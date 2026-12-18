// SATSO MTAL Portalı — Node.js + Express + pg + WebSocket Sunucusu
// Neon PostgreSQL şeması (classes, roles, permissions, role_permissions, users, user_roles, sessions, chat_channels, chat_messages, announcements, audit_logs) ile uyumludur.

const express = require('express');
const cookieParser = require('cookie-parser');
const crypto = require('crypto');
const fs = require('fs');
const path = require('path');
const http = require('http');
const { Pool } = require('pg');
const { WebSocketServer } = require('ws');

const app = express();
const PORT = Number(process.env.PORT) || 3000;

if (!process.env.DATABASE_URL) {
  console.error('HATA: DATABASE_URL ortam değişkeni tanımlı değil.');
  process.exit(1);
}

const useSsl =
  process.env.DB_SSL === 'true' ||
  process.env.DATABASE_URL.includes('sslmode=require') ||
  process.env.NODE_ENV === 'production';

const pool = new Pool({
  connectionString: process.env.DATABASE_URL,
  ssl: useSsl ? { rejectUnauthorized: false } : false
});

const SESSION_COOKIE_NAME = 'satso_session';
const CSRF_COOKIE_NAME = 'satso_csrf';
const SESSION_TTL_MS = 7 * 24 * 60 * 60 * 1000;

const MAX_IMAGE_BYTES = 25 * 1024 * 1024; // En az 25 MB resim
const MAX_PDF_BYTES = 30 * 1024 * 1024;   // En az 30 MB PDF
const MAX_VIDEO_BYTES = 30 * 1024 * 1024; // 30 MB video

const FULL_ACCESS_ROLES = new Set(['Admin', 'Developer']);
const HIGH_CONTROL_ROLES = new Set(['Admin', 'Developer', 'Manager']);
const STAFF_ROLES = new Set(['Meslek Ö.', 'Kültür Ö.', 'Psikolojik Rehber (PDR)', 'Müdür', 'Müdür Yardımcısı']);
const SMARTBOARD_ROLES = new Set(['Akıllı Tahta']);

const BUILTIN_ADMIN_USERNAME = 'admin';
const BUILTIN_ADMIN_PASSWORD = process.env.BUILTIN_ADMIN_PASSWORD || 'Admin1234';

const loginAttempts = new Map();
const builtinSessions = new Map();
const smartboardStates = new Map();
const userAvatarCache = new Map();

app.set('trust proxy', 1);
app.use(express.json({ limit: '95mb' }));
app.use(cookieParser());
app.use(express.static(__dirname));

function sha256(value) {
  return crypto.createHash('sha256').update(String(value)).digest('hex');
}

function hashPassword(password, salt = crypto.randomBytes(16).toString('hex')) {
  const derived = crypto.scryptSync(String(password), salt, 64).toString('hex');
  return `${salt}:${derived}`;
}

function verifyPassword(password, storedHash) {
  if (!storedHash || !storedHash.includes(':')) return false;
  const [salt, keyHex] = storedHash.split(':');
  const keyBuf = Buffer.from(keyHex, 'hex');
  const derivedBuf = crypto.scryptSync(String(password), salt, 64);
  if (keyBuf.length !== derivedBuf.length) return false;
  return crypto.timingSafeEqual(keyBuf, derivedBuf);
}

function getLoginLockState(key) {
  const now = Date.now();
  const entry = loginAttempts.get(key);
  if (!entry) return { locked: false, retryAfterSec: 0 };
  if (entry.lockUntil && entry.lockUntil > now) {
    return { locked: true, retryAfterSec: Math.ceil((entry.lockUntil - now) / 1000) };
  }
  if (entry.lockUntil && entry.lockUntil <= now) {
    entry.lockUntil = 0;
  }
  return { locked: false, retryAfterSec: 0 };
}

function recordFailedLogin(key) {
  const now = Date.now();
  const entry = loginAttempts.get(key) || { failCount: 0, lockUntil: 0 };
  entry.failCount += 1;
  if (entry.failCount >= 5) {
    entry.lockUntil = now + 60 * 1000;
  } else if (entry.failCount >= 2) {
    entry.lockUntil = now + 30 * 1000;
  }
  loginAttempts.set(key, entry);
  return getLoginLockState(key);
}

function clearFailedLogin(key) {
  loginAttempts.delete(key);
}

function getBuiltinSession(tokenHash) {
  const sess = builtinSessions.get(tokenHash);
  if (!sess) return null;
  if (sess.expiresAt <= Date.now()) {
    builtinSessions.delete(tokenHash);
    return null;
  }
  return sess;
}

function cookieOptions(httpOnly = true) {
  const isProd = process.env.NODE_ENV === 'production';
  const secure = process.env.COOKIE_SECURE !== undefined ? process.env.COOKIE_SECURE === 'true' : isProd;
  const sameSite = (process.env.COOKIE_SAME_SITE || 'lax').toLowerCase();
  return {
    httpOnly,
    secure,
    sameSite: ['lax', 'strict', 'none'].includes(sameSite) ? sameSite : 'lax',
    maxAge: SESSION_TTL_MS,
    path: '/'
  };
}

function setSessionCookies(res, rawToken, csrfToken) {
  res.cookie(SESSION_COOKIE_NAME, rawToken, cookieOptions(true));
  res.cookie(CSRF_COOKIE_NAME, csrfToken, cookieOptions(false));
}

function clearSessionCookies(res) {
  const baseOpts = cookieOptions(true);
  res.clearCookie(SESSION_COOKIE_NAME, {
    path: '/',
    httpOnly: true,
    secure: baseOpts.secure,
    sameSite: baseOpts.sameSite
  });
  res.clearCookie(CSRF_COOKIE_NAME, {
    path: '/',
    httpOnly: false,
    secure: baseOpts.secure,
    sameSite: baseOpts.sameSite
  });
}

function estimateBase64Bytes(dataUrl) {
  if (!dataUrl || typeof dataUrl !== 'string') return 0;
  const commaIdx = dataUrl.indexOf(',');
  const base64Part = commaIdx >= 0 ? dataUrl.slice(commaIdx + 1) : dataUrl;
  return Math.floor((base64Part.length * 3) / 4);
}

function validateImagePayload(dataUrl, label = 'Resim') {
  if (!dataUrl || typeof dataUrl !== 'string') return { ok: false, error: `${label} verisi boş.` };
  const trimmed = dataUrl.trim();
  const isDataUrl = /^data:image\/(png|jpeg|jpg|webp|gif|bmp);base64,/i.test(trimmed);
  const isHttpUrl = /^https?:\/\/\S+/i.test(trimmed);
  if (!isDataUrl && !isHttpUrl) {
    return { ok: false, error: `Desteklenmeyen ${label.toLowerCase()} biçimi.` };
  }
  if (isDataUrl && estimateBase64Bytes(trimmed) > MAX_IMAGE_BYTES) {
    return { ok: false, error: `${label} boyutu 25 MB sınırını aşıyor.` };
  }
  return { ok: true, value: trimmed };
}

function validatePdfPayload(dataUrl) {
  if (!dataUrl || typeof dataUrl !== 'string') return { ok: false, error: 'PDF verisi boş.' };
  const trimmed = dataUrl.trim();
  const isDataUrl = /^data:application\/pdf(?:;[^,]+)?;base64,/i.test(trimmed);
  const isHttpUrl = /^https?:\/\/\S+/i.test(trimmed);
  if (!isDataUrl && !isHttpUrl) {
    return { ok: false, error: 'Desteklenmeyen PDF biçimi.' };
  }
  if (isDataUrl && estimateBase64Bytes(trimmed) > MAX_PDF_BYTES) {
    return { ok: false, error: 'PDF boyutu 30 MB sınırını aşıyor.' };
  }
  return { ok: true, value: trimmed };
}

function validateVideoPayload(dataUrl) {
  if (!dataUrl || typeof dataUrl !== 'string') return { ok: false, error: 'Video verisi boş.' };
  const trimmed = dataUrl.trim();
  const isDataUrl = /^data:video\/(mp4|webm|ogg|quicktime);base64,/i.test(trimmed);
  const isHttpUrl = /^https?:\/\/\S+/i.test(trimmed);
  if (!isDataUrl && !isHttpUrl) {
    return { ok: false, error: 'Desteklenmeyen video biçimi.' };
  }
  if (isDataUrl && estimateBase64Bytes(trimmed) > MAX_VIDEO_BYTES) {
    return { ok: false, error: 'Video boyutu 30 MB sınırını aşıyor.' };
  }
  return { ok: true, value: trimmed };
}

function buildSmartboardMenuConfig(user) {
  const allowed = Boolean(user && user.isSmartboard);
  if (!allowed) {
    return {
      enabled: false,
      menuTitle: 'Akıllı Tahta Menüsü',
      boards: [],
      tools: [],
      features: { pdfUpload: false, pen: false, eraser: false }
    };
  }

  return {
    enabled: true,
    menuTitle: 'Akıllı Tahta Menüsü',
    boards: [
      { id: 'whiteboard', label: 'Beyaz Tahta', background: '#ffffff', inkColor: '#111827' },
      { id: 'chalkboard', label: 'Kara Tahta', background: '#14261c', inkColor: '#f8fafc' }
    ],
    tools: [
      { id: 'smart-pen', label: 'Akıllı Tahta Kalem', defaultColor: '#2563eb', defaultSize: 5 },
      { id: 'pen', label: 'Kalem', defaultColor: '#111827', defaultSize: 3 },
      { id: 'eraser', label: 'Silgi', defaultSize: 22 }
    ],
    features: {
      pdfUpload: true,
      maxPdfSizeMB: 30,
      pen: true,
      eraser: true
    }
  };
}

async function ensureDefaultGroupChannels() {
  try {
    await pool.query(
      `INSERT INTO chat_channels (slug, name, channel_type, class_id, required_role_name, description)
       VALUES
         ('stajyer-grup', 'Stajyer Grup', 'group', NULL, 'Stajyer Öğrenci', 'Stajyer Öğrenci rolüne sahip kullanıcılar için grup sohbet kanalı'),
         ('yks-grup', 'YKS Grup', 'group', NULL, 'YKS Grup', 'YKS Grup rolüne sahip kullanıcılar için grup sohbet kanalı')
       ON CONFLICT (slug) DO UPDATE
       SET name = EXCLUDED.name,
           channel_type = EXCLUDED.channel_type,
           required_role_name = EXCLUDED.required_role_name,
           description = EXCLUDED.description`
    );
  } catch (err) {
    console.warn('Grup kanalları kontrolü atlandı:', err.message);
  }
}

async function getUserWithAccess(userId) {
  if (userId === 'builtin-admin') {
    const cachedAvatar = userAvatarCache.get('builtin-admin') || null;
    const baseUser = {
      id: 'builtin-admin',
      username: BUILTIN_ADMIN_USERNAME,
      displayName: 'Admin',
      full_name: 'Admin',
      bio: 'Yerleşik Yönetici Hesabı',
      avatar_url: cachedAvatar,
      avatarUrl: cachedAvatar,
      classes: [],
      roles: ['Admin'],
      permissions: [
        'users.manage',
        'roles.assign',
        'announcements.create',
        'announcements.delete',
        'chat.use',
        'chat.moderate',
        'audit.read'
      ],
      isFullAccess: true,
      isHighControl: true,
      isTeacherPanel: false,
      isSmartboard: false
    };
    return {
      ...baseUser,
      smartboardMenu: buildSmartboardMenuConfig(baseUser)
    };
  }

  const userRes = await pool.query(
    `SELECT u.id, u.username, u.full_name, u.class_id, u.bio, u.is_active, c.name AS class_name
     FROM users u
     LEFT JOIN classes c ON c.id = u.class_id
     WHERE u.id = $1 AND u.is_active = TRUE`,
    [userId]
  );
  const user = userRes.rows[0];
  if (!user) return null;

  const rolesRes = await pool.query(
    `SELECT r.name
     FROM user_roles ur
     JOIN roles r ON r.id = ur.role_id
     WHERE ur.user_id = $1`,
    [userId]
  );

  const roleNames = rolesRes.rows.map((r) => r.name);
  if (user.class_name && !roleNames.includes(user.class_name)) {
    roleNames.push(user.class_name);
  }

  const permsRes = await pool.query(
    `SELECT DISTINCT p.code
     FROM permissions p
     JOIN role_permissions rp ON rp.permission_id = p.id
     JOIN roles r ON r.id = rp.role_id
     WHERE r.name = ANY($1::text[])`,
    [roleNames.length ? roleNames : ['Ziyaretçi']]
  );

  const permissions = permsRes.rows.map((p) => p.code);
  const isFullAccess = roleNames.some((r) => FULL_ACCESS_ROLES.has(r));
  const isHighControl = roleNames.some((r) => HIGH_CONTROL_ROLES.has(r));
  const isTeacherPanel = roleNames.some((r) => STAFF_ROLES.has(r));
  const isSmartboard = roleNames.some((r) => SMARTBOARD_ROLES.has(r));
  const cachedAvatar = userAvatarCache.get(String(user.id)) || null;

  const enriched = {
    ...user,
    displayName: user.full_name,
    avatar_url: cachedAvatar,
    avatarUrl: cachedAvatar,
    classes: user.class_name ? [user.class_name] : [],
    roles: roleNames,
    permissions,
    isFullAccess,
    isHighControl,
    isTeacherPanel,
    isSmartboard
  };

  return {
    ...enriched,
    smartboardMenu: buildSmartboardMenuConfig(enriched)
  };
}

function canAccessChannel(user, channel) {
  if (!user) return false;
  if (user.isFullAccess) return true;
  if (user.isSmartboard && !user.isHighControl && !user.isTeacherPanel) return false;
  if (!user.permissions.includes('chat.use') && !user.permissions.includes('chat.moderate')) return false;
  if (channel.channel_type === 'class') {
    return Boolean(channel.required_role_name && user.roles.includes(channel.required_role_name));
  }
  if (!channel.required_role_name) return true;
  return user.roles.includes(channel.required_role_name);
}

function requireSmartboardAccount(req, res, next) {
  if (!req.user) return res.status(401).json({ error: 'Oturum açmanız gerekiyor.' });
  if (!req.user.isSmartboard) {
    return res.status(403).json({ error: 'Bu özellik yalnızca Akıllı Tahta hesabına özeldir.' });
  }
  next();
}

async function attachAuth(req, res, next) {
  try {
    const rawToken = req.cookies[SESSION_COOKIE_NAME];
    req.user = null;
    req.session = null;
    if (!rawToken) return next();

    const tokenHash = sha256(rawToken);
    const builtinSess = getBuiltinSession(tokenHash);
    if (builtinSess) {
      req.user = await getUserWithAccess('builtin-admin');
      req.session = {
        id: builtinSess.id,
        user_id: 'builtin-admin',
        csrf_secret: builtinSess.csrfSecret,
        expires_at: new Date(builtinSess.expiresAt)
      };
      return next();
    }

    const sessRes = await pool.query(
      `SELECT id, user_id, csrf_secret, expires_at
       FROM sessions
       WHERE token_hash = $1 AND expires_at > NOW()`,
      [tokenHash]
    );
    const session = sessRes.rows[0];
    if (!session) {
      clearSessionCookies(res);
      return next();
    }

    const user = await getUserWithAccess(session.user_id);
    if (!user) {
      await pool.query('DELETE FROM sessions WHERE id = $1', [session.id]);
      clearSessionCookies(res);
      return next();
    }

    req.user = user;
    req.session = session;
    next();
  } catch (err) {
    next(err);
  }
}

function requireAuth(req, res, next) {
  if (!req.user) return res.status(401).json({ error: 'Oturum açmanız gerekiyor.' });
  next();
}

function requirePermission(permCode) {
  return (req, res, next) => {
    if (!req.user) return res.status(401).json({ error: 'Oturum açmanız gerekiyor.' });
    if (req.user.isFullAccess || req.user.permissions.includes(permCode)) return next();
    return res.status(403).json({ error: 'Bu işlem için yetkiniz bulunmuyor.' });
  };
}

function requireCsrf(req, res, next) {
  if (['GET', 'HEAD', 'OPTIONS'].includes(req.method)) return next();
  if (req.path === '/api/auth/login') return next();
  if (!req.session) return next();

  const headerToken = req.get('x-csrf-token') || '';
  const expected = sha256(req.session.csrf_secret);
  if (!headerToken || headerToken.length !== expected.length) {
    return res.status(403).json({ error: 'Geçersiz CSRF doğrulaması.' });
  }
  const ok = crypto.timingSafeEqual(Buffer.from(headerToken), Buffer.from(expected));
  if (!ok) return res.status(403).json({ error: 'Geçersiz CSRF doğrulaması.' });
  next();
}

async function writeAuditLog(req, action, targetType, targetId = null, metadata = {}) {
  try {
    const actorId = req.user && req.user.id !== 'builtin-admin' ? req.user.id : null;
    await pool.query(
      `INSERT INTO audit_logs (actor_id, action, target_type, target_id, metadata)
       VALUES ($1, $2, $3, $4, $5::jsonb)`,
      [actorId, action, targetType, targetId ? String(targetId) : null, JSON.stringify(metadata)]
    );
  } catch (err) {
    console.error('Audit log yazılamadı:', err.message);
  }
}

app.use(attachAuth);
app.use(requireCsrf);

app.post('/api/auth/login', async (req, res, next) => {
  try {
    const username = String(req.body.username || '').trim().toLowerCase();
    const password = String(req.body.password || '');
    if (!username || !password) {
      return res.status(400).json({ error: 'Kullanıcı adı ve şifre zorunludur.' });
    }

    const attemptKey = `${req.ip || 'ip'}:${username}`;
    const lockState = getLoginLockState(attemptKey);
    if (lockState.locked) {
      return res.status(429).json({
        error: `Çok fazla hatalı giriş denemesi. ${lockState.retryAfterSec} saniye bekleyin.`
      });
    }

    let authUserId = null;
    if (username === BUILTIN_ADMIN_USERNAME && password === BUILTIN_ADMIN_PASSWORD) {
      authUserId = 'builtin-admin';
    } else {
      const uRes = await pool.query(
        'SELECT id, username, password_hash, is_active FROM users WHERE LOWER(username) = $1',
        [username]
      );
      const row = uRes.rows[0];
      if (!row || !row.is_active || !verifyPassword(password, row.password_hash)) {
        const nextLock = recordFailedLogin(attemptKey);
        return res.status(nextLock.locked ? 429 : 401).json({
          error: nextLock.locked
            ? `Hatalı giriş. ${nextLock.retryAfterSec} saniye bekleyin.`
            : 'Kullanıcı adı veya şifre hatalı.'
        });
      }
      authUserId = row.id;
    }

    clearFailedLogin(attemptKey);
    const rawToken = crypto.randomBytes(32).toString('hex');
    const tokenHash = sha256(rawToken);
    const csrfSecret = crypto.randomBytes(24).toString('hex');
    const csrfPublicToken = sha256(csrfSecret);
    const expiresAtMs = Date.now() + SESSION_TTL_MS;

    if (authUserId === 'builtin-admin') {
      builtinSessions.set(tokenHash, {
        id: `builtin-${crypto.randomBytes(8).toString('hex')}`,
        userId: 'builtin-admin',
        csrfSecret,
        expiresAt: expiresAtMs
      });
    } else {
      await pool.query(
        `INSERT INTO sessions (user_id, token_hash, csrf_secret, ip_address, user_agent, expires_at)
         VALUES ($1, $2, $3, $4, $5, $6)`,
        [authUserId, tokenHash, csrfSecret, req.ip, req.get('user-agent') || '', new Date(expiresAtMs)]
      );
    }

    setSessionCookies(res, rawToken, csrfPublicToken);
    const user = await getUserWithAccess(authUserId);
    req.user = user;
    await writeAuditLog(req, 'auth.login', 'user', authUserId === 'builtin-admin' ? null : authUserId, { username });
    res.json({ authenticated: true, user, csrfToken: csrfPublicToken });
  } catch (err) {
    next(err);
  }
});

app.post('/api/auth/logout', async (req, res, next) => {
  try {
    if (req.session) {
      if (String(req.session.id).startsWith('builtin-')) {
        const rawToken = req.cookies[SESSION_COOKIE_NAME];
        if (rawToken) builtinSessions.delete(sha256(rawToken));
      } else {
        await pool.query('DELETE FROM sessions WHERE id = $1', [req.session.id]);
      }
      await writeAuditLog(req, 'auth.logout', 'user', req.user && req.user.id !== 'builtin-admin' ? req.user.id : null);
    }
    clearSessionCookies(res);
    res.json({ ok: true });
  } catch (err) {
    next(err);
  }
});

app.get('/api/auth/me', (req, res) => {
  res.json({
    authenticated: Boolean(req.user),
    user: req.user || null,
    csrfToken: req.session ? sha256(req.session.csrf_secret) : null
  });
});

app.get('/api/users/directory', requireAuth, async (_req, res, next) => {
  try {
    const usersRes = await pool.query(
      `SELECT u.id, u.username, u.full_name AS display_name, u.bio, u.class_id,
              c.name AS class_name,
              COALESCE(array_agg(r.name) FILTER (WHERE r.name IS NOT NULL), '{}') AS roles
       FROM users u
       LEFT JOIN classes c ON c.id = u.class_id
       LEFT JOIN user_roles ur ON ur.user_id = u.id
       LEFT JOIN roles r ON r.id = ur.role_id
       WHERE u.is_active = TRUE
       GROUP BY u.id, c.name
       ORDER BY u.full_name ASC, u.username ASC`
    );

    const users = usersRes.rows.map((u) => {
      const avatar = userAvatarCache.get(String(u.id)) || null;
      return {
        ...u,
        avatar_url: avatar,
        avatarUrl: avatar
      };
    });

    res.json({ users });
  } catch (err) {
    next(err);
  }
});

app.get('/api/portal/bootstrap', async (req, res, next) => {
  try {
    const [classesRes, announcementsRes] = await Promise.all([
      pool.query('SELECT id, name, track, sort_order FROM classes ORDER BY sort_order ASC, name ASC'),
      pool.query(
        `SELECT a.id, a.category, a.title, a.summary, a.published_at, u.full_name AS author_name
         FROM announcements a
         LEFT JOIN users u ON u.id = a.author_id
         ORDER BY a.published_at DESC
         LIMIT 50`
      )
    ]);

    res.json({
      authenticated: Boolean(req.user),
      user: req.user || null,
      classes: classesRes.rows,
      announcements: announcementsRes.rows,
      workshops: [],
      mediaLimits: {
        imageMaxBytes: MAX_IMAGE_BYTES,
        imageMaxMB: 25,
        pdfMaxBytes: MAX_PDF_BYTES,
        pdfMaxMB: 30,
        videoMaxBytes: MAX_VIDEO_BYTES,
        videoMaxMB: 30
      }
    });
  } catch (err) {
    next(err);
  }
});

app.get('/api/smartboard/state', requireSmartboardAccount, (req, res) => {
  const key = String(req.user.id);
  const current = smartboardStates.get(key) || {
    boardMode: 'whiteboard',
    activeTool: 'smart-pen',
    color: '#2563eb',
    brushSize: 5,
    strokes: [],
    pdf: null,
    updatedAt: new Date().toISOString()
  };

  res.json({
    menu: req.user.smartboardMenu,
    state: current
  });
});

app.post('/api/smartboard/state', requireSmartboardAccount, (req, res) => {
  const key = String(req.user.id);
  const prev = smartboardStates.get(key) || {
    boardMode: 'whiteboard',
    activeTool: 'smart-pen',
    color: '#2563eb',
    brushSize: 5,
    strokes: [],
    pdf: null
  };

  const boardMode = req.body.boardMode === 'chalkboard' ? 'chalkboard' : 'whiteboard';
  const validTools = new Set(['smart-pen', 'pen', 'eraser']);
  const activeTool = validTools.has(req.body.activeTool) ? req.body.activeTool : prev.activeTool;
  const color = typeof req.body.color === 'string' && req.body.color.trim()
    ? req.body.color.trim().slice(0, 32)
    : boardMode === 'chalkboard'
      ? '#f8fafc'
      : '#2563eb';
  const rawSize = Number(req.body.brushSize);
  const brushSize = Number.isFinite(rawSize) ? Math.min(80, Math.max(1, rawSize)) : prev.brushSize;
  const strokes = Array.isArray(req.body.strokes) ? req.body.strokes.slice(-500) : prev.strokes;

  const nextState = {
    ...prev,
    boardMode,
    activeTool,
    color,
    brushSize,
    strokes,
    updatedAt: new Date().toISOString()
  };

  smartboardStates.set(key, nextState);
  res.json({ ok: true, state: nextState });
});

app.post('/api/smartboard/pdf', requireSmartboardAccount, (req, res) => {
  const key = String(req.user.id);
  const prev = smartboardStates.get(key) || {
    boardMode: 'whiteboard',
    activeTool: 'smart-pen',
    color: '#2563eb',
    brushSize: 5,
    strokes: [],
    pdf: null
  };

  if (req.body.clear === true) {
    const cleared = { ...prev, pdf: null, updatedAt: new Date().toISOString() };
    smartboardStates.set(key, cleared);
    return res.json({ ok: true, state: cleared });
  }

  const pdfName = String(req.body.pdfName || 'ders-notu.pdf').trim().slice(0, 255) || 'ders-notu.pdf';
  const rawPdf = req.body.pdfDataUrl || req.body.pdf_data_url || req.body.pdfUrl || '';
  const pdfCheck = validatePdfPayload(rawPdf);
  if (!pdfCheck.ok) {
    return res.status(400).json({ error: pdfCheck.error });
  }

  const nextState = {
    ...prev,
    pdf: {
      name: pdfName,
      dataUrl: pdfCheck.value,
      uploadedAt: new Date().toISOString()
    },
    updatedAt: new Date().toISOString()
  };

  smartboardStates.set(key, nextState);
  res.json({ ok: true, state: nextState });
});

async function handleProfileUpdate(req, res, next) {
  try {
    const rawAvatar =
      req.body.avatarDataUrl ??
      req.body.avatar_data_url ??
      req.body.avatarUrl ??
      req.body.avatar_url ??
      req.body.photoDataUrl ??
      req.body.photo_data_url ??
      req.body.photoUrl ??
      req.body.photo_url;

    let nextAvatar = undefined;
    if (rawAvatar === '' || rawAvatar === null || req.body.removeAvatar === true) {
      nextAvatar = null;
    } else if (typeof rawAvatar === 'string' && rawAvatar.trim()) {
      const imgCheck = validateImagePayload(rawAvatar, 'Profil resmi');
      if (!imgCheck.ok) {
        return res.status(400).json({ error: imgCheck.error });
      }
      nextAvatar = imgCheck.value;
    }

    if (req.user.id === 'builtin-admin') {
      if (nextAvatar !== undefined) {
        if (nextAvatar) userAvatarCache.set('builtin-admin', nextAvatar);
        else userAvatarCache.delete('builtin-admin');
      }
      const updatedAdmin = await getUserWithAccess('builtin-admin');
      return res.json({
        ok: true,
        user: updatedAdmin,
        avatar_url: updatedAdmin.avatar_url,
        avatarUrl: updatedAdmin.avatarUrl
      });
    }

    const displayName = String(req.body.displayName ?? req.body.full_name ?? req.user.full_name ?? '').trim();
    const bio = String(req.body.bio ?? req.user.bio ?? '').trim();
    if (!displayName || displayName.length > 80 || bio.length > 500) {
      return res.status(400).json({ error: 'Geçersiz profil bilgileri.' });
    }

    await pool.query('UPDATE users SET full_name = $1, bio = $2, updated_at = NOW() WHERE id = $3', [
      displayName,
      bio,
      req.user.id
    ]);

    if (nextAvatar !== undefined) {
      if (nextAvatar) userAvatarCache.set(String(req.user.id), nextAvatar);
      else userAvatarCache.delete(String(req.user.id));
    }

    const updatedUser = await getUserWithAccess(req.user.id);
    res.json({
      ok: true,
      user: updatedUser,
      avatar_url: updatedUser.avatar_url,
      avatarUrl: updatedUser.avatarUrl
    });
  } catch (err) {
    next(err);
  }
}

app.put('/api/profile', requireAuth, handleProfileUpdate);
app.post('/api/profile', requireAuth, handleProfileUpdate);
app.post('/api/profile/avatar', requireAuth, handleProfileUpdate);

app.post('/api/announcements', requirePermission('announcements.create'), async (req, res, next) => {
  try {
    const category = String(req.body.category || 'Duyuru').trim() || 'Duyuru';
    const title = String(req.body.title || '').trim();
    const summary = String(req.body.summary || '').trim();
    if (!title || title.length > 180 || !summary || summary.length > 2500) {
      return res.status(400).json({ error: 'Duyuru başlığı ve özeti zorunludur.' });
    }

    const authorId = req.user.id === 'builtin-admin' ? null : req.user.id;
    const ins = await pool.query(
      `INSERT INTO announcements (author_id, category, title, summary)
       VALUES ($1, $2, $3, $4)
       RETURNING id, category, title, summary, published_at`,
      [authorId, category, title, summary]
    );
    await writeAuditLog(req, 'announcement.create', 'announcement', ins.rows[0].id, { title });
    res.status(201).json({ announcement: { ...ins.rows[0], author_name: req.user.full_name } });
  } catch (err) {
    next(err);
  }
});

app.post('/api/admin/news', requirePermission('announcements.create'), async (req, res, next) => {
  req.url = '/api/announcements';
  app.handle(req, res, next);
});

app.delete('/api/announcements/:id', requirePermission('announcements.delete'), async (req, res, next) => {
  try {
    const del = await pool.query('DELETE FROM announcements WHERE id = $1 RETURNING id', [req.params.id]);
    if (!del.rowCount) return res.status(404).json({ error: 'Duyuru bulunamadı.' });
    await writeAuditLog(req, 'announcement.delete', 'announcement', req.params.id);
    res.json({ ok: true });
  } catch (err) {
    next(err);
  }
});

app.delete('/api/admin/news/:id', requirePermission('announcements.delete'), async (req, res, next) => {
  req.url = `/api/announcements/${encodeURIComponent(req.params.id)}`;
  app.handle(req, res, next);
});

app.get('/api/chat/channels', requireAuth, async (req, res, next) => {
  try {
    await ensureDefaultGroupChannels();
    const chRes = await pool.query(
      `SELECT ch.id, ch.slug, ch.name, ch.channel_type, ch.class_id, ch.required_role_name, ch.description,
              c.name AS class_name
       FROM chat_channels ch
       LEFT JOIN classes c ON c.id = ch.class_id
       ORDER BY ch.channel_type ASC, c.sort_order ASC NULLS LAST, ch.name ASC`
    );
    const channels = chRes.rows.filter((ch) => canAccessChannel(req.user, ch));
    res.json({ channels });
  } catch (err) {
    next(err);
  }
});

const server = http.createServer(app);
const wss = new WebSocketServer({ server, path: '/ws' });

function broadcastChannelMessage(channelId, payload) {
  const raw = JSON.stringify(payload);
  wss.clients.forEach((client) => {
    if (client.readyState === 1 && client.user && client.allowedChannelIds && client.allowedChannelIds.has(String(channelId))) {
      client.send(raw);
    }
  });
}

wss.on('connection', async (ws, req) => {
  try {
    const cookies = Object.fromEntries(
      String(req.headers.cookie || '')
        .split(';')
        .map((c) => c.trim().split('='))
        .filter(([k]) => k)
        .map(([k, ...v]) => [k, decodeURIComponent(v.join('='))])
    );
    const rawToken = cookies[SESSION_COOKIE_NAME];
    if (!rawToken) return ws.close(1008, 'Unauthorized');

    const tokenHash = sha256(rawToken);
    let user = null;
    const builtinSess = getBuiltinSession(tokenHash);
    if (builtinSess) {
      user = await getUserWithAccess('builtin-admin');
    } else {
      const sRes = await pool.query('SELECT user_id FROM sessions WHERE token_hash = $1 AND expires_at > NOW()', [tokenHash]);
      if (sRes.rows[0]) user = await getUserWithAccess(sRes.rows[0].user_id);
    }
    if (!user) return ws.close(1008, 'Unauthorized');

    const chRes = await pool.query('SELECT * FROM chat_channels');
    const allowedIds = new Set(
      chRes.rows.filter((ch) => canAccessChannel(user, ch)).map((ch) => String(ch.id))
    );

    ws.user = user;
    ws.allowedChannelIds = allowedIds;
    ws.subscribedChannelId = null;

    ws.on('message', (raw) => {
      try {
        const data = JSON.parse(String(raw));
        if (data.type === 'subscribe' && data.channelId) {
          const idStr = String(data.channelId);
          ws.subscribedChannelId = ws.allowedChannelIds.has(idStr) ? idStr : null;
        }
      } catch (_err) {}
    });
  } catch (_err) {
    ws.close(1011, 'Error');
  }
});

function formatChatMessageRow(row) {
  const rawStored = row.photo_url || row.photo_data_url || null;
  const isPdfFromStored = typeof rawStored === 'string' && (/^data:application\/pdf/i.test(rawStored) || /\.pdf($|\?)/i.test(rawStored));
  const isVideoFromStored = typeof rawStored === 'string' && (/^data:video\//i.test(rawStored) || /\.(mp4|webm|ogg|mov)($|\?)/i.test(rawStored));

  const photoUrl = row.photo_data_url || (!isPdfFromStored && !isVideoFromStored ? rawStored : null);
  const videoUrl = row.video_data_url || (isVideoFromStored ? rawStored : null);
  const pdfUrl = row.pdf_data_url || (isPdfFromStored ? rawStored : null);

  return {
    id: row.id,
    channel_id: row.channel_id,
    sender_id: row.sender_id,
    body: row.body ?? row.content ?? '',
    content: row.body ?? row.content ?? '',
    photo_url: photoUrl,
    photo_data_url: photoUrl,
    video_url: videoUrl,
    video_data_url: videoUrl,
    video_name: row.video_name || null,
    pdf_url: pdfUrl,
    pdf_data_url: pdfUrl,
    pdf_name: row.pdf_name || null,
    created_at: row.created_at,
    sender_name: row.sender_name,
    sender_username: row.sender_username
  };
}

async function handleGetMessages(req, res, next) {
  try {
    const channelId = req.query.channelId || req.params.channelId;
    const chRes = await pool.query('SELECT * FROM chat_channels WHERE id = $1', [channelId]);
    const channel = chRes.rows[0];
    if (!channel) return res.status(404).json({ error: 'Kanal bulunamadı.' });
    if (!canAccessChannel(req.user, channel)) {
      return res.status(403).json({ error: 'Bu kanala erişim yetkiniz yok.' });
    }

    const msgRes = await pool.query(
      `SELECT m.id, m.channel_id, m.sender_id, m.content AS body, m.photo_url AS photo_data_url,
              m.pdf_name, m.created_at, u.full_name AS sender_name, u.username AS sender_username
       FROM chat_messages m
       JOIN users u ON u.id = m.sender_id
       WHERE m.channel_id = $1 AND m.is_deleted = FALSE
       ORDER BY m.created_at ASC
       LIMIT 100`,
      [channel.id]
    );
    res.json({ messages: msgRes.rows.map(formatChatMessageRow) });
  } catch (err) {
    next(err);
  }
}

app.get('/api/chat/messages', requireAuth, handleGetMessages);
app.get('/api/chat/channels/:channelId/messages', requireAuth, handleGetMessages);

async function handlePostMessage(req, res, next) {
  try {
    if (req.user.id === 'builtin-admin') {
      return res.status(400).json({ error: 'Mesaj göndermek için veritabanında tanımlı bir kullanıcı hesabı kullanın.' });
    }
    const channelId = req.body.channelId || req.params.channelId;
    const body = String(req.body.body || req.body.content || '').trim();

    const rawPhoto = req.body.photoDataUrl || req.body.photo_data_url || req.body.photoUrl || req.body.photo_url || null;
    const rawVideo = req.body.videoDataUrl || req.body.video_data_url || req.body.videoUrl || req.body.video_url || null;
    const rawPdf = req.body.pdfDataUrl || req.body.pdf_data_url || req.body.pdfUrl || req.body.pdf_url || null;

    let photoDataUrl = null;
    if (rawPhoto) {
      const check = validateImagePayload(rawPhoto, 'Fotoğraf');
      if (!check.ok) return res.status(400).json({ error: check.error });
      photoDataUrl = check.value;
    }

    let videoDataUrl = null;
    let videoName = null;
    if (rawVideo) {
      const check = validateVideoPayload(rawVideo);
      if (!check.ok) return res.status(400).json({ error: check.error });
      videoDataUrl = check.value;
      videoName = (req.body.videoName || req.body.video_name)
        ? String(req.body.videoName || req.body.video_name).trim().slice(0, 255)
        : 'video.mp4';
    }

    let pdfDataUrl = null;
    let pdfName = null;
    if (rawPdf) {
      const check = validatePdfPayload(rawPdf);
      if (!check.ok) return res.status(400).json({ error: check.error });
      pdfDataUrl = check.value;
      pdfName = (req.body.pdfName || req.body.pdf_name)
        ? String(req.body.pdfName || req.body.pdf_name).trim().slice(0, 255)
        : 'belge.pdf';
    } else if (req.body.pdfName || req.body.pdf_name) {
      pdfName = String(req.body.pdfName || req.body.pdf_name).trim().slice(0, 255);
    }

    if (!body && !photoDataUrl && !videoDataUrl && !pdfDataUrl && !pdfName) {
      return res.status(400).json({ error: 'Mesaj veya dosya boş olamaz.' });
    }
    if (body.length > 1000) {
      return res.status(400).json({ error: 'Mesaj en fazla 1000 karakter olabilir.' });
    }

    const chRes = await pool.query('SELECT * FROM chat_channels WHERE id = $1', [channelId]);
    const channel = chRes.rows[0];
    if (!channel) return res.status(404).json({ error: 'Kanal bulunamadı.' });
    if (!canAccessChannel(req.user, channel)) {
      return res.status(403).json({ error: 'Bu kanala mesaj gönderme yetkiniz yok.' });
    }

    const storedAttachmentUrl = photoDataUrl || pdfDataUrl || videoDataUrl || null;
    const storedFileName = pdfName || videoName || null;

    const ins = await pool.query(
      `INSERT INTO chat_messages (channel_id, sender_id, content, photo_url, pdf_name)
       VALUES ($1, $2, $3, $4, $5)
       RETURNING id, channel_id, sender_id, content AS body, photo_url AS photo_data_url, pdf_name, created_at`,
      [channel.id, req.user.id, body, storedAttachmentUrl, storedFileName]
    );

    const message = formatChatMessageRow({
      ...ins.rows[0],
      photo_data_url: photoDataUrl,
      video_data_url: videoDataUrl,
      video_name: videoName,
      pdf_data_url: pdfDataUrl,
      pdf_name: pdfName,
      sender_name: req.user.full_name,
      sender_username: req.user.username
    });

    broadcastChannelMessage(channel.id, { type: 'message', message });
    res.status(201).json({ message });
  } catch (err) {
    next(err);
  }
}

app.post('/api/chat/messages', requireAuth, handlePostMessage);
app.post('/api/chat/channels/:channelId/messages', requireAuth, handlePostMessage);

app.delete('/api/chat/messages/:messageId', requireAuth, async (req, res, next) => {
  try {
    const mRes = await pool.query('SELECT id, sender_id, channel_id FROM chat_messages WHERE id = $1', [req.params.messageId]);
    const msg = mRes.rows[0];
    if (!msg) return res.status(404).json({ error: 'Mesaj bulunamadı.' });

    const canModerate = req.user.isHighControl || req.user.permissions.includes('chat.moderate');
    if (msg.sender_id !== req.user.id && !canModerate) {
      return res.status(403).json({ error: 'Bu mesajı silme yetkiniz yok.' });
    }

    await pool.query('UPDATE chat_messages SET is_deleted = TRUE WHERE id = $1', [msg.id]);
    await writeAuditLog(req, 'chat.message.delete', 'chat_message', msg.id, { channelId: msg.channel_id });
    broadcastChannelMessage(msg.channel_id, { type: 'message.delete', messageId: msg.id, channelId: msg.channel_id });
    res.json({ ok: true });
  } catch (err) {
    next(err);
  }
});

app.get('/api/admin/overview', requireAuth, async (req, res, next) => {
  try {
    const canManageUsers = req.user.isFullAccess || req.user.permissions.includes('users.manage');
    const canAssignRoles = req.user.isFullAccess || req.user.permissions.includes('roles.assign');
    if (!canManageUsers && !canAssignRoles) {
      return res.status(403).json({ error: 'Bu işlem için yetkiniz bulunmuyor.' });
    }

    const [usersRes, classesRes, rolesRes, auditRes] = await Promise.all([
      pool.query(
        `SELECT u.id, u.username, u.full_name AS display_name, u.bio, u.class_id, u.is_active, u.created_at,
                c.name AS class_name,
                COALESCE(array_agg(r.name) FILTER (WHERE r.name IS NOT NULL), '{}') AS roles
         FROM users u
         LEFT JOIN classes c ON c.id = u.class_id
         LEFT JOIN user_roles ur ON ur.user_id = u.id
         LEFT JOIN roles r ON r.id = ur.role_id
         GROUP BY u.id, c.name
         ORDER BY u.created_at DESC`
      ),
      pool.query('SELECT id, name, track, sort_order FROM classes ORDER BY sort_order ASC, name ASC'),
      pool.query('SELECT id, name, category, description FROM roles ORDER BY category ASC, name ASC'),
      pool.query(
        `SELECT al.id, al.action, al.target_type, al.target_id, al.metadata, al.created_at,
                u.full_name AS actor_name
         FROM audit_logs al
         LEFT JOIN users u ON u.id = al.actor_id
         ORDER BY al.created_at DESC
         LIMIT 50`
      )
    ]);

    const users = usersRes.rows.map((u) => {
      const avatar = userAvatarCache.get(String(u.id)) || null;
      return {
        ...u,
        avatar_url: avatar,
        avatarUrl: avatar
      };
    });

    res.json({
      users,
      classes: classesRes.rows,
      roles: rolesRes.rows,
      auditLogs: auditRes.rows
    });
  } catch (err) {
    next(err);
  }
});

app.post('/api/admin/users', requirePermission('users.manage'), async (req, res, next) => {
  const client = await pool.connect();
  try {
    const username = String(req.body.username || '').trim().toLowerCase();
    const fullName = String(req.body.fullName || req.body.displayName || '').trim() || username;
    const password = String(req.body.password || '');
    const className = String(req.body.className || '').trim();
    const bio = String(req.body.bio || '').trim();
    const roleNames = Array.isArray(req.body.roles) ? [...req.body.roles] : [];

    if (!/^[a-z0-9_.-]{3,40}$/.test(username) || password.length < 6) {
      return res.status(400).json({ error: 'Geçerli kullanıcı adı (en az 3 karakter) ve parola (en az 6 karakter) girin.' });
    }

    let classId = null;
    if (className) {
      const cRes = await client.query('SELECT id, name FROM classes WHERE name = $1', [className]);
      if (cRes.rows[0]) {
        classId = cRes.rows[0].id;
        if (!roleNames.includes(cRes.rows[0].name)) {
          roleNames.push(cRes.rows[0].name);
        }
      }
    }

    await client.query('BEGIN');
    const uIns = await client.query(
      `INSERT INTO users (username, full_name, password_hash, class_id, bio)
       VALUES ($1, $2, $3, $4, $5)
       RETURNING id, username, full_name, class_id`,
      [username, fullName, hashPassword(password), classId, bio]
    );
    const createdUser = uIns.rows[0];

    for (const rName of roleNames) {
      const rRes = await client.query('SELECT id FROM roles WHERE name = $1', [rName]);
      if (rRes.rows[0]) {
        await client.query('INSERT INTO user_roles (user_id, role_id) VALUES ($1, $2) ON CONFLICT DO NOTHING', [
          createdUser.id,
          rRes.rows[0].id
        ]);
      }
    }

    await client.query('COMMIT');
    await writeAuditLog(req, 'user.create', 'user', createdUser.id, { username, roles: roleNames });
    res.status(201).json({ user: createdUser });
  } catch (err) {
    await client.query('ROLLBACK');
    if (err.code === '23505') return res.status(409).json({ error: 'Bu kullanıcı adı zaten kullanımda.' });
    next(err);
  } finally {
    client.release();
  }
});

async function handleAdminUpdateUser(req, res, next) {
  const client = await pool.connect();
  try {
    const targetId = req.params.userId;
    const existingRes = await client.query('SELECT id, username, full_name, class_id FROM users WHERE id = $1', [targetId]);
    const existingUser = existingRes.rows[0];
    if (!existingUser) return res.status(404).json({ error: 'Kullanıcı bulunamadı.' });

    const nextUsername = req.body.username !== undefined
      ? String(req.body.username || '').trim().toLowerCase()
      : existingUser.username;
    if (!/^[a-z0-9_.-]{3,40}$/.test(nextUsername)) {
      return res.status(400).json({ error: 'Geçerli bir kullanıcı adı girin (en az 3 karakter).' });
    }

    const nextDisplayName = req.body.displayName !== undefined || req.body.fullName !== undefined
      ? (String(req.body.displayName ?? req.body.fullName ?? '').trim() || nextUsername)
      : existingUser.full_name;

    const nextPassword = req.body.password !== undefined ? String(req.body.password) : '';
    if (nextPassword && nextPassword.length < 6) {
      return res.status(400).json({ error: 'Yeni şifre en az 6 karakter olmalıdır.' });
    }

    let nextClassId = existingUser.class_id;
    let nextClassName = null;
    if (req.body.className !== undefined) {
      const clsStr = String(req.body.className || '').trim();
      if (!clsStr) {
        nextClassId = null;
      } else {
        const cRes = await client.query('SELECT id, name FROM classes WHERE name = $1', [clsStr]);
        if (cRes.rows[0]) {
          nextClassId = cRes.rows[0].id;
          nextClassName = cRes.rows[0].name;
        }
      }
    }

    const roleNames = Array.isArray(req.body.roles) ? [...req.body.roles] : null;
    if (roleNames && nextClassName && !roleNames.includes(nextClassName)) {
      roleNames.push(nextClassName);
    }

    await client.query('BEGIN');
    if (nextPassword) {
      await client.query(
        'UPDATE users SET username = $1, full_name = $2, password_hash = $3, class_id = $4, updated_at = NOW() WHERE id = $5',
        [nextUsername, nextDisplayName, hashPassword(nextPassword), nextClassId, targetId]
      );
    } else {
      await client.query(
        'UPDATE users SET username = $1, full_name = $2, class_id = $3, updated_at = NOW() WHERE id = $4',
        [nextUsername, nextDisplayName, nextClassId, targetId]
      );
    }

    if (roleNames) {
      await client.query('DELETE FROM user_roles WHERE user_id = $1', [targetId]);
      for (const rName of roleNames) {
        const rRes = await client.query('SELECT id FROM roles WHERE name = $1', [rName]);
        if (rRes.rows[0]) {
          await client.query('INSERT INTO user_roles (user_id, role_id) VALUES ($1, $2) ON CONFLICT DO NOTHING', [
            targetId,
            rRes.rows[0].id
          ]);
        }
      }
    }

    await client.query('COMMIT');
    await writeAuditLog(req, 'user.update', 'user', targetId, {
      username: nextUsername,
      passwordChanged: Boolean(nextPassword),
      roles: roleNames
    });
    res.json({ ok: true });
  } catch (err) {
    await client.query('ROLLBACK');
    if (err.code === '23505') return res.status(409).json({ error: 'Bu kullanıcı adı zaten kullanımda.' });
    next(err);
  } finally {
    client.release();
  }
}

app.patch('/api/admin/users/:userId', requirePermission('users.manage'), handleAdminUpdateUser);
app.patch('/api/admin/users/:userId/roles', requirePermission('roles.assign'), handleAdminUpdateUser);

app.delete('/api/admin/users/:userId', requirePermission('users.manage'), async (req, res, next) => {
  try {
    const del = await pool.query('DELETE FROM users WHERE id = $1 RETURNING id', [req.params.userId]);
    if (!del.rowCount) return res.status(404).json({ error: 'Kullanıcı bulunamadı.' });
    await writeAuditLog(req, 'user.delete', 'user', req.params.userId);
    res.json({ ok: true });
  } catch (err) {
    next(err);
  }
});

app.get('*', (_req, res) => {
  const indexPath = path.join(__dirname, 'index.html');
  if (fs.existsSync(indexPath)) {
    return res.sendFile(indexPath);
  }
  return res.status(404).send('index.html bulunamadı.');
});

app.use((err, _req, res, _next) => {
  console.error('Sunucu hatası:', err);
  res.status(500).json({ error: 'Sunucu tarafında bir hata oluştu.' });
});

server.listen(PORT, () => {
  ensureDefaultGroupChannels();
  console.log(`SATSO MTAL Portalı ${PORT} portunda çalışıyor.`);
});
