// SATSO MTAL Portalı — Node.js + Express + pg + WebSocket Sunucusu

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
  ssl: useSsl ? { rejectUnauthorized: false } : false,
  max: Number(process.env.PG_POOL_MAX) || 6,
  idleTimeoutMillis: 30000,
  connectionTimeoutMillis: 10000
});

const SESSION_COOKIE_NAME = 'satso_session';
const CSRF_COOKIE_NAME = 'satso_csrf';
const SESSION_TTL_MS = 7 * 24 * 60 * 60 * 1000;

const MAX_IMAGE_BYTES = 2 * 1024 * 1024;   // 2 MB (512 MB RAM uyumlu)
const MAX_PDF_BYTES = 30 * 1024 * 1024;  // 30 MB
const MAX_VIDEO_BYTES = 30 * 1024 * 1024; // 30 MB
const ATTACHMENT_TTL_MS = 24 * 60 * 60 * 1000;

const FULL_ACCESS_ROLES = new Set(['Admin', 'Developer']);
const HIGH_CONTROL_ROLES = new Set(['Admin', 'Developer', 'Manager']);
const MESSAGE_DELETE_ROLES = new Set(['Admin', 'Manager', 'Helper']);
const STAFF_ROLES = new Set(['Meslek Ö.', 'Kültür Ö.', 'Psikolojik Rehber (PDR)', 'Müdür', 'Müdür Yardımcısı']);
const SMARTBOARD_ROLES = new Set(['Akıllı Tahta']);

const BUILTIN_ADMIN_USERNAME = 'admin';
const BUILTIN_ADMIN_PASSWORD = process.env.BUILTIN_ADMIN_PASSWORD || 'Admin1234';

const loginAttempts = new Map();
const builtinSessions = new Map();
const userAvatarCache = new Map();
const messageReplyMeta = new Map();
const chatAttachmentsStore = new Map();

const ALLOWED_IMAGE_MIMES = new Set(['image/png', 'image/jpeg', 'image/webp']);
const ALLOWED_PDF_MIME = 'application/pdf';
const ALLOWED_VIDEO_MIMES = new Set(['video/mp4', 'video/webm', 'video/ogg', 'video/quicktime']);

app.set('trust proxy', 1);
app.use(express.json({ limit: '1mb' }));
app.use(cookieParser());
app.use(express.static(__dirname));

app.get('/health', (_req, res) => {
  res.status(200).json({ ok: true });
});

app.get('/biyoloji_2.html', (_req, res) => {
  const bioPath = path.join(__dirname, 'biyoloji_2.html');
  if (fs.existsSync(bioPath)) {
    return res.sendFile(bioPath);
  }
  return res.status(404).send('biyoloji_2.html bulunamadı.');
});

app.get('/kimya_2.html', (_req, res) => {
  const chemPath = path.join(__dirname, 'kimya_2.html');
  if (fs.existsSync(chemPath)) {
    return res.sendFile(chemPath);
  }
  return res.status(404).send('kimya_2.html bulunamadı.');
});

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

function sanitizeFileName(rawName, fallback = 'dosya') {
  let decoded = fallback;
  try {
    decoded = decodeURIComponent(String(rawName || fallback));
  } catch (_e) {
    decoded = String(rawName || fallback);
  }
  const cleaned = path.basename(decoded).replace(/[^\w.\-()\s\u00C0-\u024F\u0400-\u04FF]/g, '_').trim();
  return (cleaned || fallback).slice(0, 180);
}

function pruneExpiredAttachments() {
  const now = Date.now();
  for (const [id, item] of chatAttachmentsStore.entries()) {
    if (!item || item.expiresAt <= now) {
      chatAttachmentsStore.delete(id);
    }
  }
}

async function readRawBodyWithLimit(req, maxBytes) {
  return new Promise((resolve, reject) => {
    const chunks = [];
    let total = 0;
    let aborted = false;

    req.on('data', (chunk) => {
      if (aborted) return;
      total += chunk.length;
      if (total > maxBytes) {
        aborted = true;
        reject(Object.assign(new Error('Dosya boyutu sınırını aşıyor.'), { statusCode: 413 }));
        req.destroy();
        return;
      }
      chunks.push(chunk);
    });

    req.on('end', () => {
      if (!aborted) resolve(Buffer.concat(chunks));
    });

    req.on('error', (err) => {
      if (!aborted) reject(err);
    });
  });
}

function getAvatarUrlForUserId(userId) {
  const cached = userAvatarCache.get(String(userId));
  if (!cached) return null;
  if (typeof cached === 'string') return cached;
  if (cached && cached.buffer && cached.mimeType) {
    return `/api/users/${encodeURIComponent(String(userId))}/avatar?v=${cached.version || 1}`;
  }
  return null;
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
    return { ok: false, error: `${label} boyutu 2 MB sınırını aşıyor.` };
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

async function ensureSchemaAndSeed() {
  try {
    await pool.query(`
      CREATE TABLE IF NOT EXISTS classes (
        id SERIAL PRIMARY KEY,
        name VARCHAR(60) UNIQUE NOT NULL,
        track VARCHAR(80),
        sort_order INT DEFAULT 0
      );
      CREATE TABLE IF NOT EXISTS roles (
        id SERIAL PRIMARY KEY,
        name VARCHAR(80) UNIQUE NOT NULL,
        category VARCHAR(40) DEFAULT 'general',
        description TEXT
      );
      CREATE TABLE IF NOT EXISTS permissions (
        id SERIAL PRIMARY KEY,
        code VARCHAR(80) UNIQUE NOT NULL
      );
      CREATE TABLE IF NOT EXISTS role_permissions (
        role_id INT REFERENCES roles(id) ON DELETE CASCADE,
        permission_id INT REFERENCES permissions(id) ON DELETE CASCADE,
        PRIMARY KEY (role_id, permission_id)
      );
      CREATE TABLE IF NOT EXISTS users (
        id SERIAL PRIMARY KEY,
        username VARCHAR(60) UNIQUE NOT NULL,
        full_name VARCHAR(120) NOT NULL,
        password_hash TEXT NOT NULL,
        class_id INT REFERENCES classes(id) ON DELETE SET NULL,
        bio TEXT DEFAULT '',
        is_active BOOLEAN DEFAULT TRUE,
        created_at TIMESTAMPTZ DEFAULT NOW(),
        updated_at TIMESTAMPTZ DEFAULT NOW()
      );
      CREATE TABLE IF NOT EXISTS user_roles (
        user_id INT REFERENCES users(id) ON DELETE CASCADE,
        role_id INT REFERENCES roles(id) ON DELETE CASCADE,
        PRIMARY KEY (user_id, role_id)
      );
      CREATE TABLE IF NOT EXISTS sessions (
        id SERIAL PRIMARY KEY,
        user_id INT REFERENCES users(id) ON DELETE CASCADE,
        token_hash VARCHAR(128) UNIQUE NOT NULL,
        csrf_secret VARCHAR(128) NOT NULL,
        ip_address VARCHAR(80),
        user_agent TEXT,
        expires_at TIMESTAMPTZ NOT NULL,
        created_at TIMESTAMPTZ DEFAULT NOW()
      );
      CREATE TABLE IF NOT EXISTS announcements (
        id SERIAL PRIMARY KEY,
        author_id INT REFERENCES users(id) ON DELETE SET NULL,
        category VARCHAR(80) NOT NULL DEFAULT 'Duyuru',
        title VARCHAR(200) NOT NULL,
        summary TEXT NOT NULL,
        published_at TIMESTAMPTZ DEFAULT NOW()
      );
      CREATE TABLE IF NOT EXISTS chat_channels (
        id SERIAL PRIMARY KEY,
        slug VARCHAR(100) UNIQUE NOT NULL,
        name VARCHAR(120) NOT NULL,
        channel_type VARCHAR(30) NOT NULL DEFAULT 'group',
        class_id INT REFERENCES classes(id) ON DELETE SET NULL,
        required_role_name VARCHAR(80),
        description TEXT
      );
      CREATE TABLE IF NOT EXISTS chat_messages (
        id SERIAL PRIMARY KEY,
        channel_id INT REFERENCES chat_channels(id) ON DELETE CASCADE,
        sender_id INT REFERENCES users(id) ON DELETE CASCADE,
        content TEXT DEFAULT '',
        photo_url TEXT,
        pdf_name VARCHAR(200),
        is_deleted BOOLEAN DEFAULT FALSE,
        created_at TIMESTAMPTZ DEFAULT NOW()
      );
      CREATE TABLE IF NOT EXISTS audit_logs (
        id SERIAL PRIMARY KEY,
        actor_id INT REFERENCES users(id) ON DELETE SET NULL,
        action VARCHAR(100) NOT NULL,
        target_type VARCHAR(60) NOT NULL,
        target_id VARCHAR(100),
        metadata JSONB DEFAULT '{}'::jsonb,
        created_at TIMESTAMPTZ DEFAULT NOW()
      );
    `);

    const defaultRoles = [
      ['Admin', 'highControl', 'Sistem yöneticisi'],
      ['Developer', 'highControl', 'Geliştirici'],
      ['Manager', 'highControl', 'Yönetici'],
      ['Helper', 'highControl', 'Yardımcı'],
      ['Meslek Ö.', 'teachers', 'Meslek dersi öğretmeni'],
      ['Kültür Ö.', 'teachers', 'Kültür dersi öğretmeni'],
      ['Psikolojik Rehber (PDR)', 'teachers', 'Rehberlik servisi'],
      ['Müdür', 'teachers', 'Okul müdürü'],
      ['Müdür Yardımcısı', 'teachers', 'Müdür yardımcısı'],
      ['Akıllı Tahta', 'teachers', 'Derslik akıllı tahta hesabı'],
      ['Öğrenci', 'students', 'Öğrenci'],
      ['Elektrikli Araçlar', 'students', 'Elektrikli Araçlar alanı'],
      ['Elektro Mekanik Araçlar', 'students', 'Elektro Mekanik Araçlar alanı'],
      ['YKS Grup', 'students', 'YKS hazırlık grubu'],
      ['Stajyer Öğrenci', 'students', 'Stajyer öğrenci'],
      ['Eşit Ağırlık', 'students', 'Eşit ağırlık grubu'],
      ['Sayısal', 'students', 'Sayısal grubu'],
      ['Sınıf Başkanı', 'students', 'Sınıf başkanı'],
      ['Ziyaretçi', 'students', 'Ziyaretçi']
    ];

    for (const [rName, rCat, rDesc] of defaultRoles) {
      await pool.query(
        `INSERT INTO roles (name, category, description)
         VALUES ($1, $2, $3)
         ON CONFLICT (name) DO NOTHING`,
        [rName, rCat, rDesc]
      );
    }

    const defaultPerms = [
      'users.manage',
      'roles.assign',
      'announcements.create',
      'announcements.delete',
      'chat.use',
      'chat.moderate',
      'audit.read'
    ];
    for (const pCode of defaultPerms) {
      await pool.query(
        `INSERT INTO permissions (code) VALUES ($1) ON CONFLICT (code) DO NOTHING`,
        [pCode]
      );
    }

    await pool.query(`
      INSERT INTO role_permissions (role_id, permission_id)
      SELECT r.id, p.id
      FROM roles r
      CROSS JOIN permissions p
      WHERE r.name IN ('Admin', 'Developer')
      ON CONFLICT DO NOTHING;

      INSERT INTO role_permissions (role_id, permission_id)
      SELECT r.id, p.id
      FROM roles r
      JOIN permissions p ON p.code IN ('chat.use', 'chat.moderate', 'announcements.create')
      WHERE r.name IN ('Meslek Ö.', 'Kültür Ö.', 'Psikolojik Rehber (PDR)', 'Müdür', 'Müdür Yardımcısı', 'Manager', 'Helper')
      ON CONFLICT DO NOTHING;

      INSERT INTO role_permissions (role_id, permission_id)
      SELECT r.id, p.id
      FROM roles r
      JOIN permissions p ON p.code = 'chat.use'
      WHERE r.name IN ('Öğrenci', 'Elektrikli Araçlar', 'Elektro Mekanik Araçlar', 'YKS Grup', 'Stajyer Öğrenci', 'Eşit Ağırlık', 'Sayısal', 'Sınıf Başkanı')
      ON CONFLICT DO NOTHING;
    `);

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
    console.warn('Veritabanı şema kontrolü uyarısı:', err.message);
  }
}

async function ensureDefaultGroupChannels() {
  await ensureSchemaAndSeed();
}

async function getUserWithAccess(userId) {
  if (userId === 'builtin-admin') {
    const cachedAvatar = getAvatarUrlForUserId('builtin-admin');
    return {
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
  const cachedAvatar = getAvatarUrlForUserId(String(user.id));

  return {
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

app.get('/api/users/:userId/avatar', requireAuth, (req, res) => {
  const cached = userAvatarCache.get(String(req.params.userId));
  if (!cached || typeof cached === 'string' || !cached.buffer) {
    return res.status(404).json({ error: 'Profil fotoğrafı bulunamadı.' });
  }
  res.setHeader('Content-Type', cached.mimeType);
  res.setHeader('Cache-Control', 'private, max-age=300');
  res.send(cached.buffer);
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
      const avatar = getAvatarUrlForUserId(String(u.id));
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
      workshops: []
    });
  } catch (err) {
    next(err);
  }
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

async function handleBinaryProfileAvatarUpload(req, res, next) {
  try {
    const contentType = String(req.get('content-type') || '').split(';')[0].trim().toLowerCase();
    if (!ALLOWED_IMAGE_MIMES.has(contentType)) {
      return res.status(400).json({ error: 'Profil fotoğrafı PNG, JPEG veya WebP olmalıdır.' });
    }
    const buf = await readRawBodyWithLimit(req, MAX_IMAGE_BYTES);
    if (!buf || !buf.length) {
      return res.status(400).json({ error: 'Boş profil fotoğrafı gönderilemez.' });
    }
    const key = String(req.user.id);
    const prev = userAvatarCache.get(key);
    const nextVer = (prev && typeof prev === 'object' ? Number(prev.version) || 1 : 1) + 1;
    userAvatarCache.set(key, {
      mimeType: contentType,
      buffer: buf,
      version: nextVer
    });
    const updatedUser = await getUserWithAccess(req.user.id);
    res.json({
      ok: true,
      user: updatedUser,
      avatar_url: updatedUser.avatar_url,
      avatarUrl: updatedUser.avatarUrl
    });
  } catch (err) {
    if (err.statusCode === 413) {
      return res.status(413).json({ error: 'Profil fotoğrafı en fazla 2 MB olmalıdır.' });
    }
    next(err);
  }
}

app.put('/api/profile', requireAuth, handleProfileUpdate);
app.post('/api/profile', requireAuth, handleProfileUpdate);
app.put('/api/profile/avatar', requireAuth, (req, res, next) => {
  if (req.is('application/json')) return handleProfileUpdate(req, res, next);
  return handleBinaryProfileAvatarUpload(req, res, next);
});
app.post('/api/profile/avatar', requireAuth, (req, res, next) => {
  if (req.is('application/json')) return handleProfileUpdate(req, res, next);
  return handleBinaryProfileAvatarUpload(req, res, next);
});

async function createAnnouncementHandler(req, res, next) {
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
}

async function deleteAnnouncementHandler(req, res, next) {
  try {
    const del = await pool.query('DELETE FROM announcements WHERE id = $1 RETURNING id', [req.params.id]);
    if (!del.rowCount) return res.status(404).json({ error: 'Duyuru bulunamadı.' });
    await writeAuditLog(req, 'announcement.delete', 'announcement', req.params.id);
    res.json({ ok: true });
  } catch (err) {
    next(err);
  }
}

app.post('/api/announcements', requirePermission('announcements.create'), createAnnouncementHandler);
app.post('/api/admin/news', requirePermission('announcements.create'), createAnnouncementHandler);
app.delete('/api/announcements/:id', requirePermission('announcements.delete'), deleteAnnouncementHandler);
app.delete('/api/admin/news/:id', requirePermission('announcements.delete'), deleteAnnouncementHandler);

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

app.post('/api/chat/attachments', requireAuth, async (req, res, next) => {
  try {
    pruneExpiredAttachments();
    if (req.user.id === 'builtin-admin') {
      return res.status(400).json({ error: 'Dosya yüklemek için veritabanında tanımlı bir kullanıcı hesabı kullanın.' });
    }

    const channelId = req.query.channelId || req.body?.channelId;
    if (!channelId) {
      return res.status(400).json({ error: 'Kanal bilgisi (channelId) zorunludur.' });
    }

    const chRes = await pool.query('SELECT * FROM chat_channels WHERE id = $1', [channelId]);
    const channel = chRes.rows[0];
    if (!channel) return res.status(404).json({ error: 'Kanal bulunamadı.' });
    if (!canAccessChannel(req.user, channel)) {
      return res.status(403).json({ error: 'Bu kanala dosya yükleme yetkiniz yok.' });
    }

    const mimeType = String(req.get('content-type') || '').split(';')[0].trim().toLowerCase();
    const isImage = ALLOWED_IMAGE_MIMES.has(mimeType);
    const isPdf = mimeType === ALLOWED_PDF_MIME;
    const isVideo = ALLOWED_VIDEO_MIMES.has(mimeType);
    if (!isImage && !isPdf && !isVideo) {
      return res.status(400).json({ error: 'Desteklenmeyen dosya türü (PNG, JPEG, WebP, PDF veya Video).' });
    }

    const maxBytes = isImage ? MAX_IMAGE_BYTES : isPdf ? MAX_PDF_BYTES : MAX_VIDEO_BYTES;
    const buf = await readRawBodyWithLimit(req, maxBytes);
    if (!buf || !buf.length) {
      return res.status(400).json({ error: 'Boş dosya yüklenemez.' });
    }

    const fileName = sanitizeFileName(req.get('x-file-name'), isPdf ? 'belge.pdf' : isVideo ? 'video.mp4' : 'gorsel.png');
    const attachmentId = crypto.randomUUID ? crypto.randomUUID() : crypto.randomBytes(16).toString('hex');
    const now = Date.now();

    chatAttachmentsStore.set(attachmentId, {
      id: attachmentId,
      channelId: String(channel.id),
      ownerId: String(req.user.id),
      fileName,
      mimeType,
      size: buf.length,
      buffer: buf,
      createdAt: now,
      expiresAt: now + ATTACHMENT_TTL_MS
    });

    res.status(201).json({
      attachmentId,
      attachment: {
        id: attachmentId,
        file_name: fileName,
        mime_type: mimeType,
        size: buf.length
      }
    });
  } catch (err) {
    if (err.statusCode === 413) {
      return res.status(413).json({ error: 'Dosya boyutu izin verilen sınırı aşıyor.' });
    }
    next(err);
  }
});

app.get('/api/chat/attachments/:attachmentId', requireAuth, async (req, res, next) => {
  try {
    pruneExpiredAttachments();
    const att = chatAttachmentsStore.get(String(req.params.attachmentId));
    if (!att || att.expiresAt <= Date.now()) {
      return res.status(404).json({ error: 'Dosya bulunamadı veya süresi doldu.' });
    }

    const chRes = await pool.query('SELECT * FROM chat_channels WHERE id = $1', [att.channelId]);
    const channel = chRes.rows[0];
    if (!channel || !canAccessChannel(req.user, channel)) {
      return res.status(403).json({ error: 'Bu dosyaya erişim yetkiniz yok.' });
    }

    res.setHeader('Content-Type', att.mimeType);
    const forceDownload = req.query.download === '1';
    const dispositionType = forceDownload ? 'attachment' : 'inline';
    res.setHeader('Content-Disposition', `${dispositionType}; filename*=UTF-8''${encodeURIComponent(att.fileName)}`);
    res.setHeader('Cache-Control', 'private, max-age=300');
    res.send(att.buffer);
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

function formatChatMessageRow(row, explicitAttachments = null) {
  const rawStored = row.photo_url || row.photo_data_url || null;
  const isDataUrl = typeof rawStored === 'string' && rawStored.startsWith('data:');
  const isHttpUrl = typeof rawStored === 'string' && /^https?:\/\//i.test(rawStored);
  const isPdfFromStored = typeof rawStored === 'string' && (/^data:application\/pdf/i.test(rawStored) || /\.pdf($|\?)/i.test(rawStored));
  const isVideoFromStored = typeof rawStored === 'string' && (/^data:video\//i.test(rawStored) || /\.(mp4|webm|ogg|mov)($|\?)/i.test(rawStored));

  const attachments = Array.isArray(explicitAttachments) ? explicitAttachments : [];
  const rawPdfUrl = row.pdf_data_url || (isPdfFromStored ? rawStored : null);
  const hasPdf = Boolean(rawPdfUrl || row.pdf_name);
  const pdfUrl = !attachments.length && hasPdf ? `/api/chat/messages/${encodeURIComponent(row.id)}/pdf` : null;
  const cachedReply = messageReplyMeta.get(String(row.id)) || null;

  return {
    id: row.id,
    channel_id: row.channel_id,
    sender_id: row.sender_id,
    body: row.body ?? row.content ?? '',
    content: row.body ?? row.content ?? '',
    replyTo: row.replyTo || cachedReply,
    attachments,
    legacy_photo_url: !attachments.length && !isDataUrl && isHttpUrl && !isPdfFromStored && !isVideoFromStored ? rawStored : null,
    pdf_url: pdfUrl,
    pdf_name: !attachments.length ? (row.pdf_name || null) : null,
    created_at: row.created_at,
    sender_name: row.sender_name,
    sender_username: row.sender_username
  };
}

async function handleGetMessages(req, res, next) {
  try {
    pruneExpiredAttachments();
    const channelId = req.query.channelId || req.params.channelId;
    const chRes = await pool.query('SELECT * FROM chat_channels WHERE id = $1', [channelId]);
    const channel = chRes.rows[0];
    if (!channel) return res.status(404).json({ error: 'Kanal bulunamadı.' });
    if (!canAccessChannel(req.user, channel)) {
      return res.status(403).json({ error: 'Bu kanala erişim yetkiniz yok.' });
    }

    const rawLimit = Number(req.query.limit);
    const limit = Number.isFinite(rawLimit) ? Math.min(50, Math.max(1, Math.floor(rawLimit))) : 25;
    const beforeId = req.query.beforeId ? String(req.query.beforeId).trim() : null;

    let msgRes;
    if (beforeId) {
      msgRes = await pool.query(
        `SELECT m.id, m.channel_id, m.sender_id, m.content AS body, m.photo_url AS photo_data_url,
                m.pdf_name, m.created_at, u.full_name AS sender_name, u.username AS sender_username
         FROM chat_messages m
         JOIN users u ON u.id = m.sender_id
         WHERE m.channel_id = $1 AND m.is_deleted = FALSE
           AND (
             m.created_at < COALESCE((SELECT created_at FROM chat_messages WHERE id = $2 AND channel_id = $1), NOW())
             OR (
               m.created_at = (SELECT created_at FROM chat_messages WHERE id = $2 AND channel_id = $1)
               AND m.id::text < $2::text
             )
           )
         ORDER BY m.created_at DESC, m.id DESC
         LIMIT $3`,
        [channel.id, beforeId, limit + 1]
      );
    } else {
      msgRes = await pool.query(
        `SELECT m.id, m.channel_id, m.sender_id, m.content AS body, m.photo_url AS photo_data_url,
                m.pdf_name, m.created_at, u.full_name AS sender_name, u.username AS sender_username
         FROM chat_messages m
         JOIN users u ON u.id = m.sender_id
         WHERE m.channel_id = $1 AND m.is_deleted = FALSE
         ORDER BY m.created_at DESC, m.id DESC
         LIMIT $2`,
        [channel.id, limit + 1]
      );
    }

    const hasMore = msgRes.rows.length > limit;
    const pageRows = hasMore ? msgRes.rows.slice(0, limit) : msgRes.rows;
    pageRows.reverse();

    const formattedMessages = pageRows.map((r) => formatChatMessageRow(r, []));
    const nextBeforeId = formattedMessages.length ? String(formattedMessages[0].id) : null;

    res.json({
      messages: formattedMessages,
      hasMore,
      nextBeforeId,
      oldestId: nextBeforeId
    });
  } catch (err) {
    next(err);
  }
}

app.get('/api/chat/messages', requireAuth, handleGetMessages);
app.get('/api/chat/channels/:channelId/messages', requireAuth, handleGetMessages);

app.get('/api/chat/messages/:messageId/pdf', requireAuth, async (req, res, next) => {
  try {
    const mRes = await pool.query(
      `SELECT m.id, m.channel_id, m.photo_url, m.pdf_name, m.is_deleted
       FROM chat_messages m
       WHERE m.id = $1`,
      [req.params.messageId]
    );
    const msg = mRes.rows[0];
    if (!msg || msg.is_deleted) return res.status(404).json({ error: 'PDF bulunamadı.' });

    const chRes = await pool.query('SELECT * FROM chat_channels WHERE id = $1', [msg.channel_id]);
    const channel = chRes.rows[0];
    if (!channel || !canAccessChannel(req.user, channel)) {
      return res.status(403).json({ error: 'Bu PDF dosyasına erişim yetkiniz yok.' });
    }

    const rawPdf = String(msg.photo_url || '').trim();
    if (!rawPdf) return res.status(404).json({ error: 'Bu mesajda PDF verisi yok.' });

    if (/^https?:\/\//i.test(rawPdf)) {
      return res.redirect(rawPdf);
    }

    const commaIdx = rawPdf.indexOf(',');
    const base64Data = commaIdx >= 0 ? rawPdf.slice(commaIdx + 1) : rawPdf;
    const pdfBuffer = Buffer.from(base64Data, 'base64');
    const safeName = String(msg.pdf_name || 'belge.pdf').replace(/["\r\n]/g, '_');

    res.setHeader('Content-Type', 'application/pdf');
    res.setHeader('Content-Disposition', `inline; filename="${safeName}"`);
    res.setHeader('Content-Length', String(pdfBuffer.length));
    res.send(pdfBuffer);
  } catch (err) {
    next(err);
  }
});

app.post('/api/chat/messages', requireAuth, async (req, res, next) => {
  try {
    pruneExpiredAttachments();
    const channelId = req.body.channelId || req.body.channel_id;
    const body = String(req.body.body ?? req.body.content ?? '').trim();
    const replyTo = req.body.replyTo || null;
    const rawPhoto = req.body.photoDataUrl || req.body.photo_data_url || null;
    const rawPdf = req.body.pdfDataUrl || req.body.pdf_data_url || null;
    const pdfName = req.body.pdfName ? sanitizeFileName(req.body.pdfName, 'belge.pdf') : null;

    const attachmentIds = Array.isArray(req.body.attachmentIds)
      ? req.body.attachmentIds.map((id) => String(id).trim()).filter(Boolean).slice(0, 5)
      : [];

    const resolvedAttachments = [];
    for (const attId of attachmentIds) {
      const att = chatAttachmentsStore.get(attId);
      if (!att || att.expiresAt <= Date.now()) {
        return res.status(400).json({ error: 'Yüklenen eklerden biri bulunamadı veya süresi doldu.' });
      }
      if (String(att.ownerId) !== String(req.user.id) || String(att.channelId) !== String(channelId)) {
        return res.status(403).json({ error: 'Ek dosyası bu kanal veya kullanıcı ile eşleşmiyor.' });
      }
      resolvedAttachments.push({
        id: att.id,
        file_name: att.fileName,
        mime_type: att.mimeType,
        size: att.size
      });
    }

    if (!channelId) return res.status(400).json({ error: 'Kanal seçilmedi.' });
    if (!body && !rawPhoto && !rawPdf && !resolvedAttachments.length) {
      return res.status(400).json({ error: 'Mesaj veya ek dosya boş olamaz.' });
    }

    const chRes = await pool.query('SELECT * FROM chat_channels WHERE id = $1', [channelId]);
    const channel = chRes.rows[0];
    if (!channel) return res.status(404).json({ error: 'Kanal bulunamadı.' });
    if (!canAccessChannel(req.user, channel)) {
      return res.status(403).json({ error: 'Bu kanala yazma yetkiniz yok.' });
    }

    let storedMedia = null;
    let storedPdfName = null;
    if (resolvedAttachments.length) {
      const firstPdf = resolvedAttachments.find((a) => a.mime_type === ALLOWED_PDF_MIME);
      storedPdfName = firstPdf ? firstPdf.file_name : null;
    } else if (rawPdf) {
      const pdfCheck = validatePdfPayload(rawPdf);
      if (!pdfCheck.ok) return res.status(400).json({ error: pdfCheck.error });
      storedMedia = pdfCheck.value;
      storedPdfName = pdfName || 'belge.pdf';
    } else if (rawPhoto) {
      const imgCheck = validateImagePayload(rawPhoto, 'Fotoğraf');
      if (!imgCheck.ok) return res.status(400).json({ error: imgCheck.error });
      storedMedia = imgCheck.value;
    }

    const senderId = req.user.id === 'builtin-admin' ? null : req.user.id;
    if (!senderId) {
      return res.status(400).json({ error: 'Yerleşik admin hesabı ile veritabanı sohbet mesajı kaydedilemez; lütfen normal bir yönetici hesabıyla giriş yapın.' });
    }

    const ins = await pool.query(
      `INSERT INTO chat_messages (channel_id, sender_id, content, photo_url, pdf_name)
       VALUES ($1, $2, $3, $4, $5)
       RETURNING id, channel_id, sender_id, content AS body, photo_url AS photo_data_url, pdf_name, created_at`,
      [channel.id, senderId, body, storedMedia, storedPdfName]
    );
    const row = ins.rows[0];
    if (replyTo && row.id) {
      messageReplyMeta.set(String(row.id), replyTo);
    }

    const formatted = formatChatMessageRow(
      {
        ...row,
        sender_name: req.user.displayName || req.user.full_name || req.user.username,
        sender_username: req.user.username,
        replyTo
      },
      resolvedAttachments
    );

    broadcastChannelMessage(channel.id, { type: 'message', message: formatted });
    res.status(201).json({ message: formatted });
  } catch (err) {
    next(err);
  }
});

app.delete('/api/chat/messages/:messageId', requireAuth, async (req, res, next) => {
  try {
    const mRes = await pool.query('SELECT id, sender_id, channel_id FROM chat_messages WHERE id = $1', [req.params.messageId]);
    const msg = mRes.rows[0];
    if (!msg) return res.status(404).json({ error: 'Mesaj bulunamadı.' });

    const isOwner = Boolean(msg.sender_id) && String(msg.sender_id) === String(req.user.id);
    const canDeleteByRole = req.user.roles.some((r) => MESSAGE_DELETE_ROLES.has(r));
    if (!isOwner && !canDeleteByRole) {
      return res.status(403).json({ error: 'Mesaj silme yetkiniz yok.' });
    }

    const del = await pool.query(
      'UPDATE chat_messages SET is_deleted = TRUE WHERE id = $1 RETURNING id, channel_id',
      [msg.id]
    );
    if (!del.rowCount) return res.status(404).json({ error: 'Mesaj bulunamadı.' });
    const row = del.rows[0];
    messageReplyMeta.delete(String(row.id));
    broadcastChannelMessage(row.channel_id, {
      type: 'message.delete',
      channelId: row.channel_id,
      messageId: row.id
    });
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
      const avatar = getAvatarUrlForUserId(String(u.id));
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

setInterval(pruneExpiredAttachments, 15 * 60 * 1000).unref();

server.listen(PORT, () => {
  ensureSchemaAndSeed();
  console.log(`SATSO MTAL Portalı ${PORT} portunda çalışıyor.`);
});