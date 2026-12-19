const fs = require('fs');
const path = require('path');

const htmlPath = path.join(__dirname, '..', 'index.html');
if (!fs.existsSync(htmlPath)) {
  console.error('HATA: index.html bulunamadı.');
  process.exit(1);
}

const html = fs.readFileSync(htmlPath, 'utf8');
const requiredIds = [
  'main-tab-nav',
  'nav-smartboard-btn',
  'smartboard-stage',
  'smartboard-canvas',
  'sb-pdf-frame',
  'chat-messages-box',
  'chat-message-form',
  'profile-save-form'
];

const missing = requiredIds.filter((id) => !html.includes(`id="${id}"`));
if (missing.length) {
  console.error('HATA: index.html içinde eksik ID elemanları var:', missing.join(', '));
  process.exit(1);
}

console.log('Frontend kontrolü başarılı.');