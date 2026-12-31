// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Usage: node scripts/make-icons.mjs
// Regenerates src-tauri/icons/ from src-tauri/app-icon.svg (made by scripts/make-logo.mjs).
// The large icons come straight from the SVG. At 16–64 px the hairlines of the serif letters
// fall below one pixel and the rasteriser blurs them, so the small sizes are rendered from a
// variant of the same mark: slightly larger inside the square and with the strokes thickened
// (a white outline of the glyphs), more at the smallest sizes. The design is not changed.
// The .ico is then assembled by hand: small entries from the variant, 256 px from the original.

import { execFileSync } from 'node:child_process';
import { mkdtempSync, readFileSync, rmSync, writeFileSync, copyFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const SRC = join(ROOT, 'src-tauri/app-icon.svg');
const ICONS = join(ROOT, 'src-tauri/icons');
const TAURI = join(ROOT, 'node_modules/.bin', process.platform === 'win32' ? 'tauri.cmd' : 'tauri');

/** Extra stroke (in glyph units, em = 1000) and scale factor for each small size. */
const SMALL = {
  16: { stroke: 90, grow: 1.1 },
  24: { stroke: 75, grow: 1.1 },
  32: { stroke: 60, grow: 1.1 },
  44: { stroke: 48, grow: 1.08 },
  48: { stroke: 45, grow: 1.08 },
  64: { stroke: 34, grow: 1.06 },
};

const tauri = (args) =>
  execFileSync(TAURI, ['icon', ...args], { cwd: join(ROOT, 'src-tauri'), stdio: 'pipe', shell: process.platform === 'win32' });

function variant(svg, { stroke, grow }) {
  return svg.replace(/scale\(([\d.]+)\)/, (_, s) => `scale(${(Number(s) * grow).toFixed(5)})`).replace(
    '<path fill="#ffffff"',
    `<path fill="#ffffff" stroke="#ffffff" stroke-width="${stroke}" stroke-linejoin="round"`,
  );
}

/** An .ico whose entries are PNG images (supported since Windows Vista). */
function ico(entries) {
  const header = Buffer.alloc(6 + 16 * entries.length);
  header.writeUInt16LE(0, 0);
  header.writeUInt16LE(1, 2);
  header.writeUInt16LE(entries.length, 4);
  let offset = header.length;
  entries.forEach(({ size, png }, i) => {
    const o = 6 + 16 * i;
    header.writeUInt8(size >= 256 ? 0 : size, o);
    header.writeUInt8(size >= 256 ? 0 : size, o + 1);
    header.writeUInt8(0, o + 2);
    header.writeUInt8(0, o + 3);
    header.writeUInt16LE(1, o + 4);
    header.writeUInt16LE(32, o + 6);
    header.writeUInt32LE(png.length, o + 8);
    header.writeUInt32LE(offset, o + 12);
    offset += png.length;
  });
  return Buffer.concat([header, ...entries.map((e) => e.png)]);
}

const svg = readFileSync(SRC, 'utf8');
const tmp = mkdtempSync(join(tmpdir(), 'cqent-icons-'));
try {
  // 1. The full set from the original mark (large sizes, .icns, Store logos).
  tauri([SRC, '-o', ICONS]);
  // Only desktop icons are kept in the repository.
  for (const d of ['android', 'ios']) rmSync(join(ICONS, d), { recursive: true, force: true });
  tauri([SRC, '-o', tmp, '-p', '256']);

  // 2. Small sizes from the thickened variant.
  const small = {};
  for (const [n, opts] of Object.entries(SMALL)) {
    const file = join(tmp, `v${n}.svg`);
    writeFileSync(file, variant(svg, opts));
    const out = join(tmp, `out${n}`);
    tauri([file, '-o', out, '-p', n]);
    small[n] = join(out, `${n}x${n}.png`);
  }

  // 3. Replace the small PNGs that Tauri and Windows use.
  copyFileSync(small[32], join(ICONS, '32x32.png'));
  copyFileSync(small[64], join(ICONS, '64x64.png'));
  copyFileSync(small[44], join(ICONS, 'Square44x44Logo.png'));

  // 4. The .ico: 16–64 from the variant, 256 from the original.
  const entries = [16, 24, 32, 48, 64].map((size) => ({ size, png: readFileSync(small[size]) }));
  entries.push({ size: 256, png: readFileSync(join(tmp, '256x256.png')) });
  writeFileSync(join(ICONS, 'icon.ico'), ico(entries));
  console.log('make-icons: src-tauri/icons regenerated');
} finally {
  rmSync(tmp, { recursive: true, force: true });
}
