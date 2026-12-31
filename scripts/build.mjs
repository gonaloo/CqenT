// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Usage: node scripts/build.mjs [--strict]
// 1. Builds the static web site (dist/) with Vite: always.
// 2. If `cargo` works, builds the desktop application with `pnpm tauri build`.
// Without Rust (or if the desktop toolchain fails) it prints a warning and exits with 0, so that
// `pnpm build` never fails only because the desktop toolchain is missing. `--strict` makes a
// failed desktop build an error.

import { spawnSync } from 'node:child_process';

const strict = process.argv.includes('--strict');

function run(cmd, args) {
  return spawnSync(cmd, args, { stdio: 'inherit', shell: true });
}

const web = run('pnpm', ['build:web']);
if (web.status !== 0) {
  console.error('build: the web build failed');
  process.exit(web.status ?? 1);
}

const cargo = spawnSync('cargo', ['--version'], { encoding: 'utf8', shell: true });
if (cargo.status !== 0) {
  console.warn(
    'build: WARNING: `cargo` is not available, so the desktop application was not built. ' +
      'The web site in dist/ is ready. Install Rust (https://rustup.rs) to build the desktop app.',
  );
  process.exit(0);
}

console.log(`build: ${cargo.stdout.trim()}; building the desktop application with Tauri…`);
const desktop = run('pnpm', ['tauri', 'build']);
if (desktop.status !== 0) {
  console.warn(
    'build: WARNING: the desktop build failed (see the output above; a missing C/C++ toolchain is ' +
      'the usual cause). The web site in dist/ is ready.',
  );
  process.exit(strict ? (desktop.status ?? 1) : 0);
}
console.log('build: web and desktop builds done');
