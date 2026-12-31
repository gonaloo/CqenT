// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { readdirSync, statSync } from 'node:fs';
import { join, relative, sep } from 'node:path';

const SKIP_DIRS = new Set([
  'node_modules',
  'github', // exported public copy
  'dist',
  'coverage',
  'Fuentes',
  '.git',
  '.claude',
  'target', // src-tauri/target
]);

/** All files under `root` (relative POSIX paths), skipping build output and source PDFs. */
export function walk(root, dir = root, out = []) {
  for (const name of readdirSync(dir)) {
    const full = join(dir, name);
    const rel = relative(root, full).split(sep).join('/');
    if (rel === 'docs/fuentes' || name === 'pnpm-lock.yaml') continue;
    const st = statSync(full);
    if (st.isDirectory()) {
      if (!SKIP_DIRS.has(name)) walk(root, full, out);
    } else out.push(rel);
  }
  return out;
}
