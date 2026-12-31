// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Usage: node scripts/bundle-logics.mjs [logicsDir] [outFile]
// Collects every YAML definition under logics/ into logics/dist/registry.json so that the
// web build needs no file-system access. Validation (YAML + Ajv) is done by loader/load.ts
// when the bundle is read: `registryFromTexts(bundle.files)`.

import { mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { dirname, join, relative, resolve, sep } from 'node:path';
import { fileURLToPath } from 'node:url';

function yamlFiles(dir, root = dir, out = []) {
  for (const name of readdirSync(dir).sort()) {
    const full = join(dir, name);
    if (statSync(full).isDirectory()) {
      if (name !== 'dist') yamlFiles(full, root, out);
    } else if (/\.ya?ml$/.test(name)) out.push(relative(root, full).split(sep).join('/'));
  }
  return out;
}

/** The bundle object for a logics directory. */
export function bundleLogics(dir) {
  const files = {};
  for (const rel of yamlFiles(dir)) files[rel] = readFileSync(join(dir, rel), 'utf8');
  return { cqentBundle: 1, files };
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const dir = resolve(process.argv[2] ?? 'logics');
  const out = resolve(process.argv[3] ?? join(dir, 'dist', 'registry.json'));
  const bundle = bundleLogics(dir);
  mkdirSync(dirname(out), { recursive: true });
  writeFileSync(out, JSON.stringify(bundle));
  console.log(`bundle-logics: ${Object.keys(bundle.files).length} files -> ${out}`);
}
