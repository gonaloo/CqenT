// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Usage: node scripts/gen-matrices.mjs [--check] [matricesDir]
// Writes the generated matrices of scripts/matrix-generators.mjs into logics/matrices/.
// With --check it writes nothing and exits with 1 if a file differs from its generator.

import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { GENERATORS, emitMatrixYaml } from './matrix-generators.mjs';

/** The expected text of every generated file, by relative path. */
export function generatedFiles() {
  return GENERATORS.map((g) => ({ file: g.file, text: emitMatrixYaml(g.build(), g.comments) }));
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const args = process.argv.slice(2);
  const check = args.includes('--check');
  const dir = resolve(args.find((a) => !a.startsWith('--')) ?? 'logics/matrices');
  let stale = 0;
  for (const { file, text } of generatedFiles()) {
    const path = join(dir, file);
    let current;
    try {
      current = readFileSync(path, 'utf8').replace(/\r\n/g, '\n');
    } catch {
      current = null;
    }
    if (current === text) continue;
    if (check) {
      console.error(`gen-matrices: ${file} is out of date`);
      stale++;
    } else {
      mkdirSync(dirname(path), { recursive: true });
      writeFileSync(path, text);
      console.log(`gen-matrices: wrote ${file}`);
    }
  }
  if (check && stale > 0) process.exit(1);
}
