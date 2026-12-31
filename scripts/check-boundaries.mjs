// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Usage: node scripts/check-boundaries.mjs [rootDir]
// 1. core/** imports only relative paths that resolve inside core/ (no npm, no node: modules).
// 2. Proof objects are created only inside core/kernel/.
// 3. ui/ never imports loader/fs.ts nor any node: module (node:fs must stay out of the web
//    bundle: the browser reads the YAML texts bundled by Vite, see ui/registry.ts).
// 4. loader/ never imports ui/.

import { readFileSync } from 'node:fs';
import { dirname, join, resolve, sep } from 'node:path';
import { fileURLToPath } from 'node:url';
import { walk } from './walk.mjs';

const CODE = /\.(ts|tsx|mjs|js)$/;
const IMPORT_RE = /(?:\bfrom\s*|\bimport\s*\(\s*|\bimport\s+|\brequire\s*\(\s*)['"]([^'"]+)['"]/g;
const NEW_PROOF = /\bnew\s+Proof\s*\(/;

export function checkBoundaries(root) {
  const problems = [];
  const coreDir = join(root, 'core') + sep;
  for (const rel of walk(root)) {
    if (!CODE.test(rel)) continue;
    const full = join(root, rel);
    const text = readFileSync(full, 'utf8');
    if (rel.startsWith('core/')) {
      for (const m of text.matchAll(IMPORT_RE)) {
        const spec = m[1];
        if (!spec.startsWith('.')) {
          problems.push(
            `${rel}: core/ may not import '${spec}' (only relative paths inside core/)`,
          );
        } else if (!(resolve(dirname(full), spec) + sep).startsWith(coreDir)) {
          problems.push(`${rel}: import '${spec}' escapes core/`);
        }
      }
    }
    if (rel.startsWith('ui/') || rel.startsWith('loader/')) {
      for (const m of text.matchAll(IMPORT_RE)) {
        const spec = m[1];
        if (rel.startsWith('ui/')) {
          if (spec.startsWith('node:')) {
            problems.push(`${rel}: ui/ may not import '${spec}' (Node-only module)`);
          } else if (spec.startsWith('.')) {
            const target = resolve(dirname(full), spec).split(sep).join('/');
            if (/\/loader\/fs(\.[a-z]+)?$/.test(target)) {
              problems.push(
                `${rel}: ui/ may not import loader/fs.ts (node:fs stays out of the web bundle)`,
              );
            }
          }
        } else if (spec.startsWith('.')) {
          const target = resolve(dirname(full), spec) + sep;
          if (target.startsWith(join(root, 'ui') + sep)) {
            problems.push(`${rel}: loader/ may not import from ui/`);
          }
        }
      }
    }
    if (!rel.startsWith('core/kernel/') && NEW_PROOF.test(text)) {
      problems.push(`${rel}: Proof objects may only be created in core/kernel/`);
    }
  }
  return problems;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const root = resolve(process.argv[2] ?? '.');
  const problems = checkBoundaries(root);
  for (const p of problems) console.error(p);
  if (problems.length > 0) {
    console.error(`check-boundaries: ${problems.length} problem(s)`);
    process.exit(1);
  }
  console.log('check-boundaries: ok');
}
