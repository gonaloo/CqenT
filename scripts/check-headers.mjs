// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Usage: node scripts/check-headers.mjs [rootDir]
// 1. Every source file carries the two SPDX/copyright lines in its first lines.
// 2. In ui/, README, user docs, index.html, src-tauri/tauri.conf.json and logics/*.yaml the product name is never written Cqent, CQENT or Sequent.
//    (docs/fichas and docs/plan-v1*.md are internal working documents and are exempt.)

import { readFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { walk } from './walk.mjs';

const SPDX = 'SPDX-License-Identifier: GPL-3.0-or-later';
const COPYRIGHT = 'Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors';
const SOURCE_EXT = /\.(ts|tsx|mjs|js|yaml|yml|css|rs)$/;
// JSON cannot hold comments: these files carry the notice in a leading "$comment" member.
const JSON_HEADERS = /^(logics\/schema\.json|ui\/i18n\/[a-z]+\.json)$/;
const NAME_EXEMPT = /^docs\/(fichas\/|plan-v1(\.[0-9]+)*\.md$|bibliography\.md$)/;
const NAME_SCOPE =
  /^(ui\/|docs\/|README(\.[a-z]+)?\.md$|index\.html$|src-tauri\/tauri\.conf\.json$|logics\/[^/]+\.yaml$)/;
const NAME_EXT = /\.(md|ts|tsx|json|html|css|yaml|yml)$/;
const CODE_EXT = /\.(ts|tsx|css)$/;
const BAD_NAMES = [
  { re: /\bCqent\b/, what: 'Cqent' },
  { re: /\bCQENT\b/, what: 'CQENT' },
  // "Sequent" is flagged when it stands alone as a name (not followed by a lowercase word).
  { re: /\bSequent\b(?!\s+[a-z])/, what: 'Sequent' },
];

export function checkHeaders(root) {
  const problems = [];
  for (const rel of walk(root)) {
    const text =
      SOURCE_EXT.test(rel) || NAME_SCOPE.test(rel) || JSON_HEADERS.test(rel)
        ? readFileSync(join(root, rel), 'utf8')
        : null;
    if (text === null) continue;
    if (SOURCE_EXT.test(rel) || JSON_HEADERS.test(rel)) {
      const head = text.split('\n', 6).join('\n');
      if (!head.includes(SPDX) || !head.includes(COPYRIGHT)) {
        problems.push(`${rel}: missing SPDX/copyright header`);
      }
    }
    if (NAME_SCOPE.test(rel) && NAME_EXT.test(rel) && !NAME_EXEMPT.test(rel)) {
      text.split('\n').forEach((line, i) => {
        for (const { re, what } of BAD_NAMES) {
          // `Sequent` is also the name of a TypeScript type: in code only Cqent/CQENT are checked
          if (what === 'Sequent' && CODE_EXT.test(rel)) continue;
          if (re.test(line)) problems.push(`${rel}:${i + 1}: product name written as '${what}'`);
        }
      });
    }
  }
  return problems;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const root = resolve(process.argv[2] ?? '.');
  const problems = checkHeaders(root);
  for (const p of problems) console.error(p);
  if (problems.length > 0) {
    console.error(`check-headers: ${problems.length} problem(s)`);
    process.exit(1);
  }
  console.log('check-headers: ok');
}
