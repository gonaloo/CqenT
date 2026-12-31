// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { afterEach, beforeEach, describe, expect, it } from 'vitest';

const HEADER =
  '// SPDX-License-Identifier: GPL-3.0-or-later\n// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors\n';

// Spelled in pieces so that this very file does not trip the boundary check.
const PROOF_CLASS = 'Pro' + 'of';
const NEW_PROOF = 'new ' + PROOF_CLASS;

let dir: string;
beforeEach(() => {
  dir = mkdtempSync(join(tmpdir(), 'cqent-fixture-'));
});
afterEach(() => {
  rmSync(dir, { recursive: true, force: true });
});

function put(rel: string, content: string): void {
  const full = join(dir, rel);
  mkdirSync(dirname(full), { recursive: true });
  writeFileSync(full, content);
}

function run(script: string): { code: number | null; out: string } {
  const r = spawnSync(process.execPath, [resolve('scripts', script), dir], { encoding: 'utf8' });
  return { code: r.status, out: `${r.stdout}${r.stderr}` };
}

describe('scripts/check-headers.mjs', () => {
  it('accepts a clean tree', () => {
    put('core/a.ts', `${HEADER}export const a = 1;\n`);
    put(
      'logics/x.yaml',
      '# SPDX-License-Identifier: GPL-3.0-or-later\n# Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors\nid: x\n',
    );
    put('README.md', '# CqenT\n\nSequent calculus for logics.\n');
    expect(run('check-headers.mjs')).toMatchObject({ code: 0 });
  });

  it('detects a file without header', () => {
    put('core/a.ts', 'export const a = 1;\n');
    const r = run('check-headers.mjs');
    expect(r.code).toBe(1);
    expect(r.out).toContain('core/a.ts: missing SPDX/copyright header');
  });

  it('detects a header with the wrong copyright line', () => {
    put('core/a.ts', '// SPDX-License-Identifier: GPL-3.0-or-later\nexport const a = 1;\n');
    expect(run('check-headers.mjs').code).toBe(1);
  });

  it('also checks index.html, tauri.conf.json and logics/*.yaml for the name Sequent', () => {
    put('index.html', '<title>Sequent</title>\n');
    put('src-tauri/tauri.conf.json', '{ "productName": "Sequent" }\n');
    put('logics/x.yaml', `# SPDX-License-Identifier: GPL-3.0-or-later\n# Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors\nname: { es: Sequent, en: Sequent }\n`);
    // "Sequent" as a type name in code stays exempt, and a lowercase word after it is fine
    put('ui/types.ts', `${HEADER}export type Sequent = never;\n`);
    put('logics/y.yaml', `# SPDX-License-Identifier: GPL-3.0-or-later\n# Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors\nname: { es: Sequent calculus, en: Sequent calculus }\n`);
    const r = run('check-headers.mjs');
    expect(r.code).toBe(1);
    expect(r.out).toContain("index.html:1: product name written as 'Sequent'");
    expect(r.out).toContain("src-tauri/tauri.conf.json:1: product name written as 'Sequent'");
    expect(r.out).toContain("logics/x.yaml:3: product name written as 'Sequent'");
    expect(r.out).not.toContain('ui/types.ts');
    expect(r.out).not.toContain('logics/y.yaml');
  });

  it('detects a wrongly written product name in ui/ and README', () => {
    put('ui/App.tsx', `${HEADER}export const title = 'Cqent';\n`);
    put('README.md', 'Welcome to CQENT.\n');
    put('docs/guide.md', 'Use Sequent. Done.\n');
    put('docs/fichas/notes.md', 'Cqent in a working note is exempt.\n');
    const r = run('check-headers.mjs');
    expect(r.code).toBe(1);
    expect(r.out).toContain("ui/App.tsx:3: product name written as 'Cqent'");
    expect(r.out).toContain("README.md:1: product name written as 'CQENT'");
    expect(r.out).toContain("docs/guide.md:1: product name written as 'Sequent'");
    expect(r.out).not.toContain('fichas');
  });
});

describe('scripts/check-boundaries.mjs', () => {
  it('accepts a clean tree', () => {
    put('core/syntax/a.ts', `${HEADER}import { b } from '../rules/b';\nexport const a = b;\n`);
    put('core/rules/b.ts', `${HEADER}export const b = 1;\n`);
    put('core/kernel/proof.ts', `${HEADER}export const make = () => ${NEW_PROOF}(MINT);\n`);
    put('ui/main.tsx', `${HEADER}import { a } from '../core/syntax/a';\nexport { a };\n`);
    expect(run('check-boundaries.mjs')).toMatchObject({ code: 0 });
  });

  it('detects npm and node imports inside core/', () => {
    put(
      'core/syntax/a.ts',
      `${HEADER}import React from 'react';\nimport { readFileSync } from 'node:fs';\n`,
    );
    const r = run('check-boundaries.mjs');
    expect(r.code).toBe(1);
    expect(r.out).toContain("core/syntax/a.ts: core/ may not import 'react'");
    expect(r.out).toContain("core/syntax/a.ts: core/ may not import 'node:fs'");
  });

  it('detects core importing from outside core/', () => {
    put('core/syntax/a.ts', `${HEADER}import { x } from '../../ui/x';\nexport const a = x;\n`);
    put('ui/x.ts', `${HEADER}export const x = 1;\n`);
    const r = run('check-boundaries.mjs');
    expect(r.code).toBe(1);
    expect(r.out).toContain('escapes core/');
  });

  it('detects Proof construction outside core/kernel', () => {
    put('loader/load.ts', `${HEADER}export const bad = () => ${NEW_PROOF}(1);\n`);
    put('ui/x.tsx', `${HEADER}const y = new  ${PROOF_CLASS} (2);\n`);
    const r = run('check-boundaries.mjs');
    expect(r.code).toBe(1);
    expect(r.out).toContain('loader/load.ts: Proof objects may only be created in core/kernel/');
    expect(r.out).toContain('ui/x.tsx: Proof objects may only be created in core/kernel/');
  });

  it('forbids ui/ from importing loader/fs.ts or node: modules', () => {
    put('loader/fs.ts', `${HEADER}export const x = 1;\n`);
    put('loader/load.ts', `${HEADER}export const y = 1;\n`);
    put('ui/a.ts', `${HEADER}import { x } from '../loader/fs';\nexport { x };\n`);
    put('ui/b.tsx', `${HEADER}import { x } from '../loader/fs.ts';\nexport { x };\n`);
    put(
      'ui/c/d.ts',
      `${HEADER}import { readFileSync } from 'node:fs';\nexport { readFileSync };\n`,
    );
    put('ui/ok.ts', `${HEADER}import { y } from '../loader/load';\nexport { y };\n`);
    const r = run('check-boundaries.mjs');
    expect(r.code).toBe(1);
    expect(r.out).toContain('ui/a.ts: ui/ may not import loader/fs.ts');
    expect(r.out).toContain('ui/b.tsx: ui/ may not import loader/fs.ts');
    expect(r.out).toContain("ui/c/d.ts: ui/ may not import 'node:fs'");
    expect(r.out).not.toContain('ui/ok.ts');
  });

  it('forbids loader/ from importing ui/', () => {
    put('ui/x.ts', `${HEADER}export const x = 1;\n`);
    put('loader/load.ts', `${HEADER}import { x } from '../ui/x';\nexport { x };\n`);
    const r = run('check-boundaries.mjs');
    expect(r.code).toBe(1);
    expect(r.out).toContain('loader/load.ts: loader/ may not import from ui/');
  });
});

describe('scripts/check-headers.mjs on the i18n dictionaries', () => {
  it('requires the notice in the $comment of ui/i18n/*.json', () => {
    put('ui/i18n/es.json', '{\n  "a": "b"\n}\n');
    const r = run('check-headers.mjs');
    expect(r.code).toBe(1);
    expect(r.out).toContain('ui/i18n/es.json: missing SPDX/copyright header');
    put(
      'ui/i18n/es.json',
      '{\n  "$comment": "SPDX-License-Identifier: GPL-3.0-or-later / Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors",\n  "a": "b"\n}\n',
    );
    expect(run('check-headers.mjs').code).toBe(0);
  });
});
