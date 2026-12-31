// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { execFileSync } from 'node:child_process';
import { mkdtempSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { expect, it } from 'vitest';
import { registryFromTexts } from '../../loader/load';

it('bundle:logics writes a registry.json that loads and validates', () => {
  const dir = mkdtempSync(join(tmpdir(), 'cqent-bundle-'));
  try {
    const out = join(dir, 'registry.json');
    execFileSync(process.execPath, ['scripts/bundle-logics.mjs', 'logics', out], { stdio: 'pipe' });
    const bundle = JSON.parse(readFileSync(out, 'utf8')) as { files: Record<string, string> };
    expect(Object.keys(bundle.files)).toEqual(
      expect.arrayContaining(['lk.yaml', 'lj.yaml', 'connectives.yaml', 'matrices/cl2.yaml']),
    );
    const reg = registryFromTexts(bundle.files);
    expect(reg.logic('lk').calculus.rules.has('id')).toBe(true);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
