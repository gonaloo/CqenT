// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Rule 4: no file of ui/ names a logic (C7: the check of the builder, extended to every directory).
// Ids collide with ordinary words (`la`, `cl`), so a plain id counts only inside quotes; an id with
// a hyphen or a digit counts wherever it is written. The i18n tables are prose: quoted ids only.

import { readFileSync, readdirSync, statSync } from 'node:fs';
import { join } from 'node:path';
import { describe, expect, it } from 'vitest';
import { defaultLogicId, defaultTableLanguage } from '../../ui/lib/defaults';
import { buildRegistry } from '../../ui/registry';

const reg = buildRegistry({});
const UI = join(import.meta.dirname, '..', '..', 'ui');
const files = (dir: string): string[] =>
  readdirSync(dir).flatMap((n) => {
    const p = join(dir, n);
    return statSync(p).isDirectory() ? files(p) : /\.(ts|tsx|json)$/.test(n) ? [p] : [];
  });
const escape = (s: string): string => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');

describe('rule 4: no file of ui/ names a logic', () => {
  it('in any directory', () => {
    const all = files(UI);
    for (const dir of ['builder', 'components', 'i18n', 'lib', 'pages', 'prover', 'worker']) {
      expect(all.some((f) => f.startsWith(join(UI, dir))), dir).toBe(true);
    }
    const named: string[] = [];
    for (const file of all) {
      // `sw('…')` is the suffix of an i18n key of the switches page
      const text = readFileSync(file, 'utf8').split('\n').slice(2).join('\n').replace(/\bsw\('\w+'\)/g, '');
      for (const id of reg.logicIds()) {
        const quoted = new RegExp(`(['"\`])${escape(id)}\\1`);
        const bare = new RegExp(`(?<![\\w.{-])${escape(id)}(?![\\w}-])`);
        const distinct = /[-\d]/.test(id) && !file.endsWith('.json');
        if (quoted.test(text) || (distinct && bare.test(text))) named.push(`${file}: ${id}`);
      }
    }
    expect(named).toEqual([]);
  });

  it('the defaults read from the data are the classical calculus and a level-0 calculus', () => {
    expect(defaultLogicId(reg)).toBe('lk');
    expect(defaultTableLanguage(reg)).toBe('s-plus-st');
  });
});
