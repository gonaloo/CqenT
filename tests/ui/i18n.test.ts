// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { readdirSync, readFileSync, statSync } from 'node:fs';
import { join } from 'node:path';
import { describe, expect, it } from 'vitest';
import { DICTIONARIES, translate } from '../../ui/i18n';
import type { Key } from '../../ui/i18n';
import { GROUP_ORDER } from '../../ui/lib/describe';

function sources(dir: string): string[] {
  return readdirSync(dir).flatMap((n) => {
    const p = join(dir, n);
    return statSync(p).isDirectory() ? sources(p) : /\.(ts|tsx)$/.test(n) ? [p] : [];
  });
}

const keys = (l: 'es' | 'en'): string[] =>
  Object.keys(DICTIONARIES[l]).filter((k) => k !== '$comment');

describe('i18n dictionaries', () => {
  it('es and en have exactly the same keys, all non-empty', () => {
    expect(keys('en')).toEqual(keys('es'));
    for (const l of ['es', 'en'] as const) {
      for (const k of keys(l)) expect(DICTIONARIES[l][k]?.trim(), `${l}:${k}`).not.toBe('');
    }
  });

  it('both carry the license notice in their $comment', () => {
    for (const l of ['es', 'en'] as const) {
      const c = DICTIONARIES[l]['$comment'] ?? '';
      expect(c).toContain('SPDX-License-Identifier: GPL-3.0-or-later');
      expect(c).toContain(
        'Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors',
      );
    }
  });

  it('every key used in the sources exists, and the placeholders match in both languages', () => {
    const used = new Set<string>();
    for (const file of sources('ui')) {
      const text = readFileSync(file, 'utf8');
      for (const m of text.matchAll(/\bt\('([a-zA-Z0-9.-]+)'/g)) used.add(m[1] as string);
      for (const m of text.matchAll(
        /(?:label|label=|filter)[^'\n]*'((?:logic|switches|table)\.[a-zA-Z]+)'/g,
      )) {
        used.add(m[1] as string);
      }
    }
    for (const k of used) expect(keys('es'), k).toContain(k);
    for (const k of keys('es')) {
      const ph = (s: string): string[] =>
        [...s.matchAll(/\{[^{}]*\}/g)].map((m) => m[0]).sort();
      expect(ph(DICTIONARIES.en[k] ?? ''), k).toEqual(ph(DICTIONARIES.es[k] ?? ''));
    }
  });

  it('the dynamic keys exist', () => {
    const dyn = [
      ...GROUP_ORDER.map((g) => `group.${g}`),
      ...['prover', 'builder', 'table', 'switches', 'yaml'].map((p) => `nav.${p}`),
      ...['axiom', 'operational', 'structural'].map((r) => `builder.role.${r}`),
      ...['atoms', 'connectives', 'constants', 'structure', 'parens', 'rules'].map(
        (g) => `builder.group.${g}`,
      ),
      ...['limit', 'manual', 'unsupported'].map((u) => `builder.unknown.${u}`),
      ...['empty', 'parse', 'no-rule', 'children', 'premises'].map(
        (w) => `builder.incomplete.${w}`,
      ),
      ...['contraction-active', 'node-limit', 'depth-limit', 'no-completeness-theorem'].map(
        (d) => `unknown.${d}`,
      ),
      ...['default', 'local', 'global', 'global2', 'absGlobal'].map((n) => `notion.${n}`),
      ...['off', 'split', 'shared'].map((c) => `sw.cut.${c}`),
      ...['sequence', 'multiset', 'set'].map((c) => `sw.ctx.${c}`),
      ...['semantic', 'calculus'].map((k) => `kind.${k}`),
      ...['valid', 'invalid', 'derivable', 'notDerivable', 'outOfLanguage'].map((c) => `cell.${c}`),
    ];
    for (const k of dyn) {
      expect(keys('es'), k).toContain(k);
      expect(keys('en'), k).toContain(k);
    }
  });

  it('the closing labels exist in both languages (plan R7.5.3)', () => {
    const labels: readonly [string, string, string][] = [
      ['cell.vacuous', 'Vacuo', 'Vacuous'],
      ['model.kripke', 'no certificado', 'not certified'],
      ['model.fo', 'Contramodelo finito', 'Finite first-order countermodel'],
      ['kind.theorem', 'teorema citado', 'cited theorem'],
      ['cell.derivableByTheorem', 'teorema citado', 'cited theorem'],
    ];
    for (const [k, es, en] of labels) {
      expect(DICTIONARIES.es[k], k).toContain(es);
      expect(DICTIONARIES.en[k], k).toContain(en);
    }
  });

  it('interpolates parameters', () => {
    expect(translate('es', 'goal.translated' as Key, { goal: 'p' })).toContain('p');
    expect(translate('en', 'about.translation' as Key, { AUTHOR: 'X' })).toBe(
      '(CqenT — originally created by X)',
    );
  });
});
