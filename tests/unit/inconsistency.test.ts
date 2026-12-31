// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { describe, expect, it } from 'vitest';
import { parseDefinitions, registryFromTexts } from '../../loader/load';
import { readDefinitionTexts } from '../../loader/fs';
import { SearchInconsistencyError, searchLogic } from '../../core/search/backward';
import { parseSequent } from '../../core/sequents/parse';

const BAD = `# SPDX-License-Identifier: GPL-3.0-or-later
# Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors
cqent: 1
kind: logic
id: lk-bad
extends: lk
name: { es: "LK sin contraccion (mal declarada)", en: "LK without contraction (misdeclared)" }
switches: { contraction_left: "off", contraction_right: "off" }
equivalent_to: []
search: { complete: true, complete_source: "test fixture: wrong on purpose" }
`;

describe('search/semantics consistency', () => {
  it('throws instead of silently dropping the counter-model when the semantics validates the goal', () => {
    const reg = registryFromTexts({ ...readDefinitionTexts('logics'), 'bad.yaml': BAD });
    const l = reg.logic('lk-bad');
    // classically valid, but needs contraction: the exhaustive search (wrongly declared complete)
    // refutes it while the classical semantics validates it
    const s = parseSequent('p ⊃ (p ⊃ q), p ⇒ q', l.calculus.signature, 'multiset');
    expect(() => searchLogic(reg, 'lk-bad', s)).toThrow(SearchInconsistencyError);
  });

  it('does not throw for consistent logics', () => {
    const reg = registryFromTexts(readDefinitionTexts('logics'));
    const l = reg.logic('g3cp');
    const s = parseSequent('p ⇒ q', l.calculus.signature, 'multiset');
    const r = searchLogic(reg, 'g3cp', s);
    expect(r.status).toBe('refuted');
  });

  it('the schema requires complete_source when complete is true', () => {
    const doc = (search: string): string =>
      `cqent: 1\nkind: logic\nid: x\nsearch: ${search}\n`;
    expect(() => parseDefinitions(doc('{ complete: true }'), 'x.yaml')).toThrow(/complete_source/);
    expect(() =>
      parseDefinitions(doc('{ complete: true, complete_source: "src" }'), 'x.yaml'),
    ).not.toThrow();
    expect(() => parseDefinitions(doc('{ complete: false }'), 'x.yaml')).not.toThrow();
  });
});
