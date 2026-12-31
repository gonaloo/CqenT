// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Regression: in s-plus-st the conditional is the abbreviation ¬A ∨ B, so a primitive `imp` node
// (an object written in lk or lhj) is outside its language: «fuera del lenguaje», never «refuted».

import { describe, expect, it } from 'vitest';
import { whereValid } from '../../core/search/compare';
import { parseSequent } from '../../core/sequents/parse';
import { readDefinitionTexts } from '../../loader/fs';
import { registryFromTexts } from '../../loader/load';

const reg = registryFromTexts(readDefinitionTexts('logics'));

describe('abbreviations and the language of a logic', () => {
  it('a primitive imp is out of the language of s-plus-st', () => {
    for (const lang of ['lk', 'lhj']) {
      const s = parseSequent('p ⊃ q ⇒ p ⊃ q', reg.logic(lang).calculus.signature, 'multiset');
      const rows = whereValid(reg, s).filter((r) => r.logicId === 's-plus-st');
      expect(rows).toHaveLength(1);
      expect(rows[0]?.outcome).toEqual({ status: 'out-of-language', missing: ['imp'] });
    }
  });

  it('an object written in s-plus-st itself (⊃ expanded) is still searched', () => {
    const sig = reg.logic('s-plus-st').calculus.signature;
    const s = parseSequent('p ⊃ q ⇒ ¬p ∨ q', sig, 'multiset');
    const rows = whereValid(reg, s).filter((r) => r.logicId === 's-plus-st');
    for (const r of rows) expect(r.outcome).not.toHaveProperty('status', 'out-of-language');
  });
});
