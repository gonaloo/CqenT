// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// P2.3: results DEDUCED for metasequents and Val (the numbered ones are in
// tests/facts/truth-meta.facts.test.ts): the reconstruction of LKR with weakening (VER-FR16-06b), the inverses
// of LKR+ (VER-FR16-07) and their soundness, and the pool of the global-substitutional validity
// (VER-CERVR20-07).

import { describe, expect } from 'vitest';
import { checkSchema } from '../../core/meta/schemas';
import { cst } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { formulaKey } from '../../core/syntax/formulas';
import { parseFormula } from '../../core/syntax/parse';
import { sequentKey } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import { derived } from '../helpers/fact';
import { classicallyValid } from '../helpers/gentzen2';
import { sequentPool, textOf } from '../helpers/pool';
import { reg } from '../helpers/truth';
import {
  hypQuery,
  kleenePlus,
  premisesWith,
  tsModelViolation,
  variant,
} from '../helpers/truth-meta';
import type { Three } from '../helpers/truth-meta';

describe('LKR and LKR+ (Fre16): derivability from hypotheses', () => {
  const lkr = hypQuery('lkr');
  const plus = hypQuery('lkr-plus');

  derived(
    'VER-FR16-06b',
    'D11: {p ≻ p} ⇒ p, q ≻ p holds in LKR with weakening, and not in the reading without it',
    () => {
      expect(lkr.fromHyps(['p ⇒ p'], 'p, q ⇒ p').status).toBe('proved');
      // Fre16 lists no weakening: without it no rule introduces the letter q
      const noW = hypQuery(
        variant('lkr', 'lkr-no-w', { switches: { weakening_left: 'off', weakening_right: 'off' } }),
      );
      expect(noW.fromHyps(['p ⇒ p'], 'p, q ⇒ p').status).not.toBe('proved');
      // and the additive ∧R does not derive VER-FR16-04 without weakening
      expect(noW.fromHyps(['p ⇒ p', 'q ⇒ q'], 'p, q ⇒ p ∧ q').status).not.toBe('proved');
    },
  );

  derived(
    'VER-FR16-07',
    'Fre16 p. 121: the elimination metasequents are valid in LKR+ (the inverses of →R and T R)',
    () => {
      expect(plus.fromHyps(['p ⇒ q', 'p ⇒ q → r'], 'p ⇒ r').status).toBe('proved');
      const t = plus.fromHyps(['p ⇒ T ⌜q⌝'], 'p ⇒ q');
      expect(t.status).toBe('proved');
      if (t.status === 'proved') expect(t.proof.rule).toBe('T_R_up');
      // LKR does not derive them
      expect(lkr.fromHyps(['p ⇒ q', 'p ⇒ q → r'], 'p ⇒ r').status).not.toBe('proved');
      expect(lkr.fromHyps(['p ⇒ T ⌜q⌝'], 'p ⇒ q').status).not.toBe('proved');
    },
  );

  derived(
    'LKR+ rules',
    'lkr-plus is lkr plus the inverses of ¬L, ¬R, ∧R, ∨L, ⊃R and of the rules of T, and nothing else',
    () => {
      const base = new Set(reg.logic('lkr').calculus.rules.keys());
      const added = [...reg.logic('lkr-plus').calculus.rules.keys()]
        .filter((id) => !base.has(id))
        .sort();
      expect(added).toEqual(
        [
          'T_L_up',
          'T_R_up',
          'and_R_up1',
          'and_R_up2',
          'imp_R_up',
          'neg_L_up',
          'neg_R_up',
          'or_L_up1',
          'or_L_up2',
        ].sort(),
      );
      for (const id of added)
        expect(reg.logic('lkr-plus').calculus.rules.get(id)?.search).toBe(false);
    },
  );

  derived(
    'LKR+ soundness',
    'every generated inverse is classically sound (premise valid ⇒ conclusion valid) on a pool',
    () => {
      const calc = reg.logic('lkr-plus').calculus;
      const sig = calc.signature;
      const fs = ['p', 'q', '¬p', 'p ∧ q', 'p ∨ q', 'p → q'];
      const universe = fs.map((t) => parseFormula(t, sig));
      const seen = new Set<string>();
      for (const s of sequentPool(fs, 2)) {
        const goal = parseSequent(textOf(s), sig, 'multiset');
        for (const id of [
          'neg_L_up',
          'neg_R_up',
          'and_R_up1',
          'and_R_up2',
          'or_L_up1',
          'or_L_up2',
          'imp_R_up',
        ]) {
          for (const premises of premisesWith(calc, id, goal, universe)) {
            seen.add(id);
            if (premises.every(classicallyValid)) {
              expect(classicallyValid(goal), `${id}: ${sequentKey(goal)}`).toBe(true);
            }
          }
        }
      }
      expect(seen.size).toBe(7);
    },
  );

  derived(
    'TS model',
    'the finite check of a model of the rules detects an unsound assignment',
    () => {
      const f = (t: string): Formula => parseFormula(t, lkr.calc.signature);
      const universe = ['q', 'r', 'q → r'].map(f);
      // q = 1, r = 0 and q → r = 1 breaks →L: the premises ⇒ q and r ⇒ hold, the conclusion q → r ⇒ does not
      const values = new Map<string, Three>([
        [formulaKey(f('q')), 2],
        [formulaKey(f('r')), 0],
        [formulaKey(f('q → r')), 2],
      ]);
      expect(tsModelViolation(lkr.calc, universe, values)?.rule).toBe('imp_L');
    },
  );
});

describe('the pool of the global-substitutional validity (CERvR20)', () => {
  const st = kleenePlus('st');
  const global = { kind: 'global' } as const;
  const three = [cst('top'), cst('half'), cst('bot')];
  const richer = [
    ...three,
    parseFormula('p', st.signature),
    parseFormula('¬p', st.signature),
    parseFormula('p ∧ ¬p', st.signature),
  ];
  const schemas = [
    '[A ⇒ B] ⇒₁ [¬B ⇒ ¬A]',
    '[A ⇒ B ∧ ¬B] ⇒₁ [A ⇒ C]',
    '[A ⇒ B] ⇒₁ [A ∧ C ⇒ B]',
    '[A ⇒ B ; B ⇒ C] ⇒₁ [A ⇒ C]',
    '[A ⇒ B] ⇒₁ [B ⇒ A]',
    '[⇒ A ; ⇒ A ∨ B] ⇒₁ [⇒ B]',
    '[⇒ A ; A ⇒ B] ⇒₁ [⇒ B]',
  ];

  derived(
    'VER-CERVR20-07',
    'CERvR20 Thm. 1: the pool {⊤, λ, ⊥} decides the global-substitutional validity (a richer pool agrees)',
    () => {
      for (const s of schemas) {
        const small = checkSchema(st, s, { notion: global, pool: three });
        const big = checkSchema(st, s, { notion: global, pool: richer });
        expect(small.valid, s).toBe(big.valid);
        expect(small.exact, s).toBe(true);
      }
    },
  );

  derived(
    'pool exactness',
    'the verdict "valid" is exact only for ST⁺ with the three constants in the pool',
    () => {
      const s = '[A ⇒ B] ⇒₁ [A, C ⇒ B]'; // valid (weakening): only «valid» can be inexact
      const v = checkSchema(st, s, { notion: global, pool: three });
      expect(v.valid).toBe(true);
      expect(v.exact).toBe(true);
      // a pool without λ, a local notion or another standard: «valid» is inexact
      const inexact = (r: { valid: boolean; exact: boolean }): boolean => r.valid && !r.exact;
      expect(inexact(checkSchema(st, s, { notion: global, pool: [cst('top'), cst('bot')] }))).toBe(
        true,
      );
      expect(inexact(checkSchema(st, s, { notion: { kind: 'local' }, pool: three }))).toBe(true);
      expect(inexact(checkSchema(kleenePlus('ts'), s, { notion: global, pool: three }))).toBe(true);
      expect(inexact(checkSchema(kleenePlus('lp'), s, { notion: global, pool: three }))).toBe(true);
    },
  );
});
