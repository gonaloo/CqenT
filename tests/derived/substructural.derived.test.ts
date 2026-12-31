// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Facts deduced by the reader or by inspection ([D]/[I] in docs/fichas/subestructurales.md and
// lk-lj-estructurales.md). If one fails, report it to the architect (do not edit it away).

import fc from 'fast-check';
import { describe, expect } from 'vitest';
import { evalFormula } from '../../core/semantics/evaluate';
import { foldTranslation, refuteByFold } from '../../core/semantics/fold-reading';
import { searchLogic } from '../../core/search/backward';
import { two } from '../../core/sequents/construct';
import { app, atom } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { derived } from '../helpers/fact';
import { expectProved, expectRefuted, reg, run, runCalc, seqOf } from '../helpers/registry';

const EX = 'exhaustive-cut-free' as const;

describe('derived: one-sided CLL', () => {
  derived('SUB-CLL-04', 'inspection: ⊢ 0, ⊢ ⊥ and the empty sequent are not derivable', () => {
    for (const t of ['⊢ 0', '⊢ ⊥', '⊢']) expectRefuted('mall', t, EX);
  });
  derived('SUB-CLL-09', 'inspection: A ⊗ B and A & B are not interderivable', () => {
    expectRefuted('mall', '⊢ (p ⊗ q)^⊥, p & q', EX);
    expectRefuted('mall', '⊢ (p & q)^⊥, p ⊗ q', EX);
    expectProved('la', 'p ⊗ q ⇒ p ∧ q'); // affine validates one direction (SUB-AFF-02)
    expectProved('lrnd', 'p ∧ q ⇒ p ⊗ q'); // relevant validates the other (SUB-REL-03)
  });
  derived('SUB-CLL-10', 'inspection: the additive excluded middle fails, the multiplicative one holds', () => {
    expectRefuted('mall', '⊢ p ⊕ p^⊥', EX);
    expectProved('mall', '⊢ p^⊥ ⅋ p');
  });
  derived('SUB-CLL-14', 'reader: ⊢ ?A^⊥, !A ⊗ !A (duplication of !A)', () => {
    expectProved('cll', '⊢ ?p^⊥, !p ⊗ !p');
    expectProved('cll', '⊢ ?(p ⊗ q)^⊥, !(p ⊗ q) ⊗ !(p ⊗ q)');
  });
});

describe('derived: Lambek', () => {
  derived('SUB-LAM-06', 'inspection (Tro92 p. 24): a•b ⇒ b•a and a/b ⇒ b\\a fail without exchange', () => {
    expectRefuted('lambek', 'a • b ⇒ b • a', EX);
    expectRefuted('lambek', 'a/b ⇒ b\\a', EX);
    expectProved('lambek-p', 'a • b ⇒ b • a');
  });
  derived('SUB-LAM-10', 'inspection: no weakening and no contraction', () => {
    expectRefuted('lambek', 'a ⇒ b/b', EX);
    expectRefuted('lambek', 'a ⇒ a • a', EX);
  });
  derived('SUB-LAM-13', 'reader: A ⇒ A for every type, also from atomic identity', () => {
    const atomic = reg.compileDoc({
      cqent: 1,
      kind: 'logic',
      id: 'lambek-atomic-id',
      extends: 'lambek',
      rules: [
        {
          id: 'id',
          role: 'axiom',
          switch: 'identity',
          structural: { kind: 'identity' },
          label: { unicode: 'Id', latex: 'Id' },
          conclusion: 'A ⇒ A',
          when: ['atom(A)'],
        },
      ],
    });
    for (const t of ['a', 'a/b', 'b\\a', 'a • b', '(a/b) • (b\\c)', '(a/(b\\c))\\(a • b)']) {
      expect(runCalc(atomic, `${t} ⇒ ${t}`).status).toBe('proved');
    }
  });
});

describe('derived: Lukasiewicz counter-models and the soundness of the fold reading', () => {
  const la = reg.logic('la');
  const fold = la.fold;
  if (fold === undefined) throw new Error('la has no fold-reading semantics');
  const half = 1; // index of ½ in L3

  derived('SUB-AFF-04/05-L3', 'reader on Pao02 p. 57: counter-models over {0, ½, 1}', () => {
    const cases: [string, Record<string, number>][] = [
      ['p → (p → r) ⇒ p → r', { p: half, r: 0 }],
      ['p → (q → r), p → q ⇒ p → r', { p: half, q: half, r: 0 }],
      ['¬p → p ⇒ p', { p: half }],
      ['⇒ p ∨ ¬p', { p: half }],
    ];
    for (const [text, v] of cases) {
      const s = seqOf('la', text);
      // the valuation named by the reader leaves the translation undesignated
      const value = evalFormula(fold.matrix, foldTranslation(fold, s), new Map(Object.entries(v)));
      expect(fold.designated.has(value)).toBe(false);
      expect(refuteByFold(fold, s).refuted).toBe(true);
      const r = searchLogic(reg, 'la', s);
      expect(r.status).toBe('refuted');
      if (r.status === 'refuted') expect(r.countermodel?.kind).toBe('valuation');
    }
  });

  const atomArb = fc.constantFrom('p', 'q').map(atom);
  const arb = (d: number): fc.Arbitrary<Formula> =>
    d === 0
      ? atomArb
      : fc.oneof(
          atomArb,
          arb(d - 1).map((a) => app('neg', a)),
          fc
            .tuple(fc.constantFrom('tensor', 'par', 'and', 'or', 'imp'), arb(d - 1), arb(d - 1))
            .map(([o, a, b]) => app(o, a, b)),
        );
  const seq = fc
    .tuple(fc.array(arb(2), { maxLength: 2 }), fc.array(arb(2), { maxLength: 2 }))
    .map(([l, r]) => two('multiset', l, r));

  derived('SUB-L3-sound', 'Pao02 p. 57: whatever LL or LA proves, the L3 reading does not refute', () => {
    let proved = 0;
    fc.assert(
      fc.property(seq, (s) => {
        for (const id of ['ll', 'la']) {
          const r = searchLogic(reg, id, s);
          if (r.status === 'proved') {
            proved++;
            const f = reg.logic(id).fold;
            if (f === undefined) throw new Error('no fold');
            expect(refuteByFold(f, s).refuted).toBe(false);
          }
        }
      }),
      { seed: 20260217, numRuns: 200 },
    );
    expect(proved).toBeGreaterThan(5);
  });
});

describe('derived: the fold reading never refutes what ll or la proves', () => {
  const pool = [
    'p ⇒ p',
    'p, p → q ⇒ q',
    'p ⊗ q ⇒ q ⊗ p',
    'p ⅋ q ⇒ q ⅋ p',
    '⇒ 1',
    'bot ⇒',
    '⇒ top',
    '0 ⇒ p',
    'p ∧ q ⇒ p',
    'p ⇒ p ∨ q',
    'p, ¬p ⇒',
    '⇒ p, ¬p',
    'p → q ⇒ ¬q → ¬p',
    'p ⊗ (q ∨ r) ⇒ (p ⊗ q) ∨ (p ⊗ r)',
  ];
  derived('SUB-L3-sound-pool', 'Pao02 p. 57: Lukasiewicz reading is sound for LL and LA', () => {
    let proved = 0;
    for (const id of ['ll', 'la']) {
      const fold = reg.logic(id).fold;
      if (fold === undefined) throw new Error(`${id} has no fold reading`);
      for (const text of pool) {
        let s;
        try {
          s = seqOf(id, text);
        } catch {
          continue; // glyph not in this pool's syntax: skipped, the random test below covers it
        }
        if (searchLogic(reg, id, s).status === 'proved') {
          proved++;
          expect(refuteByFold(fold, s).refuted, `${id}: ${text}`).toBe(false);
        }
      }
    }
    expect(proved).toBeGreaterThan(10);
  });
});

describe('derived: relevant logic (bounded searches)', () => {
  derived('SUB-REL-06', 'Pao02 p. 51 (distribution needs weakening): not found in LR_ND within the budget', () => {
    expect(run('lrnd', 'p ∧ (q ∨ r) ⇒ (p ∧ q) ∨ (p ∧ r)').status).not.toBe('proved');
    expect(run('lrnd', 'p ∧ (q ∨ r) ⇒ (p ∧ q) ∨ (p ∧ r)').status).not.toBe('refuted');
  });
  derived('SUB-REL-08', 'Pao02 p. 55: LR_ND + weakening is classical (bounded)', () => {
    const lrndW = reg.compileDoc({
      cqent: 1,
      kind: 'logic',
      id: 'lrnd-w',
      extends: 'lrnd',
      switches: { weakening_left: 'on', weakening_right: 'on' },
    });
    for (const t of ['p ⇒ q → p', '⇒ p ∨ ¬p', 'p ∧ (q ∨ r) ⇒ (p ∧ q) ∨ (p ∧ r)']) {
      expect(runCalc(lrndW, t).status).toBe('proved');
    }
  });
});

describe('derived: weakening and contraction in the linear family', () => {
  derived('LKJ-H10-neg', 'reader: p → (p → q) ⇒ p → q is derivable in neither LL nor LA', () => {
    expectRefuted('ll', 'p → (p → q) ⇒ p → q', EX);
    expectRefuted('la', 'p → (p → q) ⇒ p → q', EX);
  });
  derived('LKJ-H18-neg', 'reader: p ⇒ p ⊗ p is derivable in neither LL nor LA', () => {
    expectRefuted('ll', 'p ⇒ p ⊗ p', EX);
    expectRefuted('la', 'p ⇒ p ⊗ p', EX);
  });
  derived('LKJ-H13', 'reader: p, p ⇒ p needs left weakening (derivable in LA, not in LL)', () => {
    expectProved('la', 'p, p ⇒ p');
    expectRefuted('ll', 'p, p ⇒ p', EX);
  });
  derived('LKJ-H14', 'reader: p ⇒ p, p needs right weakening (derivable in LA, not in LL)', () => {
    expectProved('la', 'p ⇒ p, p');
    expectRefuted('ll', 'p ⇒ p, p', EX);
  });
});
