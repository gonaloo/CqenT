// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Results of the literature on first-order G0c, LPQ and Ripley's ss and tt over the language without T
// (docs/fichas/primer-orden.md, sections 10.3, 10.5 and 10.6; plan R7.4). If one fails, the bug is in
// the code, not in the test. Documentation only: FO-G0C-03 (Cut admissible, NvP01 Thms. 5.1.2 and
// 5.1.4), FO-G0C-04 (inversions, Lemmas 5.1.1 and 5.1.3) and FO-R12-01 (st is classical, Cor. 3.7).
// The models of the LPQ and R12 counterexamples are the reader's [D]; the invalidity is the source's.
// Values of the matrix of fo-lpq: 0 = f, 1 = p (½), 2 = t.

import fc from 'fast-check';
import { describe, expect } from 'vitest';
import { evalFOIn, holdsInModel } from '../../core/semantics/fo';
import type { FOReading } from '../../core/semantics/fo';
import { fnTerm, varTerm } from '../../core/syntax/formula';
import { parseFormula } from '../../core/syntax/parse';
import { fact } from '../helpers/fact';
import {
  expectProofOf,
  model,
  noCountermodelUpTo3,
  readingOf,
  refutes,
  step,
  twoOf,
} from '../helpers/fo-g0';
import { reg } from '../helpers/registry';

const G0C = reg.logic('fo-g0c').calculus;
const LPQ = readingOf('fo-lpq');
const lpq = (text: string) => twoOf('fo-lpq', text);

describe('first-order G0c (Negri and von Plato 2001, §5.1)', () => {
  const y = { t: varTerm('y') };

  fact('FO-G0C-01', 'NvP01 pp. 95-96; derivation of the ficha [D]', () => {
    const ax = step(G0C, 'id', 'P(y) ⇒ P(y)', []);
    const l = step(G0C, 'L_all', '∀x P(x) ⇒ P(y)', [ax], y);
    const p = step(G0C, 'R_ex', '∀x P(x) ⇒ ∃x P(x)', [l], y);
    expectProofOf(p, 'fo-g0c', '∀x P(x) ⇒ ∃x P(x)');
  });

  fact('FO-G0C-02', 'NvP01 pp. 95-96 (R∃ does not repeat); drinker formula with RC, ficha [D]', () => {
    const D = '∃x (P(x) ⊃ ∀y P(y))';
    const u = varTerm('u');
    const a = fnTerm('a');
    let p = step(G0C, 'id', 'P(u) ⇒ P(u)', []);
    p = step(G0C, 'WR', 'P(u) ⇒ ∀y P(y), P(u)', [p]);
    p = step(G0C, 'imp_R', '⇒ P(u), P(u) ⊃ ∀y P(y)', [p]);
    p = step(G0C, 'R_ex', `⇒ P(u), ${D}`, [p], { t: u });
    p = step(G0C, 'R_all', `⇒ ∀y P(y), ${D}`, [p], { y: u });
    p = step(G0C, 'WL', `P(a) ⇒ ∀y P(y), ${D}`, [p]);
    p = step(G0C, 'imp_R', `⇒ ${D}, P(a) ⊃ ∀y P(y)`, [p]);
    p = step(G0C, 'R_ex', `⇒ ${D}, ${D}`, [p], { t: a });
    p = step(G0C, 'CR', `⇒ ${D}`, [p]);
    expectProofOf(p, 'fo-g0c', `⇒ ${D}`);
  });
});

describe('LPQ: inferences that fail (Priest 1979, III.14, p. 230)', () => {
  fact('FO-LPQ-05', 'Pri79 III.14: quantified modus ponens fails', () => {
    refutes(lpq('∀x P(x), ∀x (P(x) ⊃ Q(x)) ⇒ ∀x Q(x)'), model(1, { P: [1], Q: [0] }), LPQ);
  });

  fact('FO-LPQ-06', 'Pri79 III.14: modus tollens fails', () => {
    refutes(lpq('∀x (P(x) ⊃ Q(x)), ∀x ¬Q(x) ⇒ ∀x ¬P(x)'), model(1, { P: [2], Q: [1] }), LPQ);
  });

  fact('FO-LPQ-07', 'Pri79 III.14: the conditional is not transitive', () => {
    const s = lpq('∀x (P(x) ⊃ Q(x)), ∀x (Q(x) ⊃ R(x)) ⇒ ∀x (P(x) ⊃ R(x))');
    refutes(s, model(1, { P: [2], Q: [1], R: [0] }), LPQ);
  });

  fact('FO-LPQ-08', 'Pri79 III.9 and III.14, ficha [D]: explosion fails', () => {
    refutes(lpq('∀x (P(x) ∧ ¬P(x)) ⇒ ∃x Q(x)'), model(1, { P: [1], Q: [0] }), LPQ);
  });
});

describe('LPQ: inferences the source states valid, checked only up to |D| ≤ 3', () => {
  const bounded = 'sin contramodelo hasta |D| ≤ 3, la fuente afirma validez';

  fact(`FO-LPQ-02 (${bounded})`, 'Pri79 III.14', () => {
    noCountermodelUpTo3(lpq('∀x P(x), ∀x Q(x) ⇒ ∀x (P(x) ∧ Q(x))'), LPQ);
  });

  fact(`FO-LPQ-03 (${bounded})`, 'Pri79 III.14', () => {
    noCountermodelUpTo3(lpq('∀x P(x) ⇒ ¬∃x ¬P(x)'), LPQ);
  });

  fact(`FO-LPQ-04 (${bounded})`, 'Pri79 III.14', () => {
    noCountermodelUpTo3(lpq('∀x (P(x) ⊃ Q(x)) ⇒ ∃x P(x) ⊃ ∃x Q(x)'), LPQ);
  });

  fact('FO-LPQ-09', 'Pri79 §III.12, p. 230: the value of a sentence does not depend on S', () => {
    const sig = reg.logic('fo-lpq').calculus.signature;
    const sentences = [
      '∀x P(x)',
      '∃x (P(x) ∧ ¬Q(x))',
      '∀x ∃y (P(x) ⊃ Q(y))',
      '¬∀x (P(x) ∨ ∃x Q(x))',
    ].map((t) => parseFormula(t, sig));
    const value = fc.nat({ max: 2 });
    const table = fc.array(value, { minLength: 3, maxLength: 3 });
    const elem = fc.nat({ max: 2 });
    fc.assert(
      fc.property(table, table, elem, elem, elem, elem, (p, q, a, b, c, d) => {
        const m = model(3, { P: p, Q: q });
        for (const f of sentences) {
          expect(evalFOIn(m, LPQ, f, new Map([['x', a], ['y', b]]))).toBe(
            evalFOIn(m, LPQ, f, new Map([['x', c], ['y', d]])),
          );
        }
      }),
    );
  });
});

describe('ss, tt and st over the language without T (Ripley 2012, §2, pp. 356-357)', () => {
  const reading = (prem: number[], conc: number[]): FOReading => ({
    ...LPQ,
    premDesignated: new Set(prem),
    concDesignated: new Set(conc),
  });
  const SS = reading([2], [2]);
  const TT = reading([1, 2], [1, 2]);
  const ST = reading([2], [1, 2]);
  const half = model(1, { P: [1] });

  fact('FO-R12-02', 'R12 p. 356, ficha [D]: ∀x(P(x) ∨ ¬P(x)) fails in ss, not in tt or st', () => {
    const s = lpq('⇒ ∀x (P(x) ∨ ¬P(x))');
    refutes(s, half, SS);
    for (const r of [TT, ST]) {
      expect(holdsInModel(half, s, r)).toBe(true);
      noCountermodelUpTo3(s, r);
    }
  });

  fact('FO-R12-03', 'R12 p. 356, ficha [D]: ∀x(P(x) ∧ ¬P(x)) ⇒ fails in tt, not in ss or st', () => {
    const s = lpq('∀x (P(x) ∧ ¬P(x)) ⇒');
    refutes(s, half, TT);
    for (const r of [SS, ST]) {
      expect(holdsInModel(half, s, r)).toBe(true);
      noCountermodelUpTo3(s, r);
    }
  });
});
