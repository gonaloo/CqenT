// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

/**
 * P6.2a: facts of docs/fichas/klm.md checked on explicit models (`checkModel`) and by the
 * enumerator `refuteKLM`. Source: Kraus, Lehmann and Magidor 1990 (arXiv cs/0202021, arXiv page
 * numbers). Every model the enumerator returns is re-checked with the independent evaluator of
 * tests/helpers/klm-eval.ts. A refutation proves non-derivability; its absence proves nothing.
 */
import { describe, expect } from 'vitest';
import {
  checkModel,
  monotoneConsequence,
  refuteKLM,
  satisfiesAssertion,
} from '../../core/semantics/preferential';
import type { Assertion, PrefKind, PrefModel } from '../../core/semantics/preferential';
import { classicalValid } from '../../core/semantics/classical-valid';
import { fact } from '../helpers/fact';
import { F, classOk, modelSatisfies } from '../helpers/klm-eval';

const A = (ante: string, cons: string): Assertion => ({ ante: F(ante), cons: F(cons) });

const model = (atoms: string[], labels: number[][], prec: [number, number][] = []): PrefModel => ({
  atoms,
  worlds: 2 ** atoms.length,
  states: labels.map((worlds) => ({ worlds })),
  prec,
});

/** Both the project check and the independent one agree that the model is of class `kind`. */
const inClass = (kind: PrefKind, m: PrefModel): boolean =>
  checkModel(kind, m).ok && classOk(kind, m);

const sat = (m: PrefModel, x: Assertion): boolean => {
  const a = satisfiesAssertion(m, x.ante, x.cons);
  expect(modelSatisfies(m, x.ante, x.cons), 'independent evaluator').toBe(a);
  return a;
};

// World w: atom i is true iff bit i of w is set (atoms in alphabetical order).

// Lemma 15, p. 22-23 (reading modulo 3, ficha 8A-3): atoms p0 p1 p2, states 0..2 = s0..s2 and
// 3 = s_{-1}. l(s_i) = worlds with p_i and p_{i+1}; l(s_{-1}) = worlds with at least two atoms.
const lemma15 = model(
  ['p0', 'p1', 'p2'],
  [
    [3, 7],
    [6, 7],
    [5, 7],
    [3, 5, 6, 7],
  ],
  [
    [3, 0],
    [3, 1],
    [3, 2],
    [1, 0],
    [2, 1],
    [0, 2],
  ],
);
// Pen-1 (ficha 6.3, derived): atoms b f p; s0 = (b, f), s1 = (b, p); s0 before s1.
const pen1 = model(['b', 'f', 'p'], [[3], [5]], [[0, 1]]);
// Or-1 (ficha 6.2, derived): atoms a b c; simple cumulative, empty relation.
const or1 = model(['a', 'b', 'c'], [[5], [6], [1, 2]]);

describe('KLM: explicit models (ficha klm.md 6.1-6.5)', () => {
  fact('KLM-C-03', 'KLM90 Lema 15, pp. 22-23 (4-state model, modulo-3 reading [D])', () => {
    expect(inClass('cumulative', lemma15)).toBe(true);
    expect(sat(lemma15, A('p0', 'p1'))).toBe(true);
    expect(sat(lemma15, A('p1', 'p2'))).toBe(true);
    expect(sat(lemma15, A('p2', 'p0'))).toBe(true);
    // Loop with k = 2 fails: p0 |~ p2 does not hold, so Loop is not valid in C
    expect(sat(lemma15, A('p0', 'p2'))).toBe(false);
  });

  fact('KLM-CL-05', 'KLM90 Lema 15, p. 23 (the model of KLM-C-03 is not ordered)', () => {
    // (1,0) and (0,2) but not (1,2): the relation is not transitive, so the model is not of CL
    expect(checkModel('cumulative-ordered', lemma15).ok).toBe(false);
    expect(classOk('cumulative-ordered', lemma15)).toBe(false);
    expect(checkModel('preferential', lemma15).ok).toBe(false);
  });

  fact('KLM-C-04', 'KLM90 p. 14, Monotonia no derivable en C (modelo Pen-1 [D])', () => {
    expect(inClass('preferential', pen1)).toBe(true);
    expect(inClass('cumulative', pen1)).toBe(true);
    expect(sat(pen1, A('b', 'f'))).toBe(true);
    // the side condition |= b & p -> b holds classically, and yet b & p |~ f fails
    expect(classicalValid([F('b ∧ p')], [F('b')])).toBe(true);
    expect(sat(pen1, A('b ∧ p', 'f'))).toBe(false);
  });

  fact('KLM-CM-04', 'KLM90 p. 36, Contraposicion no derivable en CM (modelo Or-1 [D])', () => {
    expect(inClass('simple-cumulative', or1)).toBe(true);
    expect(sat(or1, A('a', 'c'))).toBe(true);
    expect(sat(or1, A('¬c', '¬a'))).toBe(false);
  });

  fact('KLM-M-04', 'KLM90 Cor. 4, p. 39 (K vacia: V = todos los mundos [D])', () => {
    const everything = model(['p', 'q'], [[0], [1], [2], [3]]);
    expect(inClass('preferential-simple', everything)).toBe(true);
    expect(sat(everything, A('p', 'q'))).toBe(false);
    expect(monotoneConsequence([], F('p'), F('q'))).toBe(false);
    // only A |~ B with A |= B is monotone-derivable
    expect(sat(everything, A('p ∧ q', 'p'))).toBe(true);
    expect(monotoneConsequence([], F('p ∧ q'), F('p'))).toBe(true);
  });

  fact('KLM-M-05', 'KLM90 Cor. 4, p. 39 (Δ |= A -> B; ejemplo K = {p |~ q} [D])', () => {
    const k = [A('p', 'q')];
    // V = worlds satisfying p -> q (atoms p q r; bits 0 1 2)
    const worlds = [0, 1, 2, 3, 4, 5, 6, 7].filter((w) => (w & 1) === 0 || (w & 2) === 2);
    const v = model(
      ['p', 'q', 'r'],
      worlds.map((w) => [w]),
    );
    expect(inClass('preferential-simple', v)).toBe(true);
    expect(sat(v, k[0] as Assertion)).toBe(true);
    for (const [goal, expected] of [
      [A('p ∧ r', 'q'), true],
      [A('¬q', '¬p'), true],
      [A('r', 'q'), false],
    ] as const) {
      expect(sat(v, goal)).toBe(expected);
      expect(monotoneConsequence(k, goal.ante, goal.cons)).toBe(expected);
    }
  });
});

// ------------------------------------------------------------------ enumerator

const NIXON = [A('t', 'p'), A('t', 's'), A('p', 'e'), A('s', '¬e')];
const PENGUINS = [A('p', 'b'), A('p', '¬f'), A('b', 'f')];

/** The enumerator finds a preferential countermodel and the independent check agrees. */
function expectRefuted(
  base: readonly Assertion[],
  goal: Assertion,
  kind: PrefKind = 'preferential',
) {
  const r = refuteKLM({ kind, maxStates: 4, maxAtoms: 4 }, base, goal);
  expect(r, 'no countermodel found').not.toBeNull();
  if (r === null) return;
  const m = r.model;
  expect(classOk(kind, m), 'class conditions (independent)').toBe(true);
  expect(checkModel(kind, m).ok).toBe(true);
  for (const x of base) expect(modelSatisfies(m, x.ante, x.cons), 'base holds').toBe(true);
  expect(modelSatisfies(m, goal.ante, goal.cons), 'goal fails').toBe(false);
}

describe('KLM: countermodels found by the enumerator', () => {
  for (const [id, goal] of [
    ['KLM-P-08a', A('t', 'e')],
    ['KLM-P-08b', A('t', '¬e')],
    ['KLM-P-08c', A('s', '¬p')],
    ['KLM-P-08d', A('p', '¬s')],
  ] as const) {
    fact(id, `KLM90 §5.5, pp. 33-34 (Nixon: K no implica ${id.slice(-1)}; modelo hallado)`, () =>
      expectRefuted(NIXON, goal),
    );
  }

  fact('KLM-P-09', 'KLM90 §5.5, p. 34 (pinguinos: K no implica p |~ f; modelo hallado)', () =>
    expectRefuted(PENGUINS, A('p', 'f')),
  );

  fact('KLM-P-04b', 'KLM90 p. 14 (Monotonia sin derivar en P: modelo hallado para b |~ f)', () =>
    expectRefuted([A('b', 'f')], A('b ∧ p', 'f')),
  );

  fact('KLM-M-04b', 'KLM90 Cor. 4 p. 39 (el enumerador simple refuta p |~ q con K vacia)', () => {
    expectRefuted([], A('p', 'q'), 'preferential-simple');
    expectRefuted([], A('p', 'q'), 'simple-cumulative');
  });
});
