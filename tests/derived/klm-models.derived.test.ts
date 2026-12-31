// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

/**
 * P6.2a: facts of docs/fichas/klm.md marked [D] (deduced by the reader, checked on explicit
 * models) and properties checked on RANDOM samples of models. A sample is not a proof: the tests
 * named "(sample)" only fail to find a violation and say so. Source: Kraus, Lehmann and Magidor
 * 1990 (arXiv cs/0202021, arXiv page numbers). Evaluation goes through the independent checker of
 * tests/helpers/klm-eval.ts.
 */
import fc from 'fast-check';
import { describe, expect } from 'vitest';
import {
  checkModel,
  isSmooth,
  monotoneConsequence,
  refuteKLM,
  relationProperties,
  satisfiesAssertion,
} from '../../core/semantics/preferential';
import type { Assertion, PrefModel } from '../../core/semantics/preferential';
import { derived } from '../helpers/fact';
import { F, classOk, forces, modelArb, modelSatisfies, smoothIndep } from '../helpers/klm-eval';

const A = (ante: string, cons: string): Assertion => ({ ante: F(ante), cons: F(cons) });
const FC = { seed: 20261221, numRuns: 100 };

const model = (atoms: string[], labels: number[][], prec: [number, number][] = []): PrefModel => ({
  atoms,
  worlds: 2 ** atoms.length,
  states: labels.map((worlds) => ({ worlds })),
  prec,
});

/** The project evaluator and the independent one agree; returns the common answer. */
const sat = (m: PrefModel, ante: string, cons: string): boolean => {
  const x = A(ante, cons);
  const a = satisfiesAssertion(m, x.ante, x.cons);
  expect(modelSatisfies(m, x.ante, x.cons), `${ante} |~ ${cons}`).toBe(a);
  return a;
};

// World w: atom i is true iff bit i of w is set (atoms in the order given).

describe('KLM [D]: models of the ficha (6.2, 6.3)', () => {
  // Or-1: three atoms a b c; simple cumulative; s1 = a,¬b,c ; s2 = ¬a,b,c ; s3 = {a,¬b,¬c ; ¬a,b,¬c}
  const or1 = model(['a', 'b', 'c'], [[5], [6], [1, 2]]);

  derived('KLM-CL-04', 'klm.md 6.2 [D]: Or no derivable en CL (modelo Or-1)', () => {
    expect(checkModel('simple-cumulative', or1).ok).toBe(true);
    expect(classOk('simple-cumulative', or1)).toBe(true);
    expect(sat(or1, 'a', 'c')).toBe(true);
    expect(sat(or1, 'b', 'c')).toBe(true);
    expect(sat(or1, 'a ∨ b', 'c')).toBe(false);
    // the empty relation is an order, so Or-1 is also a model of CL (class cumulative-ordered)
    expect(checkModel('cumulative-ordered', or1).ok).toBe(true);
  });

  // Pen-1: atoms b f p; s0 = (b, f, ¬p), s1 = (b, ¬f, p); s0 before s1
  const pen1 = model(['b', 'f', 'p'], [[3], [5]], [[0, 1]]);

  derived(
    'KLM-P-04',
    'klm.md 6.3 [D]: Monotonia, EHD, Transitividad y Contraposicion fallan (Pen-1)',
    () => {
      expect(checkModel('preferential', pen1).ok).toBe(true);
      expect(sat(pen1, 'b', 'f')).toBe(true);
      expect(sat(pen1, 'b ∧ p', 'f')).toBe(false); // Monotonia / EHD
      expect(sat(pen1, 'p', 'b')).toBe(true);
      expect(sat(pen1, 'p', 'f')).toBe(false); // Transitividad
      expect(sat(pen1, '¬f', '¬b')).toBe(false); // Contraposicion (b |~ f holds)
      expect(sat(pen1, 'b', 'p ⊃ f')).toBe(true);
    },
  );

  // RM-1: atoms x y; s0 = (¬x, y), s1 = (x, y), s2 = (x, ¬y); s0 before s2
  const rm1 = model(['x', 'y'], [[2], [3], [1]], [[0, 2]]);

  derived('KLM-P-05', 'klm.md 6.3 [D]: RM no derivable en P (modelo RM-1)', () => {
    expect(checkModel('preferential', rm1).ok).toBe(true);
    expect(sat(rm1, '⊤', 'y')).toBe(true);
    expect(sat(rm1, '⊤', '¬x')).toBe(false);
    expect(sat(rm1, '⊤ ∧ x', 'y')).toBe(false);
    expect(relationProperties(rm1).rm).toBe(false);
  });

  // NR-1: atoms a b c; (a,b,c) = s0 (0,1,0), s1 (1,1,1), s2 (0,0,1), s3 (0,0,0); s0≺s2, s1≺s3
  const nr1 = model(
    ['a', 'b', 'c'],
    [[2], [7], [4], [0]],
    [
      [0, 2],
      [1, 3],
    ],
  );

  derived('KLM-P-06', 'klm.md 6.3 [D]: NR no derivable en P (modelo NR-1)', () => {
    expect(checkModel('preferential', nr1).ok).toBe(true);
    expect(sat(nr1, '⊤', 'b')).toBe(true);
    expect(sat(nr1, 'c', 'b')).toBe(false);
    expect(sat(nr1, '¬c', 'b')).toBe(false);
    expect(relationProperties(nr1).nr).toBe(false);
  });

  // DR-1: atoms a b c; s0 (0,1,1), s1 (1,0,1), s2 (1,1,0), s3 (0,1,0); s0≺s2, s1≺s3
  const dr1 = model(
    ['a', 'b', 'c'],
    [[6], [5], [3], [2]],
    [
      [0, 2],
      [1, 3],
    ],
  );

  derived('KLM-P-07', 'klm.md 6.3 [D]: DR no derivable en P (modelo DR-1)', () => {
    expect(checkModel('preferential', dr1).ok).toBe(true);
    expect(sat(dr1, 'a ∨ b', 'c')).toBe(true);
    expect(sat(dr1, 'a', 'c')).toBe(false);
    expect(sat(dr1, 'b', 'c')).toBe(false);
    expect(relationProperties(dr1).dr).toBe(false);
  });

  derived('KLM-P-12', 'klm.md 6.3 [D]: (A ∨ B)^ = Â ∪ B̂ falla en Or-1 (acumulativo)', () => {
    // s3 forces a ∨ b but neither a nor b
    expect(forces(or1, 2, F('a ∨ b'))).toBe(true);
    expect(forces(or1, 2, F('a'))).toBe(false);
    expect(forces(or1, 2, F('b'))).toBe(false);
  });
});

describe('KLM: properties on random models (sample, not a proof)', () => {
  const pool = ['p', 'q', '¬p', '¬q', 'p ∧ q', 'p ∨ q', 'p ⊃ q', '⊤'].map(F);

  derived(
    'KLM-P-12 (sample)',
    'KLM90 Lema 23, p. 28: (A ∨ B)^ = Â ∪ B̂ en modelos preferenciales',
    () => {
      fc.assert(
        fc.property(modelArb('preferential', 2, 5), (m) => {
          for (const a of pool) {
            for (const b of pool) {
              const ab = { kind: 'app' as const, op: 'or', args: [a, b] };
              for (let s = 0; s < m.states.length; s++) {
                expect(forces(m, s, ab)).toBe(forces(m, s, a) || forces(m, s, b));
              }
            }
          }
        }),
        FC,
      );
    },
  );

  derived('KLM-P-13 (sample)', 'KLM90 pp. 27-28: finito con orden estricto es suave', () => {
    for (const kind of ['preferential', 'cumulative-ordered'] as const) {
      fc.assert(
        fc.property(modelArb(kind, 3, 5), (m) => {
          expect(smoothIndep(m)).toBe(true);
          expect(isSmooth(m)).toBe(true);
        }),
        FC,
      );
    }
  });

  derived('KLM-CM-05 (sample)', 'KLM90 p. 36: un modelo simple acumulativo es suave', () => {
    for (const kind of ['simple-cumulative', 'preferential-simple'] as const) {
      fc.assert(
        fc.property(modelArb(kind, 3, 5), (m) => {
          expect(smoothIndep(m)).toBe(true);
          expect(checkModel(kind, m).ok).toBe(true);
        }),
        FC,
      );
    }
  });

  derived(
    'KLM-CL-03 (sample)',
    'KLM90 Lema 14, p. 22: Loop (k = 2 y 3) vale en modelos acumulativos ordenados',
    () => {
      let nonVacuous = 0;
      const sets = pool.map((a, i) => [a, i] as const);
      fc.assert(
        fc.property(modelArb('cumulative-ordered', 2, 4), (m) => {
          const h = (i: number, j: number): boolean => modelSatisfies(m, pool[i]!, pool[j]!);
          for (const [, i] of sets) {
            for (const [, j] of sets) {
              for (const [, k] of sets) {
                if (h(i, j) && h(j, k) && h(k, i)) {
                  nonVacuous++;
                  expect(h(i, k)).toBe(true);
                }
                for (const [, l] of sets) {
                  if (h(i, j) && h(j, k) && h(k, l) && h(l, i)) {
                    expect(h(i, l)).toBe(true);
                  }
                }
              }
            }
          }
        }),
        FC,
      );
      // the sample is not vacuous: many loops of length 3 had true premises
      expect(nonVacuous).toBeGreaterThan(100);
    },
  );

  derived('KLM-M-05 (sample)', 'KLM90 Cor. 4, p. 39: (2) <=> (4), V = mundos que cumplen Δ', () => {
    const f = fc.constantFrom('p', 'q', '¬p', '¬q', 'p ∧ q', 'p ∨ r', 'q ⊃ r', 'r', '⊤', '⊥');
    const assertion = fc.tuple(f, f).map(([a, c]) => A(a, c));
    const names = ['p', 'q', 'r'];
    fc.assert(
      fc.property(fc.array(assertion, { maxLength: 3 }), assertion, (k, goal) => {
        // V = worlds satisfying every C -> D of K
        const v: number[] = [];
        for (let w = 0; w < 8; w++) {
          const ok = k.every((x) => {
            const probe = model(names, [[w]]);
            return !forces(probe, 0, x.ante) || forces(probe, 0, x.cons);
          });
          if (ok) v.push(w);
        }
        const exact = monotoneConsequence(k, goal.ante, goal.cons);
        if (v.length === 0) {
          expect(exact).toBe(true); // Δ is unsatisfiable: everything follows
          return;
        }
        const m = model(
          names,
          v.map((w) => [w]),
        );
        expect(modelSatisfies(m, goal.ante, goal.cons)).toBe(exact);
        expect(satisfiesAssertion(m, goal.ante, goal.cons)).toBe(exact);
        for (const x of k) expect(modelSatisfies(m, x.ante, x.cons)).toBe(true);
      }),
      { ...FC, numRuns: 300 },
    );
  });
});

describe('KLM: Nixon and penguins, positive consequences (sample, not a derivation)', () => {
  const NIXON = [A('t', 'p'), A('t', 's'), A('p', 'e'), A('s', '¬e')];
  const NIXON_POS = [A('⊤', '¬t'), A('⊤', '¬(p ∧ s)')];
  const PENGUINS = [A('p', 'b'), A('p', '¬f'), A('b', 'f')];
  const PENGUINS_POS = [
    A('p ∧ b', '¬f'),
    A('f', '¬p'),
    A('b', '¬p'),
    A('b ∨ p', 'f'),
    A('b ∨ p', '¬p'),
  ];
  const draw = (atoms: string[], n: number): PrefModel[] =>
    fc.sample(modelArb('preferential', atoms, 5), { seed: 20261221, numRuns: n });

  const run = (
    atoms: string[],
    base: Assertion[],
    goals: Assertion[],
    n: number,
    minSat: number,
  ) => {
    let satisfying = 0;
    for (const m of draw(atoms, n)) {
      if (!base.every((x) => modelSatisfies(m, x.ante, x.cons))) continue;
      satisfying++;
      for (const g of goals)
        expect(modelSatisfies(m, g.ante, g.cons), JSON.stringify(g)).toBe(true);
    }
    expect(satisfying, 'models of the base in the sample').toBeGreaterThanOrEqual(minSat);
  };

  derived('KLM-P-08 (sample)', 'KLM90 §5.5, pp. 33-34: P implica ⊤ |~ ¬t y ⊤ |~ ¬(p ∧ s)', () =>
    run(['e', 'p', 's', 't'], NIXON, NIXON_POS, 4000, 5),
  );

  derived(
    'KLM-P-09 (sample)',
    'KLM90 §5.5, p. 34: las cinco consecuencias positivas de los pinguinos',
    () => run(['b', 'f', 'p'], PENGUINS, PENGUINS_POS, 4000, 20),
  );

  derived(
    'KLM-P-08/09 (exhaustive up to 3 states)',
    'idem; ningun contramodelo con <= 3 estados',
    () => {
      const spec = { kind: 'preferential' as const, maxStates: 3, maxAtoms: 4 };
      // null here means "none found up to 3 states": it is not a proof of derivability
      for (const g of NIXON_POS) expect(refuteKLM(spec, NIXON, g)).toBeNull();
      for (const g of PENGUINS_POS) expect(refuteKLM(spec, PENGUINS, g)).toBeNull();
    },
  );
});
