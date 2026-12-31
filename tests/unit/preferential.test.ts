// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

/**
 * P6.2a: the preferential-model core (core/semantics/preferential.ts) and the classical evaluator
 * (core/semantics/classical-valid.ts). The enumerator is judged by an independent evaluator
 * (tests/helpers/klm-eval.ts), never by itself.
 */
import fc from 'fast-check';
import { describe, expect, it } from 'vitest';
import { check } from '../../core/meta/validity';
import { two } from '../../core/sequents/construct';
import {
  ClassicalError,
  MAX_CLASSICAL_ATOMS,
  classicalEval,
  classicalRefutation,
  classicalValid,
} from '../../core/semantics/classical-valid';
import {
  PrefError,
  checkModel,
  formulaWorlds,
  isSmooth,
  refuteKLM,
  relationProperties,
  satisfiesAssertion,
} from '../../core/semantics/preferential';
import type { Assertion, PrefKind, PrefModel } from '../../core/semantics/preferential';
import { app, atom, cst } from '../../core/syntax/formula';
import { CL } from '../helpers/meta';
import {
  F,
  classOk,
  formulaArb,
  holdsAt,
  modelArb,
  modelSatisfies,
  or,
  smoothIndep,
} from '../helpers/klm-eval';

const A = (ante: string, cons: string): Assertion => ({ ante: F(ante), cons: F(cons) });
const FC = { seed: 20261221, numRuns: 150 };

describe('classical-valid: semValid support (R7.3)', () => {
  it('agrees with the semantic check of CL on random sequents (<= 3 atoms)', () => {
    const f = formulaArb(['p', 'q', 'r'], 2);
    fc.assert(
      fc.property(fc.array(f, { maxLength: 2 }), fc.array(f, { maxLength: 2 }), (left, right) => {
        const semantic = check(CL, two('set', left, right)).valid;
        expect(classicalValid(left, right)).toBe(semantic);
      }),
      FC,
    );
  });

  it('agrees with the semantic check of CL on sequents with constants and the top connective', () => {
    const t = cst('top');
    const b = cst('bot');
    for (const [l, r] of [
      [[t], [atom('p')]],
      [[atom('p')], [t]],
      [[b], [atom('p')]],
      [[atom('p'), app('neg', atom('p'))], []],
      [[], [app('or', atom('p'), app('neg', atom('p')))]],
    ] as const) {
      expect(classicalValid(l, r)).toBe(check(CL, two('set', [...l], [...r])).valid);
    }
  });

  it('accepts 14 atoms and fails with ClassicalError above that', () => {
    const names = Array.from({ length: MAX_CLASSICAL_ATOMS + 1 }, (_, i) => `x${i}`);
    const conj = (ns: string[]) => ns.map(atom).reduce((a, b) => app('and', a, b));
    expect(classicalValid([conj(names.slice(0, 14))], [atom('x0')])).toBe(true);
    let caught: unknown;
    try {
      classicalValid([conj(names)], [atom('x0')]);
    } catch (e) {
      caught = e;
    }
    expect(caught).toBeInstanceOf(ClassicalError);
    expect((caught as ClassicalError).reason).toBe('too-many-atoms');
  });

  it('rejects connectives with no classical reading and returns a real countermodel', () => {
    expect(() => classicalEval(app('tensor', atom('p'), atom('q')), new Map())).toThrow(
      ClassicalError,
    );
    const v = classicalRefutation([atom('p')], [atom('q')]);
    expect(v).not.toBeNull();
    expect(classicalEval(atom('p'), v ?? new Map())).toBe(true);
    expect(classicalEval(atom('q'), v ?? new Map())).toBe(false);
  });
});

const KINDS: PrefKind[] = [
  'cumulative',
  'cumulative-ordered',
  'preferential',
  'simple-cumulative',
  'preferential-simple',
];

describe('preferential: evaluation of assertions (Def. 8)', () => {
  it('agrees with the independent evaluator on random models of every class', () => {
    const f = formulaArb(['p', 'q'], 2);
    for (const kind of KINDS) {
      fc.assert(
        fc.property(modelArb(kind, 2, 4), f, f, (m, a, b) => {
          expect(satisfiesAssertion(m, a, b)).toBe(modelSatisfies(m, a, b));
        }),
        { ...FC, numRuns: 100 },
      );
    }
  });

  it('formulaWorlds reads the bit convention and rejects foreign atoms', () => {
    // atoms [p, q]: world 1 = p only, 2 = q only, 3 = both
    expect(formulaWorlds(['p', 'q'], F('p'))).toBe(0b1010);
    expect(formulaWorlds(['p', 'q'], F('p ∧ q'))).toBe(0b1000);
    expect(formulaWorlds(['p', 'q'], F('⊤'))).toBe(0b1111);
    expect(() => formulaWorlds(['p'], F('q'))).toThrow(PrefError);
  });
});

const model = (atoms: string[], labels: number[][], prec: [number, number][] = []): PrefModel => ({
  atoms,
  worlds: 2 ** atoms.length,
  states: labels.map((worlds) => ({ worlds })),
  prec,
});

describe('preferential: checkModel and smoothness (Defs. 4, 7)', () => {
  it('a cycle between two states is not smooth, so it is no model of any class that allows it', () => {
    const cyc = model(
      ['p'],
      [[0], [1]],
      [
        [0, 1],
        [1, 0],
      ],
    );
    expect(isSmooth(cyc)).toBe(false);
    expect(smoothIndep(cyc)).toBe(false);
    expect(checkModel('cumulative', cyc).ok).toBe(false);
    expect(checkModel('cumulative', cyc).reason).toMatch(/smooth/);
    expect(checkModel('cumulative-ordered', cyc).ok).toBe(false);
  });

  it('rejects labels and relations that break the class', () => {
    const two1 = model(['p'], [[0, 1]]);
    expect(checkModel('cumulative', two1).ok).toBe(true);
    expect(checkModel('preferential', two1).ok).toBe(false); // two worlds in a state
    expect(checkModel('preferential-simple', two1).ok).toBe(false);
    expect(checkModel('cumulative', model(['p'], [[]])).ok).toBe(false); // empty label
    expect(checkModel('cumulative', model(['p'], [[2]])).ok).toBe(false); // world out of range
    expect(checkModel('cumulative', model(['p'], [[0]], [[0, 3]])).ok).toBe(false); // bad pair
    expect(checkModel('cumulative', { ...two1, worlds: 3 }).ok).toBe(false);
    expect(checkModel('cumulative', model(['p'], [])).ok).toBe(false); // no states
    const ordered = model(['p'], [[0], [1]], [[0, 1]]);
    expect(checkModel('preferential', ordered).ok).toBe(true);
    expect(checkModel('preferential-simple', ordered).ok).toBe(false); // relation not empty
    expect(checkModel('simple-cumulative', ordered).ok).toBe(false);
    expect(checkModel('preferential', model(['p'], [[0]], [[0, 0]])).ok).toBe(false); // reflexive
    const chain = model(
      ['p', 'q'],
      [[0], [1], [2]],
      [
        [0, 1],
        [1, 2],
      ],
    );
    expect(checkModel('preferential', chain).ok).toBe(false); // not transitive
    expect(checkModel('cumulative', chain).ok).toBe(false); // s2 is not minimal and no minimal state is below it
    expect(
      checkModel(
        'cumulative',
        model(
          ['p', 'q'],
          [[0], [1], [2]],
          [
            [0, 1],
            [1, 2],
            [0, 2],
          ],
        ),
      ).ok,
    ).toBe(true);
  });

  it('every generated model of a class passes both checks (KLM-CM-05 and KLM-P-13 in small)', () => {
    for (const kind of KINDS) {
      fc.assert(
        fc.property(modelArb(kind, 3, 4), (m) => {
          expect(checkModel(kind, m).ok).toBe(true);
          expect(classOk(kind, m)).toBe(true);
        }),
        { ...FC, numRuns: 60 },
      );
    }
  });

  it('smoothness: the project check and the independent one agree on arbitrary relations', () => {
    const arb = fc
      .integer({ min: 1, max: 4 })
      .chain((n) =>
        fc.tuple(
          fc.array(fc.integer({ min: 0, max: 3 }), { minLength: n, maxLength: n }),
          fc.array(fc.tuple(fc.nat(n - 1), fc.nat(n - 1)), { maxLength: 6 }),
        ),
      );
    fc.assert(
      fc.property(arb, ([ws, prec]) => {
        const m = model(
          ['p', 'q'],
          ws.map((w) => [w]),
          prec,
        );
        expect(isSmooth(m)).toBe(smoothIndep(m));
      }),
      FC,
    );
  });
});

describe('preferential: relationProperties (NR, DR, RM, ficha 4.8)', () => {
  it('every simple preferential model (a set V of worlds) satisfies all three (p. 32)', () => {
    fc.assert(
      fc.property(modelArb('preferential-simple', 3, 6), (m) => {
        expect(relationProperties(m)).toEqual({ nr: true, dr: true, rm: true });
      }),
      FC,
    );
  });

  it('agrees with the formula-level definitions of NR, DR and RM (all 16 world sets over p, q)', () => {
    // one formula per set of worlds: a disjunction of minterms (⊥ for the empty set)
    const minterm = (w: number) => F(`${w & 1 ? 'p' : '¬p'} ∧ ${w & 2 ? 'q' : '¬q'}`);
    const sets = Array.from({ length: 16 }, (_, x) => {
      const ws = [0, 1, 2, 3].filter((w) => ((x >> w) & 1) === 1);
      return ws.length === 0 ? F('⊥') : ws.map(minterm).reduce((a, b) => or(a, b));
    });
    for (const kind of ['preferential', 'cumulative'] as const) {
      fc.assert(
        fc.property(modelArb(kind, 2, 4), (m) => {
          const rel = relationProperties(m);
          const holds = sets.map((a) => sets.map((b) => modelSatisfies(m, a, b)));
          const h = (x: number, y: number): boolean => holds[x]?.[y] === true;
          let nr = true;
          let dr = true;
          let rm = true;
          for (let x = 0; x < 16; x++) {
            for (let y = 0; y < 16; y++) {
              const notY = 15 - y;
              for (let z = 0; z < 16; z++) {
                // NR (23): A∧C |≁ B and A∧¬C |≁ B, yet A |~ B
                if (!h(x & y, z) && !h(x & notY, z) && h(x, z)) nr = false;
                // DR (24): A |≁ C and B |≁ C, yet A∨B |~ C
                if (!h(x, z) && !h(y, z) && h(x | y, z)) dr = false;
                // RM (25): A∧B |≁ C and A |≁ ¬B, yet A |~ C
                if (!h(x & y, z) && !h(x, notY) && h(x, z)) rm = false;
              }
            }
          }
          expect(rel).toEqual({ nr, dr, rm });
        }),
        { ...FC, numRuns: 60 },
      );
    }
  });
});

describe('refuteKLM: bounds, errors and soundness of what it returns', () => {
  const spec = { kind: 'preferential' as const, maxStates: 3, maxAtoms: 3 };

  it('raises a distinguishable error above the atom limit', () => {
    let caught: unknown;
    try {
      refuteKLM(spec, [], A('p ∧ q ∧ r ∧ s', 't'));
    } catch (e) {
      caught = e;
    }
    expect(caught).toBeInstanceOf(PrefError);
    expect((caught as PrefError).reason).toBe('too-many-atoms');
    // and the hard limits of the module
    expect(() => refuteKLM({ ...spec, maxAtoms: 5 }, [], A('p', 'q'))).toThrow(PrefError);
    expect(() => refuteKLM({ ...spec, maxStates: 6 }, [], A('p', 'q'))).toThrow(PrefError);
    expect(() => refuteKLM({ ...spec, maxStates: 0 }, [], A('p', 'q'))).toThrow(PrefError);
  });

  it('does not enumerate the cumulative classes', () => {
    for (const kind of ['cumulative', 'cumulative-ordered'] as const) {
      let caught: unknown;
      try {
        refuteKLM({ ...spec, kind }, [], A('p', 'q'));
      } catch (e) {
        caught = e;
      }
      expect((caught as PrefError).reason).toBe('unsupported');
    }
  });

  it('null means "not found": it is also the answer for goals that do follow', () => {
    // Reflexivity, And and Cut-like goals follow in P: no countermodel exists, and null is NOT a proof
    expect(refuteKLM(spec, [], A('p', 'p'))).toBeNull();
    expect(refuteKLM(spec, [A('p', 'q'), A('p', 'r')], A('p', 'q ∧ r'))).toBeNull();
    expect(refuteKLM(spec, [A('p ∧ q', 'r'), A('p', 'q')], A('p', 'r'))).toBeNull(); // Cut
  });

  it('is deterministic and returns the smallest model first', () => {
    const r1 = refuteKLM(spec, [A('p', 'q')], A('p ∧ r', 'q'));
    const r2 = refuteKLM(spec, [A('p', 'q')], A('p ∧ r', 'q'));
    expect(r1).toEqual(r2);
    expect(r1?.model.states.length).toBe(2); // one state cannot do: Monotonia needs an order
  });

  it('every model returned meets its class, the base and the failure of the goal (random problems)', () => {
    const f = formulaArb(['p', 'q', 'r'], 1);
    const assertion = fc.tuple(f, f).map(([ante, cons]): Assertion => ({ ante, cons }));
    for (const kind of ['preferential', 'preferential-simple', 'simple-cumulative'] as const) {
      fc.assert(
        fc.property(fc.array(assertion, { maxLength: 2 }), assertion, (base, goal) => {
          const r = refuteKLM({ kind, maxStates: 3, maxAtoms: 3 }, base, goal);
          if (r === null) return;
          expect(classOk(kind, r.model)).toBe(true);
          expect(checkModel(kind, r.model).ok).toBe(true);
          for (const x of base) expect(modelSatisfies(r.model, x.ante, x.cons)).toBe(true);
          expect(modelSatisfies(r.model, goal.ante, goal.cons)).toBe(false);
        }),
        { ...FC, numRuns: 80 },
      );
    }
  });

  it('a simple class refutes iff some class model with a single state does', () => {
    // simple models are independent per state: the search stops at one state and is complete
    const r = refuteKLM(
      { kind: 'simple-cumulative', maxStates: 5, maxAtoms: 3 },
      [A('p', 'q')],
      A('p ∨ r', 'q'),
    );
    expect(r?.model.states.length).toBe(1);
    expect(
      refuteKLM(
        { kind: 'preferential-simple', maxStates: 5, maxAtoms: 3 },
        [A('p', 'q')],
        A('p ∧ q', 'q'),
      ),
    ).toBeNull();
  });

  it('holdsAt (independent evaluator) reads the bit convention too', () => {
    expect(holdsAt(F('p ∧ ¬q'), 1, ['p', 'q'])).toBe(true);
    expect(holdsAt(F('q'), 1, ['p', 'q'])).toBe(false);
  });
});
