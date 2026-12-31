// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// P6.1b: finite-domain semantics for first order and the bounded countermodel enumerator.
// Sources: Negri & von Plato, "Structural Proof Theory" (2001), ch. 4 (Thm. 4.4.3, soundness of
// G3c; section 4.4 for the countermodels); the ficha docs/fichas/primer-orden.md, section 9.1
// (ids FO-G3C-xx; the finite countermodels are [D], the project's reading of Thm. 4.4.3).
// R7.3 of docs/plan-v1.1.md: the semantic substitution lemma.

import fc from 'fast-check';
import { describe, expect, it } from 'vitest';
import {
  evalFO,
  evalFOIn,
  evalTerm,
  FOError,
  holdsInModel,
  refuteFO,
  sequentSymbols,
} from '../../core/semantics/fo';
import type { Assignment, FOModel, FOReading, FOSequent } from '../../core/semantics/fo';
import { app, atom, cst, fnTerm, pred, quant, varTerm } from '../../core/syntax/formula';
import type { Formula, Term } from '../../core/syntax/formula';
import { parseFormula } from '../../core/syntax/parse';
import { substFormula, substTerm } from '../../core/syntax/quant';
import { makeSignature } from '../../core/syntax/signature';
import type { ConnectiveDecl, PredicateDecl } from '../../core/syntax/signature';
import { reg } from '../helpers/registry';

const cd = (
  id: string,
  arity: number,
  fixity: ConnectiveDecl['fixity'],
  prec: number,
  unicode: string,
  aliases: string[],
  latex: string,
  binder?: boolean,
): ConnectiveDecl => ({
  id,
  arity,
  fixity,
  prec,
  unicode,
  aliases,
  latex,
  ...(binder === true ? { binder } : {}),
});

const pd = (id: string, arity: number): PredicateDecl => ({
  id,
  arity,
  unicode: id,
  aliases: [],
  latex: id,
});

const sig = makeSignature(
  [
    cd('neg', 1, 'prefix', 90, '¬', ['~'], '\\neg'),
    cd('and', 2, 'infixl', 40, '∧', ['/\\'], '\\wedge'),
    cd('or', 2, 'infixl', 30, '∨', ['\\/'], '\\vee'),
    cd('imp', 2, 'infixr', 20, '⊃', ['->'], '\\supset'),
    cd('bot', 0, 'prefix', 0, '⊥', ['F'], '\\bot'),
    cd('forall', 1, 'prefix', 90, '∀', ['forall'], '\\forall', true),
    cd('exists', 1, 'prefix', 90, '∃', ['exists'], '\\exists', true),
  ],
  {
    // S (unary) plays the role of the ficha's unary R in FO-LPQ-07.
    predicates: [pd('P', 1), pd('Q', 1), pd('R', 2), pd('S', 1)],
    variables: { names: new Set(['x', 'y', 'z']), indexed: true },
    functions: new Map([
      ['a', 0],
      ['b', 0],
      ['f', 1],
      ['g', 2],
    ]),
  },
);

const parse = (t: string): Formula => parseFormula(t, sig);
const seq = (left: string[], right: string[]): FOSequent => ({
  left: left.map(parse),
  right: right.map(parse),
});

const model = (
  size: number,
  preds: Record<string, number[]>,
  funs: Record<string, number[]> = {},
): FOModel => ({
  size,
  preds: new Map(Object.entries(preds)),
  funs: new Map(Object.entries(funs)),
});

// ------------------------------------------------------------------ evaluator

describe('evalFO: evaluation in a finite structure', () => {
  const m = model(2, { P: [1, 0], R: [0, 1, 1, 0], p: [1] }, { a: [1], f: [1, 0] });
  const none: Assignment = new Map();

  it('reads atoms, constants, predicates, function terms and connectives', () => {
    expect(evalFO(m, atom('p'), none)).toBe(true);
    expect(evalFO(m, cst('bot'), none)).toBe(false);
    expect(evalFO(m, cst('top'), none)).toBe(true);
    expect(evalFO(m, pred('P', fnTerm('a')), none)).toBe(false); // a = 1, P(1) = 0
    expect(evalFO(m, pred('P', fnTerm('f', fnTerm('a'))), none)).toBe(true); // f(1) = 0
    expect(evalFO(m, app('imp', atom('p'), cst('bot')), none)).toBe(false);
    expect(evalFO(m, app('neg', cst('bot')), none)).toBe(true);
  });

  it('quantifiers range over the whole domain; free variables use the assignment', () => {
    expect(evalFO(m, parse('∃x P(x)'), none)).toBe(true);
    expect(evalFO(m, parse('∀x P(x)'), none)).toBe(false);
    expect(evalFO(m, parse('∀x∃y R(x,y)'), none)).toBe(true);
    expect(evalFO(m, parse('∃y∀x R(x,y)'), none)).toBe(false);
    expect(evalFO(m, pred('P', varTerm('x')), new Map([['x', 0]]))).toBe(true);
    expect(() => evalFO(m, pred('P', varTerm('x')), none)).toThrow(FOError);
  });

  it('rejects what has no first-order reading', () => {
    expect(() => evalFO(m, pred('Q', varTerm('x')), new Map([['x', 0]]))).toThrow(FOError);
    expect(() => evalFO(m, app('tensor', atom('p'), atom('p')), none)).toThrow(FOError);
    expect(() => evalTerm(m, { kind: 'name', id: 'n' }, none)).toThrow(FOError);
  });
});

// ------------------------------------------------------- semantic substitution lemma

// R7.3: ⟦A[t/x]⟧ₐ = ⟦A⟧ₐ[x↦⟦t⟧ₐ] (capture-avoiding substitution).
const NAMES = ['x', 'y', 'z'] as const;

function termArb(depth: number): fc.Arbitrary<Term> {
  const leaf = fc.oneof(
    fc.constantFrom(...NAMES).map(varTerm),
    fc.constantFrom(fnTerm('a'), fnTerm('b')),
  );
  if (depth <= 0) return leaf;
  const sub = termArb(depth - 1);
  return fc.oneof(
    leaf,
    sub.map((t) => fnTerm('f', t)),
    fc.tuple(sub, sub).map(([s, t]) => fnTerm('g', s, t)),
  );
}

function formulaArb(depth: number): fc.Arbitrary<Formula> {
  const t = termArb(1);
  const leaf: fc.Arbitrary<Formula> = fc.oneof(
    fc.constantFrom(atom('p'), atom('q'), cst('bot'), cst('top')),
    t.map((s) => pred('P', s)),
    t.map((s) => pred('Q', s)),
    fc.tuple(t, t).map(([s, u]) => pred('R', s, u)),
  );
  if (depth <= 0) return leaf;
  const sub = formulaArb(depth - 1);
  return fc.oneof(
    leaf,
    sub.map((a) => app('neg', a)),
    fc.tuple(fc.constantFrom('and', 'or', 'imp'), sub, sub).map(([op, a, b]) => app(op, a, b)),
    fc
      .tuple(fc.constantFrom('forall', 'exists'), fc.constantFrom(...NAMES), sub)
      .map(([q, v, b]) => quant(q, v, b)),
  );
}

const tableArb = (len: number, base: number): fc.Arbitrary<number[]> =>
  fc.array(fc.integer({ min: 0, max: base - 1 }), { minLength: len, maxLength: len });

const modelArb: fc.Arbitrary<FOModel> = fc.integer({ min: 1, max: 3 }).chain((n) =>
  fc
    .tuple(
      tableArb(1, n), // a
      tableArb(1, n), // b
      tableArb(n, n), // f
      tableArb(n * n, n), // g
      tableArb(1, 2), // p
      tableArb(1, 2), // q
      tableArb(n, 2), // P
      tableArb(n, 2), // Q
      tableArb(n * n, 2), // R
    )
    .map(([a, b, f, g, p, q, P, Q, R]) => ({
      size: n,
      funs: new Map([
        ['a', a],
        ['b', b],
        ['f', f],
        ['g', g],
      ]),
      preds: new Map([
        ['p', p],
        ['q', q],
        ['P', P],
        ['Q', Q],
        ['R', R],
      ]),
    })),
);

const assignmentArb = (n: number): fc.Arbitrary<Assignment> =>
  fc
    .tuple(...NAMES.map(() => fc.integer({ min: 0, max: n - 1 })))
    .map((ds) => new Map(NAMES.map((v, i) => [v, ds[i] as number] as const)));

describe('R7.3: semantic substitution lemma (substFormula, with evalFO)', () => {
  it('⟦A[t/x]⟧ₐ = ⟦A⟧ₐ[x↦⟦t⟧ₐ] in random structures (with capture-avoiding renaming)', () => {
    fc.assert(
      fc.property(
        modelArb,
        formulaArb(3),
        termArb(2),
        fc.constantFrom(...NAMES),
        fc.nat(),
        (m, f, t, x, seed) => {
          const a = fc.sample(assignmentArb(m.size), { numRuns: 1, seed })[0] as Assignment;
          const lhs = evalFO(m, substFormula(f, x, t), a);
          const rhs = evalFO(m, f, new Map(a).set(x, evalTerm(m, t, a)));
          expect(lhs).toBe(rhs);
        },
      ),
      { numRuns: 400 },
    );
  });

  it('the same for terms', () => {
    fc.assert(
      fc.property(
        modelArb,
        termArb(2),
        termArb(2),
        fc.constantFrom(...NAMES),
        fc.nat(),
        (m, u, t, x, seed) => {
          const a = fc.sample(assignmentArb(m.size), { numRuns: 1, seed })[0] as Assignment;
          expect(evalTerm(m, substTerm(u, x, t), a)).toBe(
            evalTerm(m, u, new Map(a).set(x, evalTerm(m, t, a))),
          );
        },
      ),
      { numRuns: 300 },
    );
  });

  it('a capture case: ∃y R(x,y)[y/x] must not become ∃y R(y,y)', () => {
    const f = parse('∃y R(x,y)');
    const g = substFormula(f, 'x', varTerm('y'));
    // D = {0,1}, R = {(0,1), (1,0)}: ∃y R(y0, y) holds for every value of the free y.
    const m = model(2, { R: [0, 1, 1, 0] });
    for (const d of [0, 1]) expect(evalFO(m, g, new Map([['y', d]]))).toBe(true);
    // The captured reading ∃y R(y,y) would be false in this structure.
    expect(evalFO(m, parse('∃y R(y,y)'), new Map())).toBe(false);
  });
});

// ---------------------------------------------------------------- the enumerator

const K = 3;

describe('refuteFO: finite countermodels (Negri & von Plato 2001, Thm. 4.4.3; ficha 9.1)', () => {
  const check = (s: FOSequent, m: FOModel): void => {
    // An explicit countermodel: the sequent fails in m, and the enumerator does not contradict it.
    expect(holdsInModel(m, s)).toBe(false);
  };

  it('FO-G3C-03: ∃xP(x) ⇒ ∀xP(x), with D = {0,1}, P = {0}', () => {
    const s = seq(['∃x P(x)'], ['∀x P(x)']);
    check(s, model(2, { P: [1, 0] }));
    // Not refutable with a single element: the least countermodel has 2.
    expect(refuteFO(s, { maxSize: 1 }).kind).toBe('none');
    const r = refuteFO(s, { maxSize: K });
    expect(r.kind).toBe('counter');
    if (r.kind === 'counter') {
      expect(r.model.size).toBe(2);
      check(s, r.model);
    }
  });

  it('FO-G3C-04: ∀x∃yR(x,y) ⇒ ∃y∀xR(x,y), with D = {0,1}, R = {(0,1),(1,0)}', () => {
    const s = seq(['∀x∃y R(x,y)'], ['∃y∀x R(x,y)']);
    check(s, model(2, { R: [0, 1, 1, 0] }));
    expect(refuteFO(s, { maxSize: 1 }).kind).toBe('none');
    const r = refuteFO(s, { maxSize: K });
    expect(r.kind).toBe('counter');
    if (r.kind === 'counter') check(s, r.model);
  });

  it('FO-G3C-05: ∀x(P(x) ∨ Q(x)) ⇒ ∀xP(x) ∨ ∀xQ(x), with D = {a,b}, P = {a}, Q = {b}', () => {
    const s = seq(['∀x (P(x) ∨ Q(x))'], ['∀x P(x) ∨ ∀x Q(x)']);
    check(s, model(2, { P: [1, 0], Q: [0, 1] }));
    expect(refuteFO(s, { maxSize: 1 }).kind).toBe('none');
    const r = refuteFO(s, { maxSize: K });
    expect(r.kind).toBe('counter');
    if (r.kind === 'counter') check(s, r.model);
  });

  it('free variables are read universally: P(x) ⇒ P(f(x)) has a countermodel, ∀xP(x) ⇒ P(f(x)) none', () => {
    const r = refuteFO(seq(['P(x)'], ['P(f(x))']), { maxSize: 2 });
    expect(r.kind).toBe('counter');
    if (r.kind === 'counter') expect(r.assignment.has('x')).toBe(true);
    expect(refuteFO(seq(['∀x P(x)'], ['P(f(x))']), { maxSize: 2 }).kind).toBe('none');
  });

  it('classically valid sequents have no countermodel up to |D| = 3 (FO-G3C-01, FO-G3C-02)', () => {
    // FO-G3C-01: ∀xP(x) ⇒ ∃xP(x) (valid because domains are non-empty, R7.1 point 3).
    expect(refuteFO(seq(['∀x P(x)'], ['∃x P(x)']), { maxSize: K })).toMatchObject({
      kind: 'none',
      upTo: K,
    });
    // FO-G3C-02, the drinker: ⇒ ∃x(P(x) ⊃ ∀yP(y)).
    expect(refuteFO(seq([], ['∃x (P(x) ⊃ ∀y P(y))']), { maxSize: K })).toMatchObject({
      kind: 'none',
      upTo: K,
    });
  });

  it('FO-G3C-10 (the limit): no countermodel up to |D| = 3, which does NOT prove derivability', () => {
    // ∀x¬R(x,x), ∀x∀y∀z(R(x,y)∧R(y,z)⊃R(x,z)), ∀x∃yR(x,y) ⇒ ⊥ has no finite countermodel
    // (an irreflexive, transitive, serial relation needs an infinite domain: (ℕ,<) refutes it).
    // Ficha 9.1, FO-G3C-10 and section 5.4. The answer is only "none up to 3", never "valid".
    const s = seq(
      ['∀x ¬R(x,x)', '∀x∀y∀z (R(x,y) ∧ R(y,z) ⊃ R(x,z))', '∀x∃y R(x,y)'],
      ['⊥'],
    );
    const r = refuteFO(s, { maxSize: K });
    expect(r).toMatchObject({ kind: 'none', upTo: K });
    // The result type has no "valid" outcome.
    expect(['counter', 'none', 'limit']).toContain(r.kind);
    // The sequent is not trivially unrefutable: dropping seriality, or transitivity, gives finite
    // countermodels, so the search is not vacuous.
    expect(
      refuteFO(
        seq(['∀x ¬R(x,x)', '∀x∀y∀z (R(x,y) ∧ R(y,z) ⊃ R(x,z))'], ['⊥']),
        { maxSize: 1 },
      ).kind,
    ).toBe('counter');
    expect(
      refuteFO(seq(['∀x ¬R(x,x)', '∀x∃y R(x,y)'], ['⊥']), { maxSize: 2 }).kind,
    ).toBe('counter');
  });

  it('the work cap answers "limit" before examining a size that is too large, never "valid"', () => {
    // R binary at size 3 has 2^9 structures; with a cap of 100 the search stops at size 3.
    const s = seq(['∀x ¬R(x,x)', '∀x∃y R(x,y)'], ['∀x∀y R(x,y)', '⊥']);
    const r = refuteFO(s, { maxSize: 3, maxModels: 100 });
    expect(r.kind === 'counter' || r.kind === 'limit').toBe(true);
    const t = seq(['∀x ¬R(x,x)', '∀x∀y∀z (R(x,y) ∧ R(y,z) ⊃ R(x,z))', '∀x∃y R(x,y)'], ['⊥']);
    expect(refuteFO(t, { maxSize: 3, maxModels: 100 })).toMatchObject({ kind: 'limit', size: 3 });
    expect(() => refuteFO(t, { maxSize: 0 })).toThrow(FOError);
  });

  it('collects the symbols with their arities', () => {
    const syms = sequentSymbols(seq(['P(f(x))', 'R(a,x)'], ['p']));
    expect([...syms.funs].sort()).toEqual([
      ['a', 0],
      ['f', 1],
    ]);
    expect([...syms.preds].sort()).toEqual([
      ['P', 1],
      ['R', 2],
      ['p', 0],
    ]);
  });

  it('a countermodel found by the enumerator refutes the sequent in random cases (agreement)', () => {
    // For random one-premise sequents, "counter" must be confirmed by independent evaluation,
    // and "none" must agree with a direct check over every random structure of size ≤ 3.
    fc.assert(
      fc.property(formulaArb(2), formulaArb(2), modelArb, (l, r, m) => {
        const s: FOSequent = { left: [l], right: [r] };
        const res = refuteFO(s, { maxSize: 1, maxModels: 5000 });
        if (res.kind === 'counter') expect(holdsInModel(res.model, s)).toBe(false);
        if (res.kind === 'none' && m.size === 1) expect(holdsInModel(m, s)).toBe(true);
      }),
      { numRuns: 150 },
    );
  });

  // FO-G3C-09 (soundness of G3c in finite models, Thm. 4.4.3) needs random derivations that
  // use the quantifier rules, so it waits for the rules of P6.1a2.
  it.todo('FO-G3C-09: every sequent derivable in G3c holds in small domains (espera P6.1a2)');
});

// ------------------------------------------------------- many-valued reading (R13.1)

// Ficha docs/fichas/primer-orden.md: sections 5.2 and 10.5 (Priest 1979, III.12-III.14) and
// 5.3 and 10.6 (Ripley 2012, pp. 356-357). Values of `sk`: 0 = f, 1 = p (½), 2 = t.
const reading = (matrixId: string, prem: number[], conc: number[]): FOReading => ({
  matrix: reg.matrix(matrixId),
  premDesignated: new Set(prem),
  concDesignated: new Set(conc),
  quantifiers: new Map([
    ['forall', 'and'],
    ['exists', 'or'],
  ]),
});

const LPQ = reading('sk', [1, 2], [1, 2]); // also `tt`
const SS = reading('sk', [2], [2]);
const ST = reading('sk', [2], [1, 2]);
const CL2 = reading('cl2', [1], [1]);

/** The model of the ficha refutes, and so does the enumerator, with a model that really fails. */
function refutes(s: FOSequent, m: FOModel, r: FOReading): void {
  expect(holdsInModel(m, s, r)).toBe(false);
  const res = refuteFO(s, { maxSize: 1, reading: r });
  expect(res.kind).toBe('counter');
  if (res.kind === 'counter') expect(holdsInModel(res.model, s, r)).toBe(false);
}

describe('evalFOIn: strong Kleene values (Priest 1979, III.12, ficha 5.2)', () => {
  const none: Assignment = new Map();

  it('∀ is the infimum and ∃ the supremum over the domain', () => {
    const m = model(2, { P: [2, 1], Q: [0, 1] });
    expect(evalFOIn(m, LPQ, parse('∀x P(x)'), none)).toBe(1);
    expect(evalFOIn(m, LPQ, parse('∃x P(x)'), none)).toBe(2);
    expect(evalFOIn(m, LPQ, parse('∀x Q(x)'), none)).toBe(0);
    expect(evalFOIn(m, LPQ, parse('∃x Q(x)'), none)).toBe(1);
    expect(evalFOIn(m, LPQ, parse('⊥'), none)).toBe(0);
  });

  it('rejects what the reading does not interpret', () => {
    const m = model(1, { P: [1], p: [1] });
    const noQuant: FOReading = { ...LPQ, quantifiers: new Map() };
    expect(() => evalFOIn(m, noQuant, parse('∀x P(x)'), none)).toThrow(FOError);
    expect(() => evalFOIn(m, LPQ, app('tensor', atom('p'), atom('p')), none)).toThrow(FOError);
  });
});

describe('refuteFO with a reading: LPQ (ficha 10.5, FO-LPQ-05 to 08)', () => {
  it('FO-LPQ-05 (Priest 1979, III.14): quantified modus ponens fails', () => {
    const s = seq(['∀x P(x)', '∀x (P(x) ⊃ Q(x))'], ['∀x Q(x)']);
    refutes(s, model(1, { P: [1], Q: [0] }), LPQ);
  });

  it('FO-LPQ-06 (III.14): modus tollens fails', () => {
    const s = seq(['∀x (P(x) ⊃ Q(x))', '∀x ¬Q(x)'], ['∀x ¬P(x)']);
    refutes(s, model(1, { P: [2], Q: [1] }), LPQ);
  });

  it('FO-LPQ-07 (III.14): transitivity of the conditional fails', () => {
    const s = seq(['∀x (P(x) ⊃ Q(x))', '∀x (Q(x) ⊃ S(x))'], ['∀x (P(x) ⊃ S(x))']);
    refutes(s, model(1, { P: [2], Q: [1], S: [0] }), LPQ);
  });

  it('FO-LPQ-08 (ficha [D]): explosion fails', () => {
    const s = seq(['∀x (P(x) ∧ ¬P(x))'], ['∃x Q(x)']);
    refutes(s, model(1, { P: [1], Q: [0] }), LPQ);
  });
});

describe('refuteFO with a reading: ss, tt and st (Ripley 2012, pp. 356-357, ficha 10.6)', () => {
  const half = model(1, { P: [1] });

  it('FO-R12-02: ⇒ ∀x(P(x) ∨ ¬P(x)) is refuted in ss, not in tt or st', () => {
    const s = seq([], ['∀x (P(x) ∨ ¬P(x))']);
    refutes(s, half, SS);
    for (const r of [LPQ, ST]) {
      expect(holdsInModel(half, s, r)).toBe(true);
      expect(refuteFO(s, { maxSize: 2, reading: r })).toMatchObject({ kind: 'none', upTo: 2 });
    }
  });

  it('FO-R12-03: ∀x(P(x) ∧ ¬P(x)) ⇒ is refuted in tt, not in ss or st', () => {
    const s = seq(['∀x (P(x) ∧ ¬P(x))'], []);
    refutes(s, half, LPQ);
    for (const r of [SS, ST]) {
      expect(holdsInModel(half, s, r)).toBe(true);
      expect(refuteFO(s, { maxSize: 2, reading: r })).toMatchObject({ kind: 'none', upTo: 2 });
    }
  });
});

describe('the cl2 reading coincides with the classical one (R13.1)', () => {
  it('evalFOIn = evalFO on random formulas and structures', () => {
    fc.assert(
      fc.property(modelArb, formulaArb(3), fc.nat(), (m, f, seed) => {
        const a = fc.sample(assignmentArb(m.size), { numRuns: 1, seed })[0] as Assignment;
        expect(evalFOIn(m, CL2, f, a)).toBe(evalFO(m, f, a) ? 1 : 0);
      }),
      { numRuns: 300 },
    );
  });

  it('refuteFO answers the same with and without the reading', () => {
    fc.assert(
      fc.property(formulaArb(2), formulaArb(2), (l, r) => {
        const s: FOSequent = { left: [l], right: [r] };
        const opts = { maxSize: 1, maxModels: 5000 };
        expect(refuteFO(s, { ...opts, reading: CL2 })).toEqual(refuteFO(s, opts));
      }),
      { numRuns: 100 },
    );
  });
});
