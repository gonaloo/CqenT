// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Results of the literature on LK, LJ, G3cp, G3ip (docs/fichas/lk-lj-estructurales.md, sec. 6).
// IDs follow the plan: LKJ-H*, LKJ-P*, LKJ-C*; SEM-H-* are in metainferencial-semantica.md.

import fc from 'fast-check';
import { describe, expect } from 'vitest';
import { Proof } from '../../core/kernel';
import { allCandidates } from '../../core/rules/match';
import { searchLogic } from '../../core/search/backward';
import { refutes } from '../../core/semantics/validity0';
import { checkSequent0 } from '../../core/semantics/validity0';
import type { Std } from '../../core/semantics/standard';
import { two } from '../../core/sequents/construct';
import type { Sequent } from '../../core/sequents/types';
import { app, atom } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { subformulas } from '../../core/syntax/formulas';
import { fact } from '../helpers/fact';
import { expectProved, expectRefuted, reg, run, seqOf } from '../helpers/registry';

const FC = { seed: 20260216, numRuns: 150 };

// ---------------------------------------------------------------- helpers

function stdOf(id: string): Std {
  const s = reg.logic(id).sem?.std;
  if (s === undefined || s.kind === 'omega') throw new Error(`no level-0 semantics for ${id}`);
  return s;
}

/** Valuation over cl2: value 0 or 1 per atom. */
const val = (o: Record<string, number>): Map<string, number> => new Map(Object.entries(o));

function classicallyValid(s: Sequent): boolean {
  const l = reg.logic('g3cp');
  if (l.sem === undefined) throw new Error('g3cp has no semantics');
  return checkSequent0(l.sem, s).valid;
}

const atomArb = fc.constantFrom('p', 'q', 'r').map(atom);
function formulaArb(depth: number): fc.Arbitrary<Formula> {
  if (depth === 0) return atomArb;
  const sub = formulaArb(depth - 1);
  return fc.oneof(
    atomArb,
    sub.map((a) => app('neg', a)),
    fc.tuple(sub, sub).map(([a, b]) => app('and', a, b)),
    fc.tuple(sub, sub).map(([a, b]) => app('or', a, b)),
    fc.tuple(sub, sub).map(([a, b]) => app('imp', a, b)),
  );
}
const f3 = formulaArb(3);
const sequentArb = fc
  .tuple(fc.array(f3, { maxLength: 2 }), fc.array(f3, { maxLength: 2 }))
  .map(([l, r]) => two('multiset', l, r));
const f2 = formulaArb(2);
const smallArb = fc
  .tuple(fc.array(f2, { maxLength: 1 }), fc.array(f2, { maxLength: 1 }))
  .map(([l, r]) => two('multiset', l, r));
const singleArb = fc
  .tuple(fc.array(f3, { maxLength: 2 }), fc.array(f3, { maxLength: 1 }))
  .map(([l, r]) => two('multiset', l, r));

function proofSequents(p: Proof): Sequent[] {
  return [p.conclusion, ...p.premises.flatMap(proofSequents)];
}

// ---------------------------------------------------------------- LK vs LJ

describe('LKJ: derivability in LK and non-derivability in LJ', () => {
  const classicalOnly: [string, string, string][] = [
    ['LKJ-H1', 'NvP01 Thm. 2.5.6(i), p. 43; Gen35 IV sec. 1.3, pp. 407-408', '⇒ p ∨ ¬p'],
    ['LKJ-H2', 'NvP01 Thm. 2.5.6(ii), p. 43', '⇒ ¬p ∨ ¬¬p'],
    ['LKJ-H3', 'NvP01 Thm. 2.5.6(iii), p. 44', '⇒ ((p ⊃ q) ⊃ p) ⊃ p'],
    ['LKJ-H4', 'NvP01 p. 43 sec. 2.5(c) (list)', '⇒ (p ⊃ q) ∨ (q ⊃ p)'],
    ['LKJ-H5a', 'NvP01 p. 43 sec. 2.5(c)', '⇒ ¬¬p ⊃ p'],
    ['LKJ-H5b', 'NvP01 p. 43 sec. 2.5(c)', '¬¬p ⇒ p'],
    ['LKJ-H7', 'NvP01 Thm. 2.5.6(iv), p. 44', '⇒ (p ⊃ q ∨ r) ⊃ (p ⊃ q) ∨ (p ⊃ r)'],
  ];
  for (const [id, src, text] of classicalOnly) {
    fact(id, `${src}: ${text} is derivable in LK, G3cp; not in LJ, G3ip`, () => {
      expectProved('lk', text);
      expectProved('g3cp', text);
      expectRefuted('g3ip', text, 'exhaustive-cut-free');
      expectRefuted('lj', text, 'equivalence');
      expect(run('lj', text)).toMatchObject({ via: 'g3ip' });
    });
  }

  const both: [string, string, string][] = [
    ['LKJ-H6', 'direct computation (R-neg after L-neg)', 'p ⇒ ¬¬p'],
    ['LKJ-H8a', 'direct computation (ex falso)', '⊥ ⇒ p'],
    ['LKJ-H8b', 'direct computation', '⇒ ¬(p ∧ ¬p)'],
  ];
  for (const [id, src, text] of both) {
    fact(id, `${src}: ${text} is derivable in LK, LJ, G3cp, G3ip`, () => {
      for (const l of ['lk', 'lj', 'g3cp', 'g3ip']) expectProved(l, text);
    });
  }

  fact('LKJ-H9', 'NvP01 Thm. 2.5.2: disjunction property of G3ip (fails in LK, H1)', () => {
    fc.assert(
      fc.property(formulaArb(2), formulaArb(2), (a, b) => {
        const lr = (f: Formula): Sequent => two('multiset', [], [f]);
        const or = searchLogic(reg, 'g3ip', lr(app('or', a, b)));
        expect(or.status).not.toBe('unknown');
        if (or.status === 'proved') {
          const sa = searchLogic(reg, 'g3ip', lr(a)).status === 'proved';
          const sb = searchLogic(reg, 'g3ip', lr(b)).status === 'proved';
          expect(sa || sb).toBe(true);
        }
      }),
      { seed: FC.seed, numRuns: 200 },
    );
    // and it fails in LK: p ∨ ¬p is derivable but neither disjunct is
    expectProved('lk', '⇒ p ∨ ¬p');
    expectRefuted('g3cp', '⇒ p', 'exhaustive-cut-free');
    expectRefuted('g3cp', '⇒ ¬p', 'exhaustive-cut-free');
  });
});

describe('LKJ: structural rules are needed', () => {
  fact('LKJ-H11', 'Res00 pp. 27-28 (contraction): p ⊃ (p ⊃ q), p ⇒ q', () => {
    const text = 'p ⊃ (p ⊃ q), p ⇒ q';
    expectProved('lk', text);
    expectProved('g3cp', text);
    const noC = reg.compileDoc({
      ...reg.logicDoc('lk'),
      id: 'lk-no-contraction',
      extends: 'lk',
      switches: { contraction_left: 'off', contraction_right: 'off' },
      search: { complete: true },
      equivalent_to: [],
    });
    expect(noC.calculus.rules.has('CL')).toBe(false);
    const r = searchLogic(reg, 'lk', seqOf('lk', text)); // sanity: LK proves it
    expect(r.status).toBe('proved');
    // without contraction an exhaustive cut-free search refutes it
    const res = searchLogicDoc(noC.id, noC, text);
    expect(res).toMatchObject({ status: 'refuted', basis: 'exhaustive-cut-free' });
  });

  fact('LKJ-H12', 'Pao02 Prop. 2.13(i), p. 55; Res00 p. 26: p ⇒ q ⊃ p (LK and LJ part)', () => {
    for (const l of ['lk', 'lj', 'g3cp', 'g3ip']) expectProved(l, 'p ⇒ q ⊃ p');
  });

  fact('LKJ-H16', 'Pao02 Def. 1.3: p ⇒ p is derivable in every calculus with Id', () => {
    for (const l of ['lk', 'lj', 'st-lk', 'g3cp', 'g3ip']) expectProved(l, 'p ⇒ p');
  });
});

// A fresh, unregistered logic document is searched through its own calculus.
import { search } from '../../core/search/backward';
import type { CompiledLogic } from '../../core/definitions/types';
import { parseSequent } from '../../core/sequents/parse';
function searchLogicDoc(_id: string, l: CompiledLogic, text: string): ReturnType<typeof search> {
  const s = parseSequent(text, l.calculus.signature, l.calculus.format.ctx);
  return search(l.calculus, s, {
    maxDepth: l.search.depth,
    contractionBudget: l.search.contractionBudget,
    complete: l.search.complete,
  });
}

// ---------------------------------------------------------------- properties

describe('LKJ: properties of the calculi', () => {
  fact(
    'LKJ-P2',
    'NvP01 Thms. 3.3.5-3.3.6: G3cp derives exactly the classically valid sequents',
    () => {
      fc.assert(
        fc.property(sequentArb, (s) => {
          const r = searchLogic(reg, 'g3cp', s);
          expect(r.status).not.toBe('unknown');
          expect(r.status === 'proved').toBe(classicallyValid(s));
        }),
        FC,
      );
    },
  );

  fact('LKJ-P4', 'NvP01 Thm. 3.1.1: every rule of G3cp is invertible', () => {
    const calc = reg.logic('g3cp').calculus;
    fc.assert(
      fc.property(sequentArb, (s) => {
        fc.pre(classicallyValid(s));
        for (const c of allCandidates(calc, s)) {
          if (calc.rules.get(c.ruleId)?.role !== 'operational') continue;
          for (const q of c.premises) {
            expect(searchLogic(reg, 'g3cp', q).status).toBe('proved');
          }
        }
      }),
      { seed: FC.seed, numRuns: 100 },
    );
  });

  fact('LKJ-P5', 'NvP01 Cor. 3.2.4, Thm. 2.5.1: subformula property of the proofs found', () => {
    for (const [id, gen] of [
      ['g3cp', sequentArb],
      ['g3ip', singleArb],
      ['lk', smallArb],
    ] as const) {
      fc.assert(
        fc.property(gen, (s) => {
          const r = searchLogic(reg, id, s);
          if (r.status !== 'proved') return;
          const allowed = new Set(
            [...(s.fmt === 'two' ? [...s.left, ...s.right] : [])]
              .flatMap(subformulas)
              .map((f) => JSON.stringify(f)),
          );
          for (const q of proofSequents(r.proof)) {
            if (q.fmt !== 'two') continue;
            for (const f of [...q.left, ...q.right]) {
              // constants may enter through the rules for negation (neg = implies bot)
              expect(f.kind === 'const' || allowed.has(JSON.stringify(f))).toBe(true);
            }
          }
        }),
        { seed: FC.seed, numRuns: 60 },
      );
    }
  });

  fact(
    'LKJ-P6',
    'Gen35 IV sec. 1.1; NvP01 Cor. 4.3.3: the empty sequent and ⇒ ⊥ are not derivable',
    () => {
      for (const l of ['lk', 'lj', 'g3cp', 'g3ip']) {
        expect(run(l, '⇒').status).toBe('refuted');
        expect(run(l, '⇒ ⊥').status).toBe('refuted');
      }
      expectRefuted('g3cp', '⇒', 'exhaustive-cut-free');
      expectRefuted('g3ip', '⇒ ⊥', 'exhaustive-cut-free');
    },
  );

  fact(
    'LKJ-P7',
    'Gen35 IV sec. 1.2; NvP01 Thm. 2.5.7: propositional LK and LJ are decidable',
    () => {
      fc.assert(
        fc.property(sequentArb, (s) => {
          expect(searchLogic(reg, 'g3cp', s).status).not.toBe('unknown');
        }),
        FC,
      );
      fc.assert(
        fc.property(singleArb, (s) => {
          expect(searchLogic(reg, 'g3ip', s).status).not.toBe('unknown');
        }),
        FC,
      );
    },
  );
});

// ---------------------------------------------------------------- classical counter-models

describe('LKJ: counter-models on the classical matrix', () => {
  const cases: [string, string, Record<string, number>][] = [
    ['LKJ-C1', 'p ∨ q ⇒ p', { p: 0, q: 1 }],
    ['LKJ-C2', 'p ⇒ p ∧ q', { p: 1, q: 0 }],
    ['LKJ-C3', 'p ⊃ q ⇒ q ⊃ p', { p: 0, q: 1 }],
    ['LKJ-C4', '¬(p ∧ q) ⇒ ¬p ∧ ¬q', { p: 1, q: 0 }],
    ['LKJ-C5', '⇒ p', { p: 0 }],
    ['LKJ-C6', 'p ⇒', { p: 1 }],
    ['LKJ-C7', '⇒', {}],
    ['LKJ-C8', 'p ⇒ q', { p: 1, q: 0 }],
    ['LKJ-C9', 'p ⊃ q, q ⇒ p', { p: 0, q: 1 }],
  ];
  for (const [id, text, v] of cases) {
    fact(id, `NvP01 Def. 3.3.2, p. 58: ${text} is refuted by ${JSON.stringify(v)}`, () => {
      const s = seqOf('g3cp', text);
      if (s.fmt !== 'two') throw new Error('expected a two-sided sequent');
      expect(refutes(stdOf('g3cp'), s.left, s.right, val(v))).toBe(true);
      const verdict = checkSequent0(reg.logic('g3cp').sem!, s);
      expect(verdict.valid).toBe(false);
      if (!verdict.valid && verdict.counterexample.kind === 'valuation') {
        expect(refutes(stdOf('g3cp'), s.left, s.right, verdict.counterexample.v)).toBe(true);
      }
      for (const l of ['g3cp', 'lk']) expectRefuted(l, text);
      const r = run('lk', text);
      if (r.status === 'refuted') expect(r.countermodel?.kind).toBe('valuation');
    });
  }

  fact(
    'LKJ-C-valid',
    'NvP01 Thms. 3.3.5-3.3.6: controls without counter-model are derivable',
    () => {
      for (const text of [
        '⇒ p ∨ ¬p',
        '⇒ p ⊃ (q ⊃ p)',
        '⇒ ((p ⊃ q) ⊃ p) ⊃ p',
        'p ∧ q ⇒ p',
        'p ⇒ p ∨ q',
      ]) {
        expect(checkSequent0(reg.logic('g3cp').sem!, seqOf('g3cp', text)).valid).toBe(true);
        expectProved('g3cp', text);
        expectProved('lk', text);
      }
    },
  );
});

// ---------------------------------------------------------------- level-0 semantics of ST and TS

describe('SEM: reflexivity at level 0', () => {
  fact(
    'SEM-H-02',
    'PD23 Fact 3.1.5, p. 32: TS is not reflexive (p ⇒ p fails with v(p) = ½)',
    () => {
      const l = reg.logic('ts-lk').sem!;
      const s = seqOf('ts-lk', 'p ⇒ p');
      const v = checkSequent0(l, s);
      expect(v.valid).toBe(false);
      if (!v.valid && v.counterexample.kind === 'valuation') {
        expect(v.counterexample.v.get('p')).toBe(1); // index 1 = ½
      }
    },
  );

  fact('SEM-H-04', 'PD23 p. 31: ST is reflexive', () => {
    const l = reg.logic('st-lk').sem!;
    for (const t of ['p ⇒ p', 'p ∧ q ⇒ p ∧ q', '¬p ⇒ ¬p']) {
      expect(checkSequent0(l, seqOf('st-lk', t)).valid).toBe(true);
    }
  });
});
