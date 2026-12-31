// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Results of the literature on the calculi with elimination rules of [TB25] (Teijeiro and Barrio 2025; pages
// printed): LK^{-c}_{+E} (`lk-c-e`), LK^{-i}_{+E} (`lk-i-e`), LK^{-i}_{+E-I} (`lk-i-e-i`) and the calculi LK^{-c}
// (`st-lk`) and LK^{-i} (`ts-lk`) they extend. Ids MET-01-* (LK^{-c}_{+E}), MET-02-* and MET-03-* follow
// docs/fichas/schutte-eliminacion.md; the hand-written derivations are replayed by the kernel (`infer`), because
// the backward search never uses Cut or the elimination rules (V3, V32). The deductions of the reader (semantic
// witnesses of non-derivability) are in tests/derived/elimination.derived.test.ts.
// Language of TB25: no constants, so the variants without ⊤ and ⊥ of st-lk / ts-lk are used (`withoutConstants`).

import { describe, expect } from 'vitest';
import { assume, infer, Proof } from '../../core/kernel';
import { ruleCandidates } from '../../core/rules/match';
import type { Calculus } from '../../core/rules/types';
import { emptySubst } from '../../core/rules/types';
import { search } from '../../core/search/backward';
import { equalSequent } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import type { Sequent } from '../../core/sequents/types';
import { instantiate } from '../../core/rules/instantiate';
import type { Formula } from '../../core/syntax/formula';
import { formulaKey } from '../../core/syntax/formulas';
import { parseFormula } from '../../core/syntax/parse';
import { fact, factTodo } from '../helpers/fact';
import { step } from '../helpers/gentzen2';
import { legalSet, localRange, matrix, poolOf, satisfies, withoutConstants } from '../helpers/ranges';
import { reg } from '../helpers/registry';

const LKCE = reg.logic('lk-c-e').calculus;
const LKIE = reg.logic('lk-i-e').calculus;
const LKIEI = reg.logic('lk-i-e-i').calculus;
const LKC = withoutConstants('st-lk', 'lk-c-test'); // LK^{-c}
const LKI = withoutConstants('ts-lk', 'lk-i-test'); // LK^{-i}
const LK = withoutConstants('lk', 'lk-test'); // LK with Cut

const sq = (c: Calculus, text: string): Sequent => parseSequent(text, c.signature, c.format.ctx);
const proved = (c: Calculus, text: string): boolean =>
  search(c, sq(c, text), { maxDepth: 40, contractionBudget: 2 }).status === 'proved';

/** The registered logic `base` (without constants) plus extra axioms (the `°` of TB25 Ex. 25 and Fact 3.3.3). */
function withAxioms(base: string, id: string, conclusions: readonly string[]): Calculus {
  return reg.compileDoc({
    cqent: 1,
    kind: 'logic',
    id,
    extends: base,
    language: { connectives: ['neg', 'and', 'or', 'imp'], constants: [] },
    rules: conclusions.map((conclusion, i) => ({
      id: `ax${i}`,
      role: 'axiom' as const,
      label: { unicode: `Ax${i}`, latex: `\\mathrm{Ax}_{${i}}` },
      conclusion,
    })),
  }).calculus;
}

// The pool of the ranges: atoms and one formula of each connective (closed under subformulas)
const POOL = ['p', 'q', '¬p', 'p ∧ q', 'p ∨ q', 'p ⊃ q'];

describe('MET-01: LK^{-c}_{+E} (TB25 §3.2)', () => {
  // [rule id, premise, conclusion] with A := p, B := q, Γ := r, Δ := s
  const TABLE: readonly [string, string, string][] = [
    ['neg_L_e', 'r, ¬p ⇒ s', 'r ⇒ p, s'],
    ['neg_R_e', 'r ⇒ ¬p, s', 'r, p ⇒ s'],
    ['and_L_e', 'r, p ∧ q ⇒ s', 'r, p, q ⇒ s'],
    ['and_R_e1', 'r ⇒ p ∧ q, s', 'r ⇒ p, s'],
    ['and_R_e2', 'r ⇒ p ∧ q, s', 'r ⇒ q, s'],
    ['or_L_e1', 'r, p ∨ q ⇒ s', 'r, p ⇒ s'],
    ['or_L_e2', 'r, p ∨ q ⇒ s', 'r, q ⇒ s'],
    ['or_R_e', 'r ⇒ p ∨ q, s', 'r ⇒ p, q, s'],
    ['imp_L_e1', 'r, p ⊃ q ⇒ s', 'r ⇒ p, s'],
    ['imp_L_e2', 'r, p ⊃ q ⇒ s', 'r, q ⇒ s'],
    ['imp_R_e', 'r ⇒ p ⊃ q, s', 'r, p ⇒ q, s'],
  ];

  fact('MET-01-01', 'TB25 Def. 3.2.3, p. 62: LK^{-c}_{+E} is LK^{-c} plus exactly the eleven elimination rules, of the form of the table (premise above, conclusion below)', () => {
    const extra = [...LKCE.rules.keys()].filter((id) => !LKC.rules.has(id));
    expect(extra.sort()).toEqual(TABLE.map(([id]) => id).sort());
    expect([...LKC.rules.keys()].every((id) => LKCE.rules.has(id))).toBe(true);
    const f = (t: string): Formula => parseFormula(t, LKCE.signature);
    const subst = {
      f: new Map<string, Formula>([['A', f('p')], ['B', f('q')]]),
      c: new Map<string, readonly Formula[]>([['Γ', [f('r')]], ['Δ', [f('s')]]]),
      l: new Map(),
    };
    for (const [id, premise, conclusion] of TABLE) {
      const rule = LKCE.rules.get(id);
      expect(rule, id).toBeDefined();
      const prem = rule?.premises[0];
      if (rule === undefined || rule.premises.length !== 1 || prem === undefined || prem.fmt === 'each') throw new Error(id);
      expect(rule.search, id).toBe(false); // outside the backward search (V32)
      expect(equalSequent(instantiate(prem, subst, LKCE.signature, 'multiset'), sq(LKCE, premise)), `${id}: premise`).toBe(true);
      expect(equalSequent(instantiate(rule.conclusion, subst, LKCE.signature, 'multiset'), sq(LKCE, conclusion)), `${id}: conclusion`).toBe(true);
    }
  });

  fact('MET-01-02', 'TB25 pp. 61-62; Cor. 3.3.2, p. 72: the elimination rules are admissible: on a pool, if the premise of an instance is cut-free derivable so is its conclusion (LK^{-c}_{+E} proves the same sequents as LK)', () => {
    const fs = ['p', 'q', '¬p', 'p ∧ q', 'p ∨ q', 'p ⊃ q'];
    const sides = [[], ...fs.map((x) => [x])];
    let checked = 0;
    for (const l of sides) for (const r of sides) {
      const t = `${l.join(', ')} ⇒ ${r.join(', ')}`;
      const goal = sq(LKCE, t);
      for (const rule of LKCE.rules.values()) {
        if (!rule.id.endsWith('_e') && !/_e[12]$/.test(rule.id)) continue;
        for (const c of ruleCandidates(LKCE, rule, goal)) {
          if (c.unbound.length > 0) continue;
          if (c.premises.every((p) => search(LKCE, p, { maxDepth: 40, contractionBudget: 2 }).status === 'proved')) {
            expect(proved(LKCE, t), `${rule.id}: ${t}`).toBe(true);
            checked++;
          }
        }
      }
    }
    expect(checked).toBeGreaterThan(5);
  });

  fact('MET-01-03', 'TB25 Ex. 25, p. 63: with the axiom ⇒ p ∧ ¬p, LK^{-c}_{+E}° proves p ⇒ q (∧R-E₂, ¬R-E, weakening)', () => {
    const c = withAxioms('lk-c-e', 'lk-c-e-ex25', ['⇒ p ∧ ¬p']);
    const ax = infer(c, 'ax0', emptySubst, []);
    const notp = step(c, 'and_R_e2', '⇒ ¬p', [ax], { A: parseFormula('p', c.signature) });
    const pLeft = step(c, 'neg_R_e', 'p ⇒', [notp]);
    const pq = step(c, 'WR', 'p ⇒ q', [pLeft]);
    expect(Proof.isProof(pq)).toBe(true);
    expect(equalSequent(pq.conclusion, sq(c, 'p ⇒ q'))).toBe(true);
    expect(pq.hypotheses).toEqual([]);
  });

  fact('MET-01-04', 'TB25 Ex. 25, p. 63: with the same axiom LK^{-c}° does not prove p ⇒ q (bounded cut-free search; the semantic reason is DERIVED-ELIM-06)', () => {
    const c = withAxioms('st-lk', 'lk-c-ex25', ['⇒ p ∧ ¬p']);
    expect(proved(c, '⇒ p ∧ ¬p')).toBe(true);
    expect(proved(c, 'p ⇒ q')).toBe(false);
  });

  fact('MET-01-05', 'TB25 Fact 3.3.3, p. 72: Cut is admissible but not derivable in LK^{-c} and LK^{-c}_{+E}: with the axioms ⇒ p and p ⇒ the empty sequent is the conclusion of no rule but Cut, so it is not derivable without it, while Cut gives it', () => {
    for (const base of ['st-lk', 'lk-c-e']) {
      const c = withAxioms(base, `${base}-ax`, ['⇒ p', 'p ⇒']);
      const empty = sq(c, '⇒');
      for (const r of c.rules.values()) {
        expect([...ruleCandidates(c, r, empty)], `${base}: ${r.id}`).toEqual([]);
      }
      expect(proved(c, '⇒')).toBe(false);
    }
    // with Cut (LK plus the same axioms) the empty sequent is derived: ⇒ p ; p ⇒ / ⇒
    const c = withAxioms('lk', 'lk-ax', ['⇒ p', 'p ⇒']);
    const empty = step(c, 'cut_split', '⇒', [infer(c, 'ax0', emptySubst, []), infer(c, 'ax1', emptySubst, [])], { A: parseFormula('p', c.signature) });
    expect(equalSequent(empty.conclusion, sq(c, '⇒'))).toBe(true);
  });

  fact('MET-01-06', 'TB25 Fact 3.3.3, p. 72: LK^{-c} and LK^{-c}_{+E} are not structurally complete (Cut is an admissible rule that neither derives, MET-01-05)', () => {
    // the metainference ⇒ p ; p ⇒ / ⇒ has an instance with derivable premises (both are axioms of the extension)
    // and an underivable conclusion
    const c = withAxioms('lk-c-e', 'lk-c-e-ax', ['⇒ p', 'p ⇒']);
    expect(proved(c, '⇒ p')).toBe(true);
    expect(proved(c, 'p ⇒')).toBe(true);
    expect(proved(c, '⇒')).toBe(false);
  });

  fact('MET-01-08', 'TB25 Ex. 34(a), p. 73: φ ⇒ ¬φ / ⇒ ¬φ is derivable in LK^{-c} (¬R then right contraction), from the hypothesis', () => {
    const h = assume(LKC, sq(LKC, 'p ⇒ ¬p'));
    const d = step(LKC, 'CR', '⇒ ¬p', [step(LKC, 'neg_R', '⇒ ¬p, ¬p', [h])]);
    expect(equalSequent(d.conclusion, sq(LKC, '⇒ ¬p'))).toBe(true);
    expect(d.hypotheses.map((s) => equalSequent(s, sq(LKC, 'p ⇒ ¬p')))).toEqual([true]);
  });

  fact('MET-01-09', 'TB25 Ex. 34(b), p. 73: ¬φ ⇒ φ / ⇒ φ is derivable in LK^{-c}_{+E} (¬L-E then right contraction); in LK^{-c} it is not (DERIVED-ELIM-02, MET-02-14)', () => {
    const h = assume(LKCE, sq(LKCE, '¬p ⇒ p'));
    const d = step(LKCE, 'CR', '⇒ p', [step(LKCE, 'neg_L_e', '⇒ p, p', [h])]);
    expect(equalSequent(d.conclusion, sq(LKCE, '⇒ p'))).toBe(true);
    expect(d.hypotheses.map((s) => equalSequent(s, sq(LKCE, '¬p ⇒ p')))).toEqual([true]);
  });

  fact('MET-01-10', 'TB25 Ex. 34(c), p. 73: MMP ⇒ φ ⊃ ψ ; ⇒ φ / ⇒ ψ is derivable in LK (two Cuts); it is not in LK^{-c} nor in LK^{-c}_{+E} (DERIVED-ELIM-03)', () => {
    const p = parseFormula('p', LK.signature);
    const q = parseFormula('q', LK.signature);
    const imp = parseFormula('p ⊃ q', LK.signature);
    const hImp = assume(LK, sq(LK, '⇒ p ⊃ q'));
    const hP = assume(LK, sq(LK, '⇒ p'));
    const idP = infer(LK, 'id', { ...emptySubst, f: new Map([['A', p]]) }, []);
    const idQ = infer(LK, 'id', { ...emptySubst, f: new Map([['A', q]]) }, []);
    const mp = step(LK, 'imp_L', 'p ⊃ q, p ⇒ q', [idP, idQ]); // p ⊃ q, p ⇒ q
    const c1 = step(LK, 'cut_split', 'p ⇒ q', [hImp, mp], { A: imp });
    const c2 = step(LK, 'cut_split', '⇒ q', [hP, c1], { A: p });
    expect(equalSequent(c2.conclusion, sq(LK, '⇒ q'))).toBe(true);
    expect(c2.hypotheses.map((s) => s.fmt === 'two' && s.left.length === 0 && s.right.length === 1)).toEqual([true, true]);
  });
});

describe('MET-02: LK^{-c} and LK^{-c}_{+E} and the Schütte and Kleene valuations (TB25 §3.3)', () => {
  const pool = poolOf(LKCE, POOL);
  const atoms = poolOf(LKCE, ['p', 'q']);

  fact('MET-02-09', 'TB25 Facts 3.3.10 and 3.3.11, pp. 75, 77: the local st range of LK^{-c}_{+E} in V³ is V^SK and that of LK^{-c} is V^Sch (on the pool p, q, ¬p, p∧q, p∨q, p⊃q: the valuations that make every rule instance locally st-valid are exactly the legal ones)', () => {
    expect(localRange(LKCE, 'st', pool, atoms)).toEqual(legalSet(matrix('sk'), pool));
    expect(localRange(LKC, 'st', pool, atoms)).toEqual(legalSet(matrix('schutte'), pool));
  });

  fact('MET-02-10', 'TB25 Thm. 3.3.29, p. 84: LK^{-c} is declared with rule_derivability: derivable iff locally st-valid in V^Sch (semantic logic st-sch)', () => {
    const d = reg.logic('st-lk').ruleDerivability;
    expect(d).toMatchObject({ semlogic: 'st-sch', notion: 'local' });
    expect(d?.source.where).toMatch(/Thm\. 3\.3\.29, p\. 84/);
    expect(() => reg.semLogic('st-sch')).not.toThrow();
  });

  fact('MET-02-11', 'TB25 Thm. 3.3.31, p. 88: LK^{-c}_{+E} is declared with rule_derivability: derivable iff locally st-valid in V^SK (ST over the strong Kleene valuations)', () => {
    const d = reg.logic('lk-c-e').ruleDerivability;
    expect(d).toMatchObject({ semlogic: 'st-lk', notion: 'local' });
    expect(d?.source.where).toMatch(/Thm\. 3\.3\.31, p\. 88/);
    expect(() => reg.semLogic('st-lk')).not.toThrow();
  });

  fact('MET-02-12', 'TB25 p. 88: p∧q ⇒ / r∧s, p, q, r, s ⇒ (link 3 of Fact 3.3.7) is not derivable in LK^{-c}: it fails at a non-uniform valuation of V^Sch, and every rule of LK^{-c} is locally st-valid there', () => {
    const pool2 = poolOf(LKC, ['p', 'q', 'r', 's', 'p ∧ q', 'r ∧ s']);
    const range = localRange(LKC, 'st', pool2, poolOf(LKC, ['p', 'q', 'r', 's']));
    // p = q = r = s = 1, v(p∧q) = ½, v(r∧s) = 1 (both in the cell {1, ½} of ∧̃(1,1))
    expect(range.has('1,1,1,1,0.5,1')).toBe(true);
    // premise p∧q ⇒ is st-satisfied (v(p∧q) ≠ 1); conclusion r∧s, p, q, r, s ⇒ is not (all strict)
    const v = new Map(pool2.map((f, i) => [formulaKey(f), [1, 1, 1, 1, 0.5, 1][i] as number]));
    const val = (f: Formula): number => v.get(formulaKey(f)) as number;
    expect(satisfies('st', sq(LKC, 'p ∧ q ⇒'), val)).toBe(true);
    expect(satisfies('st', sq(LKC, 'r ∧ s, p, q, r, s ⇒'), val)).toBe(false);
  });

  fact('MET-02-16', 'TB25 Fact 3.3.3, p. 72: admissible rules that are not derivable (Cut): see MET-01-05', () => {
    const c = withAxioms('st-lk', 'lk-c-ax2', ['⇒ p', 'p ⇒']);
    expect(proved(c, '⇒')).toBe(false);
  });

  factTodo('MET-02-17', 'TB25 Cor. 3.3.30, p. 88: local validity in the local range vs absolute global validity (needs the absolute global ranges)');
});

describe('MET-03: LK^{-i}, LK^{-i}_{+E}, LK^{-i}_{+E-I} (TB25 §4.1-4.2)', () => {
  const pool = poolOf(LKIE, POOL);
  const atoms = poolOf(LKIE, ['p', 'q']);

  fact('MET-03-01', 'TB25 Defs. 4.1.1-4.1.3, pp. 106-107: without Id the three calculi have no axioms, so no sequent is provable (the pool is not provable either)', () => {
    for (const c of [LKI, LKIE, LKIEI]) {
      expect([...c.rules.values()].filter((r) => r.premises.length === 0), c.id).toEqual([]);
      for (const t of ['p ⇒ p', '⇒', 'p ⇒ q', 'p ∧ q ⇒ p', '⇒ p ∨ ¬p']) expect(proved(c, t), `${c.id}: ${t}`).toBe(false);
    }
  });

  fact('MET-03-05', 'TB25 Fact 4.1.7, p. 110: the three calculi prove the same inferences (none, MET-03-01) and ts-valid inferences coincide with them: p ⇒ p is not ts-valid in V^SK (Fact 4.1.4)', () => {
    const provable = (c: Calculus): string[] =>
      ['p ⇒ p', 'p ⇒ q', '⇒ p', 'p ⇒', '⇒', 'p, ¬p ⇒', 'p ∧ q ⇒ p'].filter((t) => proved(c, t));
    expect(provable(LKI)).toEqual([]);
    expect(provable(LKIE)).toEqual([]);
    expect(provable(LKIEI)).toEqual([]);
  });

  fact('MET-03-09', 'TB25 Fact 4.2.7, p. 113: the local ts range of LK^{-i}_{+E} in V³ is V^SK (pool: the valuations that make every rule instance locally ts-valid are exactly the strong Kleene ones)', () => {
    expect(localRange(LKIE, 'ts', pool, atoms)).toEqual(legalSet(matrix('sk'), pool));
  });

  fact('MET-03-10', 'TB25 Fact 4.2.8, p. 114: the local ts range of LK^{-i} in V³ is V^SSch (strong Schütte)', () => {
    expect(localRange(LKI, 'ts', pool, atoms)).toEqual(legalSet(matrix('schutte-strong'), pool));
  });

  fact('MET-03-11', 'TB25 Fact 4.2.9, p. 115: the local ts range of LK^{-i}_{+E-I} in V³ is V^Sch (Schütte)', () => {
    expect(localRange(LKIEI, 'ts', pool, atoms)).toEqual(legalSet(matrix('schutte'), pool));
  });

  fact('MET-03-17', 'TB25 Thm. 4.2.16, p. 120: LK^{-i}_{+E} is declared with rule_derivability: derivable iff locally ts-valid in V^SK (TS over the strong Kleene valuations); Thms. 4.2.15 and 4.2.17 go to TS over V^SSch and V^Sch, which are not registered logics (V2, annex R1) and are not declared', () => {
    expect(reg.logic('lk-i-e').ruleDerivability).toMatchObject({ semlogic: 'ts-lk', notion: 'local' });
    expect(reg.logic('lk-i-e').ruleDerivability?.source.where).toMatch(/Thm\. 4\.2\.16, p\. 120/);
    expect(reg.logic('lk-i-e-i').ruleDerivability).toBeUndefined();
    expect(reg.logic('ts-lk').ruleDerivability).toBeUndefined();
    expect(() => reg.semLogic('ts-lk')).not.toThrow();
  });

  factTodo('MET-03-16', 'TB25 Facts 4.2.12-4.2.13, pp. 116-117: ranges of absolute global validity (needs absolute global ranges)');
  factTodo('MET-03-18', 'TB25 Fact 4.2.1, pp. 110-111: structural incompleteness of LK^{-i}, LK^{-i}_{+E} (needs derivability from hypotheses)');
});
