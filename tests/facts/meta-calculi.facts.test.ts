// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Results of the literature on the calculi of the metainferential logics
// (docs/fichas/metainferencial-calculos.md, section 7 and annex T0). IDs: CAL-H*, SEM-H-48.
// Sources: [DP22] Da Ré and Pailos, Studia Logica 110 (2022); [PD23] Pailos and Da Ré 2023;
// [CTL22] Cobreros, La Rosa and Tranchini, JPL 51 (2022); [TB25] Teijeiro and Barrio (eds.) 2026;
// [R12] Ripley 2012. The step-by-step derivations follow the annex (A.2) of the sheet, with the
// errata noted there. Every proof is checked by the kernel's `infer`.

import fc from 'fast-check';
import { describe, expect } from 'vitest';
import { EncodeError, encodeObject } from '../../core/definitions/encodings';
import { Proof } from '../../core/kernel';
import { check } from '../../core/meta/validity';
import { base, pair } from '../../core/meta/sxy';
import type { BaseId } from '../../core/meta/sxy';
import { ruleCandidates } from '../../core/rules/match';
import { antiForm, proveSxy, validForm } from '../../core/search/tactics/sxy';
import { searchLogic } from '../../core/search/backward';
import { g3skCountermodel } from '../../core/search/tactics/g3sk';
import { checkSequentSem, satisfiesLabelled } from '../../core/semantics/sequent-sem';
import { labelled, meta, recontext, two } from '../../core/sequents/construct';
import { equalSequent } from '../../core/sequents/equal';
import { printSequent } from '../../core/sequents/print';
import { parseSequent } from '../../core/sequents/parse';
import type { Sequent } from '../../core/sequents/types';
import type { Valuation } from '../../core/semantics/standard';
import { fact } from '../helpers/fact';
import { CL, FC, basic, formulaArb, inferenceArb, mixed, obj, objectArb, val } from '../helpers/meta';
import { antiTextOf, sequentPool, textOf } from '../helpers/pool';
import { reg, run, seqOf } from '../helpers/registry';
import { calcs, expectConclusion, minusAxiom, parseIn, step, weakenInside } from '../helpers/sxy';

const BASES: readonly BaseId[] = ['st', 'ts', 'lp', 'k3'];
const status = (id: string, text: string): string => run(id, text).status;
const memo = new Map<string, boolean>();
const derivable = (id: string, text: string): boolean => {
  const k = `${id}|${text}`;
  let v = memo.get(k);
  if (v === undefined) {
    v = status(id, text) === 'proved';
    memo.set(k, v);
  }
  return v;
};
/** Search on a sequent already built (the text `⇒` is always an inference, never a labelled sequent). */
const statusOf = (id: string, goal: Sequent): string => searchLogic(reg, id, goal).status;
const rulesOf = (p: Proof): Set<string> => {
  const out = new Set<string>();
  const go = (q: Proof): void => {
    if (q.rule !== null) out.add(q.rule);
    q.premises.forEach(go);
  };
  go(p);
  return out;
};
const proof = (id: string, text: string): Proof => {
  const r = run(id, text);
  if (r.status !== 'proved') throw new Error(`${id}: ${text} is not derivable (${r.status})`);
  return r.proof;
};

// ---------------------------------------------------------------- 7.1: calculi of level 0

describe('CAL: validity calculi S⁺_X (DP22 §2)', () => {
  fact('CAL-H01', 'DP22 Def. 2.4, Fact 2.8: p ⇒ p is derivable in S⁺_ST (axiom Id)', () => {
    const p = proof('s-plus-st', 'p ⇒ p');
    expect(p.rule).toBe('id_at');
    expect(derivable('s-plus-ts', 'p ⇒ p')).toBe(false);
  });

  fact('CAL-H02', 'DP22 Fact 2.8; PD23 Fact 3.1.7: p ⇒ p is not derivable in S⁺_TS, nor any sequent of atoms; v(p) = ½', () => {
    expect(status('s-plus-ts', 'p ⇒ p')).toBe('refuted');
    const k = sequentPool(['p', 'q', 'r'], 2);
    for (const s of k) expect(derivable('s-plus-ts', textOf(s)), textOf(s)).toBe(false);
    const v = check(basic('ts'), obj(basic('ts'), 'p ⇒ p'));
    expect(v.valid).toBe(false);
    if (!v.valid && v.counterexample.kind === 'valuation') {
      expect(v.counterexample.v).toEqual(val({ p: '½' }));
    }
  });

  fact('CAL-H03', 'DP22 Def. 2.3: ⊥ ⇒ and ⇒ ⊤ are derivable in S⁺_TS (axioms ⊥⊤)', () => {
    expect(derivable('s-plus-ts', '⊥ ⇒')).toBe(true);
    expect(derivable('s-plus-ts', '⇒ ⊤')).toBe(true);
    expect(derivable('s-plus-ts', '⇒')).toBe(false);
  });

  fact('CAL-H04', 'DP22 Def. 2.4: ⇒ p ∨ ¬p is derivable in S⁺_ST via p ⇒ p, R¬, R∨', () => {
    const p = proof('s-plus-st', '⇒ p ∨ ¬p');
    expect(rulesOf(p)).toEqual(new Set(['or_R', 'neg_R', 'id_at']));
    expect(p.premises[0]?.rule).toBe('neg_R');
    expect(p.premises[0]?.premises[0]?.rule).toBe('id_at');
  });

  fact('CAL-H05', 'DP22 Def. 2.4: p, ¬p ⇒ q is derivable in S⁺_ST (Id with context, L¬)', () => {
    const p = proof('s-plus-st', 'p, ¬p ⇒ q');
    expect(p.rule).toBe('neg_L');
    expect(p.premises[0]?.rule).toBe('id_at');
    expect(p.premises[0] ? equalSequent(p.premises[0].conclusion, seqOf('s-plus-st', 'p ⇒ q, p')) : false).toBe(true);
  });

  fact('CAL-H06', 'DP22 Def. 2.1: p, ¬p ⇒ q is derivable in S⁺_K3 (EFSQ)', () => {
    expect(proof('s-plus-k3', 'p, ¬p ⇒ q').rule).toBe('efsq_at');
  });

  fact('CAL-H07', 'DP22 Thm. 2.10: p, ¬p ⇒ q is not derivable in S⁺_LP; v(p) = ½, v(q) = 0', () => {
    expect(status('s-plus-lp', 'p, ¬p ⇒ q')).toBe('refuted');
    const v = check(basic('lp'), obj(basic('lp'), 'p, ¬p ⇒ q'));
    expect(v.valid).toBe(false);
    if (!v.valid && v.counterexample.kind === 'valuation') {
      expect(v.counterexample.v).toEqual(val({ p: '½', q: '0' }));
    }
  });

  fact('CAL-H08', 'DP22 Thm. 2.10: ⇒ p ∨ ¬p is not derivable in S⁺_K3; v(p) = ½', () => {
    expect(status('s-plus-k3', '⇒ p ∨ ¬p')).toBe('refuted');
    const v = check(basic('k3'), obj(basic('k3'), '⇒ p ∨ ¬p'));
    expect(v.valid).toBe(false);
    if (!v.valid && v.counterexample.kind === 'valuation') {
      expect(v.counterexample.v).toEqual(val({ p: '½' }));
    }
  });

  fact('CAL-H09', 'DP22 Def. 2.2: ⇒ p ∨ ¬p is derivable in S⁺_LP (LEM, R∨)', () => {
    const p = proof('s-plus-lp', '⇒ p ∨ ¬p');
    expect(p.rule).toBe('or_R');
    expect(p.premises[0]?.rule).toBe('lem_at');
  });

  fact('CAL-H10', 'DP22 Fact 2.9, p. 332: with the constant λ, ⇒ λ and λ ⇒ are derivable in S⁺_ST but ⇒ is not (Cut)', () => {
    expect(derivable('s-plus-st', '⇒ ½')).toBe(true);
    expect(derivable('s-plus-st', '½ ⇒')).toBe(true);
    expect(derivable('s-plus-st', '⇒')).toBe(false);
  });

  // the pool: sequents with at most two formulas on each side, over a few formulas
  const F = ['p', 'q', '¬p', 'p ∧ q', 'p ∨ q', '⊤', '⊥'];
  const pool = sequentPool(F, 2);

  fact('CAL-H11', 'DP22 Fact 2.9: Cut is admissible in S⁺_K3, S⁺_LP and S⁺_TS', () => {
    for (const x of ['k3', 'lp', 'ts']) {
      const id = `s-plus-${x}`;
      const D = pool.filter((s) => derivable(id, textOf(s)));
      expect(D.length).toBeGreaterThan(10);
      const cases = fc.constantFrom(...F).chain((phi) => {
        const withRight = D.filter((s) => s.right.includes(phi));
        const withLeft = D.filter((s) => s.left.includes(phi));
        if (withRight.length === 0 || withLeft.length === 0) return fc.constant(null);
        return fc.tuple(
          fc.constant(phi),
          fc.constantFrom(...withRight),
          fc.constantFrom(...withLeft),
        );
      });
      fc.assert(
        fc.property(cases, (c) => {
          if (c === null) return true;
          const [phi, s1, s2] = c;
          const drop = (xs: readonly string[]): string[] => {
            const i = xs.indexOf(phi);
            return xs.filter((_, j) => j !== i);
          };
          const conclusion = {
            left: [...s1.left, ...drop(s2.left)],
            right: [...drop(s1.right), ...s2.right],
          };
          return derivable(id, textOf(conclusion));
        }),
        { seed: FC.seed, numRuns: 150 },
      );
    }
  });

  const G = ['p', '¬p', 'p ∧ q', '⊤', '⊥'];
  const small = sequentPool(G, 2);

  fact('CAL-H12', 'DP22 Lemma 2.6, Fact 2.7: every rule of S⁺_X is invertible; W and C are admissible', () => {
    for (const x of BASES) {
      const id = `s-plus-${x}`;
      const calc = reg.logic(id).calculus;
      const D = small.filter((s) => derivable(id, textOf(s)));
      for (const s of D) {
        const goal = seqOf(id, textOf(s));
        // invertibility: every premise of every application of an operational rule is derivable
        for (const rule of calc.rules.values()) {
          if (rule.role !== 'operational') continue;
          for (const c of ruleCandidates(calc, rule, goal)) {
            for (const q of c.premises) {
              expect(derivable(id, printSequent(q, calc.signature, 'unicode')), `${id}: ${textOf(s)} / ${rule.id}`).toBe(true);
            }
          }
        }
        // weakening
        for (const f of G) {
          expect(derivable(id, textOf({ left: [f, ...s.left], right: s.right })), `W ${f}, ${textOf(s)}`).toBe(true);
          expect(derivable(id, textOf({ left: s.left, right: [...s.right, f] })), `W ${textOf(s)}, ${f}`).toBe(true);
        }
        // contraction: a repeated formula can be dropped
        const dup = (xs: readonly string[]): string[] | null => {
          const i = xs.findIndex((f, j) => xs.indexOf(f) !== j);
          return i < 0 ? null : xs.filter((_, j) => j !== i);
        };
        const l = dup(s.left);
        if (l !== null) expect(derivable(id, textOf({ left: l, right: s.right }))).toBe(true);
        const r = dup(s.right);
        if (r !== null) expect(derivable(id, textOf({ left: s.left, right: r }))).toBe(true);
      }
    }
  });
});


describe('CAL: invalidity calculi S⁻_X (DP22 §3)', () => {
  fact('CAL-H13', 'DP22 Def. 3.3: p ⇏ p is derivable in S⁻_TS (axiom: TS is not reflexive)', () => {
    expect(derivable('s-minus-ts', 'p ⇏ p')).toBe(true);
  });

  fact('CAL-H14', 'DP22 Defs. 3.1, 3.2, 3.4: p ⇏ p is not derivable in S⁻_ST, S⁻_K3, S⁻_LP', () => {
    for (const x of ['st', 'k3', 'lp']) expect(status(`s-minus-${x}`, 'p ⇏ p')).toBe('refuted');
  });

  fact('CAL-H15', 'DP22 Def. 3.1, note 16: ⇏ p ∨ ¬p is derivable in S⁻_K3 (axiom ⇏ p, ¬p and R∨⁻); v(p) = ½', () => {
    const p = proof('s-minus-k3', '⇏ p ∨ ¬p');
    expect(p.rule).toBe('or_R');
    expect(p.premises[0]?.rule).toBe('ax');
  });

  fact('CAL-H16', 'DP22 Thm. 3.5: ⇏ p ∨ ¬p is not derivable in S⁻_LP and S⁻_ST (valid there)', () => {
    expect(status('s-minus-lp', '⇏ p ∨ ¬p')).toBe('refuted');
    expect(status('s-minus-st', '⇏ p ∨ ¬p')).toBe('refuted');
  });

  fact('CAL-H17', 'DP22 Def. 3.2: p, ¬p ⇏ q is derivable in S⁻_LP (axiom); v(p) = ½, v(q) = 0', () => {
    expect(proof('s-minus-lp', 'p, ¬p ⇏ q').rule).toBe('ax');
  });

  fact('CAL-H18', 'DP22 Def. 3.1: p, ¬p ⇏ q is not derivable in S⁻_K3 nor in S⁻_ST (EFSQ is valid)', () => {
    expect(status('s-minus-k3', 'p, ¬p ⇏ q')).toBe('refuted');
    expect(status('s-minus-st', 'p, ¬p ⇏ q')).toBe('refuted');
  });

  fact('CAL-H19', 'DP22 §3: ⇏ and ⇏ p are derivable in the four S⁻_X (ESeq; Id⁻ with ψ = {p})', () => {
    for (const x of BASES) {
      expect(derivable(`s-minus-${x}`, '⇏'), x).toBe(true);
      expect(derivable(`s-minus-${x}`, '⇏ p'), x).toBe(true);
    }
  });

  fact('CAL-H20', 'DP22 Fact 3.6, Thms. 2.10, 3.5: without LK⁻/RK⁻ the search agrees with validity and invalidity', () => {
    for (const x of BASES) {
      expect(reg.logic(`s-minus-${x}`).calculus.rules.get('LK_m')?.structural?.kind).toBe('other');
      expect(reg.logic(`s-minus-${x}`).calculus.rules.get('RK_m')?.structural?.kind).toBe('other');
    }
    const G = ['p', '¬p', 'p ∧ q', '⊤', '⊥', '½', '¬½'];
    for (const x of BASES) {
      const sem = basic(x);
      for (const s of sequentPool(G, 2)) {
        const valid = check(sem, seqOf(`s-plus-${x}`, textOf(s))).valid;
        expect(derivable(`s-plus-${x}`, textOf(s)), `S+ ${x}: ${textOf(s)}`).toBe(valid);
        expect(derivable(`s-minus-${x}`, antiTextOf(s)), `S- ${x}: ${textOf(s)}`).toBe(!valid);
      }
    }
  });
});

// ---------------------------------------------------------------- 7.2: metainferences of level 1

describe('CAL: S⁺_{X/Y} and S⁻_{X/Y} of level 1 (DP22 §4; PD23 §8.2)', () => {
  fact('CAL-H21', 'DP22 p. 337 (annex A.2): [p∧q ⇒ p ; q ⇒ q∨s] ⇒₁ [r∧q ⇒ r∧q] in S⁺_{ST/ST}', () => {
    const { plus } = calcs('st/st');
    const s1 = step(plus, 'tp_id_at', '[] ⇒₁ [q, r ⇒ r]', []);
    const s2 = step(plus, 'tp_id_at', '[] ⇒₁ [q, r ⇒ q]', []);
    const s3 = step(plus, 'tp_and_R', '[] ⇒₁ [r, q ⇒ r ∧ q]', [s1, s2]);
    const s4 = step(plus, 'tp_and_L', '[] ⇒₁ [r ∧ q ⇒ r ∧ q]', [s3]);
    const s5 = step(plus, 'wup', '[p ∧ q ⇒ p ; q ⇒ q ∨ s] ⇒₁ [r ∧ q ⇒ r ∧ q]', [s4]);
    expectConclusion(s5, plus, '[p ∧ q ⇒ p ; q ⇒ q ∨ s] ⇒₁ [r ∧ q ⇒ r ∧ q]');
    expect(Proof.isProof(s5)).toBe(true);
    const g = parseIn(plus, '[p ∧ q ⇒ p ; q ⇒ q ∨ s] ⇒₁ [r ∧ q ⇒ r ∧ q]');
    expect(proveSxy(reg, pair(base('st'), base('st')), g).status).toBe('proved');
  });

  fact('CAL-H22', 'PD23 p. 98: [p∧¬p ⇒ q ; q ⇒ q∨s] ⇒₁ [r∧q ⇒ r∧q] in S⁺_{K3/K3}', () => {
    const { plus } = calcs('k3/k3');
    const s1 = step(plus, 'tp_id_lit', '[] ⇒₁ [q, r ⇒ r]', []);
    const s2 = step(plus, 'tp_id_lit', '[] ⇒₁ [q, r ⇒ q]', []);
    const s3 = step(plus, 'tp_and_R', '[] ⇒₁ [r, q ⇒ r ∧ q]', [s1, s2]);
    const s4 = step(plus, 'tp_and_L', '[] ⇒₁ [r ∧ q ⇒ r ∧ q]', [s3]);
    const s5 = step(plus, 'wup', '[p ∧ ¬p ⇒ q ; q ⇒ q ∨ s] ⇒₁ [r ∧ q ⇒ r ∧ q]', [s4]);
    expectConclusion(s5, plus, '[p ∧ ¬p ⇒ q ; q ⇒ q ∨ s] ⇒₁ [r ∧ q ⇒ r ∧ q]');
    const g = parseIn(plus, '[p ∧ ¬p ⇒ q ; q ⇒ q ∨ s] ⇒₁ [r ∧ q ⇒ r ∧ q]');
    expect(proveSxy(reg, pair(base('k3'), base('k3')), g).status).toBe('proved');
  });

  fact('CAL-H23', 'DP22 pp. 337-338 (annex A.2): [p ⇒ q∧r ; q ⇒ q∨s] ⇒₁ [r ⇒ r∧p] in S⁺_{ST/ST}', () => {
    const { plus } = calcs('st/st');
    const s1 = step(plus, 'tm_ax', '[p ⇒ q] ⇒₁ [⇒]', []);
    const s2 = step(plus, 'tm_and_R1', '[p ⇒ q ∧ r] ⇒₁ [⇒]', [s1]);
    const s3 = step(plus, 'wup', '[p ⇒ q ∧ r ; q ⇒ q ∨ s] ⇒₁ [⇒]', [s2]);
    const s4 = step(plus, 'wdown', '[p ⇒ q ∧ r ; q ⇒ q ∨ s] ⇒₁ [r ⇒ r ∧ p]', [s3]);
    expectConclusion(s4, plus, '[p ⇒ q ∧ r ; q ⇒ q ∨ s] ⇒₁ [r ⇒ r ∧ p]');
    const g = parseIn(plus, '[p ⇒ q ∧ r ; q ⇒ q ∨ s] ⇒₁ [r ⇒ r ∧ p]');
    expect(proveSxy(reg, pair(base('st'), base('st')), g).status).toBe('proved');
  });

  fact('CAL-H24', 'PD23 p. 98 (annex: the printed last line carries over the ST/ST example): [p ⇒ q∨¬q ; s ⇒ q∨s] ⇒₁ [r ⇒ r∧p] in S⁺_{K3/K3}', () => {
    const { plus } = calcs('k3/k3');
    const s1 = step(plus, 'tm_ax', '[p ⇒ q, ¬q] ⇒₁ [⇒]', []);
    const s2 = step(plus, 'tm_or_R', '[p ⇒ q ∨ ¬q] ⇒₁ [⇒]', [s1]);
    const s3 = step(plus, 'wup', '[p ⇒ q ∨ ¬q ; s ⇒ q ∨ s] ⇒₁ [⇒]', [s2]);
    const s4 = step(plus, 'wdown', '[p ⇒ q ∨ ¬q ; s ⇒ q ∨ s] ⇒₁ [r ⇒ r ∧ p]', [s3]);
    expectConclusion(s4, plus, '[p ⇒ q ∨ ¬q ; s ⇒ q ∨ s] ⇒₁ [r ⇒ r ∧ p]');
  });

  fact('CAL-H25', 'DP22 p. 340 (annex A.2; "," read as ";"): [p∧q ⇒ p ; q ⇒ q∨s] ⇏₁ [r ⇒ r∧p] in S⁻_{ST/ST}', () => {
    const cal = calcs('st/st');
    const x = calcs('st');
    const s1 = minusAxiom(cal, x.plus, x.minus, 'ax', ['p, q ⇒ p', 'q ⇒ q, s'], 'r ⇏ p');
    expectConclusion(s1, cal.minus, '[p, q ⇒ p ; q ⇒ q, s] ⇏₁ [r ⇒ p]');
    const s2 = step(cal.minus, 'rp_and_L', '[p ∧ q ⇒ p ; q ⇒ q, s] ⇏₁ [r ⇒ p]', [s1]);
    const s3 = step(cal.minus, 'rp_or_R', '[p ∧ q ⇒ p ; q ⇒ q ∨ s] ⇏₁ [r ⇒ p]', [s2]);
    const s4 = step(cal.minus, 'rm_and_R2', '[p ∧ q ⇒ p ; q ⇒ q ∨ s] ⇏₁ [r ⇒ r ∧ p]', [s3]);
    expectConclusion(s4, cal.minus, '[p ∧ q ⇒ p ; q ⇒ q ∨ s] ⇏₁ [r ⇒ r ∧ p]');
    const g = parseIn(cal.minus, '[p ∧ q ⇒ p ; q ⇒ q ∨ s] ⇏₁ [r ⇒ r ∧ p]');
    expect(proveSxy(reg, pair(base('st'), base('st')), g).status).toBe('proved');
    // the metainference is not derivable in S⁺ (it is invalid)
    expect(proveSxy(reg, pair(base('st'), base('st')), validForm(g)).status).toBe('refuted');
  });

  fact('CAL-H26', 'PD23 p. 100: the same antisequent in S⁻_{K3/K3}', () => {
    const cal = calcs('k3/k3');
    const x = calcs('k3');
    const s1 = minusAxiom(cal, x.plus, x.minus, 'ax', ['p, q ⇒ p', 'q ⇒ q, s'], 'r ⇏ p');
    const s2 = step(cal.minus, 'rp_and_L', '[p ∧ q ⇒ p ; q ⇒ q, s] ⇏₁ [r ⇒ p]', [s1]);
    const s3 = step(cal.minus, 'rp_or_R', '[p ∧ q ⇒ p ; q ⇒ q ∨ s] ⇏₁ [r ⇒ p]', [s2]);
    const s4 = step(cal.minus, 'rm_and_R2', '[p ∧ q ⇒ p ; q ⇒ q ∨ s] ⇏₁ [r ⇒ r ∧ p]', [s3]);
    expectConclusion(s4, cal.minus, '[p ∧ q ⇒ p ; q ⇒ q ∨ s] ⇏₁ [r ⇒ r ∧ p]');
  });

  fact('CAL-H27', 'DP22 p. 341 (annex A.2, R∨⁻ rule name corrected); PD23 p. 100: [p ⇒ p∨r ; q,p ⇒ p ; p,q ⇒ p∧q] ⇏₁ [r ⇒ s∨p] in S⁻_{K3/K3} and S⁻_{ST/ST}', () => {
    for (const lg of ['k3', 'st'] as const) {
      const cal = calcs(`${lg}/${lg}`);
      const x = calcs(lg);
      expect(cal.minus.subcalculi.get(x.plus.id)).toBe(x.plus);
      const s1 = minusAxiom(cal, x.plus, x.minus, 'ax', ['p ⇒ p, r', 'q, p ⇒ p', 'p, q ⇒ q'], 'r ⇏ s, p');
      expectConclusion(s1, cal.minus, '[p ⇒ p, r ; q, p ⇒ p ; p, q ⇒ q] ⇏₁ [r ⇒ s, p]');
      const s2 = step(cal.minus, 'rp_and_R', '[p ⇒ p, r ; p, q ⇒ p ∧ q] ⇏₁ [r ⇒ s, p]', [s1]);
      const s3 = step(cal.minus, 'rp_or_R', '[p ⇒ p ∨ r ; p, q ⇒ p ∧ q] ⇏₁ [r ⇒ s, p]', [s2]);
      // Weakening Inside with the axiom q, p ⇒ p
      const s4 = weakenInside(cal, s3, x.plus, 'q, p ⇒ p');
      expectConclusion(s4, cal.minus, '[p ⇒ p ∨ r ; p, q ⇒ p ∧ q ; q, p ⇒ p] ⇏₁ [r ⇒ s, p]');
      const s5 = step(cal.minus, 'rm_or_R', '[p ⇒ p ∨ r ; p, q ⇒ p ∧ q ; q, p ⇒ p] ⇏₁ [r ⇒ s ∨ p]', [s4]);
      const goal = parseIn(cal.minus, '[p ⇒ p ∨ r ; q, p ⇒ p ; p, q ⇒ p ∧ q] ⇏₁ [r ⇒ s ∨ p]');
      expect(equalSequent(s5.conclusion, goal)).toBe(true);
      expect(proveSxy(reg, pair(base(lg), base(lg)), goal).status).toBe('proved');
    }
  });

  fact('CAL-H28', 'DP22 Def. 1.7, Thm. 4.3: a level-1 sequent with a premise globally invalid in X is valid in X/Y whatever the conclusion', () => {
    for (const x of BASES) {
      const bad = inferenceArb(false, true).filter((s) => !check(basic(x), s).valid);
      fc.assert(
        fc.property(bad, fc.array(inferenceArb(false, true), { maxLength: 1 }), inferenceArb(false, true), (b, others, c) => {
          const g = recontext(meta(1, false, [b, ...others], [c]), 'multiset');
          for (const y of BASES) {
            const r = proveSxy(reg, pair(base(x), base(y)), g);
            if (r.status !== 'proved') return false;
          }
          return true;
        }),
        { seed: FC.seed, numRuns: 25 },
      );
    }
  });
});

// ---------------------------------------------------------------- 7.3: against the semantics

describe('CAL: the calculi of level 1 against global validity (PD23 Thms. 8.2.6, 8.2.11)', () => {
  const level1 = (consts: boolean): fc.Arbitrary<Sequent> =>
    fc
      .tuple(fc.array(inferenceArb(false, consts), { maxLength: 2 }), inferenceArb(false, consts))
      .map(([p, c]) => recontext(meta(1, false, p, [c]), 'multiset'));

  /** S⁺ derives exactly the globally valid, S⁻ exactly the globally invalid metainferences. */
  function agrees(x: BaseId, y: BaseId, o: Sequent): boolean {
    const valid = check(mixed(x, y), o, { kind: 'global' }).valid;
    const spec = pair(base(x), base(y));
    const plus = proveSxy(reg, spec, o).status === 'proved';
    const minus = proveSxy(reg, spec, antiForm(o)).status === 'proved';
    return plus === valid && minus === !valid;
  }

  fact('CAL-H29', 'PD23 Thms. 8.2.6, 8.2.11 (DP22 Thms. 4.3, 4.8): in each of the 16 X/Y, S⁺ and S⁻ of level 1 decide global validity', () => {
    for (const x of BASES) {
      for (const y of BASES) {
        fc.assert(
          fc.property(level1(true), (o) => agrees(x, y, o)),
          { seed: FC.seed, numRuns: 40 },
        );
      }
    }
  });

  fact('CAL-H30', 'PD23 Teor. 3.2.6, Hecho 4.1.7: TS/ST (= ST₁) and CL validate the same metainferences of level 1', () => {
    fc.assert(
      fc.property(objectArb(1), (o) => check(mixed('ts', 'st'), o).valid === check(CL, o).valid),
      FC,
    );
  });

  fact('CAL-H32', 'PD23 Hecho 3.2.8, p. 38: ST/TS validates no metainference of level 1 (v = ½)', () => {
    fc.assert(
      fc.property(objectArb(1, true), (o) => !check(mixed('st', 'ts'), o).valid),
      FC,
    );
  });

  fact('CAL-H33', 'PD23 Hechos 4.2.2-4.2.3: the TS hierarchy validates no metainference of level 1', () => {
    fc.assert(
      fc.property(objectArb(1, true), (o) => !check(reg.semLogic('ts-hierarchy:1'), o).valid),
      FC,
    );
  });

  const lpk3 = '[⇒ q, ¬q ; q ⇒ q] ⇒₁ [⇒ q, ¬q]';
  const cut = '[a ⇒ q ; q ⇒ b] ⇒₁ [a ⇒ b]';
  const metaId = '[p ⇒ q] ⇒₁ [p ⇒ q]';
  const instance = (t: string): Sequent => parseSequent(t, reg.logic('s-plus-st').calculus.signature, 'multiset');

  fact('CAL-H35', 'PD23 Hecho 3.2.10, p. 39: Cut fails in LP/K3 on [⇒ q,¬q ; q ⇒ q] ⇒₁ [⇒ q,¬q]; S⁻_{LP/K3} derives it', () => {
    expect(check(mixed('lp', 'k3'), obj(mixed('lp', 'k3'), lpk3)).valid).toBe(false);
    const o = instance(lpk3);
    expect(agrees('lp', 'k3', o)).toBe(true);
    expect(proveSxy(reg, pair(base('lp'), base('k3')), antiForm(o)).status).toBe('proved');
    expect(proveSxy(reg, pair(base('lp'), base('k3')), o).status).toBe('refuted');
  });

  fact('CAL-H36', 'PD23 Hecho 3.2.13, p. 41: Cut fails in K3/LP locally (a = q = ½, b = 0); the calculi agree with global validity', () => {
    const l = mixed('k3', 'lp');
    expect(check(l, obj(l, cut)).valid).toBe(false);
    for (const x of BASES) for (const y of BASES) expect(agrees(x, y, instance(cut)), `${x}/${y}`).toBe(true);
  });

  fact('CAL-H37', 'PD23 Hecho 3.2.16, p. 41: Cut fails in ST/LP locally (a = 1, q = ½, b = 0); the calculi agree with global validity', () => {
    const l = mixed('st', 'lp');
    expect(check(l, obj(l, cut)).valid).toBe(false);
    for (const x of BASES) for (const y of BASES) expect(agrees(x, y, instance(cut)), `${x}/${y}`).toBe(true);
  });

  fact('CAL-H38', 'PD23 Hechos 3.2.11, 3.2.14, 3.2.17: Meta-Identity fails in LP/K3, K3/LP and ST/LP; the calculi agree with global validity', () => {
    const lpk3Id = '[⇒ p, ¬p] ⇒₁ [⇒ p, ¬p]';
    const l1 = mixed('lp', 'k3');
    expect(check(l1, obj(l1, lpk3Id)).valid).toBe(false);
    for (const [x, y] of [['k3', 'lp'], ['st', 'lp']] as const) {
      const l = mixed(x, y);
      expect(check(l, obj(l, metaId)).valid).toBe(false);
    }
    for (const t of [lpk3Id, metaId]) {
      for (const x of BASES) for (const y of BASES) expect(agrees(x, y, instance(t)), `${x}/${y}: ${t}`).toBe(true);
    }
  });

  fact('CAL-H41', 'PD23 p. 31 n. 4; CTL22 Ex. 8: every instance of Cut is globally valid in ST/ST, although the local verdict fails (1, ½, 0); S⁺_{ST/ST} derives it', () => {
    expect(check(mixed('st', 'st'), obj(mixed('st', 'st'), cut)).valid).toBe(false);
    const cutArb = fc
      .tuple(formulaArb(1), formulaArb(1), formulaArb(1), formulaArb(1), formulaArb(1))
      .map(([g, d, a, s, pi]) =>
        recontext(
          meta(1, false, [two('set', [g], [a, d]), two('set', [a, s], [pi])], [two('set', [g, s], [d, pi])]),
          'multiset',
        ),
      );
    fc.assert(
      fc.property(cutArb, (o) => proveSxy(reg, pair(base('st'), base('st')), o).status === 'proved'),
      { seed: FC.seed, numRuns: 60 },
    );
  });
});

// ---------------------------------------------------------------- 7.4: labelled calculi

describe('CAL: G3SK and G3SKω (CTL22; PD23 §8.1)', () => {
  fact('CAL-H42', 'CTL22 §3.1, PD23 Def. 8.1.1: s:P ⇒ t:P is initial; t:P ⇒ s:P is not derivable (only quasi-initial)', () => {
    expect(proof('g3sk', 's:p ⇒ t:p').rule).toBe('init_st');
    expect(status('g3sk', 't:p ⇒ s:p')).toBe('refuted');
    // the quasi-initial sequent gives the countermodel v(p) = ½
    const m = g3skCountermodel(reg, 'g3sk', seqOf('g3sk', 't:p ⇒ s:p'));
    expect(m).toEqual(val({ p: '½' }));
  });

  fact('CAL-H43', 'CTL22 Obs. 1, Facts 2, 3: ⇒ t:(p∨¬p) is derivable (s:p ⇒ t:p, R¬, R∨); ⇒ s:(p∨¬p) is not', () => {
    const p = proof('g3sk', '⇒ t:(p ∨ ¬p)');
    expect(rulesOf(p)).toEqual(new Set(['or_R', 'neg_R', 'init_st']));
    expect(status('g3sk', '⇒ s:(p ∨ ¬p)')).toBe('refuted');
  });

  fact('CAL-H44', 'CTL22 §3: s:p, s:¬p ⇒ s:q is derivable (L¬ with x = s, premise s:p ⇒ s:q, t:p); t:p, t:¬p ⇒ t:q is not', () => {
    const p = proof('g3sk', 's:p, s:¬p ⇒ s:q');
    expect(p.rule).toBe('neg_L');
    expect(p.premises[0] ? equalSequent(p.premises[0].conclusion, seqOf('g3sk', 's:p ⇒ s:q, t:p')) : false).toBe(true);
    expect(status('g3sk', 't:p, t:¬p ⇒ t:q')).toBe('refuted');
  });

  const falsifies = (id: string, text: string, v: Valuation): boolean => {
    const l = reg.logic(id);
    if (l.seqSem?.kind !== 'labelled') throw new Error('no labelled semantics');
    return !satisfiesLabelled(l.seqSem, seqOf(id, text), v);
  };

  fact('CAL-H45', 'CTL22 Ex. 2, p. 1425: t:A⊃B, t:B⊃C ⇒ t:A⊃C is not derivable (the conditional of LP is not transitive); A = 1, B = ½, C = 0', () => {
    const t = 't:(p ⊃ q), t:(q ⊃ r) ⇒ t:(p ⊃ r)';
    expect(status('g3sk', t)).toBe('refuted');
    expect(falsifies('g3sk', t, val({ p: '1', q: '½', r: '0' }))).toBe(true);
    const m = g3skCountermodel(reg, 'g3sk', seqOf('g3sk', t));
    expect(m).not.toBeNull();
    expect(falsifies('g3sk', t, m as Valuation)).toBe(true);
  });

  const tr = (label: string): string => `⇒ ${label}:((p ⇒ q), (q ⇒ r) ⇒ (p ⇒ r))`;

  fact('CAL-H46', 'CTL22 Ex. 6, p. 1438: ⊨_{tt·tt} A⇒B, B⇒C ⇒ A⇒C is derivable in G3SKω', () => {
    expect(derivable('g3sk-omega', tr('(tt)(tt)'))).toBe(true);
  });

  fact('CAL-H47', 'CTL22 Ex. 7: ⊨_{ts·st} A⇒B, B⇒C ⇒ A⇒C is derivable in G3SKω', () => {
    expect(derivable('g3sk-omega', tr('(ts)(st)'))).toBe(true);
  });

  fact('CAL-H48', 'CTL22 Ex. 8: ⊭_{st·st} A⇒B, B⇒C ⇒ A⇒C; P = 1, Q = ½, R = 0', () => {
    expect(status('g3sk-omega', tr('(st)(st)'))).toBe('refuted');
    expect(falsifies('g3sk-omega', tr('(st)(st)'), val({ p: '1', q: '½', r: '0' }))).toBe(true);
    const m = g3skCountermodel(reg, 'g3sk-omega', seqOf('g3sk-omega', tr('(st)(st)')));
    expect(m).not.toBeNull();
    expect(falsifies('g3sk-omega', tr('(st)(st)'), m as Valuation)).toBe(true);
  });

  fact('CAL-H49', 'CTL22 Fact 2, Cor. 3: no structural ts-sequent t:Γ ⇒ s:Δ is derivable in G3SK', () => {
    fc.assert(
      fc.property(inferenceArb(), (s) => {
        if (s.fmt !== 'two') return true;
        const l = reg.logic('ts-g3sk');
        const goal = encodeObject(reg, l.encode as NonNullable<typeof l.encode>, s, 'multiset');
        return statusOf('ts-g3sk', goal) === 'refuted';
      }),
      { seed: FC.seed, numRuns: 60 },
    );
  });

  fact('CAL-H50', 'CTL22 Fact 1, Cor. 2; PD23 Fact 3.1.8: s:Γ ⇒ t:Δ is derivable iff Γ ⇒ Δ is classically valid (ST = CL; no constant for ½)', () => {
    fc.assert(
      fc.property(inferenceArb(), (s) => {
        if (s.fmt !== 'two') return true;
        const l = reg.logic('st-g3sk');
        const goal = encodeObject(reg, l.encode as NonNullable<typeof l.encode>, s, 'multiset');
        return statusOf('st-g3sk', goal) === 'proved' === check(CL, s).valid;
      }),
      { seed: FC.seed, numRuns: 80 },
    );
  });

  /**
   * The (meta)inference `o` as the sequent `⇒ ℓ:(Π ⇒ Σ)` of the omega calculus `id`, with ℓ the
   * label of the standard of its hierarchy (D22); null for the objects that have no encoding
   * (an empty metainference `[] ⇒ₖ []` carries no depth).
   */
  const encodedIn = (id: string, o: Sequent): Sequent | null => {
    const l = reg.logic(id);
    try {
      return encodeObject(reg, l.encode as NonNullable<typeof l.encode>, o, 'multiset');
    } catch (e) {
      if (e instanceof EncodeError) return null;
      throw e;
    }
  };
  const goalDerivable = (id: string, o: Sequent): boolean | null => {
    const g = encodedIn(id, o);
    return g === null ? null : statusOf(id, g) === 'proved';
  };
  /** The calculus agrees with a semantic logic on the objects it can encode. */
  const agreesWith = (id: string, level: number, runs: number, sem: (o: Sequent) => boolean): void =>
    fc.assert(
      fc.property(objectArb(level), (o) => {
        const d = goalDerivable(id, o);
        return d === null || d === sem(o);
      }),
      { seed: FC.seed, numRuns: runs },
    );
  /** No object that the calculus can encode is derivable. */
  const derivesNone = (id: string, level: number, runs: number): void =>
    fc.assert(
      fc.property(objectArb(level, true), (o) => goalDerivable(id, o) !== true),
      { seed: FC.seed, numRuns: runs },
    );

  fact('CAL-H51', 'CTL22 Facts 6, 7; PD23 Facts 8.1.3, 8.1.4: ⊨_{tₙ} coincides with CL on n-inferences; no structural n-inference is s_n-valid', () => {
    for (const level of [0, 1, 2]) {
      agreesWith('g3sk-omega', level, level === 2 ? 25 : 40, (o) => check(CL, o).valid);
      derivesNone('ts-g3sk-omega', level, level === 2 ? 25 : 40);
    }
  });

  fact('CAL-H52', 'CTL22 Def. 2, Fact 4, §5; BPS20 Lemma 4.15 (the descent as data, P4.1b): the translations lower-ctl22 and lower-bps20 exist as documents; an object holds in g3c-omega iff its lowering holds in G3cp (Def. 5, Thm. 5, Cor. 8 of CTL22 on SK labels are not in the sheet)', () => {
    const ctl = reg.translation('lower-ctl22');
    const bps = reg.translation('lower-bps20');
    expect(ctl.spec).toEqual({ type: 'descent', empty: 'constants', steps: 'full' });
    expect(bps.spec).toEqual({ type: 'descent', empty: 'negate', steps: 1 });
    expect(reg.logic('g3c-omega').bridges.map((b) => [b.translation, b.target])).toEqual([['lower-ctl22', 'g3cp']]);
    // Cut of level 1 lowers to ⊤ ⊃ p, p ⊃ ⊥ / ⊤ ⊃ ⊥ and is classically valid; ST (g3sk-omega with st labels) rejects it
    expect(derivable('g3c-omega', '⇒ (ss)(ss):((⇒ p), (p ⇒) ⇒ (⇒))')).toBe(true);
    expect(status('g3sk-omega', '⇒ (st)(st):((⇒ p), (p ⇒) ⇒ (⇒))')).toBe('refuted');
  });

  fact('CAL-H53', 'CTL22 p. 1429, n. 13; PD23 p. 92: with a constant λ for ½, Cut_st is not admissible: ⇒ t:λ and s:λ ⇒ are derivable, ⇒ is not', () => {
    expect(derivable('g3sk-half', '⇒ t:½')).toBe(true);
    expect(derivable('g3sk-half', 's:½ ⇒')).toBe(true);
    // Cut_st (Γ ⇒ Δ, t:A ; s:A, Γ' ⇒ Δ' / Γ,Γ' ⇒ Δ,Δ') would turn them into the empty sequent
    expect(statusOf('g3sk-half', labelled('multiset', [], []))).toBe('refuted');
  });

  fact('SEM-H-48', 'PD23 Facts 8.1.3, 8.1.4, p. 93: G3SK captures the metainferences valid in the n-th member of the ST hierarchy; no structural n-inference is derivable for the TS hierarchy', () => {
    for (const level of [0, 1, 2]) {
      agreesWith('g3sk-omega', level, 20, (o) => check(reg.semLogic(`st-hierarchy:${level}`), o).valid);
      derivesNone('ts-g3sk-omega', level, 20);
    }
  });
});

function printGoal(goal: Sequent, id: string): string {
  return printSequent(goal, reg.logic(id).calculus.signature, 'unicode');
}

// ---------------------------------------------------------------- 7.5: three sides

describe('CAL: 3SK (TB25 §4.5; R12)', () => {
  const sigOf = (id: string) => reg.logic(id).calculus.signature;
  const encoded = (id: string, text: string): string => {
    const l = reg.logic(id);
    const s = parseSequent(text, sigOf(id), 'set');
    return printGoal(encodeObject(reg, l.encode as NonNullable<typeof l.encode>, s, 'set'), id);
  };

  fact('CAL-H54', 'TB25 Def. 4.5.5: p ⊨_ST p iff p | p | p is derivable in 3SK (axiom Id)', () => {
    expect(encoded('st-3sk', 'p ⇒ p')).toBe('p | p | p');
    expect(proof('3sk', 'p | p | p').rule).toBe('id');
    expect(derivable('st-3sk', encoded('st-3sk', 'p ⇒ p'))).toBe(true);
  });

  fact('CAL-H55', 'TB25 Def. 4.5.5; PD23 Fact 3.1.7: p ⊨_TS p iff p | ∅ | p is derivable: it is not (v(p) = ½ falsifies it; 3SK is sound)', () => {
    const t = encoded('ts-3sk', 'p ⇒ p');
    expect(derivable('ts-3sk', t)).toBe(false);
    const l = reg.logic('ts-3sk');
    if (l.seqSem === undefined) throw new Error('no semantics');
    const v = checkSequentSem(l.seqSem, seqOf('ts-3sk', t));
    expect(v.valid).toBe(false);
    if (!v.valid && v.counterexample.kind === 'valuation') {
      expect(v.counterexample.v).toEqual(val({ p: '½' }));
    }
  });

  fact('CAL-H56', 'TB25 Defs. 4.5.4-4.5.5: p,¬p ⊨_K3 q iff p,¬p | p,¬p | q is derivable: p|p|p →1W →½¬ →0¬', () => {
    const calc = reg.logic('3sk').calculus;
    const id = step(calc, 'id', 'p | p | p', []);
    const w = step(calc, 'W1', 'p | p | p, q', [id]);
    const h = step(calc, 'neg_h', 'p | p, ¬p | p, q', [w]);
    const z = step(calc, 'neg_0', 'p, ¬p | p, ¬p | q', [h]);
    expect(equalSequent(z.conclusion, seqOf('k3-3sk', 'p, ¬p | p, ¬p | q'))).toBe(true);
    expect(encoded('k3-3sk', 'p, ¬p ⇒ q')).toBe('p, ¬p | p, ¬p | q');
    expect(derivable('k3-3sk', 'p, ¬p | p, ¬p | q')).toBe(true);
  });

  fact('CAL-H57', 'TB25 Defs. 4.5.4-4.5.5: p,¬p ⊨_LP q iff p,¬p | q | q is derivable: it is not (v(p) = ½, v(q) = 0)', () => {
    const t = encoded('lp-3sk', 'p, ¬p ⇒ q');
    expect(t).toBe('p, ¬p | q | q');
    expect(derivable('lp-3sk', t)).toBe(false);
    const l = reg.logic('lp-3sk');
    if (l.seqSem === undefined) throw new Error('no semantics');
    const v = checkSequentSem(l.seqSem, seqOf('lp-3sk', t));
    expect(v.valid).toBe(false);
    if (!v.valid && v.counterexample.kind === 'valuation') {
      expect(v.counterexample.v).toEqual(val({ p: '½', q: '0' }));
    }
  });

  // CAL-H58 and CAL-H59 (R12 Facts 4.2 and 4.4) are facts of the truth predicate: tests/facts/truth.facts.test.ts
});

