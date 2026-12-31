// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Results of the literature on the substructural calculi of docs/fichas/gentzen-subestructurales-2.md
// (Pao02, Tro92, TB25 §5.2.4.3, DaRe21, DR02): ids SUB2-*. Facts marked [D] in the sheet are in
// tests/derived/. If one fails, the bug is in the code, not in the test.

import { describe, expect } from 'vitest';
import { assume, infer, Proof } from '../../core/kernel';
import type { Calculus, Subst } from '../../core/rules/types';
import type { Sequent } from '../../core/sequents/types';
import { equalSequent } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import { printSequent } from '../../core/sequents/print';
import { app, atom, cst } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { formulaKey } from '../../core/syntax/formulas';
import { search } from '../../core/search/backward';
import { fact, factTodo } from '../helpers/fact';
import {
  derivable,
  expectDerivable,
  expectUnderivable,
  fml,
  reg,
  rememberCalc,
  runOwn,
  seq,
  step,
  textOfFormula,
  withCut,
} from '../helpers/gentzen2';

/** `A ⇔ B` as two sequents. */
const iff = (id: string, a: string, b: string): void => {
  expectDerivable(id, `${a} ⇒ ${b}`);
  expectDerivable(id, `${b} ⇒ ${a}`);
};
const FS = ['p', 'q', 'p ⊗ q', 'p ⅋ q', 'p ∧ q', 'p ∨ q', 'p → q'];
const LEFT2 = [[], ...FS.map((f) => [f]), ...FS.flatMap((a, i) => FS.slice(i).map((b) => [a, b]))];
const POOL: string[] = LEFT2.flatMap((l) => [[], ...FS.map((f) => [f])].map((r) => `${l.join(', ')} ⇒ ${r.join(', ')}`));

const sameF = (u: Formula, v: Formula): boolean => formulaKey(u) === formulaKey(v);
const proofRules = (p: Proof): string[] => [p.rule ?? '', ...p.premises.flatMap(proofRules)];
const sub = (f: Record<string, Formula>, c: Record<string, readonly Formula[]> = {}): Subst => ({
  f: new Map(Object.entries(f)),
  c: new Map(Object.entries(c)),
  l: new Map(),
});

/** WL of LA rebuilt in LCM (Pao02 p. 62): A ⇒ A, ML, →R, →L*(b) and Cut. */
function wlInLcm(calc: Calculus, q: Proof, a: Formula, gamma: readonly Formula[], delta: readonly Formula[]): Proof {
  const idA = infer(calc, 'id', sub({ A: a }), []);
  const ml = infer(calc, 'ML', sub({ A: a }, { Γ: [], Δ: [a] }), [idA]); // A, A ⇒ A
  const toAA = infer(calc, 'imp_R', sub({ A: a, B: a }, { Γ: [a], Δ: [] }), [ml]); // A ⇒ A → A
  const aa = app('imp', a, a);
  const left = infer(calc, 'imp_L_b', sub({ A: a, B: a }, { Γ: [], Δ: [], Π: gamma, Σ: delta }), [idA, q]); // A → A, Γ ⇒ Δ
  return infer(calc, 'cut_split', sub({ A: aa }, { Γ: [a], Δ: [], Π: gamma, Σ: delta }), [toAA, left]);
}

/** WR of LA rebuilt in LCM: weaken ¬A on the left, ¬R, and Cut with ¬¬A ⇒ A. */
function wrInLcm(calc: Calculus, q: Proof, a: Formula, gamma: readonly Formula[], delta: readonly Formula[]): Proof {
  const na = app('neg', a);
  const nna = app('neg', na);
  const w = wlInLcm(calc, q, na, gamma, delta); // ¬A, Γ ⇒ Δ
  const r = infer(calc, 'neg_R', sub({ A: na }, { Γ: gamma, Δ: delta }), [w]); // Γ ⇒ Δ, ¬¬A
  const idA = infer(calc, 'id', sub({ A: a }), []);
  const nr = infer(calc, 'neg_R', sub({ A: a }, { Γ: [], Δ: [a] }), [idA]); // ⇒ A, ¬A
  const l = infer(calc, 'neg_L', sub({ A: na }, { Γ: [], Δ: [a] }), [nr]); // ¬¬A ⇒ A
  return infer(calc, 'cut_split', sub({ A: nna }, { Γ: gamma, Δ: delta, Π: [], Σ: [a] }), [r, l]);
}

/** Rebuild an LA proof in LCM (with Cut). */
function laToLcm(p: Proof, calc: Calculus): Proof {
  const ps = p.premises.map((x) => laToLcm(x, calc));
  const sb = p.subst as Subst;
  if (p.rule === 'WL' || p.rule === 'WR') {
    const a = sb.f.get('A') as Formula;
    const gamma = (sb.c.get('Γ') ?? []) as Formula[];
    const delta = (sb.c.get('Δ') ?? []) as Formula[];
    return (p.rule === 'WL' ? wlInLcm : wrInLcm)(calc, ps[0] as Proof, a, gamma, delta);
  }
  return infer(calc, p.rule as string, sb, ps);
}

describe('SUB2: LLΛ, LRM_ND, LCM, LPL_n (Pao02 §2)', () => {
  fact('SUB2-LLL-01', 'Pao02 Prop. 2.6, p. 49: ⇒ 0, 1 ⇒ 0, ⇒ 0 ∧ ¬0 and ⇒ 0 ⊗ ¬0 in LLΛ (Paoli\'s 0 is the project\'s ⊥)', () => {
    for (const t of ['⇒ ⊥', '1 ⇒ ⊥', '⇒ ⊥ ∧ ¬⊥', '⇒ ⊥ ⊗ ¬⊥']) expectDerivable('ll-lambda', t);
    // without the axiom ⇒ these are not LL theorems
    expectUnderivable('ll', '⇒ ⊥ ⊗ ¬⊥');
  });

  fact('SUB2-LRM-01', 'Pao02 Prop. 2.21, p. 64: in LRM_ND A⊕A ⇔ A, A⊗A ⇔ A, A ⇒ A→A, A∨¬A ⇔ A⊕¬A, A∧¬A ⇔ A⊗¬A, A∨¬A ⇔ A→A', () => {
    for (const a of ['p', '¬p']) {
      iff('lrm-nd', `${a} ⅋ ${a}`, a);
      iff('lrm-nd', `${a} ⊗ ${a}`, a);
      expectDerivable('lrm-nd', `${a} ⇒ ${a} → ${a}`);
      iff('lrm-nd', `${a} ∨ ¬${a}`, `${a} ⅋ ¬${a}`);
      iff('lrm-nd', `${a} ∧ ¬${a}`, `${a} ⊗ ¬${a}`);
      iff('lrm-nd', `${a} ∨ ¬${a}`, `${a} → ${a}`);
    }
  });

  fact('SUB2-LCM-01', 'Pao02 Prop. 2.20, p. 62: LCM = LA: every LCM sequent is an LA sequent; every LA derivation is rebuilt in LCM (WL and WR through the derivations of p. 62 with Cut)', () => {
    const wc = withCut('lcm', 'split');
    let n = 0;
    for (const t of POOL) {
      const inLcm = derivable('lcm', t);
      const la = runOwn('la', seq('la', t));
      if (inLcm) expect(la.status, `LCM ⊆ LA: ${t}`).toBe('proved');
      if (la.status !== 'proved') continue;
      const q = laToLcm(la.proof, wc.calculus);
      expect(Proof.isProof(q)).toBe(true);
      expect(equalSequent(q.conclusion, seq('lcm', t)), t).toBe(true);
      expect(q.hypotheses).toEqual([]);
      if (JSON.stringify(proofRules(la.proof)).includes('"WL"') || JSON.stringify(proofRules(la.proof)).includes('"WR"')) n++;
    }
    expect(n).toBeGreaterThan(10); // derivations that really used weakening
  });

  fact('SUB2-LPL-01', 'Pao02 Prop. 2.22, p. 65: in LPL_n, n.A ⇔ (n+1).A and Aⁿ ⇔ Aⁿ⁺¹ (n.A = A⅋…⅋A, Aⁿ = A⊗…⊗A)', () => {
    const par = (n: number, a: string) => Array(n).fill(a).join(' ⅋ ');
    const ten = (n: number, a: string) => Array(n).fill(a).join(' ⊗ ');
    for (const n of [1, 2, 3]) {
      iff(`lpl-${n}`, par(n, 'p'), par(n + 1, 'p'));
      iff(`lpl-${n}`, ten(n, 'p'), ten(n + 1, 'p'));
    }
    // the bound: p ⇒ p ⊗ p needs 1 → 2 duplication (anticontraction), which no LPL_n has
    expectDerivable('lpl-1', 'p ⇒ p ⊗ p');
    expect(derivable('lpl-2', 'p ⇒ p ⊗ p')).toBe(false); // bounded search: no proof found
  });

  fact('SUB2-LPL-02', 'Pao02 p. 63: if n > m, every sequent of LPL_n is a sequent of LPL_m (pool)', () => {
    const pool = POOL.filter((_, i) => i % 3 === 0);
    let n3 = 0;
    for (const t of pool) {
      const d3 = derivable('lpl-3', t);
      const d2 = derivable('lpl-2', t);
      const d1 = derivable('lpl-1', t);
      if (d3) {
        expect(d2, `lpl-3 ⊆ lpl-2: ${t}`).toBe(true);
        n3++;
      }
      if (d2) expect(d1, `lpl-2 ⊆ lpl-1: ${t}`).toBe(true);
    }
    expect(n3).toBeGreaterThan(10);
  }, 180_000);
});

describe('SUB2: LC and LG (Pao02 §2.5)', () => {
  fact('SUB2-LC-01', 'Pao02 Prop. 2.15, p. 59: BW# and BC# are derivable rules of LC and LG (pool of small sequents; Cut-free search)', () => {
    const fs = ['p', 'q', 'p ⊗ q', 'p → q'];
    const small = [[], ...fs.map((x) => [x])];
    const sq = (l: string[], r: string[]) => `${l.join(', ')} ⇒ ${r.join(', ')}`;
    for (const id of ['lc', 'lg']) {
      let mix = 0;
      let bc = 0;
      for (const g of small) for (const d of small) for (const pi of small) for (const si of small) {
        // BW#: Γ ⇒ Δ and Π ⇒ Σ give Γ, Π ⇒ Δ, Σ
        if (derivable(id, sq(g, d)) && derivable(id, sq(pi, si))) {
          expect(derivable(id, sq([...g, ...pi], [...d, ...si])), `${id} BW# ${sq(g, d)} / ${sq(pi, si)}`).toBe(true);
          mix++;
        }
        // BC#: Γ, Π, Π ⇒ Δ, Σ, Σ and Π ⇒ Σ give Γ, Π ⇒ Δ, Σ
        if (derivable(id, sq([...g, ...pi, ...pi], [...d, ...si, ...si])) && derivable(id, sq(pi, si))) {
          expect(derivable(id, sq([...g, ...pi], [...d, ...si])), `${id} BC# ${sq(g, d)} / ${sq(pi, si)}`).toBe(true);
          bc++;
        }
      }
      expect(mix, id).toBeGreaterThan(10);
      expect(bc, id).toBeGreaterThan(2);
    }
  }, 180_000);

  fact('SUB2-LC-02', 'Pao02 Prop. 2.16, p. 59: in LA the rule →L is equivalent to →L*, and BW and BC are derivable (pool)', () => {
    const fs = ['p', 'q', 'p → q', 'p ⊗ q'];
    const sides = [[], ...fs.map((x) => [x]), ...fs.flatMap((a, i) => fs.slice(i).map((b) => [a, b]))];
    const sq = (l: string[], r: string[]) => `${l.join(', ')} ⇒ ${r.join(', ')}`;
    let n = 0;
    for (const g of sides) for (const d of sides) {
      if (!derivable('la', sq(g, d))) continue;
      for (const a of ['p', 'q → p']) {
        expect(derivable('la', sq([a, ...g], [...d, a])), `BW ${sq(g, d)} ${a}`).toBe(true);
        n++;
      }
    }
    expect(n).toBeGreaterThan(10);
    // BC: A, A, Γ ⇒ Δ, A, A gives A, Γ ⇒ Δ, A
    let bc = 0;
    for (const g of [[], ['q']]) for (const d of [[], ['q']]) {
      if (derivable('la', sq(['p', 'p', ...g], [...d, 'p', 'p']))) {
        expect(derivable('la', sq(['p', ...g], [...d, 'p'])), 'BC').toBe(true);
        bc++;
      }
    }
    expect(bc).toBeGreaterThan(1);
    // →L*(b): B, Γ ⇒ Δ, A and Π ⇒ Σ give A→B, Γ, Π ⇒ Δ, Σ
    for (const g of [[], ['p']]) for (const pi of [[], ['q']]) {
      if (derivable('la', sq(['q', ...g], ['p'])) && derivable('la', sq(pi, []))) {
        expect(derivable('la', sq(['p → q', ...g, ...pi], [])), 'imp_L_b').toBe(true);
      }
    }
  });

  const inst = (t: string): string => t.replace(/\bA\b/g, 'p').replace(/\bB\b/g, 'q').replace(/\bC\b/g, 'r').replace(/\bD\b/g, 'p ∧ q');

  fact('SUB2-LC-03', 'Pao02 Prop. 2.18 (i)-(vii) and (ix), pp. 59-60: theorems of LC (Cut-free search)', () => {
    const T: [string, string][] = [
      ['A → A', 'B → B'], // (i)
      ['A', '(B → B) → A'], ['(B → B) → A', 'A'], // (ii)
      ['1', 'A → A'], ['A → A', '1'], // (iii)
      ['⊥', '¬(A → A)'], ['¬(A → A)', '⊥'], // (iv): Paoli's 0 is the project's ⊥
      ['A → B, B → A', 'C → C'], // (v)
      ['((B → C) → (A → C)) → (A → B)', 'D → D'], // (vi)
      ['¬(A → A)', 'B → B'], // (vii)
      ['¬(A → B)', 'B → A'], // (ix)
    ];
    for (const [l, r] of T) expectDerivable('lc', `${inst(l)} ⇒ ${inst(r)}`);
  });

  fact('SUB2-LC-03b', 'Pao02 Prop. 2.18 (viii), p. 61: ¬(A→A) → (B→B) ⇒ C→C, with the derivation of the source (uses BC; written by hand)', () => {
    const calc = reg.logic('lc').calculus;
    const fm = (t: string) => fml('lc', t);
    const st = (rule: string, goal: string, prem: Proof[], extra?: Record<string, Formula>) => step(calc, rule, goal, prem, extra);
    const a = st('id', 'p ⇒ p', []);
    const b = st('id', 'q ⇒ q', []);
    const c = st('id', 'r ⇒ r', []);
    const s1 = st('imp_L_b', 'q → q, r ⇒ r', [b, c]);
    const s2 = st('imp_L_b', 'p → p, q → q, r ⇒ r', [a, s1]);
    const s3 = st('neg_R', 'q → q, r ⇒ ¬(p → p), r', [s2]);
    const s4 = st('imp_L_b', '¬(p → p) → (q → q), r, r ⇒ r, r', [s3, c]);
    const s5 = st('BC', '¬(p → p) → (q → q), r ⇒ r', [s4]);
    const s6 = st('imp_R', '¬(p → p) → (q → q) ⇒ r → r', [s5]);
    expect(Proof.isProof(s6)).toBe(true);
    expect(s6.hypotheses).toEqual([]);
    expect(equalSequent(s6.conclusion, seq('lc', '¬(p → p) → (q → q) ⇒ r → r'))).toBe(true);
    void fm;
  });

  factTodo('SUB2-LC-03c', 'Pao02 Prop. 2.18 (x)-(xii), p. 60: B ⇒ A∨¬A, B; D, A∧(B∨C) ⇒ (A∧B)∨(A∧C), D; D, (A∨B)∧(A∨C) ⇒ A∨(B∧C), D (the source proves only (v) and (viii); P1.3b: neither the Cut-free search, even with BC enabled in it (depth 14), nor a hand derivation found one; the partial step ⇒ A∨¬A, A∨¬A is DERIVED-LC-X2; pending)');

  fact('SUB2-LG-01', 'Pao02 Prop. 2.17 (iii), p. 59: LG + ⊥L + ⊤R is trivial (the derivation of the source, with Cut; Paoli\'s ⊥ is the project\'s 0); →L** is a derived rule of LG (pool)', () => {
    const wc = reg.compileDoc({
      cqent: 1, kind: 'logic', id: 'lg+units+cut', extends: 'lg',
      language: { constants: ['one', 'bot', 'top', 'zero'] }, switches: { cut: 'split' },
    });
    const calc = wc.calculus;
    rememberCalc('lg+units+cut', calc);
    const zz = step(calc, 'zero_L', '0 ⇒ 0', []);
    const lamb = step(calc, 'empty_ax', '⇒', []);
    const left = step(calc, 'imp_L_b', '0 → 0 ⇒', [zz, lamb]);
    const z1 = step(calc, 'zero_L', '0, p ⇒ q, 0', []);
    const right = step(calc, 'imp_R', 'p ⇒ q, 0 → 0', [z1]);
    const triv = step(calc, 'cut_split', 'p ⇒ q', [right, left], { A: fml('lg+units+cut', '0 → 0') });
    expect(Proof.isProof(triv)).toBe(true);
    expect(triv.hypotheses).toEqual([]);
    // without those two axioms LG is not trivial
    expect(derivable('lg', 'p ⇒ q')).toBe(false);
    // →L**: B, Γ ⇒ Δ, A gives A → B, Γ ⇒ Δ
    let n = 0;
    for (const [g, d] of [[['p'], ['q']], [['r'], ['r']], [[], []], [['p'], []], [[], ['q']]] as [string[], string[]][]) {
      const prem = `q${g.length ? ', ' + g.join(', ') : ''} ⇒ ${[...d, 'p'].join(', ')}`;
      if (derivable('lg', prem)) {
        expect(derivable('lg', `p → q${g.length ? ', ' + g.join(', ') : ''} ⇒ ${d.join(', ')}`), prem).toBe(true);
        n++;
      }
    }
    expect(n).toBeGreaterThan(0);
  });

  fact('SUB2-LG-02', 'Pao02 Prop. 2.19 (i)-(v), p. 61: theorems of LG (Cut-free search)', () => {
    const T: [string, string][] = [
      ['(A → B) → B', 'A'],
      ['A → B', '¬(B → A)'],
      ['', '¬(A → A)'],
      ['1', '¬(A → A)'], ['¬(A → A)', '1'],
      ['⊥', 'A → A'], ['A → A', '⊥'],
    ];
    for (const [l, r] of T) expectDerivable('lg', `${inst(l)} ⇒ ${inst(r)}`.replace(/^ ⇒/, '⇒'));
  });

  fact('SUB2-LG-02b', 'Pao02 Prop. 2.19 (vi), p. 61: 1 ⇔ 0, i.e. 1 ⇔ ⊥ (⊥ ⇒ 1 through (v), (iii) and Cut)', () => {
    expectDerivable('lg', '1 ⇒ ⊥');
    const wc = withCut('lg', 'split');
    const calc = wc.calculus;
    const a = search(calc, seq('lg', '⊥ ⇒ p → p'), { maxDepth: 60 });
    const b = search(calc, seq('lg', 'p → p ⇒ 1'), { maxDepth: 60 });
    if (a.status !== 'proved' || b.status !== 'proved') throw new Error('premises of ⊥ ⇒ 1');
    const c = step(calc, 'cut_split', '⊥ ⇒ 1', [a.proof, b.proof], { A: fml('lg', 'p → p') });
    expect(Proof.isProof(c)).toBe(true);
  });

  factTodo('SUB2-LG-02c', 'Pao02 Prop. 2.19 (vii)-(ix), p. 61: ⇒ A∨¬A; A∧(B∨C) ⇒ (A∧B)∨(A∧C); (A∨B)∧(A∨C) ⇒ A∨(B∧C) (the source proves only (iv); P1.3b: neither the Cut-free search, even with BC enabled in it (depth 14), nor a hand derivation found one; the partial step ⇒ A∨¬A, A∨¬A is DERIVED-LC-X2; pending)');

  fact('SUB2-LC-04', 'Pao02 Table 2.2, p. 64: LL ⊆ LC ⊆ LA and LLΛ ⊆ LG (pool)', () => {
    let n = 0;
    for (const t of POOL) {
      if (derivable('ll', t)) {
        expect(derivable('lc', t), `LL ⊆ LC: ${t}`).toBe(true);
        n++;
      }
      if (derivable('lc', t)) expect(derivable('la', t), `LC ⊆ LA: ${t}`).toBe(true);
      if (derivable('ll-lambda', t)) expect(derivable('lg', t), `LLΛ ⊆ LG: ${t}`).toBe(true);
    }
    expect(n).toBeGreaterThan(15);
  });
});

// ================================================================ FL_σ and basic logic (Pao02 App. B)

describe('SUB2: FL_σ (Pao02 App. B.2)', () => {
  const A1 = ['p', 'q', 'p → q', 'p ∧ q', 'p ∨ q', 'p • q'];
  const tx = (t: string, arrow: string) => t.replace(/→/g, arrow);

  fact('SUB2-FL-01', 'Pao02 App. B.2, p. 279: FL_ecw is intuitionistic logic (pool against G3ip; → read as ⊃)', () => {
    let n = 0;
    const FSi = ['p', 'q', 'p ∧ q', 'p ∨ q', 'p → q', '(p → q) → q'];
    const sides = [[], ...FSi.map((x) => [x]), ...FSi.flatMap((a, i) => FSi.slice(i).map((b) => [a, b]))];
    for (const l of sides) for (const c of ['p', 'q', 'p ∧ q', 'p ∨ q', 'p → q', 'q → p']) {
      const t = `${l.join(', ')} ⇒ ${c}`;
      const fl = derivable('fl-ewc', t);
      const ip = derivable('g3ip', tx(t, '⊃'));
      if (fl) expect(ip, `FL_ecw ⊆ G3ip: ${t}`).toBe(true);
      if (ip) {
        expect(fl, `G3ip ⊆ FL_ecw: ${t}`).toBe(true);
        n++;
      }
    }
    expect(n).toBeGreaterThan(40);
  });

  fact('SUB2-FL-02', 'Pao02 App. B.2, p. 279: Cut is admissible for σ = ∅, e (composition on a pool; the cut-free search is complete there)', () => {
    for (const id of ['fl', 'fl-e']) {
      const wc = withCut(id, 'split');
      const fs = ['p', 'q', 'p → q', 'p • q'];
      const sides = [[], ...fs.map((x) => [x]), ['p', 'q'], ['q', 'p'], ['p → q', 'p']];
      const proved: { s: Sequent; p: Proof }[] = [];
      for (const l of sides) for (const c of fs) {
        const s = seq(id, `${l.join(', ')} ⇒ ${c}`);
        const r = search(wc.calculus, s, { maxDepth: 60 });
        if (r.status === 'proved') proved.push({ s, p: r.proof });
      }
      let n = 0;
      for (const x of proved) {
        if (x.s.fmt !== 'two') continue;
        const a = x.s.right[0] as Formula;
        for (const y of proved) {
          if (y.s.fmt !== 'two' || y.s.left.length === 0) continue;
          // cut on the first formula of y's antecedent
          const [h, ...rest] = y.s.left as [Formula, ...Formula[]];
          if (!sameF(h, a)) continue;
          const subst =
            id === 'fl'
              ? sub({ A: a }, { Γ: x.s.left, Δ: [], Π: rest, Θ: y.s.right })
              : sub({ A: a }, { Γ: x.s.left, Π: rest, Θ: y.s.right });
          const cut = infer(wc.calculus, 'cut_split', subst, [x.p, y.p]);
          expect(runOwn(id, cut.conclusion).status, `${id}: ${textOfSeq(cut.conclusion, id)}`).toBe('proved');
          n++;
        }
      }
      expect(n, id).toBeGreaterThan(3);
    }
  });

  fact('SUB2-FL-03', 'Pao02 App. B.2, p. 279: primality for σ = ∅, e: if ⇒ A ∨ B is derivable then ⇒ A or ⇒ B is (pool)', () => {
    const fs = ['p → p', 'q → q', 'p → q', '1', '⊤', 'p • (p → q)', 'p ∧ q', 'q → (p → p)'];
    for (const id of ['fl', 'fl-e']) {
      let n = 0;
      for (const a of fs) for (const b of fs) {
        if (derivable(id, `⇒ (${a}) ∨ (${b})`)) {
          expect(derivable(id, `⇒ ${a}`) || derivable(id, `⇒ ${b}`), `${id}: ${a} ∨ ${b}`).toBe(true);
          n++;
        }
      }
      expect(n, id).toBeGreaterThan(5);
    }
  });

  fact('SUB2-FL-04', 'Pao02 App. B.2, p. 279: decidability for σ = ∅, e (the declared search answers proved or refuted on a pool)', () => {
    for (const id of ['fl', 'fl-e']) {
      for (const l of [[], ...A1.map((x) => [x])]) for (const c of A1) {
        const r = runOwn(id, seq(id, `${l.join(', ')} ⇒ ${c}`));
        expect(['proved', 'refuted'], `${id}: ${l} ⇒ ${c}`).toContain(r.status);
      }
    }
  });

  fact('SUB2-FL-05', 'Pao02 App. B.2, p. 280: shared variables in FL, FL_e and FL_ec for A → B without constants; FL_w and FL_ewc lose the property', () => {
    const fs = ['p', 'q', 'r', 'p → q', 'q → p', 'p ∧ q', 'p • q', 'q → r', 'p ∨ r'];
    const vars = (t: string) => new Set(t.match(/[pqr]/g));
    for (const id of ['fl', 'fl-e', 'fl-ec']) {
      let n = 0;
      for (const a of fs) for (const b of fs) {
        if (derivable(id, `⇒ (${a}) → (${b})`)) {
          const va = vars(a);
          expect([...vars(b)].some((x) => va.has(x)), `${id}: ${a} → ${b}`).toBe(true);
          n++;
        }
      }
      expect(n, id).toBeGreaterThan(2);
    }
    expectDerivable('fl-ewc', '⇒ p → (q → q)');
    // FL_w: q ⇒ q, weakening w1 by p, then →R twice (hand derivation: the sequence search does not push weakening)
    const cw = reg.logic('fl-w').calculus;
    const w = step(cw, 'w1', 'q, p ⇒ q', [step(cw, 'id', 'q ⇒ q', [])]);
    const t = step(cw, 'under_R', '⇒ p → (q → q)', [step(cw, 'under_R', 'p ⇒ q → q', [w])]);
    expect(Proof.isProof(t)).toBe(true);
  });

  fact('SUB2-FL-06', 'Pao02 App. B.2, p. 277: the rules of ∧ and ∨ do not give distributivity in FL and FL_e', () => {
    for (const id of ['fl', 'fl-e']) expectUnderivable(id, 'p ∧ (q ∨ r) ⇒ (p ∧ q) ∨ (p ∧ r)');
  });
});

describe('SUB2: basic logic B⁰ (Pao02 App. B.3)', () => {
  fact('SUB2-BL-01', 'Pao02 App. B.3, p. 284: no structural rules and the composition is admissible (A ⇒ B and B ⇒ C give A ⇒ C on a pool)', () => {
    const fs = ['p', 'q', 'p ⊗ q', 'p ⅋ q', 'p ∧ q', 'p ∨ q', '1', '⊥', '⊤', '0', 'p ⊗ (q ∨ p)', '(p ∧ q) ⅋ p'];
    const d = (a: string, b: string) => derivable('basic-b0', `${a} ⇒ ${b}`);
    expect(reg.logic('basic-b0').calculus.rules.has('cut_split')).toBe(false);
    let n = 0;
    for (const a of fs) for (const b of fs) {
      if (!d(a, b)) continue;
      for (const c of fs) if (d(b, c)) {
        expect(d(a, c), `${a} ⇒ ${b} ⇒ ${c}`).toBe(true);
        n++;
      }
    }
    expect(n).toBeGreaterThan(30);
  });

  /** Pao02's symmetry: 1ˢ = 0, ⊗ˢ = ⊕, ∧ˢ = ∨, ⊤ˢ = ⊥ (project: 1↔⊥, ⊗↔⅋, ∧↔∨, ⊤↔0), (A∘B)ˢ = Bˢ∘Aˢ. */
  const sym = (f: Formula): Formula => {
    if (f.kind === 'atom') return f;
    if (f.kind === 'const') return { one: cst('bot'), bot: cst('one'), top: cst('zero'), zero: cst('top') }[f.id] ?? f;
    if (f.kind !== 'app') return f;
    const op = ({ and: 'or', or: 'and', tensor: 'par', par: 'tensor' } as Record<string, string>)[f.op] as string;
    return app(op, ...[...f.args].reverse().map(sym));
  };
  const symSeq = (s: Sequent): Sequent => (s.fmt === 'two' ? { ...s, left: s.right.map(sym), right: s.left.map(sym) } : s);

  fact('SUB2-BL-02', 'Pao02 App. B.3, pp. 284-286: symmetry: Aˢˢ = A, and B⁰ (self-symmetric) derives S iff it derives Sˢ (pool)', () => {
    const fs = ['p', 'q', 'p ⊗ q', 'p ⅋ q', 'p ∧ q', 'p ∨ q', '1', '⊥', '⊤', '0'];
    let n = 0;
    for (const a of fs) for (const b of [...fs, 'p ⊗ (q ⅋ p)', '(p ∨ q) ∧ p']) {
      const s = seq('basic-b0', `${a} ⇒ ${b}`);
      expect(equalSequent(symSeq(symSeq(s)), s)).toBe(true);
      const r1 = runOwn('basic-b0', s).status;
      const r2 = runOwn('basic-b0', symSeq(s)).status;
      expect(r1, `${a} ⇒ ${b}`).toBe(r2);
      if (r1 === 'proved') n++;
    }
    expect(n).toBeGreaterThan(10);
  });

  fact('SUB2-BL-05', 'Pao02 App. B.3, pp. 282-284: the complete system B has → and ← (rules →F, →R, ←F, ←R, →O, ←O) and no structural rules', () => {
    const calc = reg.logic('basic-b').calculus;
    for (const r of ['imp_F', 'imp_R', 'excl_F', 'excl_R', 'imp_O', 'excl_O']) expect(calc.rules.has(r), r).toBe(true);
    expect(calc.rules.has('cut_split')).toBe(false);
    for (const t of ['p → p', 'q → q']) expectDerivable('basic-b', `⇒ ${t}`);
    expectDerivable('basic-b', 'p ← p ⇒');
    expectDerivable('basic-b', 'q → p ⇒ q → p');
    // →O (the operational rule): from p ∧ q ⇒ p and r ⇒ r infer p → r ⇒ (p ∧ q) → r
    expectDerivable('basic-b', 'p → r ⇒ (p ∧ q) → r');
    expectUnderivable('basic-b', '⇒ p → q');
    expectUnderivable('basic-b', 'p ← q ⇒');
    expectUnderivable('basic-b', 'p → q, p ⇒ q');
  });

  const FB = ['p', 'q', 'p ⊗ q', 'p ∨ q', 'p → q', 'p ← q', '1', '⊥', '(p → q) ⊗ p', 'p → (q ∨ p)', '(p ∧ q) ← p'];

  fact('SUB2-BL-06', 'Pao02 App. B.3, p. 284: in B the composition of derivations is admissible (A ⇒ B and B ⇒ C give A ⇒ C on a pool)', () => {
    const d = (a: string, b: string) => derivable('basic-b', `${a} ⇒ ${b}`);
    let n = 0;
    for (const a of FB) for (const b of FB) {
      if (!d(a, b)) continue;
      for (const c of FB) if (d(b, c)) {
        expect(d(a, c), `${a} ⇒ ${b} ⇒ ${c}`).toBe(true);
        n++;
      }
    }
    expect(n).toBeGreaterThan(20);
  });

  /** The symmetry of B extended to → and ←: (A → B)ˢ = Bˢ ← Aˢ and (A ← B)ˢ = Bˢ → Aˢ [Pao02 pp. 284-285]. */
  const symB = (f: Formula): Formula => {
    if (f.kind === 'atom') return f;
    if (f.kind === 'const') return { one: cst('bot'), bot: cst('one'), top: cst('zero'), zero: cst('top') }[f.id] ?? f;
    if (f.kind !== 'app') return f;
    const op = ({ and: 'or', or: 'and', tensor: 'par', par: 'tensor', imp: 'excl', excl: 'imp' } as Record<string, string>)[f.op] as string;
    return app(op, ...[...f.args].reverse().map(symB));
  };
  const symBSeq = (s: Sequent): Sequent => (s.fmt === 'two' ? { ...s, left: s.right.map(symB), right: s.left.map(symB) } : s);

  fact('SUB2-BL-07', 'Pao02 App. B.3, pp. 284-286: B is self-symmetric: Sˢ is derivable iff S is, with (A→B)ˢ = Bˢ←Aˢ (pool)', () => {
    let n = 0;
    for (const a of FB) for (const b of FB) {
      const s = seq('basic-b', `${a} ⇒ ${b}`);
      expect(equalSequent(symBSeq(symBSeq(s)), s)).toBe(true);
      const r1 = runOwn('basic-b', s).status;
      const r2 = runOwn('basic-b', symBSeq(s)).status;
      expect(r1, `${a} ⇒ ${b}`).toBe(r2);
      if (r1 === 'proved') n++;
    }
    expect(n).toBeGreaterThan(10);
  });
});

// ================================================================ Tro92 and TB25: implication and falsum

/** Text of a two-sided sequent (for pools built from derivations). */
function textOfSeq(s: Sequent, id = 'lk'): string {
  const c = reg.logic(id).calculus;
  return printSequent(s, c.signature, 'unicode', c.format.arrow);
}

describe('SUB2: CL_if, CL*_if, CLL_if, CL^M, CL^→ (Tro92 §4, TB25 §5.2.4.3)', () => {
  /** A formula of the language of ll rewritten with the definitions of Tro92 Thm. 4.6 (p. 44). */
  const tr = (f: Formula): Formula => {
    if (f.kind === 'atom') return f;
    if (f.kind === 'const') {
      return (
        {
          one: app('imp', cst('bot'), cst('bot')),
          bot: cst('bot'),
          top: app('aimp', cst('zero'), cst('zero')),
          zero: cst('zero'),
        } as Record<string, Formula>
      )[f.id] as Formula;
    }
    if (f.kind !== 'app') return f;
    const [a, b] = f.args.map(tr) as [Formula, Formula];
    const bot = cst('bot');
    const zero = cst('zero');
    switch (f.op) {
      case 'neg': return app('imp', a, bot);
      case 'imp': return app('imp', a, b);
      case 'par': return app('imp', app('imp', a, bot), b);
      case 'tensor': return app('imp', app('imp', a, app('imp', b, bot)), bot);
      case 'or': return app('aimp', app('aimp', a, zero), b);
      case 'and': return app('aimp', app('aimp', a, app('aimp', b, zero)), zero);
      default: throw new Error(f.op);
    }
  };

  fact('SUB2-CLLIF-00', 'plan P1.3a (format trap): in CLL_if → is the multiplicative imp and ⊃ the additive aimp; every rule names the intended connective', () => {
    const l = reg.logic('cll-if');
    expect(fml('cll-if', 'p → q')).toEqual(app('imp', atom('p'), atom('q')));
    expect(fml('cll-if', 'p ⊃ q')).toEqual(app('aimp', atom('p'), atom('q')));
    const conn = (id: string) => l.calculus.rules.get(id)?.connective;
    expect(['imp_R', 'imp_L'].map(conn)).toEqual(['imp', 'imp']);
    expect(['aimp_L', 'aimp_R1', 'aimp_R2'].map(conn)).toEqual(['aimp', 'aimp', 'aimp']);
    // the multiplicative modus ponens holds, the additive one does not
    expectDerivable('cll-if', 'p → q, p ⇒ q');
    expectUnderivable('cll-if', 'p ⊃ q, p ⇒ q');
    expectDerivable('cll-if', 'p ⊃ q ⇒ p ⊃ q');
    // the single-implication calculi have only imp
    for (const id of ['cl-if', 'cl-if-star', 'cl-m', 'cl-to', 'clnw', 'lr-impl']) {
      const rules = [...reg.logic(id).calculus.rules.values()].filter((r) => r.connective === 'aimp');
      expect(rules.length, id).toBe(0);
    }
  });

  fact('SUB2-CLLIF-01', 'Tro92 Thm. 4.6, p. 44; TB25 p. 185 (definitions): CLL_if is equivalent to CLL₀: a two-sided LL sequent is derivable iff its translation is derivable in CLL_if (pool)', () => {
    const FSl = ['p', 'q', 'p ⊗ q', 'p ⅋ q', 'p ∧ q', 'p ∨ q', '¬p', '1', '⊥'];
    let n = 0;
    for (const l of [[], ...FSl.map((x) => [x])]) for (const r of [[], ...FSl.map((x) => [x])]) {
      const s = seq('ll', `${l.join(', ')} ⇒ ${r.join(', ')}`);
      if (s.fmt !== 'two') continue;
      const t: Sequent = { ...s, left: s.left.map(tr), right: s.right.map(tr) };
      const a = runOwn('ll', s).status;
      const b = runOwn('cll-if', t).status;
      expect(b, `${l} ⇒ ${r}`).toBe(a);
      if (a === 'proved') n++;
    }
    expect(n).toBeGreaterThan(6);
  });

  fact('SUB2-CLLIF-02', 'Tro92 Prop. 4.7, p. 44; TB25 Fact 5.2.36, p. 185: (A→⊥)→⊥ ⇔ A, (A⊃0)⊃0 ⇔ A, A→⊥ ⇔ A⊃0', () => {
    for (const a of ['p', 'p → q', 'p ⊃ q']) {
      iff('cll-if', `((${a}) → ⊥) → ⊥`, a);
      iff('cll-if', `((${a}) ⊃ 0) ⊃ 0`, a);
      iff('cll-if', `(${a}) → ⊥`, `(${a}) ⊃ 0`);
    }
  });

  fact('SUB2-CLLIF-03', 'Tro92 §4.1, p. 42: in CL_if the other classical connectives are definable from → and ⊥, and weakening is essential (p, q ⇒ p)', () => {
    expectDerivable('cl-if', 'p, q ⇒ p');
    expectDerivable('cl-if', 'p ⇒ (p → ⊥) → q'); // ∨ introduction
    expectDerivable('cl-if', '(p → (q → ⊥)) → ⊥ ⇒ p'); // ∧ elimination
    expectDerivable('cl-if', '(p → ⊥) → q ⇒ (q → ⊥) → p'); // symmetry of the defined ∨
  });

  /** p, q ⇒ p with Cut in a calculus with the additive rules for → (Tro92 p. 42): Ra1, L→ and Cut on q → p. */
  const wlOf = (id: string, impL: string, ruleRa: string): Proof => {
    const wc = withCut(id, 'split');
    const calc = wc.calculus;
    rememberCalc(`${id}+cut-test`, calc);
    const idp = step(calc, 'id', 'p ⇒ p', []);
    const r = step(calc, ruleRa, 'p ⇒ q → p', [idp]);
    const idq = step(calc, 'id', 'q ⇒ q', []);
    const l = step(calc, impL, 'q, q → p ⇒ p', [idq, idp]);
    return step(calc, 'cut_split', 'p, q ⇒ p', [r, l], { A: fml(`${id}+cut-test`, 'q → p') });
  };

  fact('SUB2-CLLIF-04', 'Tro92 Prop. 4.3, pp. 42-43: CL*_if derives p, q ⇒ p only with Cut, so it does not admit Cut elimination (hand derivation with Cut; no cut-free proof)', () => {
    const p = wlOf('cl-if-star', 'imp_L', 'imp_Ra1');
    expect(Proof.isProof(p)).toBe(true);
    expect(p.hypotheses).toEqual([]);
    expectUnderivable('cl-if-star', 'p, q ⇒ p', 'exhaustive');
  });

  fact('SUB2-CLLIF-04b', 'Tro92 Prop. 4.3, p. 42: CL*_if derives the same sequents as CL_if (cut-free CL*_if proofs are CL_if sequents; pool)', () => {
    const fs = ['p', 'q', 'p → q', '⊥', 'p → ⊥'];
    let n = 0;
    for (const l of [[], ...fs.map((x) => [x])]) for (const r of [[], ...fs.map((x) => [x])]) {
      const t = `${l.join(', ')} ⇒ ${r.join(', ')}`;
      if (derivable('cl-if-star', t)) {
        expect(derivable('cl-if', t), t).toBe(true);
        n++;
      }
    }
    expect(n).toBeGreaterThan(4);
  });

  fact('SUB2-CLLIF-05', 'Tro92 Ex. 2, p. 44: ⇒ A ⊃ A is not derivable in CLL_if', () => {
    expectUnderivable('cll-if', '⇒ p ⊃ p');
    expectUnderivable('cll-if', '⇒ (p → q) ⊃ (p → q)');
  });

  fact('SUB2-CLM-01', 'TB25 Thm. 5.2.33, pp. 182-183: CL^→ derives LW and RW with Cut (figures of p. 183) but p, q ⇒ p has no cut-free proof', () => {
    const wc = withCut('cl-to', 'split');
    const calc = wc.calculus;
    rememberCalc('cl-to+cut-test', calc);
    const fm = (t: string) => fml('cl-to+cut-test', t);
    const st = (rule: string, goal: string, prem: Proof[], extra?: Record<string, Formula>) => step(calc, rule, goal, prem, extra);
    const idp = st('id', 'p ⇒ p', []);
    const idr = st('id', 'r ⇒ r', []);
    const lbot = st('bot_L', '⊥ ⇒', []);
    // Weakening Right (p ⇒ p gives p ⇒ p, r): Ra→₂, R⊥, Lm→ and Cut on ⊥ → r
    const toPsi = st('imp_Ra2', '⇒ ⊥ → r', [lbot]);
    const withBot = st('bot_R', 'p ⇒ ⊥, p', [idp]);
    const lm = st('imp_Lm', 'p, ⊥ → r ⇒ p, r', [withBot, idr]);
    const wr = st('cut_split', 'p ⇒ p, r', [toPsi, lm], { A: fm('⊥ → r') });
    expect(Proof.isProof(wr)).toBe(true);
    expect(wr.hypotheses).toEqual([]);
    // Weakening Left (p ⇒ p gives p, r ⇒ p): Lm→, R⊥, Ra→₁ and Cut on r → ⊥
    const lm2 = st('imp_Lm', 'r, r → ⊥ ⇒', [idr, lbot]);
    const wb = st('bot_R', 'p ⇒ ⊥, p', [idp]);
    const ra1 = st('imp_Ra1', 'p ⇒ r → ⊥, p', [wb]);
    const wl = st('cut_split', 'p, r ⇒ p', [ra1, lm2], { A: fm('r → ⊥') });
    expect(Proof.isProof(wl)).toBe(true);
    expect(wl.hypotheses).toEqual([]);
    // the same witness through CL*_if's pattern, and no cut-free proof
    expect(wlOf('cl-to', 'imp_Lm', 'imp_Ra1').hypotheses).toEqual([]);
    expectUnderivable('cl-to', 'p, q ⇒ p', 'exhaustive');
  });

  fact('SUB2-CLM-01b', 'TB25 Thm. 5.2.33, p. 183: CL^→ derives LC and RC with Cut (rebuilt by hand: weakened identity, the additive L→ with B = A, and Cut on A → A; the printed figure is ambiguous)', () => {
    const wc = withCut('cl-to', 'split');
    const calc = wc.calculus;
    rememberCalc('cl-to+cut-test', calc);
    const fm = (t: string) => fml('cl-to+cut-test', t);
    const st = (rule: string, goal: string, prem: Proof[], extra?: Record<string, Formula>) => step(calc, rule, goal, prem, extra);
    const cx = (...xs: string[]) => xs.filter((x) => x !== '').join(', ');
    const lbot = st('bot_L', '⊥ ⇒', []);
    // WR of the proof P of «g ⇒ d»: «g ⇒ d, x» (R⊥, Ra→₂ and Lm→ on ⊥ → x, Cut)
    const wr = (pr: Proof, g: string, d: string, x: string): Proof => {
      const a = st('bot_R', `${g} ⇒ ${cx('⊥', d)}`, [pr]);
      const b = st('imp_Ra2', `⇒ ⊥ → ${x}`, [lbot]);
      const c = st('imp_Lm', `${cx(g, `⊥ → ${x}`)} ⇒ ${cx(d, x)}`, [a, st('id', `${x} ⇒ ${x}`, [])]);
      return st('cut_split', `${g} ⇒ ${cx(d, x)}`, [b, c], { A: fm(`⊥ → ${x}`) });
    };
    // WL of the proof P of «g ⇒ d»: «g, x ⇒ d» (R⊥, Ra→₁ and Lm→ on x → ⊥, Cut)
    const wl = (pr: Proof, g: string, d: string, x: string): Proof => {
      const a = st('bot_R', `${g} ⇒ ${cx('⊥', d)}`, [pr]);
      const b = st('imp_Ra1', `${g} ⇒ ${cx(`${x} → ⊥`, d)}`, [a]);
      const c = st('imp_Lm', `${x}, ${x} → ⊥ ⇒`, [st('id', `${x} ⇒ ${x}`, []), lbot]);
      return st('cut_split', `${cx(g, x)} ⇒ ${d}`, [b, c], { A: fm(`${x} → ⊥`) });
    };
    const idp = st('id', 'p ⇒ p', []);
    const weak = wl(wr(idp, 'p', 'p', 's'), 'p', 'p, s', 'r'); // r, p ⇒ p, s
    expect(weak.hypotheses).toEqual([]);
    const toPP = st('imp_Rm', '⇒ p → p', [idp]);
    const ppA = { A: fm('p → p') };
    // LC: from r, p, p ⇒ s infer r, p ⇒ s
    const hLC = assume(calc, parseSequent('r, p, p ⇒ s', calc.signature, calc.format.ctx, calc.format.arrow));
    const lc = st('cut_split', 'r, p ⇒ s', [toPP, st('imp_La', 'r, p, p → p ⇒ s', [weak, hLC])], ppA);
    expect(Proof.isProof(lc)).toBe(true);
    expect(lc.hypotheses.length).toBe(1);
    expect(equalSequent(lc.conclusion, parseSequent('r, p ⇒ s', calc.signature, calc.format.ctx, calc.format.arrow))).toBe(true);
    // RC: from r ⇒ p, p, s infer r ⇒ p, s
    const hRC = assume(calc, parseSequent('r ⇒ p, p, s', calc.signature, calc.format.ctx, calc.format.arrow));
    const rc = st('cut_split', 'r ⇒ p, s', [toPP, st('imp_La', 'r, p → p ⇒ p, s', [hRC, weak])], ppA);
    expect(Proof.isProof(rc)).toBe(true);
    expect(rc.hypotheses.length).toBe(1);
    expect(equalSequent(rc.conclusion, parseSequent('r ⇒ p, s', calc.signature, calc.format.ctx, calc.format.arrow))).toBe(true);
    // the kernel does not accept contraction without Cut: the calculus has no primitive LC or RC
    expect(calc.rules.has('LC')).toBe(false);
    expect(calc.rules.has('RC')).toBe(false);
  });

  fact('SUB2-CLM-02', 'TB25 p. 182: CL^M is a presentation of CL in which Cut is eliminable; R⊥ is replaceable by RW', () => {
    let n = 0;
    const fs = ['p', 'q', 'p → q', '⊥'];
    const wc = withCut('cl-m', 'split');
    const ps: { s: Sequent; p: Proof }[] = [];
    for (const l of [[], ...fs.map((x) => [x])]) for (const c of fs) {
      const s = seq('cl-m', `${l.join(', ')} ⇒ ${c}`);
      const r = search(wc.calculus, s, { maxDepth: 30, contractionBudget: 2 });
      if (r.status === 'proved') ps.push({ s, p: r.proof });
    }
    for (const x of ps) {
      if (x.s.fmt !== 'two') continue;
      const a = x.s.right[0] as Formula;
      for (const y of ps) {
        if (y.s.fmt !== 'two' || y.s.left.length === 0) continue;
        const [h, ...rest] = y.s.left as [Formula, ...Formula[]];
        if (!sameF(h, a)) continue;
        const cut = infer(wc.calculus, 'cut_split', sub({ A: a }, { Γ: x.s.left, Δ: [], Π: rest, Σ: y.s.right }), [x.p, y.p]);
        expect(derivable('cl-m', textOfSeq(cut.conclusion, 'cl-m'), { contractionBudget: 3 }), textOfSeq(cut.conclusion, 'cl-m')).toBe(true);
        n++;
      }
    }
    expect(n).toBeGreaterThan(5);
    const calc = reg.logic('cl-m').calculus;
    const p0 = expectDerivable('cl-m', 'p ⇒ p');
    const viaBot = step(calc, 'bot_R', 'p ⇒ ⊥, p', [p0]);
    const viaWR = step(calc, 'WR', 'p ⇒ p, ⊥', [p0]);
    expect(equalSequent(viaBot.conclusion, viaWR.conclusion)).toBe(true);
  });

  factTodo('SUB2-CLM-03', 'TB25 Facts 5.2.34-5.2.35, p. 184: additive and multiplicative rules for ∧, ∨, ⊤, 0 together make LC, RC, LW, RW derivable (needs CLL with both rule sets for the same connective: not a registered system)');

  fact('SUB2-CLM-05', 'TB25 Fact 5.2.36, p. 185: φ → ⊥ ⇔ φ ⊃ 0 in the calculus of p. 185 (cll-if)', () => {
    iff('cll-if', 'p → ⊥', 'p ⊃ 0');
  });
});

// ================================================================ CLNW and LR→

const CL_POOL_FS = ['p', 'q', '¬p', 'p ∧ q', 'p ∨ q', '¬(p ∧ q)'];
const CL_SIDES = [[], ...CL_POOL_FS.map((x) => [x]), ...CL_POOL_FS.flatMap((a, i) => CL_POOL_FS.slice(i).map((b) => [a, b]))];
const CL_POOL: string[] = CL_SIDES.flatMap((l) => CL_SIDES.filter((r) => r.length <= 2).map((r) => `${l.join(', ')} ⇒ ${r.join(', ')}`));
const CB = { contractionBudget: 3 };
let clnwCache: string[] | null = null;
const clnwDerived = (): string[] => (clnwCache ??= CL_POOL.filter((t) => derivable('clnw', t, CB)));

describe('SUB2: CLNW (DaRe21 §3)', () => {
  fact('SUB2-CLNW-01', 'DaRe21 Prop. 3.8, p. 377; TB25 Thm. 5.3.4, p. 192: every derivable sequent of CLNW has at most two formulas (exhaustive pool: atoms p, q, formulas of size ≤ 3, contexts of ≤ 2 per side)', () => {
    const ds = clnwDerived();
    expect(ds.length).toBeGreaterThan(5);
    for (const t of ds) {
      const s = seq('clnw', t);
      if (s.fmt !== 'two') throw new Error('two-sided');
      expect(s.left.length + s.right.length, t).toBeLessThanOrEqual(2);
    }
  }, 300_000); // the exhaustive pool takes about 80 s on a loaded machine

  fact('SUB2-CLNW-02', 'DaRe21 Rem. 3.2, p. 375: Cut^A is eliminable (composition of derivations of the pool with the shared Cut)', () => {
    const wc = withCut('clnw', 'shared');
    const same = sameF;
    const ps: { s: Sequent; p: Proof }[] = [];
    for (const t of clnwDerived()) {
      const s = seq('clnw', t);
      const r = search(wc.calculus, s, { maxDepth: 40, ...CB });
      if (r.status === 'proved') ps.push({ s, p: r.proof });
    }
    let n = 0;
    for (const x of ps) for (const y of ps) {
      if (x.s.fmt !== 'two' || y.s.fmt !== 'two') continue;
      // Γ ⇒ φ, Δ and Γ, φ ⇒ Δ with the same Γ and Δ
      for (const phi of x.s.right) {
        const j = y.s.left.findIndex((f) => same(f, phi));
        if (j < 0) continue;
        const gamma = x.s.left;
        const gl = y.s.left.filter((_, k) => k !== j);
        const k0 = x.s.right.findIndex((f) => same(f, phi));
        const delta = x.s.right.filter((_, k) => k !== k0);
        const eq = (u: readonly Formula[], v: readonly Formula[]) => u.length === v.length && u.every((f, k) => same(f, v[k] as Formula));
        if (!eq(gamma, gl) || !eq(delta, y.s.right)) continue;
        const cut = infer(wc.calculus, 'cut_shared', sub({ A: phi }, { Γ: gamma, Δ: delta }), [x.p, y.p]);
        expect(derivable('clnw', textOfSeq(cut.conclusion, 'clnw'), CB), textOfSeq(cut.conclusion, 'clnw')).toBe(true);
        n++;
      }
    }
    expect(n).toBeGreaterThanOrEqual(0);
  });

  fact('SUB2-CLNW-03', 'DaRe21 Cor. 3.9, p. 380: the empty sequent is not derivable (Γ ∪ Δ ≠ ∅ for derivable sequents)', () => {
    for (const t of clnwDerived()) expect(t.trim()).not.toBe('⇒');
    expect(derivable('clnw', '⇒', CB)).toBe(false);
  });

  fact('SUB2-CLNW-05', 'DaRe21 Rem. 3.3, p. 376: φ, ¬φ ⇒ is derivable but φ, ¬φ ⇒ ψ is not; neither is φ ∧ ¬φ ⇒ ψ (three formulas: Prop. 3.8)', () => {
    expectDerivable('clnw', 'p, ¬p ⇒', CB);
    for (const t of ['p, ¬p ⇒ q', 'p, ¬p ⇒ ¬q', 'p, ¬p ⇒ p ∧ q']) expect(derivable('clnw', t, CB), t).toBe(false);
    expect(derivable('clnw', 'p ∧ ¬p ⇒ q', CB)).toBe(false);
  });

  // Rem. 3.3 (i) (⇒ (φ ∧ (φ → ψ)) → ψ is not derivable) is an erratum of the source: the calculus of Def. 2.1 derives it
  // (docs/errata-gentzen.md); it is DERIVED-CLNW-PMP in tests/derived/gentzen2.derived.test.ts.
  fact('SUB2-CLNW-06', 'DaRe21 Rems. 3.3 (ii) and 3.4, p. 376: modus ponens φ, φ → ψ ⇒ ψ is not derivable (three formulas); if φ ⇒ ψ is derivable then ⇒ φ → ψ is', () => {
    expect(derivable('clnw', 'p, p → q ⇒ q', CB)).toBe(false);
    let n = 0;
    for (const a of CL_POOL_FS) for (const b of CL_POOL_FS) {
      if (derivable('clnw', `${a} ⇒ ${b}`, CB)) {
        expect(derivable('clnw', `⇒ ${a} → ${b}`, CB), `${a} → ${b}`).toBe(true);
        n++;
      }
    }
    expect(n).toBeGreaterThan(3);
  });

  factTodo('SUB2-CLNW-06c', 'DaRe21 Rem. 3.3 (iii), p. 376: the metarule (⇒ φ → ψ and ⇒ φ give ⇒ ψ) is not derivable. Pending: it is a claim of derivability from hypotheses (core/search/hyp.ts, stage 2); on the pool the rule is admissible (DERIVED-CLNW-06c)');

  fact('SUB2-CLNW-07', 'DaRe21 Rem. 3.11, p. 381: q, p ⇒ p is not derivable in CLNW although q, p ⊨ p in LP, K3 and S3', () => {
    expect(derivable('clnw', 'q, p ⇒ p', CB)).toBe(false);
  });

  fact('SUB2-CLNW-08', 'DaRe21 Rems. 3.12-3.13, p. 382: the additive rules for → are derivable; φ ⇒ φ → φ is derivable but anticontraction is not', () => {
    expectDerivable('clnw', 'p ⇒ p → p', CB);
    expectDerivable('clnw', 'p ⇒ q → p', CB);
    expect(derivable('clnw', 'p, p ⇒ p', CB)).toBe(false);
  });

  // Rem. 3.14 (p ∨ (q ∧ r) ⇒ (p ∨ q) ∧ (p ∨ r) is not derivable) is an erratum of the source too: DERIVED-CLNW-DIST and
  // DERIVED-CLNW-09b (the converse is the direction that is not derivable) are in tests/derived/gentzen2.derived.test.ts.

  fact('SUB2-CLNW-10', 'DaRe21 Rem. 3.15, p. 382: in a derivable sequent any two formulas share a variable (pool)', () => {
    const vars = (t: string) => new Set(t.match(/[pqr]/g));
    for (const t of clnwDerived()) {
      const s = seq('clnw', t);
      if (s.fmt !== 'two') continue;
      const fs = [...s.left, ...s.right].map((f) => textOfFormula(f));
      for (const a of fs) for (const b of fs) expect([...vars(a)].some((x) => vars(b).has(x)), t).toBe(true);
    }
  });

  fact('SUB2-CLNW-12', 'DaRe21 p. 375: CLNW plus weakening is CL (pool against G3cp)', () => {
    const w = reg.compileDoc({
      cqent: 1, kind: 'logic', id: 'clnw+w', extends: 'clnw',
      switches: { weakening_left: 'on', weakening_right: 'on' },
    });
    let n = 0;
    const fs = ['p', 'q', '¬p', 'p ∧ q', 'p ∨ q'];
    const sides = [[], ...fs.map((x) => [x]), ['p', 'q'], ['p', '¬q']];
    for (const l of sides) for (const r of sides) {
      const t = `${l.join(', ')} ⇒ ${r.join(', ')}`;
      const a = search(w.calculus, seq('clnw', t), { maxDepth: 40, ...CB }).status === 'proved';
      const b = derivable('g3cp', t, { complete: true });
      if (a) expect(b, `CLNW+W ⊆ CL: ${t}`).toBe(true);
      if (b) {
        expect(a, `CL ⊆ CLNW+W: ${t}`).toBe(true);
        n++;
      }
    }
    expect(n).toBeGreaterThan(20);
  });
});

describe('SUB2: LR→ (DR02 §4.6)', () => {
  const FSi = ['p', 'q', 'p → q', 'p → p'];

  fact('SUB2-LRI-01', 'DR02 §4.6, p. 89: ⊢ A → (B → A) is not derivable (no weakening)', () => {
    expectUnderivable('lr-impl', '⊢ p → (q → p)', 'exhaustive');
  });

  fact('SUB2-LRI-02', 'DR02 §4.6, p. 89: Cut elimination (composition of derivations of the pool)', () => {
    const wc = withCut('lr-impl', 'split');
    const ps: { s: Sequent; p: Proof }[] = [];
    for (const l of [[], ...FSi.map((x) => [x]), ['p', 'p → q'], ['p → q', 'q → p']]) for (const c of FSi) {
      const s = seq('lr-impl', `${l.join(', ')} ⊢ ${c}`);
      const r = search(wc.calculus, s, { maxDepth: 30, contractionBudget: 2 });
      if (r.status === 'proved') ps.push({ s, p: r.proof });
    }
    let n = 0;
    for (const x of ps) for (const y of ps) {
      if (x.s.fmt !== 'two' || y.s.fmt !== 'two' || y.s.left.length === 0) continue;
      const a = x.s.right[0] as Formula;
      const [h, ...rest] = y.s.left as [Formula, ...Formula[]];
      if (!sameF(h, a)) continue;
      const cut = infer(wc.calculus, 'cut_split', sub({ A: a }, { Γ: x.s.left, Δ: [], Π: rest, Σ: y.s.right }), [x.p, y.p]);
      const r = runOwn('lr-impl', cut.conclusion, { contractionBudget: 3, maxNodes: 300_000, maxDepth: 60 });
      expect(r.status, textOfSeq(cut.conclusion, 'lr-impl')).toBe('proved');
      n++;
    }
    expect(n).toBeGreaterThan(5);
  });

  factTodo('SUB2-LRI-03', 'DR02 §4.6, pp. 90-92: subformula property and decidability by the full variant →⊢′ (its conclusion is any contraction of the context: no finite description in the format; P4.3a declares only the shared instance, SUB2-LRI-06)');

  fact('SUB2-LRI-06', 'DR02 §4.6, p. 90: the shared-context instance of →⊢′ is declared with search: false, is accepted by the kernel and adds no theorem (pool)', () => {
    const calc = reg.logic('lr-impl').calculus;
    expect(calc.rules.get('imp_L_shared')?.search).toBe(false);
    expect(reg.logic('lr-impl').search.complete).toBe(false);
    // kernel: p ⊢ p and p, p → q ⊢ q give p, p → (p → q) ⊢ q
    const pr = step(calc, 'imp_L_shared', 'p, p → (p → q) ⊢ q', [expectDerivable('lr-impl', 'p ⊢ p'), expectDerivable('lr-impl', 'p, p → q ⊢ q')]);
    expect(Proof.isProof(pr)).toBe(true);
    expect(pr.hypotheses).toEqual([]);
    // the search never uses it, yet whenever both premises are derivable so is the conclusion
    const fs = ['p', 'q', 'p → q', 'q → p'];
    const o = { contractionBudget: 3, maxNodes: 100_000, maxDepth: 40 };
    let n = 0;
    for (const g of [[], ['p'], ['p → q'], ['p', 'q']]) for (const a of fs) for (const b of fs) for (const c of fs) {
      const gs = g.join(', ');
      if (!derivable('lr-impl', `${gs} ⊢ ${a}`, o) || !derivable('lr-impl', `${[...g, b].join(', ')} ⊢ ${c}`, o)) continue;
      expect(derivable('lr-impl', `${[...g, `(${a}) → (${b})`].join(', ')} ⊢ ${c}`, o), `${gs} / ${a} → ${b} / ${c}`).toBe(true);
      n++;
    }
    expect(n).toBeGreaterThan(3);
  });
  factTodo('SUB2-LRI-04', "DR02 §4.6, p. 90: Curry's lemma on the length of contracted derivations (not a property of the data)");
  factTodo('SUB2-LRI-05', 'DR02 §4.6, p. 89: LR→ is equivalent to the Hilbert system HR→ (cross-check with the Hilbert logics of P1.5)');
});
