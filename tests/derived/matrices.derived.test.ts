// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Deductions of the reader of docs/fichas/matrices-varias.md marked [D] (they are not statements of
// the sources) and the checks of the project on the matrix logics of v1.1: consequence of the Sugihara
// chains, FDE by order and by designated values (V18), the external tables of B3, the substitution
// failure of S0, the Lukasiewicz logics L_n (index of the bounded contraction, annex R1 point 7, and
// the soundness by validity of the registered calculus of L3), the matrix of da Costa and LP.

import { describe, expect } from 'vitest';
import { derived } from '../helpers/fact';
import {
  cmIn,
  foldAssignments,
  foldCm,
  foldSatisfiedBy,
  foldValid,
  multisetsUpTo,
  opValue,
  refutedBy,
  reg,
  step,
  validIn,
  valueIn,
} from '../helpers/matrices';
import { Proof } from '../../core/kernel';
import { run } from '../helpers/registry';

// ------------------------------------------------------------------ Sugihara

describe('MAT-SUG [D]: consequence in the Sugihara chains', () => {
  const CHAINS = ['sugihara-1', 'sugihara-2', 'sugihara-3'] as const;

  derived('MAT-SUG-00', 'the generated tables are the definition of AB92 p. 470 (neg = -x, min, max, the two branches of →)', () => {
    for (const n of [1, 2, 3]) {
      const vals = [...Array.from({ length: n }, (_, k) => k - n), ...Array.from({ length: n }, (_, k) => k + 1)];
      for (const x of vals) {
        expect(opValue(`sug${n}`, 'neg', String(x))).toBe(String(-x));
        for (const y of vals) {
          const [a, b] = [String(x), String(y)];
          expect(opValue(`sug${n}`, 'and', a, b)).toBe(String(Math.min(x, y)));
          expect(opValue(`sug${n}`, 'or', a, b)).toBe(String(Math.max(x, y)));
          expect(opValue(`sug${n}`, 'imp', a, b), `${x} → ${y}`).toBe(String(x <= y ? Math.max(-x, y) : Math.min(-x, y)));
        }
      }
    }
  });

  derived('MAT-SUG-02', 'AB92 sec. 27.1.1 (mingle): ⇒ p → (p → p) is valid in every S_n', () => {
    for (const id of CHAINS) expect(validIn(id, '⇒ p → (p → p)'), id).toBe(true);
  });

  derived('MAT-SUG-03', 'contraction ⇒ (p → (p → q)) → (p → q) is valid in S1, S2, S3', () => {
    for (const id of CHAINS) expect(validIn(id, '⇒ (p → (p → q)) → (p → q)'), id).toBe(true);
  });

  derived('MAT-SUG-04', '⇒ p ∨ ¬p is valid in S1, S2, S3', () => {
    for (const id of CHAINS) expect(validIn(id, '⇒ p ∨ ¬p'), id).toBe(true);
  });

  derived('MAT-SUG-05', '⇒ p ∧ ¬p → q is valid in S1 (Boolean) and invalid in S2 and S3 (p = 1, q = -n)', () => {
    const s = '⇒ p ∧ ¬p → q';
    expect(validIn('sugihara-1', s)).toBe(true);
    expect(validIn('sugihara-2', s)).toBe(false);
    expect(refutedBy('sugihara-2', s, { p: '1', q: '-2' })).toBe(true);
    expect(validIn('sugihara-3', s)).toBe(false);
    expect(refutedBy('sugihara-3', s, { p: '1', q: '-3' })).toBe(true);
  });

  derived('MAT-SUG-06', '⇒ p → (q → p) (p = 1, q = n) and ⇒ p ∧ (¬p ∨ q) → q (p = 1, q = -n) are invalid in S2 and S3', () => {
    for (const [id, n] of [['sugihara-2', 2], ['sugihara-3', 3]] as const) {
      expect(validIn(id, '⇒ p → (q → p)'), id).toBe(false);
      expect(refutedBy(id, '⇒ p → (q → p)', { p: '1', q: String(n) }), id).toBe(true);
      expect(validIn(id, '⇒ p ∧ (¬p ∨ q) → q'), id).toBe(false);
      expect(refutedBy(id, '⇒ p ∧ (¬p ∨ q) → q', { p: '1', q: String(-n) }), id).toBe(true);
    }
  });

  derived('MAT-SUG-07', 'as rules: p, ¬p ⇒ q and p, p → q ⇒ q are valid in every S_n', () => {
    for (const id of CHAINS) {
      expect(validIn(id, 'p, ¬p ⇒ q'), id).toBe(true);
      expect(validIn(id, 'p, p → q ⇒ q'), id).toBe(true);
    }
  });

  derived('MAT-SUG-08', '⇒ p → p is valid in every S_n', () => {
    for (const id of CHAINS) expect(validIn(id, '⇒ p → p'), id).toBe(true);
  });
});

// ------------------------------------------------------------------ FDE

describe('MAT-FDE [D]: FDE by designated values and by the order of L4', () => {
  const N4 = ['N', 'F', 'T', 'B'];

  derived('MAT-FDE-04', 'disjunctive syllogism (p ∨ q) ∧ ¬p ⇒ q is invalid (p = B, q in {N, F})', () => {
    expect(validIn('fde', '(p ∨ q) ∧ ¬p ⇒ q')).toBe(false);
    for (const q of ['N', 'F']) expect(refutedBy('fde', '(p ∨ q) ∧ ¬p ⇒ q', { p: 'B', q })).toBe(true);
  });

  derived('MAT-FDE-05', 'p, ¬p ∨ q ⇒ q is invalid (the same counter-valuation)', () => {
    expect(validIn('fde', 'p, ¬p ∨ q ⇒ q')).toBe(false);
    for (const q of ['N', 'F']) expect(refutedBy('fde', 'p, ¬p ∨ q ⇒ q', { p: 'B', q })).toBe(true);
  });

  derived('MAT-FDE-06', 'p ⇒ p ∨ q, p ⇒ ¬¬p and ¬(p ∧ q) ⇒ ¬p ∨ ¬q are valid', () => {
    for (const s of ['p ⇒ p ∨ q', 'p ⇒ ¬¬p', '¬(p ∧ q) ⇒ ¬p ∨ ¬q']) expect(validIn('fde', s), s).toBe(true);
  });

  derived('MAT-FDE-08', 'V18: the order reading of Bel77 p. 15 (v(A) ≤ v(B) in L4) and the designated values {T, B} give the same inferences', () => {
    const lits = ['p', 'q', '¬p', '¬q'];
    const pool = [
      ...lits,
      ...lits.flatMap((a) => lits.flatMap((b) => [`${a} ∧ ${b}`, `${a} ∨ ${b}`])),
      ...lits.flatMap((a) => lits.flatMap((b) => [`¬(${a} ∧ ${b})`, `¬(${a} ∨ ${b})`])),
      ...lits.map((a) => `¬¬${a}`),
    ];
    const formulas = [...new Set(pool)];
    expect(formulas.length).toBeGreaterThan(50);
    const rows = N4.flatMap((p) => N4.map((q) => ({ p, q })));
    const vals = new Map(formulas.map((f) => [f, rows.map((r) => valueIn('fde', f, r))]));
    // L4: F at the bottom, T at the top, N and B incomparable
    const leq = (x: string, y: string): boolean => x === y || x === 'F' || y === 'T';
    let valid = 0;
    for (const a of formulas) {
      for (const b of formulas) {
        const va = vals.get(a) ?? [];
        const vb = vals.get(b) ?? [];
        const byOrder = va.every((x, i) => leq(x, vb[i] ?? ''));
        if (byOrder) valid++;
        expect(validIn('fde', `${a} ⇒ ${b}`), `${a} / ${b}`).toBe(byOrder);
      }
    }
    expect(valid).toBeGreaterThan(formulas.length); // not only the reflexive pairs
  });

  derived('MAT-FDE-10', 'the negation printed in Bel77 p. 13 is not monotone for the approximation order of A4 (N is the bottom, B the top); the corrected one is', () => {
    const below = (x: string, y: string): boolean => x === y || x === 'N' || y === 'B';
    const printed: Record<string, string> = { N: 'B', F: 'T', T: 'F', B: 'N' };
    const corrected: Record<string, string> = { N: 'N', F: 'T', T: 'F', B: 'B' };
    const monotone = (neg: Record<string, string>): boolean =>
      N4.every((x) => N4.every((y) => !below(x, y) || below(neg[x] ?? '', neg[y] ?? '')));
    expect(monotone(printed)).toBe(false);
    expect(below('N', 'T') && !below(printed.N ?? '', printed.T ?? '')).toBe(true); // N ⊑ T but ¬N = B ⋢ ¬T = F
    expect(monotone(corrected)).toBe(true);
    for (const x of N4) expect(valueIn('fde', '¬p', { p: x })).toBe(corrected[x]);
  });
});

// ------------------------------------------------------------------ L4

describe('MAT-L4 [D]: the algebra L and its q-matrices', () => {
  // 1 = (1,1), 2 = (1,0), 3 = (0,1), 4 = (0,0): the product of two Boolean algebras
  const PAIR: Record<string, readonly [boolean, boolean]> = {
    '1': [true, true],
    '2': [true, false],
    '3': [false, true],
    '4': [false, false],
  };
  const NAME = (a: boolean, b: boolean): string => (a ? (b ? '1' : '2') : b ? '3' : '4');

  derived('MAT-L4-01', 'Mal04 p. 12 [D]: → and ¬ act coordinate by coordinate; Δ(a, b) = (a, 1) and ∇(a, b) = (1, b)', () => {
    for (const x of ['1', '2', '3', '4']) {
      const [a, b] = PAIR[x] ?? [true, true];
      expect(opValue('l4', 'neg', x)).toBe(NAME(!a, !b));
      expect(opValue('l4', 'delta', x)).toBe(NAME(a, true));
      expect(opValue('l4', 'nabla', x)).toBe(NAME(true, b));
      for (const y of ['1', '2', '3', '4']) {
        const [c, d] = PAIR[y] ?? [true, true];
        expect(opValue('l4', 'imp', x, y), `${x} → ${y}`).toBe(NAME(!a || c, !b || d));
      }
    }
  });

  derived('MAT-L4-04', 'q-matrices have no reflexivity: p ⇒ p is invalid in M_Δ (p = 2) and in M_∇ (p = 3)', () => {
    expect(validIn('l4-delta', 'p ⇒ p')).toBe(false);
    expect(refutedBy('l4-delta', 'p ⇒ p', { p: '2' })).toBe(true);
    expect(validIn('l4-nabla', 'p ⇒ p')).toBe(false);
    expect(refutedBy('l4-nabla', 'p ⇒ p', { p: '3' })).toBe(true);
  });

  derived('MAT-L4-05', 'p, p → q ⇒ q is invalid in M_Δ (p = 1, q = 2) and in M_∇ (p = 1, q = 3)', () => {
    expect(refutedBy('l4-delta', 'p, p → q ⇒ q', { p: '1', q: '2' })).toBe(true);
    expect(refutedBy('l4-nabla', 'p, p → q ⇒ q', { p: '1', q: '3' })).toBe(true);
    expect(validIn('l4-delta', 'p, p → q ⇒ q')).toBe(false);
    expect(validIn('l4-nabla', 'p, p → q ⇒ q')).toBe(false);
  });

  derived('MAT-L4-06', 'p ⇒ △p is valid in M_Δ and invalid in M_∇ (p = 3)', () => {
    expect(validIn('l4-delta', 'p ⇒ △p')).toBe(true);
    expect(validIn('l4-nabla', 'p ⇒ △p')).toBe(false);
    expect(refutedBy('l4-nabla', 'p ⇒ △p', { p: '3' })).toBe(true);
  });
});

// ------------------------------------------------------------------ B3 and externals

const T = (a: string): string => `Ⓣ(${a})`;
const andE = (a: string, b: string): string => `(${T(a)} ∧ ${T(b)})`;
const orE = (a: string, b: string): string => `(${T(a)} ∨ ${T(b)})`;
const impE = (a: string, b: string): string => `(${T(a)} ⊃ ${T(b)})`;
const iffE = (a: string, b: string): string => `(${impE(a, b)} ∧ ${impE(b, a)})`;
const eqv = (a: string, b: string): string => `(${iffE(a, b)} ∧ ${iffE(`¬(${a})`, `¬(${b})`)})`;

describe('MAT-B3, MAT-EXT [D]', () => {
  derived('MAT-B3-TABLES', 'Boc81 p. 92, D4-D8, calculated by the reader: tables of the external binary connectives (order T, F, N)', () => {
    const O = ['t', 'f', 'n'];
    const tbl = (f: (a: string, b: string) => string, rows: readonly string[][]): void =>
      rows.forEach((row, i) =>
        row.forEach((out, j) => {
          const [a, b] = [O[i] ?? '', O[j] ?? ''];
          expect(valueIn('bochvar-ext', f('a', 'b'), { a, b }), `${f('a', 'b')} at ${a}, ${b}`).toBe(out);
        }),
      );
    tbl(andE, [['t', 'f', 'f'], ['f', 'f', 'f'], ['f', 'f', 'f']]);
    tbl(orE, [['t', 't', 't'], ['t', 'f', 'f'], ['t', 'f', 'f']]);
    tbl(impE, [['t', 'f', 'f'], ['t', 't', 't'], ['t', 't', 't']]);
    tbl(iffE, [['t', 'f', 'f'], ['f', 't', 't'], ['f', 't', 't']]);
    tbl(eqv, [['t', 'f', 'f'], ['f', 't', 'f'], ['f', 'f', 't']]);
  });

  derived('MAT-B3-05-converse', 'Boc81 p. 97 (21), (22): the implications are one-directional (converses are invalid)', () => {
    expect(validIn('bochvar-ext', `⇒ ${impE(orE('a', 'b'), '(a ∨ b)')}`)).toBe(false);
    expect(refutedBy('bochvar-ext', `⇒ ${impE(orE('a', 'b'), '(a ∨ b)')}`, { a: 't', b: 'n' })).toBe(true);
    expect(validIn('bochvar-ext', `⇒ ${impE(impE('a', 'b'), '(a ⊃ b)')}`)).toBe(false);
    expect(refutedBy('bochvar-ext', `⇒ ${impE(impE('a', 'b'), '(a ⊃ b)')}`, { a: 'n', b: 'n' })).toBe(true);
  });

  derived('MAT-B3-10', 'a ∪ ∼a takes n at a = n (not valid); a ∨ not-true(a) is valid', () => {
    expect(valueIn('bochvar-ext', 'a ∨ ¬a', { a: 'n' })).toBe('n');
    expect(validIn('bochvar-ext', '⇒ a ∨ ¬a')).toBe(false);
    expect(validIn('bochvar-ext', `⇒ ${orE('a', '∼(a)')}`)).toBe(true);
  });

  derived('MAT-EXT-05', 'SZMMD pp. 9-10: modus ponens and simplification fail in PWK (p = n, q = f; p = f, q = n)', () => {
    expect(refutedBy('pwk', 'p, ¬p ∨ q ⇒ q', { p: 'n', q: 'f' })).toBe(true);
    expect(validIn('pwk', 'p, ¬p ∨ q ⇒ q')).toBe(false);
    expect(refutedBy('pwk', 'p ∧ q ⇒ p', { p: 'f', q: 'n' })).toBe(true);
    expect(validIn('pwk', 'p ∧ q ⇒ p')).toBe(false);
  });

  derived('MAT-EXT-06', 'in Kw3, p, ¬p ⇒ q is valid (the premises cannot both be t) and there is no tautology', () => {
    expect(validIn('kw3', 'p, ¬p ⇒ q')).toBe(true);
    expect(validIn('kw3', '⇒ p ∨ ¬p')).toBe(false);
  });

  derived('MAT-EXT-15', 'in the external logic of Bochvar, p ⊓ ∼p ⇒ q and ⇒ p ⊔ ∼p are valid', () => {
    expect(validIn('bochvar-ext', 'p ⊓ ∼p ⇒ q')).toBe(true);
    expect(validIn('bochvar-ext', '⇒ p ⊔ ∼p')).toBe(true);
  });

  derived('MAT-S0-subst', 'SZMMD pp. 16-18: S0 is not invariant under substitution (p_d ∨ ¬p_d is valid, p ∨ ¬p is not)', () => {
    expect(validIn('s0', '⇒ p_d ∨ ¬p_d')).toBe(true);
    expect(validIn('s0', '⇒ p ∨ ¬p')).toBe(false);
    expect(refutedBy('s0', '⇒ p ∨ ¬p', { p: 'n' })).toBe(true);
    // a distinguished variable never takes n: the counter-valuation of the checker uses f or t only
    const cm = cmIn('s0', 'p_d ⇒ q');
    expect(cm?.p_d === 'n').toBe(false);
  });
});

// ------------------------------------------------------------------ Lukasiewicz

/** `p → (p → ... → q)` with k copies of p (k = 1 is `p → q`). */
const arrow = (k: number, a = 'p', b = 'q'): string => (k === 0 ? b : `${a} → (${arrow(k - 1, a, b)})`);
const copies = (k: number, a = 'p'): string => Array(k).fill(a).join(', ');
const tensors = (k: number, a = 'p'): string => Array(k).fill(a).join(' ⊗ ');

const LN: readonly (readonly [string, number])[] = [['ln3', 2], ['ln4', 3], ['ln5', 4]]; // [logic, m] with k+1 = m+1 values

describe('MAT-LN [D]: Lukasiewicz L_n', () => {
  derived('MAT-LN-03', 'TB25 p. 188 (fixed): (p →ₙ q) → (p →ₙ₋₁ q) is not valid in L_{n+1}, (p →ₙ₊₁ q) → (p →ₙ q) is (n = 2, 3, 4)', () => {
    for (const [id, m] of LN) {
      expect(foldValid(id, `⇒ (${arrow(m)}) → (${arrow(m - 1)})`), `${id}: n = ${m}`).toBe(false);
      expect(foldValid(id, `⇒ (${arrow(m + 1)}) → (${arrow(m)})`), `${id}: n = ${m + 1}`).toBe(true);
    }
    // also the printed ficha examples: p = 1/2 in L3 and 2/3 in L4 (MAT-LN-01, 02) are the instances n = 2, 3
    expect(foldCm('ln3', `⇒ (${arrow(2)}) → (${arrow(1)})`)).toEqual({ p: '½', q: '0' });
  });

  derived('MAT-LN-03-arith', 'the same, by integer arithmetic on S_m for m = 2..5 (L3..L6)', () => {
    for (let m = 2; m <= 5; m++) {
      const imp = (x: number, y: number): number => Math.min(m, m - x + y);
      const arrowK = (k: number, a: number, b: number): number => (k === 0 ? b : imp(a, arrowK(k - 1, a, b)));
      const validAt = (n: number): boolean => {
        for (let a = 0; a <= m; a++) for (let b = 0; b <= m; b++) if (imp(arrowK(n, a, b), arrowK(n - 1, a, b)) !== m) return false;
        return true;
      };
      expect(validAt(m), `m = ${m}, n = ${m}`).toBe(false);
      expect(validAt(m + 1), `m = ${m}, n = ${m + 1}`).toBe(true);
    }
  });

  derived('MAT-LN-04-e', 'axiom (e) is specific to L3: it is not valid in L4 [D]', () => {
    const d = '((p ∧ ¬p) ⅋ (p ∧ ¬p))';
    const e = `⇒ ((p ⊗ p) ∨ (${d} ⊗ ${d})) ∨ (¬p ⊗ ¬p)`;
    expect(foldValid('ln3', e)).toBe(true);
    expect(foldValid('ln4', e)).toBe(false);
  });

  derived('MAT-LN-05', 'explosion and modus ponens are valid in L3, L4, L5', () => {
    for (const [id] of LN) {
      expect(foldValid(id, 'p, ¬p ⇒ q'), id).toBe(true);
      expect(foldValid(id, 'p, p → q ⇒ q'), id).toBe(true);
    }
  });

  derived('MAT-LN-07', 'consequence of MAT-LN-01: p → (p → q) ⇒ p → q is not valid in L3', () => {
    expect(foldValid('ln3', 'p → (p → q) ⇒ p → q')).toBe(false);
    expect(foldSatisfiedBy('ln3', 'p → (p → q) ⇒ p → q', { p: '½', q: '0' })).toBe(false);
  });

  derived('MAT-LN-09-1', 'the printed rule 2 → 1 is not sound for L3: p, p ⇒ p ⊗ p is valid, p ⇒ p ⊗ p is not (p = 1/2); the right rule likewise', () => {
    expect(foldValid('ln3', 'p, p ⇒ p ⊗ p')).toBe(true);
    expect(foldValid('ln3', 'p ⇒ p ⊗ p')).toBe(false);
    expect(foldCm('ln3', 'p ⇒ p ⊗ p')).toEqual({ p: '½' });
    expect(foldValid('ln3', '¬(p ⊗ p) ⇒ ¬p, ¬p')).toBe(true);
    expect(foldValid('ln3', '¬(p ⊗ p) ⇒ ¬p')).toBe(false);
  });

  /** Is the rule "k copies of p into k-1" (left or right) sound by valuation in the logic, on a pool of contexts? */
  function soundByValuation(id: string, k: number, side: 'left' | 'right'): boolean {
    const rest = ['q', '¬q', 'p ⊗ p', 'q → p'];
    const ctxs = multisetsUpTo(rest, 1);
    const vals = foldAssignments(id, ['p', 'q']);
    for (const g of ctxs) {
      for (const d of ctxs) {
        const seq = (n: number): string =>
          side === 'left'
            ? `${[...g, ...Array(n).fill('p')].join(', ')} ⇒ ${d.join(', ')}`
            : `${g.join(', ')} ⇒ ${[...d, ...Array(n).fill('p')].join(', ')}`;
        for (const v of vals) {
          if (foldSatisfiedBy(id, seq(k), v) && !foldSatisfiedBy(id, seq(k - 1), v)) return false;
        }
      }
    }
    return true;
  }

  derived('MAT-LN-09-2', 'the contraction of 3 copies into 2 is sound in L3 and that of 4 into 3 in L4, left and right', () => {
    for (const side of ['left', 'right'] as const) {
      expect(soundByValuation('ln3', 3, side), `ln3 ${side}`).toBe(true);
      expect(soundByValuation('ln4', 4, side), `ln4 ${side}`).toBe(true);
    }
  });

  derived('MAT-LN-09-2b', '3 → 2 is not sound in L4: p, p, p ⇒ p⊗p⊗p is valid and p, p ⇒ p⊗p⊗p is not (p = 2/3)', () => {
    expect(foldValid('ln4', `p, p, p ⇒ ${tensors(3)}`)).toBe(true);
    expect(foldValid('ln4', `p, p ⇒ ${tensors(3)}`)).toBe(false);
    expect(foldSatisfiedBy('ln4', `p, p ⇒ ${tensors(3)}`, { p: '2/3' })).toBe(false);
  });

  derived('MAT-LN-09-3', 'k → k-1 is sound by valuation in S_m (L_{m+1}) iff k >= m+1, for m = 2, 3, 4 and k = 2..6', () => {
    for (const [id, m] of LN) {
      for (let k = 2; k <= 6; k++) {
        if (k >= m + 1) {
          for (const side of ['left', 'right'] as const) {
            expect(soundByValuation(id, k, side), `${id} k = ${k} ${side}`).toBe(true);
          }
        } else {
          // the witnesses: premise valid, conclusion not (a = 1 - 1/m)
          expect(foldValid(id, `${copies(k)} ⇒ ${tensors(k)}`), `${id} k = ${k} left premise`).toBe(true);
          expect(foldValid(id, `${copies(k - 1)} ⇒ ${tensors(k)}`), `${id} k = ${k} left conclusion`).toBe(false);
          const gamma = `¬(${tensors(k)})`;
          expect(foldValid(id, `${gamma} ⇒ ${Array(k).fill('¬p').join(', ')}`), `${id} k = ${k} right premise`).toBe(true);
          expect(foldValid(id, `${gamma} ⇒ ${Array(k - 1).fill('¬p').join(', ')}`), `${id} k = ${k} right conclusion`).toBe(false);
        }
      }
    }
  });
});

describe('ln3: the registered calculus of L3 is sound for its semantics [D]', () => {
  derived('MAT-LN-09-cal', 'every sequent the search proves in ln3 is valid for the exact semantics of Def. 5.3.1', () => {
    const fs = ['p', 'q', '¬p', 'p ⊗ p', 'p → q'];
    const sides = multisetsUpTo(fs, 2);
    let proved = 0;
    for (const l of sides) {
      for (const r of multisetsUpTo(fs, 1)) {
        const text = `${l.join(', ')} ⇒ ${r.join(', ')}`;
        const res = run('ln3', text, { maxNodes: 4000, maxDepth: 12 });
        if (res.status === 'proved') {
          proved++;
          expect(foldValid('ln3', text), `ln3 proves ${text} but it is not valid`).toBe(true);
        }
      }
    }
    expect(proved).toBeGreaterThan(10);
  });

  derived('MAT-LN-09-cal-ex', 'the bounded contraction 3 → 2 is used: ⇒ (p →₃ q) → (p →₂ q) has a derivation in ln3 (replayed by the kernel) and none in LA', () => {
    const X1 = 'p → q';
    const X2 = 'p → (p → q)';
    const X3 = 'p → (p → (p → q))';
    const idp = step('ln3', 'id', 'p ⇒ p', []);
    const idq = step('ln3', 'id', 'q ⇒ q', []);
    const s1 = step('ln3', 'imp_L', `${X1}, p ⇒ q`, [idp, idq]);
    const s2 = step('ln3', 'imp_L', `${X2}, p, p ⇒ q`, [idp, s1]);
    const s3 = step('ln3', 'imp_L', `${X3}, p, p, p ⇒ q`, [idp, s2]);
    const s4 = step('ln3', 'CLn', `${X3}, p, p ⇒ q`, [s3]); // 3 copies of p into 2
    const s5 = step('ln3', 'imp_R', `${X3}, p ⇒ ${X1}`, [s4]);
    const s6 = step('ln3', 'imp_R', `${X3} ⇒ ${X2}`, [s5]);
    const goal = `⇒ (${X3}) → (${X2})`;
    const s7 = step('ln3', 'imp_R', goal, [s6]);
    expect(Proof.isProof(s7)).toBe(true);
    expect(s7.hypotheses).toEqual([]);
    expect(foldValid('ln3', goal)).toBe(true);
    // without contraction (LA) the sequent has no proof: the exhaustive search of LA refutes it
    expect(run('la', goal).status).toBe('refuted');
    // and the premise of the contraction needs the third copy: 2 → 1 is not a rule of ln3
    expect(run('ln3', 'p ⇒ p ⊗ p', { maxNodes: 4000, maxDepth: 12 }).status).not.toBe('proved');
  });

  derived('MAT-LN-09-rule', 'the bounded contraction of the calculus is the 3 → 2 rule: CL_n has A{3} as its premise and A{2} as its conclusion', () => {
    const cl = reg.logic('ln3').calculus.rules.get('CLn');
    expect(cl).toBeDefined();
    const sw = reg.logicDoc('ln3').switches?.contraction_left;
    expect(sw).toEqual({ bound: 2 });
  });
});

// ------------------------------------------------------------------ da Costa

describe('MAT-DC [D]: the refutation matrix of da Costa', () => {
  const POSTULATES: readonly (readonly [string, string])[] = [
    ['(1)', 'p ⊃ (q ⊃ p)'],
    ['(2)', '(p ⊃ q) ⊃ ((p ⊃ (q ⊃ r)) ⊃ (p ⊃ r))'],
    ['(4)', 'p ∧ q ⊃ p'],
    ['(5)', 'p ∧ q ⊃ q'],
    ['(6)', 'p ⊃ (q ⊃ p ∧ q)'],
    ['(7)', 'p ⊃ p ∨ q'],
    ['(8)', 'q ⊃ p ∨ q'],
    ['(9)', '(p ⊃ r) ⊃ ((q ⊃ r) ⊃ (p ∨ q ⊃ r))'],
    ['(10)', 'p ∨ ¬p'],
    ['(11)', '¬¬p ⊃ p'],
    ['(12)', '¬(q ∧ ¬q) ⊃ ((p ⊃ q) ⊃ ((p ⊃ ¬q) ⊃ ¬p))'],
    ['(13)', '¬(p ∧ ¬p) ∧ ¬(q ∧ ¬q) ⊃ ¬((p ∧ q) ∧ ¬(p ∧ q))'],
    ['(14)', '¬(p ∧ ¬p) ∧ ¬(q ∧ ¬q) ⊃ ¬((p ∨ q) ∧ ¬(p ∨ q))'],
    ['(15)', '¬(p ∧ ¬p) ∧ ¬(q ∧ ¬q) ⊃ ¬((p ⊃ q) ∧ ¬(p ⊃ q))'],
  ];

  derived('MAT-DC-16', 'the postulates (1), (2), (4)-(15) always take a designated value and modus ponens preserves designated values', () => {
    for (const [name, s] of POSTULATES) expect(validIn('c1-matrix', `⇒ ${s}`), `postulate ${name}`).toBe(true);
    const D = ['1', '2'];
    for (const a of D) for (const b of ['1', '2', '3']) {
      if (D.includes(opValue('dc74', 'imp', a, b))) expect(D, `MP at ${a}, ${b}`).toContain(b);
    }
  });

  derived('MAT-DC-17', 'A ∨ ¬A and ¬¬A ⊃ A are valid in the matrix (2 is the "paradoxical" value: ¬2 = 1)', () => {
    expect(validIn('c1-matrix', '⇒ p ∨ ¬p')).toBe(true);
    expect(validIn('c1-matrix', '⇒ ¬¬p ⊃ p')).toBe(true);
    expect(opValue('dc74', 'neg', '2')).toBe('1');
  });

  derived('MAT-DC-18', 'dC74 Def. 1, Thm. 5 (read on the matrix): with ¬*A := ¬A ∧ A°, A ∨ ¬*A and ¬*(A ∧ ¬*A) are designated; ¬* takes 3, 3, 1 on 1, 2, 3', () => {
    const star = (a: string): string => `(¬(${a}) ∧ ¬((${a}) ∧ ¬(${a})))`;
    expect(validIn('c1-matrix', `⇒ p ∨ ${star('p')}`)).toBe(true);
    expect(validIn('c1-matrix', `⇒ ${star(`p ∧ ${star('p')}`)}`)).toBe(true);
    expect(['1', '2', '3'].map((a) => valueIn('c1-matrix', star('p'), { p: a }))).toEqual(['3', '3', '1']);
  });
});

// ------------------------------------------------------------------ LP

describe('MAT-LP [D]: LP of Priest', () => {
  const LP = 'kleene-basic:lp';

  derived('MAT-LP-07', 'Pri79: ⇒ A ↔ A and A ↔ B ⇒ A → B are valid; A, A ↔ B ⇒ B is not (A = p, B = f)', () => {
    const iff = (a: string, b: string): string => `((${a}) → (${b})) ∧ ((${b}) → (${a}))`;
    expect(validIn(LP, `⇒ ${iff('p', 'p')}`)).toBe(true);
    expect(validIn(LP, `${iff('p', 'q')} ⇒ p → q`)).toBe(true);
    expect(validIn(LP, `p, ${iff('p', 'q')} ⇒ q`)).toBe(false);
    expect(refutedBy(LP, `p, ${iff('p', 'q')} ⇒ q`, { p: '½', q: '0' })).toBe(true);
  });

  derived('MAT-LP-08', '⇒ (p → q) ∨ (q → p) is valid', () => {
    expect(validIn(LP, '⇒ (p → q) ∨ (q → p)')).toBe(true);
  });

  derived('MAT-LP-09', 'the arrow of Priest is the material one: p → q takes the value of ¬p ∨ q, and p at (p, p) and (p, f)', () => {
    for (const a of ['0', '½', '1']) {
      for (const b of ['0', '½', '1']) {
        expect(valueIn(LP, 'p → q', { p: a, q: b }), `${a} → ${b}`).toBe(valueIn(LP, '¬p ∨ q', { p: a, q: b }));
      }
    }
    expect(valueIn(LP, 'p → q', { p: '½', q: '½' })).toBe('½');
    expect(valueIn(LP, 'p → q', { p: '½', q: '0' })).toBe('½');
  });
});
