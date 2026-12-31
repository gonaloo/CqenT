// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Deductions of the reader ([D] in docs/fichas/schutte-eliminacion.md) about the calculi with elimination rules
// of [TB25]: semantic witnesses of non-derivability. The argument is soundness: if every rule of a calculus is
// locally xy-valid at a valuation `v` (v is in its local range) and `v` xy-satisfies the hypotheses of a
// metainference but not its conclusion, the metainference is not derivable. The ranges are computed over a finite
// pool (tests/helpers/ranges.ts); the witnesses are the ones of the sheet. If one fails, report it to the
// architect (do not edit it away).

import { describe, expect } from 'vitest';
import type { Calculus } from '../../core/rules/types';
import { parseSequent } from '../../core/sequents/parse';
import type { Sequent } from '../../core/sequents/types';
import type { Formula } from '../../core/syntax/formula';
import { formulaKey } from '../../core/syntax/formulas';
import { derived } from '../helpers/fact';
import { localRange, poolOf, ruleInstances, satisfies, withoutConstants } from '../helpers/ranges';
import type { Mode } from '../helpers/ranges';
import { reg } from '../helpers/registry';

const LKCE = reg.logic('lk-c-e').calculus;
const LKC = withoutConstants('st-lk', 'lk-c-derived'); // LK^{-c}
const POOL = poolOf(LKCE, ['p', 'q', '¬p', 'p ∧ q', 'p ∨ q', 'p ⊃ q']);
const ATOMS = poolOf(LKCE, ['p', 'q']);
const KEYS = POOL.map(formulaKey);

const sq = (c: Calculus, t: string): Sequent => parseSequent(t, c.signature, c.format.ctx);
const vecs = (calc: Calculus, mode: Mode): number[][] =>
  [...localRange(calc, mode, POOL, ATOMS)].map((s) => s.split(',').map(Number));
const valOf = (vec: readonly number[]) => (f: Formula): number => vec[KEYS.indexOf(formulaKey(f))] as number;

/** A valuation of the range that xy-satisfies all `premises` and not `conclusion`: a witness of non-derivability. */
function witness(calc: Calculus, mode: Mode, premises: readonly string[], conclusion: string): number[] | undefined {
  return vecs(calc, mode).find((v) => {
    const val = valOf(v);
    return premises.every((t) => satisfies(mode, sq(calc, t), val)) && !satisfies(mode, sq(calc, conclusion), val);
  });
}

describe('derived: LK^{-c} and LK^{-c}_{+E}', () => {
  derived('DERIVED-ELIM-01', 'the elimination rules shrink the local st range strictly: the range of LK^{-c}_{+E} is contained in that of LK^{-c} (V^SK ⊂ V^Sch)', () => {
    const big = new Set(vecs(LKC, 'st').map((v) => v.join(',')));
    const small = vecs(LKCE, 'st').map((v) => v.join(','));
    expect(small.every((v) => big.has(v))).toBe(true);
    expect(small.length).toBeLessThan(big.size);
  });

  derived('DERIVED-ELIM-02', 'Ex. 34(b): ¬φ ⇒ φ / ⇒ φ is not derivable in LK^{-c} (witness φ = 0, ¬φ = ½ in V^Sch; every rule of LK^{-c} is valid there) and it is valid in the range of LK^{-c}_{+E}', () => {
    const w = witness(LKC, 'st', ['¬p ⇒ p'], '⇒ p');
    expect(w).toBeDefined();
    expect(witness(LKCE, 'st', ['¬p ⇒ p'], '⇒ p')).toBeUndefined();
  });

  derived('DERIVED-ELIM-03', 'Ex. 34(c): MMP ⇒ φ ⊃ ψ ; ⇒ φ / ⇒ ψ is not derivable in LK^{-c} nor in LK^{-c}_{+E} (witness φ = ½, ψ = 0, φ ⊃ ψ = ½, which is in V^SK)', () => {
    const w = witness(LKCE, 'st', ['⇒ p ⊃ q', '⇒ p'], '⇒ q');
    expect(w).toBeDefined();
    const v = valOf(w as number[]);
    expect([v(POOL[0] as Formula), v(POOL[1] as Formula), v(POOL[5] as Formula)]).toEqual([0.5, 0, 0.5]);
    expect(witness(LKC, 'st', ['⇒ p ⊃ q', '⇒ p'], '⇒ q')).toBeDefined(); // V^SK ⊂ V^Sch
  });

  derived('DERIVED-ELIM-04', 'none of the eleven elimination rules is derivable in LK^{-c}: each fails at a valuation of the local range of LK^{-c} (V^Sch); admissible but not derivable', () => {
    let n = 0;
    for (const inst of ruleInstances(LKCE, ATOMS)) {
      if (!/_e\d?$/.test(inst.rule)) continue;
      const all = [inst.conclusion, ...inst.premises];
      const keys = new Set(KEYS);
      if (!all.every((s) => s.fmt === 'two' && [...s.left, ...s.right].every((f) => keys.has(formulaKey(f))))) continue;
      const bad = vecs(LKC, 'st').find((v) => {
        const val = valOf(v);
        return inst.premises.every((p) => satisfies('st', p, val)) && !satisfies('st', inst.conclusion, val);
      });
      expect(bad, inst.rule).toBeDefined();
      n++;
    }
    expect(n).toBe(11);
  });

  derived('DERIVED-ELIM-05', 'Ex. 34(a): φ ⇒ ¬φ / ⇒ ¬φ is valid in every valuation of the local range of LK^{-c}, as a derivable rule must be', () => {
    expect(witness(LKC, 'st', ['p ⇒ ¬p'], '⇒ ¬p')).toBeUndefined();
  });

  derived('DERIVED-ELIM-06', 'Ex. 25: the axiom ⇒ p ∧ ¬p holds at a valuation of the range of LK^{-c} (for instance p = 1, q = 0, ¬p = 0, p ∧ ¬p = ½) where p ⇒ q fails, so LK^{-c}° does not prove p ⇒ q (LK^{-c}_{+E}° does: MET-01-03)', () => {
    const pool = poolOf(LKCE, ['p', 'q', '¬p', 'p ∧ ¬p']);
    const keys = pool.map(formulaKey);
    const find = (calc: Calculus): number[] | undefined =>
      [...localRange(calc, 'st', pool, ATOMS)].map((s) => s.split(',').map(Number)).find((vec) => {
        const val = (f: Formula): number => vec[keys.indexOf(formulaKey(f))] as number;
        return satisfies('st', sq(calc, '⇒ p ∧ ¬p'), val) && !satisfies('st', sq(calc, 'p ⇒ q'), val);
      });
    expect(find(LKC)).toBeDefined();
  });

  derived('DERIVED-ELIM-07', 'link 3 of Fact 3.3.7 (p∧q ⇒ / r∧s, p, q, r, s ⇒) is valid in V^SK, as ST^SK says, so it is in the range of LK^{-c}_{+E}', () => {
    const pool = poolOf(LKCE, ['p', 'q', 'r', 's', 'p ∧ q', 'r ∧ s']);
    const keys = pool.map(formulaKey);
    const atoms = poolOf(LKCE, ['p', 'q', 'r', 's']);
    const bad = [...localRange(LKCE, 'st', pool, atoms)].map((s) => s.split(',').map(Number)).find((vec) => {
      const val = (f: Formula): number => vec[keys.indexOf(formulaKey(f))] as number;
      return satisfies('st', sq(LKCE, 'p ∧ q ⇒'), val) && !satisfies('st', sq(LKCE, 'r ∧ s, p, q, r, s ⇒'), val);
    });
    expect(bad).toBeUndefined();
  });
});
