// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Classification of the rules of a calculus for backward search, and the closure of a goal
// by an axiom followed by weakenings (weakening is only ever used at the leaves).

import { infer } from '../kernel';
import type { Proof } from '../kernel';
import { ruleCandidates, withFormula } from '../rules/match';
import type { Candidate } from '../rules/match';
import type { Calculus, RuleSchema } from '../rules/types';
import { equalSequent } from '../sequents/equal';
import { formatViolation } from '../sequents/format';
import type { Sequent } from '../sequents/types';

export type Prep = {
  readonly axioms: readonly RuleSchema[];
  readonly invertible: readonly RuleSchema[];
  readonly others: readonly RuleSchema[];
  /** Weakening rule per slot. */
  readonly weakening: ReadonlyMap<string, RuleSchema>;
  /** Contraction rules per slot. */
  readonly contraction: ReadonlyMap<string, readonly RuleSchema[]>;
};

const cache = new WeakMap<Calculus, Prep>();

export function prepare(calc: Calculus): Prep {
  const hit = cache.get(calc);
  if (hit !== undefined) return hit;
  const axioms: RuleSchema[] = [];
  const invertible: RuleSchema[] = [];
  const others: RuleSchema[] = [];
  const weakening = new Map<string, RuleSchema>();
  const contraction = new Map<string, RuleSchema[]>();
  for (const r of calc.rules.values()) {
    if (r.search === false) continue; // explicit exclusion (V32)
    if (r.role === 'axiom' && r.premises.length === 0) axioms.push(r);
    else if (
      r.role === 'operational' ||
      // `search: true` brings a structural rule without slot (BW, mingle) into the search as an operational one
      (r.role === 'structural' && r.search === true && r.structural?.slot === undefined)
    ) {
      (r.invertible === true ? invertible : others).push(r);
    } else if (r.role === 'structural' && r.structural?.slot !== undefined) {
      const slot = r.structural.slot;
      if (r.structural.kind === 'weakening' && !weakening.has(slot)) weakening.set(slot, r);
      if (r.structural.kind === 'contraction')
        contraction.set(slot, [...(contraction.get(slot) ?? []), r]);
    }
  }
  const prep = { axioms, invertible, others, weakening, contraction };
  cache.set(calc, prep);
  return prep;
}

/** The candidate of `rule` on `target` whose single premise is `premise` (structural steps). */
export function findStep(
  calc: Calculus,
  rule: RuleSchema,
  target: Sequent,
  premise: Sequent,
): Candidate | null {
  for (const c of ruleCandidates(calc, rule, target)) {
    const p = c.premises[0];
    if (
      c.unbound.length === 0 &&
      c.premises.length === 1 &&
      p !== undefined &&
      equalSequent(p, premise)
    ) {
      return c;
    }
  }
  return null;
}

/** Close `goal` with an axiom plus weakenings on the formulas the axiom does not mention. */
export function tryClosure(calc: Calculus, prep: Prep, goal: Sequent): Proof | null {
  if (prep.weakening.size === 0) return null;
  const absorb = new Set(prep.weakening.keys());
  for (const ax of prep.axioms) {
    for (const cand of ruleCandidates(calc, ax, goal, { absorb })) {
      if (cand.unbound.length > 0) continue;
      let proof = infer(calc, ax.id, cand.subst, []);
      let ok = true;
      for (const { slot, formulas } of cand.leftover) {
        const w = prep.weakening.get(slot);
        if (w === undefined) {
          ok = false;
          break;
        }
        for (const x of formulas) {
          const target = withFormula(proof.conclusion, slot, x);
          if (formatViolation(target, calc.format) !== null) {
            ok = false;
            break;
          }
          const step = findStep(calc, w, target, proof.conclusion);
          if (step === null) {
            ok = false;
            break;
          }
          proof = infer(calc, w.id, step.subst, [proof]);
        }
        if (!ok) break;
      }
      if (ok) return proof;
    }
  }
  return null;
}
