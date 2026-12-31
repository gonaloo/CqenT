// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Countermodels from G3SK and G3SKω [CTL22 §3.2-3.3]. Every rule is invertible, so a sequent is
// invalid iff some premise of the (first) rule that applies is invalid; a sequent with no rule and
// no axiom has only labelled atoms, and the quasi-initial sequent `t:P ⇒ s:P` (valid for no
// valuation) tells which value of P to pick. The quasi-initial sequents are used here only to read
// the valuation off a failed branch: they are never rules of the calculus.

import type { Registry } from '../../definitions/registry';
import { ruleCandidates } from '../../rules/match';
import type { Sequent } from '../../sequents/types';
import type { Valuation } from '../../semantics/standard';

/** Index of the values 0 < ½ < 1 of the strong Kleene matrix. */
const HALF = 1;
const ONE = 2;

/** The valuation (over {0, ½, 1}) that falsifies an irreducible labelled sequent of atoms. */
function valuationOf(g: Sequent): Valuation {
  if (g.fmt !== 'labelled') throw new Error('Expected a labelled sequent');
  const lo = new Map<string, number>(); // lower bounds forced by the left side
  const hi = new Map<string, number>(); // upper bounds forced by the right side
  const note = (m: Map<string, number>, name: string, v: number, up: boolean): void => {
    const cur = m.get(name);
    m.set(name, cur === undefined ? v : up ? Math.min(cur, v) : Math.max(cur, v));
  };
  for (const it of g.left) {
    if (it.body.kind === 'atom') {
      // s:P needs v(P) = 1; t:P needs v(P) >= ½
      note(lo, it.body.name, it.label.kind === 's' ? ONE : HALF, false);
    }
  }
  for (const it of g.right) {
    if (it.body.kind === 'atom') {
      // s:P needs v(P) <= ½; t:P needs v(P) = 0
      note(hi, it.body.name, it.label.kind === 's' ? HALF : 0, true);
    }
  }
  const names = new Set([...lo.keys(), ...hi.keys()]);
  return new Map([...names].map((n) => [n, lo.get(n) ?? 0]));
}

/**
 * A valuation that falsifies `goal` in the labelled calculus `logicId` (g3sk, g3sk-half,
 * g3sk-omega, ...), or null when the sequent is derivable (valid).
 */
export function g3skCountermodel(reg: Registry, logicId: string, goal: Sequent): Valuation | null {
  const calc = reg.logic(logicId).calculus;
  const rules = [...calc.rules.values()];
  const axioms = rules.filter((r) => r.role === 'axiom' && r.premises.length === 0);
  const operational = rules.filter((r) => r.role === 'operational');
  function go(g: Sequent): Valuation | null {
    for (const ax of axioms) {
      for (const c of ruleCandidates(calc, ax, g)) if (c.unbound.length === 0) return null;
    }
    for (const rule of operational) {
      for (const c of ruleCandidates(calc, rule, g)) {
        if (c.unbound.length > 0) continue;
        for (const p of c.premises) {
          const m = go(p);
          if (m !== null) return m;
        }
        return null;
      }
    }
    return valuationOf(g);
  }
  return go(goal);
}
