// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Exhaustive decision of cut-free derivability in CLNW for a goal, by saturation over the sequents with
// at most two formulas built from the subformulas of the goal. It is sound and complete under two results
// of the source: every derivable sequent of CLNW has at most two formulas [DaRe21 Prop. 3.8, p. 377] and
// Cut is eliminable [DaRe21 Rem. 3.2, p. 375], so a derivation of the goal needs no cut and only sequents
// of this finite universe (the subformula property of the cut-free rules). The saturation applies every
// non-Cut rule of the calculus, through its own matcher, to every sequent of the universe until nothing new
// is derived; a rule instance whose premises leave the universe (a contraction on a sequent with two
// formulas has a premise with three) has an underivable premise by Prop. 3.8.

import { ruleCandidates } from '../../core/rules/match';
import { sequentKey } from '../../core/sequents/equal';
import type { Sequent } from '../../core/sequents/types';
import type { Formula } from '../../core/syntax/formula';
import { formulaKey } from '../../core/syntax/formulas';
import { reg, seq, textOfFormula } from './gentzen2';

function subformulas(f: Formula, out: Map<string, Formula>): void {
  out.set(formulaKey(f), f);
  if (f.kind === 'app') for (const a of f.args) subformulas(a, out);
}

/** Every derivable sequent (cut-free) of the universe of `goal`, as sequent keys. */
export function clnwDerivableUniverse(goal: string): { derivable: ReadonlySet<string>; size: number } {
  const calc = reg.logic('clnw').calculus;
  const g = seq('clnw', goal);
  if (g.fmt !== 'two') throw new Error('two-sided');
  const fs = new Map<string, Formula>();
  for (const f of [...g.left, ...g.right]) subformulas(f, fs);
  const texts = [...fs.values()].map((f) => textOfFormula(f, 'clnw'));
  const multisets = (max: number): string[][] => {
    const out: string[][] = [[]];
    for (let i = 0; i < texts.length; i++) {
      if (max >= 1) out.push([texts[i] as string]);
      for (let j = i; j < texts.length && max >= 2; j++) out.push([texts[i] as string, texts[j] as string]);
    }
    return out;
  };
  const universe: Sequent[] = [];
  for (const l of multisets(2)) {
    for (const r of multisets(2)) {
      if (l.length + r.length <= 2) universe.push(seq('clnw', `${l.join(', ')} ⇒ ${r.join(', ')}`));
    }
  }
  const rules = [...calc.rules.values()].filter((r) => r.structural?.kind !== 'cut');
  const derived = new Set<string>();
  for (let changed = true; changed; ) {
    changed = false;
    for (const s of universe) {
      const k = sequentKey(s);
      if (derived.has(k)) continue;
      const ok = rules.some((r) =>
        [...ruleCandidates(calc, r, s)].some(
          (c) => c.unbound.length === 0 && c.premises.every((p) => derived.has(sequentKey(p))),
        ),
      );
      if (ok) {
        derived.add(k);
        changed = true;
      }
    }
  }
  return { derivable: derived, size: universe.length };
}

/** Is the goal derivable without Cut in CLNW? Decided exhaustively (see the header). */
export function clnwDerivableExhaustive(goal: string): boolean {
  return clnwDerivableUniverse(goal).derivable.has(sequentKey(seq('clnw', goal)));
}
