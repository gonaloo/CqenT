// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Satisfaction of an object by a valuation, recursive in the standard tree [PD23 Defs. 2.2.2,
// 2.2.4, 2.2.5]: `v` satisfies `Π ⇒ₙ Σ` iff NOT (v satisfies every π of Π according to the
// premise standard and satisfies no σ of Σ according to the conclusion standard).
//
// Anti-objects (V21; TB25 Def. 4.3.5): `v` satisfies `Γ ⇏ Δ` iff it does not satisfy `Γ ⇒ Δ`, and the same for
// `Π ⇏ₙ Σ`. They can be nested anywhere in a metainference: a premise or a conclusion may be an anti-object.

import type { Sequent } from '../sequents/types';
import { evalFormula } from '../semantics/evaluate';
import type { Std, Valuation } from '../semantics/standard';
import { atoms } from '../syntax/formulas';
import type { Formula } from '../syntax/formula';
import { LevelError } from './levels';

/** Sorted atom names occurring anywhere in an object. */
export function objectAtoms(obj: Sequent): string[] {
  const out = new Set<string>();
  const go = (s: Sequent): void => {
    switch (s.fmt) {
      case 'two':
      case 'anti':
        [...s.left, ...s.right].forEach((f: Formula) => atoms(f).forEach((a) => out.add(a)));
        return;
      case 'meta':
        [...s.premises, ...s.conclusions].forEach(go);
        return;
      default:
        throw new LevelError(`A '${s.fmt}' sequent is not a semantic object`);
    }
  };
  go(obj);
  return [...out].sort();
}

/** Every formula occurring in an object (the subformulas the valuations of a space must cover). */
export function objectFormulas(obj: Sequent): Formula[] {
  const out: Formula[] = [];
  const go = (s: Sequent): void => {
    switch (s.fmt) {
      case 'two':
      case 'anti':
        out.push(...s.left, ...s.right);
        return;
      case 'meta':
        [...s.premises, ...s.conclusions].forEach(go);
        return;
      default:
        throw new LevelError(`A '${s.fmt}' sequent is not a semantic object`);
    }
  };
  go(obj);
  return out;
}

/**
 * Does `u` satisfy `obj`? `std` must have depth level(obj) + 1 (see `atLevel`). Each leaf
 * evaluates formulas with its own matrix, so hybrid strong/weak standards work (D19).
 */
export function satisfies(u: Valuation, obj: Sequent, std: Std): boolean {
  if (std.kind !== 'pair') throw new LevelError('Standard too shallow for the object');
  if (obj.fmt === 'anti') return !satisfies(u, { ...obj, fmt: 'two' }, std);
  if (obj.fmt === 'two') {
    const { prem, conc } = std;
    if (prem.kind !== 'leaf' || conc.kind !== 'leaf') {
      throw new LevelError('A level-0 object needs a level-0 standard');
    }
    const allPrem = obj.left.every((f) => prem.designated.has(evalFormula(prem.matrix, f, u)));
    if (!allPrem) return true;
    return obj.right.some((f) => conc.designated.has(evalFormula(conc.matrix, f, u)));
  }
  if (obj.fmt === 'meta') {
    if (obj.anti) return !satisfies(u, { ...obj, anti: false }, std);
    const allPrem = obj.premises.every((p) => satisfies(u, p, std.prem));
    if (!allPrem) return true;
    return obj.conclusions.some((c) => satisfies(u, c, std.conc));
  }
  throw new LevelError(`A '${obj.fmt}' sequent is not a semantic object`);
}
