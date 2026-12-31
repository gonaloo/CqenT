// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import type { Sequent } from '../sequents/types';
import type { Formula } from '../syntax/formula';
import type { Signature } from '../syntax/signature';
import { evalFormula } from './evaluate';
import { atomChoicesOf, singleMatrix, VACUOUS } from './standard';
import type { Leaf, SemLogic, Std, Valuation, Verdict } from './standard';
import { atomValuations, spaceValuations } from './space';
import type { ValSpace } from './space';

export class SemanticsError extends Error {}

/** All valuations of `names` over a domain of `size` values (see `atomValuations`). */
export const valuations = atomValuations;

/** The (premise, conclusion) leaves of a level-0 standard. */
export function level0Leaves(std: Std): { readonly prem: Leaf; readonly conc: Leaf } {
  if (std.kind === 'pair' && std.prem.kind === 'leaf' && std.conc.kind === 'leaf') {
    return { prem: std.prem, conc: std.conc };
  }
  if (std.kind === 'leaf') return { prem: std, conc: std };
  throw new SemanticsError('Not a level-0 standard');
}

/** Does `v` refute the inference `left ⇒ right`? (all premises designated, no conclusion) */
export function refutes(
  std: Std,
  left: readonly Formula[],
  right: readonly Formula[],
  v: Valuation,
): boolean {
  const { prem, conc } = level0Leaves(std);
  return (
    left.every((f) => prem.designated.has(evalFormula(prem.matrix, f, v))) &&
    !right.some((f) => conc.designated.has(evalFormula(conc.matrix, f, v)))
  );
}

/** Level-0 validity (local = global at this level) with a counter-valuation when invalid. */
export function checkInference0(
  std: Std,
  left: readonly Formula[],
  right: readonly Formula[],
  space?: ValSpace,
  sig?: Signature,
): Verdict {
  const { prem, conc } = level0Leaves(std);
  if (prem.matrix.domain.length !== conc.matrix.domain.length) {
    throw new SemanticsError('Leaves of a standard must share the domain');
  }
  if (space !== undefined && (space.base !== 'atoms' || space.fixpoint !== undefined)) {
    singleMatrix(std); // V17
  }
  let any = false;
  for (const v of spaceValuations(space, prem.matrix, [...left, ...right], atomChoicesOf(std), sig)) {
    any = true;
    if (refutes(std, left, right, v)) {
      return { valid: false, counterexample: { kind: 'valuation', v } };
    }
  }
  return any ? { valid: true, method: 'exhaustive' } : VACUOUS;
}

/**
 * Validity of a two-sided sequent in a semantic logic of level 0. The table of names comes from
 * the signature of the logic: a query with names uses a copy of the logic over the signature
 * with the table declared (`signatureWithNames`).
 */
export function checkSequent0(logic: SemLogic, s: Sequent): Verdict {
  if (s.fmt !== 'two') throw new SemanticsError(`Cannot evaluate a '${s.fmt}' sequent at level 0`);
  if (logic.std.kind === 'omega') {
    return checkInference0(logic.std.at(0), s.left, s.right, logic.space, logic.signature);
  }
  return checkInference0(logic.std, s.left, s.right, logic.space, logic.signature);
}
