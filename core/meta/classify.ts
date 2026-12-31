// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Classification of a formula by what a logic validates about it, the proposal of Barrio and Pailos
// [BP21 p. 267; docs/fichas/inventario-metainferencial.md, G3-25]: a formula is a tautology of the
// logic when `⇒ A` is valid, a logical falsity when `A ⇒` is valid, and a contingency otherwise. In
// CL `p ∧ ¬p` is a falsity; in LP it is a contingency. A logic that validates both (an
// explosive or an empty space) makes the formula `trivial`: the sources do not name that case.

import { two } from '../sequents/construct';
import type { Notion, SemLogic } from '../semantics/standard';
import type { Formula } from '../syntax/formula';
import { check } from './validity';

export type FormulaClass = 'tautology' | 'falsity' | 'contingency' | 'trivial';

/** The class of `A` in `logic` (local validity unless `notion` says otherwise). */
export function classifyFormula(logic: SemLogic, a: Formula, notion?: Notion): FormulaClass {
  const taut = check(logic, two('set', [], [a]), notion).valid;
  const fals = check(logic, two('set', [a], []), notion).valid;
  if (taut && fals) return 'trivial';
  if (taut) return 'tautology';
  return fals ? 'falsity' : 'contingency';
}
