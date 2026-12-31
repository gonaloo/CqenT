// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { one } from '../../core/sequents/construct';
import { parseSequent } from '../../core/sequents/parse';
import { searchLogic } from '../../core/search/backward';
import type { Formula } from '../../core/syntax/formula';
import type { GirardVariant } from '../../core/transform/translate';
import { reg } from './registry';

/** The glyph variant of Girard's maps that Thm. 5.2.8 selects (see docs/errata-gentzen.md). */
export const GIRARD_VARIANT: GirardVariant = 'printed';

export type GirardCase = { left: string[]; right: string[]; valid: boolean };

const c = (left: string[], right: string[], valid: boolean): GirardCase => ({ left, right, valid });

/** Small LK sequents: valid ones and invalid ones (all over the atoms p, q, r). */
export const girardCases: GirardCase[] = [
  c(['p'], ['p'], true),
  c([], ['p ∨ ¬p'], true),
  c(['p ∧ q'], ['p'], true),
  c([], ['p ⊃ (q ⊃ p)'], true),
  c(['p', 'p ⊃ q'], ['q'], true),
  c(['p ∨ q'], ['q ∨ p'], true),
  c(['p ∧ q'], ['q ∧ p'], true),
  c(['¬¬p'], ['p'], true),
  c([], ['((p ⊃ q) ⊃ p) ⊃ p'], true),
  c(['p ⊃ q', 'q ⊃ r'], ['p ⊃ r'], true),
  c(['p ∨ q', '¬p'], ['q'], true),
  c(['p'], ['q'], false),
  c([], ['p'], false),
  c(['p ∨ q'], ['p'], false),
  c(['p ⊃ q'], ['q ⊃ p'], false),
  c(['p ⊃ q'], ['p'], false),
  c([], ['p ∨ q'], false),
  c(['p ∧ q'], ['¬p'], false),
];

export function provedInLK(left: readonly Formula[], right: readonly Formula[]): boolean {
  const l = reg.logic('lk');
  const s = parseSequent(
    `${left.map(show).join(', ')} ⇒ ${right.map(show).join(', ')}`,
    l.calculus.signature,
    l.calculus.format.ctx,
  );
  return searchLogic(reg, 'lk', s).status === 'proved';
}

import { printFormula } from '../../core/syntax/print';
const show = (f: Formula): string => printFormula(f, reg.logic('lk').calculus.signature);

export function provedInCLL(items: readonly Formula[]): boolean {
  // `proved` is kernel-verified either way; the cheap budget-0 search finds most proofs first
  const goal = one('multiset', items);
  if (searchLogic(reg, 'cll', goal, { contractionBudget: 0 }).status === 'proved') return true;
  return searchLogic(reg, 'cll', goal).status === 'proved';
}
