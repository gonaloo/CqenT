// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { formulaKey } from '../syntax/formulas';
import { labelKey } from './labels';
import { structKey } from './struct';
import type { Inf, LItem, Sequent } from './types';

export function infKey(i: Inf): string {
  return i.kind === 'inf'
    ? `(${i.left.map(infKey).join(',')}=>${i.right.map(infKey).join(',')})`
    : formulaKey(i);
}

export const litemKey = (it: LItem): string => `${labelKey(it.label)}:${infKey(it.body)}`;

const list = (xs: readonly string[]): string => `[${xs.join(',')}]`;

/**
 * Canonical key of a sequent. Sequents are canonicalised by their constructors, so key
 * equality is structural equality. A non-canonical (forged) value can only compare unequal.
 */
export function sequentKey(s: Sequent): string {
  switch (s.fmt) {
    case 'two':
    case 'anti':
      return `${s.fmt}/${s.ctx}${list(s.left.map(formulaKey))}${list(s.right.map(formulaKey))}`;
    case 'one':
      return `one/${s.ctx}${list(s.items.map(formulaKey))}`;
    case 'three':
      return `three/${s.ctx}${list(s.zero.map(formulaKey))}${list(s.half.map(formulaKey))}${list(s.one.map(formulaKey))}`;
    case 'labelled':
      return `labelled/${s.ctx}${list(s.left.map(litemKey))}${list(s.right.map(litemKey))}`;
    case 'struct':
      return `struct/${structKey(s.left)}/${structKey(s.right)}`;
    case 'hyper':
      return `hyper/${s.ctx}${list(s.components.map(sequentKey))}`;
    case 'meta':
      return `meta/${s.level}/${s.anti ? 'anti' : 'valid'}${list(s.premises.map(sequentKey))}${list(s.conclusions.map(sequentKey))}`;
  }
}

export function equalSequent(a: Sequent, b: Sequent): boolean {
  return a === b || sequentKey(a) === sequentKey(b);
}

/** Set equality of two lists of sequents. */
export function equalSequentSets(a: readonly Sequent[], b: readonly Sequent[]): boolean {
  const ka = new Set(a.map(sequentKey));
  const kb = new Set(b.map(sequentKey));
  return ka.size === kb.size && [...ka].every((k) => kb.has(k));
}
