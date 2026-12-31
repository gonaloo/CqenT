// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import type { Label } from './types';

export const S: Label = { kind: 's' };
export const T: Label = { kind: 't' };
export class LabelError extends Error {}

/** Pair of labels; label trees must be balanced (both components of the same depth). */
export function pairLabel(prem: Label, conc: Label): Label {
  if (labelDepth(prem) !== labelDepth(conc)) {
    throw new LabelError('Unbalanced label tree: both components must have the same depth');
  }
  return { kind: 'pair', prem, conc };
}

export function labelKey(l: Label): string {
  return l.kind === 'pair' ? `<${labelKey(l.prem)}${labelKey(l.conc)}>` : l.kind;
}

export function equalLabels(a: Label, b: Label): boolean {
  return labelKey(a) === labelKey(b);
}

/** Depth of a label tree (leaves are 0). Note: depth = D9 level + 1 for objects of that level. */
export function labelDepth(l: Label): number {
  return l.kind === 'pair' ? 1 + labelDepth(l.prem) : 0; // balanced: both sides agree
}

/** Bar of a label: s<->t, and pair(a,b) -> pair(b,a) (not recursive). */
export function barLabel(l: Label): Label {
  switch (l.kind) {
    case 's':
      return T;
    case 't':
      return S;
    case 'pair':
      return pairLabel(l.conc, l.prem);
  }
}
