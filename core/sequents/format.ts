// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import type { Sequent, SequentFormat } from './types';

/** Returns a reason when `s` violates `f`, or null when it conforms. */
export function formatViolation(s: Sequent, f: SequentFormat): string | null {
  if (s.fmt !== f.fmt) return `expected a '${f.fmt}' sequent, got '${s.fmt}'`;
  if (s.fmt !== 'meta' && s.fmt !== 'struct' && s.ctx !== f.ctx) return `expected context '${f.ctx}', got '${s.ctx}'`;
  if (s.fmt === 'two' || s.fmt === 'anti' || s.fmt === 'labelled') {
    if (f.minLeft !== undefined && s.left.length < f.minLeft) {
      return `antecedent has fewer than ${f.minLeft} formulas`;
    }
    if (f.maxLeft !== undefined && s.left.length > f.maxLeft) {
      return `antecedent has more than ${f.maxLeft} formulas`;
    }
    if (f.maxRight !== undefined && s.right.length > f.maxRight) {
      return `succedent has more than ${f.maxRight} formulas`;
    }
    if (f.minRight !== undefined && s.right.length < f.minRight) {
      return `succedent has fewer than ${f.minRight} formulas`;
    }
  }
  if (s.fmt === 'struct' && f.rightFormula === true && s.right.kind !== 'leaf') {
    return 'the succedent must be a single formula';
  }
  if (s.fmt === 'hyper') {
    const min = f.minComponents ?? 1;
    if (s.components.length < min) return `fewer than ${min} components`;
    if (f.component !== undefined) {
      for (const c of s.components) {
        const bad = formatViolation(c, f.component);
        if (bad !== null) return `component: ${bad}`;
      }
    }
  }
  if (s.fmt === 'meta') {
    if (f.level !== undefined && s.level !== f.level) {
      return `expected level ${f.level}, got ${s.level}`;
    }
    if (f.maxConclusions !== undefined && s.conclusions.length > f.maxConclusions) {
      return `more than ${f.maxConclusions} conclusions`;
    }
  }
  return null;
}
