// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Display calculi, second part B (P5.3c): facts deduced by the reader (docs/fichas/display.md,
// section 6) for LR of Paoli: DSP-54 as a bounded search ("not found up to depth d", which proves
// nothing about underivability), with positive controls that the same search does find the proofs
// of DSP-53 and the theorem of contraction. Sources: [Pao02] sec. 4.1.4, Props. 4.7-4.8; the
// relation with R follows from DSP-51.

import { describe, expect } from 'vitest';
import { boundedSearch, displayKit } from '../helpers/display';
import { derived } from '../helpers/fact';

describe('LR: bounded search (DSP-54)', () => {
  const k = displayKit('dl-lr');

  derived('DSP-54', 'Pao02 Prop. 4.7, p. 134 (∅ ⇒ A→(B→A) is not a theorem of R: not found up to depth 11)', () => {
    const r = boundedSearch(k, '∅ ⇒ p → (q → p)', 11);
    expect(r.found).toBe(false);
    expect(r.explored).toBeGreaterThan(1000);
  }, 60000);

  derived('DSP-54', 'DR02 sec. 4.9, p. 100 (p ; q ⇒ p, thinning on ";": not found up to depth 10; p , q ⇒ p is found)', () => {
    expect(boundedSearch(k, 'p ; q ⇒ p', 10).found).toBe(false);
    expect(boundedSearch(k, 'p , q ⇒ p', 4).found).toBe(true);
  }, 60000);

  derived('DSP-54', 'Pao02 p. 135 (positive controls of the bounded search: it finds the theorems of R it should)', () => {
    expect(boundedSearch(k, '∅ ⇒ p → p', 4).found).toBe(true);
    expect(boundedSearch(k, '∅ ⇒ (p → (p → q)) → (p → q)', 9).found).toBe(true);
    expect(boundedSearch(k, '∅ ⇒ (p → (q → r)) → (q → (p → r))', 12).found).toBe(true);
  }, 60000);
});
