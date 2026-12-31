// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// A side of a rule pattern with no context variable matches EXACTLY (annex R1, point 3 of
// docs/plan-v1.1.md): the axioms of a Hilbert system with hypotheses have an empty left side and
// must not apply to a sequent that has assumptions; `hyp: A ⊢ A` has exactly one formula.

import { describe, expect, it } from 'vitest';
import { ruleCandidates } from '../../core/rules/match';
import { reg, seq } from '../helpers/hilbert';

const cands = (id: string, rule: string, goal: string): number => {
  const calc = reg.logic(id).calculus;
  const r = calc.rules.get(rule);
  if (r === undefined) throw new Error(`no rule ${rule}`);
  return [...ruleCandidates(calc, r, seq(id, goal))].length;
};

describe('exact matching of a side without a context variable', () => {
  it('an axiom with an empty left side matches only an empty left side (hl, F1)', () => {
    expect(cands('hl', 'F1', '⊢ p → p')).toBe(1);
    expect(cands('hl', 'F1', 'q ⊢ p → p')).toBe(0);
    expect(cands('hl', 'F1', 'q, q ⊢ p → p')).toBe(0);
  });

  it('hyp matches one formula on the left, equal to the right one', () => {
    expect(cands('hl', 'hyp', 'p ⊢ p')).toBe(1);
    expect(cands('hl', 'hyp', 'p, q ⊢ p')).toBe(0);
    expect(cands('hl', 'hyp', '⊢ p')).toBe(0);
    expect(cands('hl', 'hyp', 'p ⊢ q')).toBe(0);
  });

  it('the rule on theorems R5 of hl-e needs an empty context in the conclusion', () => {
    expect(cands('hl-e', 'R5', '⊢ !(p → p)')).toBe(1);
    expect(cands('hl-e', 'R5', 'q ⊢ !(p → p)')).toBe(0);
  });

  it('a theorem-only system (max_left: 0) has the same exact axioms', () => {
    expect(cands('r-imp', 'S1', '⊢ p → p')).toBe(1);
    expect(cands('r-imp', 'S1', '⊢ p → q')).toBe(0);
  });

  it('with a context variable the rule matches any context (MP of hl)', () => {
    expect(cands('hl', 'MP', 'p, q ⊢ r')).toBeGreaterThan(0);
  });
});
