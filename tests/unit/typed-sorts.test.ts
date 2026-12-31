// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// R12.1.2: a goal typed by hand is validated by `sort` when it is entered (core/rules), without any
// change to the matcher. Typing as of Pao02 Def. 4.13, p. 131 (see sorts.test.ts).

import { describe, expect, it } from 'vitest';
import { sortViolation } from '../../core/rules/instantiate';
import { parseSequent } from '../../core/sequents/parse';
import { GoalSortError, parseGoal } from '../../ui/prover/goal';
import { parseOptionsFor } from '../../ui/lib/parse-options';
import { goalExample } from '../../ui/lib/goal-examples';
import { buildRegistry } from '../../ui/registry';

const reg = buildRegistry({});
const lr = reg.logic('dl-lr');
const { signature, format } = lr.calculus;
const glyph = (id: string): string => signature.structOps.get(id)?.unicode ?? id;
const typed = (text: string) =>
  parseSequent(text, signature, 'set', format.arrow, parseOptionsFor(format));

describe('sorts of a typed goal', () => {
  it('accepts a well-typed goal', () => {
    expect(sortViolation(signature, typed(`p ${glyph('lr_comma')} q ⇒ r`))).toBeNull();
  });

  it('rejects "," in the consequent and names the side', () => {
    const text = `p ⇒ q ${glyph('lr_comma')} r`;
    expect(sortViolation(signature, typed(text))).toEqual({ op: 'lr_comma', sort: 'ant', side: 'cons' });
    expect(() => parseGoal(reg, lr, text)).toThrow(GoalSortError);
  });

  it('the examples of the empty state can be read by their logic', () => {
    let seen = 0;
    for (const id of reg.logicIds()) {
      const l = reg.logic(id);
      const example = goalExample(l);
      if (example === null) continue;
      seen++;
      expect(() => parseGoal(reg, l, example), `${id}: ${example}`).not.toThrow();
    }
    expect(seen).toBeGreaterThan(20);
  });
});
