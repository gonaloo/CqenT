// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// P5.5: the sequent typed by the user is read with the options of the format of the calculus.

import { describe, expect, it } from 'vitest';
import { parseGoal } from '../../ui/prover/goal';
import { readSequent } from '../../ui/builder/check';
import { parseOptionsFor } from '../../ui/lib/parse-options';
import { tokenize } from "../../ui/builder/tokens";
import { reg } from '../helpers/registry';

const fmt = (id: string) => reg.logic(id).calculus.format;

describe('parseOptionsFor', () => {
  it('gives the component context for hyper, struct for struct and nothing otherwise', () => {
    expect(parseOptionsFor(fmt('hyper-lluk3'))).toEqual({ componentCtx: 'multiset' });
    expect(parseOptionsFor(fmt('dl-b'))).toEqual({ struct: true });
    expect(parseOptionsFor(fmt('bn-r'))).toEqual({ struct: true });
    expect(parseOptionsFor(fmt('lk'))).toBeUndefined();
  });
});

describe('the goal of the user is read with its format', () => {
  it('a hypersequent of hyper-lluk3', () => {
    const l = reg.logic('hyper-lluk3');
    const { goal, translated } = parseGoal(reg, l, 'p ⇒ q ‖ q ⇒ p');
    expect(translated).toBe(false);
    expect(goal.fmt).toBe('hyper');
    const one = parseGoal(reg, l, 'p ⇒ p').goal;
    expect(one.fmt).toBe('hyper');
  });
  it('a struct sequent of bn-r and of dl-b', () => {
    for (const [id, text] of [['bn-r', 'p ⇒ q → q'], ['dl-b', 'p ⇒ p']] as const) {
      const g = parseGoal(reg, reg.logic(id), text);
      expect(g.goal.fmt, id).toBe('struct');
    }
  });
  it('a two-sided sequent of lk (unchanged)', () => {
    expect(parseGoal(reg, reg.logic('lk'), 'p ⇒ p').goal.fmt).toBe('two');
  });
  it('the Constructor reads them too', () => {
    const l = reg.logic('hyper-lluk3');
    const r = readSequent(reg, l, tokenize('p ⇒ q ‖ q ⇒ p', l.calculus.signature));
    expect(r.kind).toBe('ok');
  });
});
