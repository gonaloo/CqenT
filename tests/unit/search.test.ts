// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { describe, expect, it } from 'vitest';
import { Proof } from '../../core/kernel';
import { search, searchLogic } from '../../core/search/backward';
import { parseSequent } from '../../core/sequents/parse';
import { reg, run, seqOf } from '../helpers/registry';

function rulesUsed(p: Proof): string[] {
  return [p.rule ?? '(hyp)', ...p.premises.flatMap(rulesUsed)];
}

const lkNoEq = reg.compileDoc({
  ...reg.logicDoc('lk'),
  id: 'lk-alone',
  extends: 'lk',
  equivalent_to: [],
});
const goalOf = (l: typeof lkNoEq, t: string) => parseSequent(t, l.calculus.signature, 'multiset');

describe('backward search', () => {
  it('uses weakening only to close a goal with an axiom', () => {
    const r = run('lk', 'p, q ⇒ r, p');
    expect(r.status).toBe('proved');
    if (r.status === 'proved') {
      expect(rulesUsed(r.proof).sort()).toEqual(['WL', 'WR', 'id']);
    }
  });

  it('contracts the principal formula to prove p ∨ ¬p, within the budget', () => {
    const r = searchLogic(reg, 'lk', seqOf('lk', '⇒ p ∨ ¬p'));
    expect(r.status).toBe('proved');
    if (r.status === 'proved') expect(rulesUsed(r.proof)).toContain('CR');
    expect(
      search(reg.logic('lk').calculus, seqOf('lk', '⇒ p ∨ ¬p'), { contractionBudget: 0 }).status,
    ).toBe('unknown');
  });

  it('never uses Cut and rebuilds every proof with the kernel', () => {
    for (const t of ['⇒ p ∨ ¬p', 'p ∧ q ⇒ q ∧ p', '⇒ (p ⊃ q) ∨ (q ⊃ p)']) {
      const r = run('lk', t);
      expect(r.status).toBe('proved');
      if (r.status === 'proved') {
        expect(Proof.isProof(r.proof)).toBe(true);
        expect(rulesUsed(r.proof).some((x) => x.startsWith('cut'))).toBe(false);
        expect(Object.isFrozen(r.proof)).toBe(true);
      }
    }
  });

  it('answers unknown (not refuted) when contraction makes the search incomplete', () => {
    const r = search(lkNoEq.calculus, goalOf(lkNoEq, '⇒ p ∨ q'), {
      complete: lkNoEq.search.complete,
      contractionBudget: 1,
    });
    expect(r.status).toBe('unknown');
    // the same declaration with `complete: true` is still not exhaustive while C is active
    expect(search(lkNoEq.calculus, goalOf(lkNoEq, '⇒ p ∨ q'), { complete: true }).status).toBe(
      'unknown',
    );
  });

  it('refutes exhaustively when no contraction rule is active and the search is complete', () => {
    const noC = reg.compileDoc({
      ...reg.logicDoc('lk'),
      id: 'lk-noc',
      extends: 'lk',
      switches: { contraction_left: 'off', contraction_right: 'off' },
    });
    expect(search(noC.calculus, goalOf(noC, '⇒ p ∨ ¬p'), { complete: true }).status).toBe(
      'refuted',
    );
    expect(search(noC.calculus, goalOf(noC, '⇒ p ∨ ¬p'), {}).status).toBe('unknown');
  });

  it('G3ip terminates by the loop check modulo contraction', () => {
    expect(run('g3ip', '¬¬p ⇒ p')).toMatchObject({
      status: 'refuted',
      basis: 'exhaustive-cut-free',
    });
    expect(run('g3ip', '⇒ ¬¬(p ∨ ¬p)').status).toBe('proved');
  });

  it('reports a budget cut-off when the node limit is hit', () => {
    const r = search(reg.logic('g3cp').calculus, seqOf('g3cp', '⇒ ((p ⊃ q) ⊃ p) ⊃ p'), {
      maxNodes: 2,
      complete: true,
    });
    expect(r).toEqual({ status: 'unknown', reason: 'budget', detail: 'node-limit' });
  });

  it('refutes in LJ through the equivalent logic and attaches a counter-valuation in LK', () => {
    expect(run('lj', '⇒ p ∨ ¬p')).toMatchObject({
      status: 'refuted',
      basis: 'equivalence',
      via: 'g3ip',
    });
    const r = run('lk', 'p ⇒ q');
    expect(r).toMatchObject({ status: 'refuted', basis: 'equivalence', via: 'g3cp' });
    if (r.status === 'refuted') expect(r.countermodel?.kind).toBe('valuation');
    expect(run('lj', 'p ⇒ q')).toMatchObject({ status: 'refuted' });
    expect((run('lj', 'p ⇒ q') as { countermodel?: unknown }).countermodel).toBeUndefined();
  });

  it('does not search in logics without a decision procedure when the goal is invalid and unprovable', () => {
    // TS-LK has no Id: p ⇒ p is not found; nothing equivalent refutes it
    expect(run('ts-lk', 'p ⇒ p').status).toBe('unknown');
  });
});
