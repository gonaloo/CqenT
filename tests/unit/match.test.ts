// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { describe, expect, it } from 'vitest';
import { infer } from '../../core/kernel';
import { ruleCandidates, withFormula } from '../../core/rules/match';
import type { Candidate } from '../../core/rules/match';
import { parseSequent } from '../../core/sequents/parse';
import { printSequent } from '../../core/sequents/print';
import type { ContextKind } from '../../core/sequents/types';
import { classicalSig, cllSig } from '../helpers/signatures';
import { mkCalculus, mkRule } from '../helpers/calc';
import { atom } from '../../core/syntax/formula';

const sig = classicalSig;

function candidates(
  ctx: ContextKind,
  rule: Parameters<typeof mkRule>[1],
  goal: string,
  maxRight?: number,
): Candidate[] {
  const r = mkRule(sig, rule);
  const calc = mkCalculus(
    't',
    sig,
    { fmt: 'two', ctx, ...(maxRight !== undefined ? { maxRight } : {}) },
    [r],
  );
  return [...ruleCandidates(calc, r, parseSequent(goal, sig, ctx))];
}

const show = (c: Candidate): string[] => c.premises.map((p) => printSequent(p, sig, 'ascii'));

describe('matching: multisets', () => {
  const impL = {
    id: 'impL',
    premises: ['Γ ⇒ Δ, A', 'B, Π ⇒ Σ'],
    conclusion: 'A ⊃ B, Γ, Π ⇒ Δ, Σ',
  };

  it('enumerates every partition of separate contexts (2^2 x 2^2)', () => {
    const cs = candidates('multiset', impL, 'p ⊃ q, r, s ⇒ t, u');
    expect(cs).toHaveLength(16);
    expect(new Set(cs.map((c) => show(c).join(' / '))).size).toBe(16);
  });

  it('identical formulas are interchangeable (no duplicate candidates)', () => {
    expect(candidates('multiset', impL, 'p ⊃ q, r, r ⇒ ')).toHaveLength(3);
  });

  it('shared contexts yield one candidate per principal formula', () => {
    const cs = candidates(
      'multiset',
      { id: 'andR', premises: ['Γ ⇒ Δ, A', 'Γ ⇒ Δ, B'], conclusion: 'Γ ⇒ Δ, A ∧ B' },
      'p ⇒ p ∧ q, r ∧ s',
    );
    expect(cs.map((c) => show(c)[0]).sort()).toEqual(['p => p, r /\\ s', 'p => r, p /\\ q']);
    expect(cs).toHaveLength(2);
  });

  it('a repeated metavariable must match equal formulas', () => {
    const cs = candidates(
      'multiset',
      { id: 'ax', conclusion: 'P, Γ ⇒ Δ, P', when: ['atom(P)'] },
      'p, q ⇒ q, r',
    );
    expect(cs).toHaveLength(1);
    expect(cs[0]?.main.map((m) => m.slot)).toEqual(['left', 'right']);
    expect(
      candidates('multiset', { id: 'ax', conclusion: 'P, Γ ⇒ Δ, P', when: ['atom(P)'] }, 'p ⇒ q'),
    ).toHaveLength(0);
    // the side condition filters non-atomic matches
    expect(
      candidates(
        'multiset',
        { id: 'ax', conclusion: 'P, Γ ⇒ Δ, P', when: ['atom(P)'] },
        'p ∧ q ⇒ p ∧ q',
      ),
    ).toHaveLength(0);
  });

  it('copies match n equal occurrences', () => {
    const cs = candidates(
      'multiset',
      { id: 'cl3', premises: ['A{3}, Γ ⇒ Δ'], conclusion: 'A{2}, Γ ⇒ Δ' },
      'p, p, q ⇒ r',
    );
    expect(cs).toHaveLength(1);
    expect(show(cs[0] as Candidate)).toEqual(['p, p, p, q => r']);
  });

  it('reports premise-only variables as unbound (the cut formula)', () => {
    const cs = candidates(
      'multiset',
      { id: 'cut', premises: ['Γ ⇒ Δ, A', 'A, Π ⇒ Σ'], conclusion: 'Γ, Π ⇒ Δ, Σ' },
      'p ⇒ q',
    );
    expect(cs.length).toBeGreaterThan(0);
    expect(cs.every((c) => c.unbound.includes('A'))).toBe(true);
    expect(cs.every((c) => c.premises.length === 0)).toBe(true);
  });

  it('drops candidates whose premises violate the format (LJ)', () => {
    const goal = 'p ⊃ q, r ⇒ s';
    expect(candidates('multiset', impL, goal)).toHaveLength(4);
    // with one succedent formula, the left premise (Γ ⇒ Δ, A) may not also carry s
    const lj = candidates('multiset', impL, goal, 1);
    expect(lj).toHaveLength(2);
    expect(lj.every((c) => c.premises.every((q) => q.fmt === 'two' && q.right.length <= 1))).toBe(
      true,
    );
  });

  it('absorb mode returns the formulas an axiom does not mention', () => {
    const r = mkRule(sig, { id: 'id', conclusion: 'A ⇒ A' });
    const calc = mkCalculus('t', sig, { fmt: 'two', ctx: 'multiset' }, [r]);
    const goal = parseSequent('p, q ⇒ p, r', sig, 'multiset');
    expect([...ruleCandidates(calc, r, goal)]).toHaveLength(0);
    const cs = [...ruleCandidates(calc, r, goal, { absorb: new Set(['left', 'right']) })];
    expect(cs).toHaveLength(1);
    expect(cs[0]?.leftover).toEqual([
      { slot: 'left', formulas: [atom('q')] },
      { slot: 'right', formulas: [atom('r')] },
    ]);
  });

  it('candidates are accepted by the kernel', () => {
    const r = mkRule(sig, { id: 'andL1', premises: ['A, Γ ⇒ Δ'], conclusion: 'A ∧ B, Γ ⇒ Δ' });
    const id = mkRule(sig, { id: 'id', conclusion: 'A ⇒ A' });
    const calc = mkCalculus('t', sig, { fmt: 'two', ctx: 'multiset' }, [r, id]);
    const goal = parseSequent('p ∧ q ⇒ p', sig, 'multiset');
    const [c] = [...ruleCandidates(calc, r, goal)];
    expect(c).toBeDefined();
    const prem = [
      ...ruleCandidates(calc, id, (c as Candidate).premises[0] as never),
    ][0] as Candidate;
    const proof = infer(calc, 'andL1', (c as Candidate).subst, [infer(calc, 'id', prem.subst, [])]);
    expect(printSequent(proof.conclusion, sig, 'ascii')).toBe('p /\\ q => p');
  });
});

describe('matching: sequences and sets', () => {
  it('sequences respect contiguous positions', () => {
    const cs = candidates(
      'sequence',
      { id: 'andL', premises: ['Γ, A, Π ⇒ Δ'], conclusion: 'Γ, A ∧ B, Π ⇒ Δ' },
      'p, q ∧ r, s ⇒ t',
    );
    expect(cs).toHaveLength(1);
    expect(show(cs[0] as Candidate)).toEqual(['p, q, s => t']);
    const two = candidates(
      'sequence',
      { id: 'andL', premises: ['Γ, A, Π ⇒ Δ'], conclusion: 'Γ, A ∧ B, Π ⇒ Δ' },
      'p ∧ q, r ∧ s ⇒ t',
    );
    expect(two).toHaveLength(2);
  });

  it('sequence contexts are not permuted', () => {
    const cs = candidates(
      'sequence',
      { id: 'r', premises: ['Γ, Π ⇒ Δ'], conclusion: 'Γ, Π ⇒ Δ' },
      'p, q ⇒ ',
    );
    expect(cs).toHaveLength(3); // splits at 0, 1, 2
  });

  it('set contexts may keep the principal formula in the context', () => {
    const cs = candidates(
      'set',
      { id: 'andL', premises: ['A, Γ ⇒ Δ'], conclusion: 'A ∧ B, Γ ⇒ Δ' },
      'p ∧ q ⇒ r',
    );
    expect(cs.map((c) => show(c)[0]).sort()).toEqual(['p => r', 'p, p /\\ q => r']);
  });
});

describe('matching: duals (one-sided, negation on atoms)', () => {
  it('matches A^⊥ against the dual of the formula', () => {
    const r = mkRule(cllSig, { id: 'ax', conclusion: '⊢ A, A^⊥' });
    const calc = mkCalculus('cll', cllSig, { fmt: 'one', ctx: 'multiset' }, [r]);
    const goal = parseSequent('⊢ p, p^⊥', cllSig, 'multiset');
    const cs = [...ruleCandidates(calc, r, goal)];
    expect(cs).toHaveLength(2); // A = p or A = p^⊥
    expect(infer(calc, 'ax', (cs[0] as Candidate).subst, []).conclusion).toEqual(goal);
    const g2 = parseSequent('⊢ p ⊗ q, p^⊥ ⅋ q^⊥', cllSig, 'multiset');
    expect([...ruleCandidates(calc, r, g2)]).toHaveLength(2);
    expect([...ruleCandidates(calc, r, parseSequent('⊢ p, q', cllSig, 'multiset'))]).toHaveLength(
      0,
    );
  });

  it('withFormula adds a copy to a slot', () => {
    const s = parseSequent('p ⇒ q', sig, 'multiset');
    expect(printSequent(withFormula(s, 'left', atom('p')), sig, 'ascii')).toBe('p, p => q');
  });
});
