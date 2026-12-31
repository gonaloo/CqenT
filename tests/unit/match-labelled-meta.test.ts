// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Matching of labelled sequents (label variables, bars, inference items, variadic premises) and of
// metasequents (nested sequents, set contexts, sequent variables), and the `⇒^{st}` annotation.

import { describe, expect, it } from 'vitest';
import { infer } from '../../core/kernel';
import { ruleCandidates } from '../../core/rules/match';
import type { Candidate } from '../../core/rules/match';
import { parseSequentPat } from '../../core/rules/parsePattern';
import { equalSequent } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import { printSequent } from '../../core/sequents/print';
import type { Sequent } from '../../core/sequents/types';
import { parseSpec, sxyCalculi } from '../../core/meta/sxy';
import { ParseError } from '../../core/syntax/parse';
import { classicalSig } from '../helpers/signatures';
import { reg, seqOf } from '../helpers/registry';

const show = (c: Candidate, id: string): string[] =>
  c.premises.map((p) => printSequent(p, reg.logic(id).calculus.signature, 'ascii'));

function cands(id: string, rule: string, goal: string): Candidate[] {
  const l = reg.logic(id);
  const r = l.calculus.rules.get(rule);
  if (r === undefined) throw new Error(`no rule ${rule}`);
  return [...ruleCandidates(l.calculus, r, seqOf(id, goal))];
}

describe('matching: labelled sequents', () => {
  it('binds label variables and applies the bar', () => {
    const [c] = cands('g3sk', 'neg_L', 't:¬p, s:q ⇒ s:r');
    expect(c).toBeDefined();
    expect(c?.subst.l.get('x')).toEqual({ kind: 't' });
    // ¬L: premise `Γ ⇒ Δ, x̄:A` with x = t gives s:p on the right
    expect(show(c as Candidate, 'g3sk')).toEqual(['s:q => s:p, s:r']);
  });

  it('a repeated label variable must match equal labels', () => {
    expect(cands('g3sk', 'init_same', 's:p, t:q ⇒ s:p')).toHaveLength(1);
    expect(cands('g3sk', 'init_same', 's:p ⇒ t:p')).toHaveLength(0);
    expect(cands('g3sk', 'init_st', 's:p ⇒ t:p')).toHaveLength(1);
    expect(cands('g3sk', 'init_st', 't:p ⇒ s:p')).toHaveLength(0);
  });

  it('keeps one candidate per principal item; the conditions filter non-atoms', () => {
    expect(cands('g3sk', 'and_R', '⇒ s:(p ∧ q), t:(r ∧ r)')).toHaveLength(2);
    expect(cands('g3sk', 'init_same', 's:(p ∧ q) ⇒ s:(p ∧ q)')).toHaveLength(0);
  });

  it('matches an inference item with a label tree (R⇒) and binds Γ and Δ as sets', () => {
    const [c] = cands('g3sk-omega', 'arrow_R', '⇒ (p, q ⇒^{st} r)');
    expect(c).toBeDefined();
    expect(c?.subst.l.get('x')).toEqual({ kind: 's' });
    expect(c?.subst.l.get('y')).toEqual({ kind: 't' });
    expect(show(c as Candidate, 'g3sk-omega')).toEqual(['s:p, s:q => t:r']);
  });

  it('expands the variadic premises of L⇒ (one premise per element)', () => {
    const [c] = cands('g3sk-omega', 'arrow_L', '(p, q ⇒^{ts} r), t:a ⇒ s:b');
    expect(c).toBeDefined();
    expect(show(c as Candidate, 'g3sk-omega')).toEqual([
      't:a => s:b, t:p',
      't:a => s:b, t:q',
      's:r, t:a => s:b',
    ]);
  });

  it('level-2 items: the label tree of the premise matches the nesting', () => {
    const goal = '⇒ (ts)(st):((p ⇒ q), (q ⇒ r) ⇒ (p ⇒ r))';
    const [c] = cands('g3sk-omega', 'arrow_R', goal);
    expect(c).toBeDefined();
    expect(show(c as Candidate, 'g3sk-omega')).toEqual(['ts:(p => q), ts:(q => r) => st:(p => r)']);
  });

  it('candidates are accepted by the kernel (each-premises included)', () => {
    const l = reg.logic('g3sk-omega');
    const goal = seqOf('g3sk-omega', '⇒ (p ⇒^{st} p)');
    const [c] = cands('g3sk-omega', 'arrow_R', '⇒ (p ⇒^{st} p)');
    const ax = cands('g3sk-omega', 'init_st', 's:p ⇒ t:p')[0] as Candidate;
    const leaf = infer(l.calculus, 'init_st', ax.subst, []);
    const proof = infer(l.calculus, 'arrow_R', (c as Candidate).subst, [leaf]);
    expect(equalSequent(proof.conclusion, goal)).toBe(true);
  });
});

describe('matching: metasequents', () => {
  const cal = sxyCalculi(reg, parseSpec('st/ts'));
  const sig = cal.plus.signature;
  const meta = (t: string): Sequent => parseSequent(t, sig, 'multiset');
  const run = (rule: string, goal: string): Candidate[] => {
    const r = cal.plus.rules.get(rule);
    if (r === undefined) throw new Error(`no rule ${rule}`);
    return [...ruleCandidates(cal.plus, r, meta(goal))];
  };

  it('matches nested sequents with their contexts', () => {
    const cs = run('tp_and_L', '[] ⇒₁ [p ∧ q ⇒ r]');
    expect(cs.length).toBeGreaterThan(0);
    const want = meta('[] ⇒₁ [p, q ⇒ r]');
    expect(cs.some((c) => equalSequent(c.premises[0] as Sequent, want))).toBe(true);
  });

  it('set contexts of the premises of a metasequent are matched as sets (weakening up)', () => {
    const cs = run('wup', '[a ⇒ b ; c ⇒ d] ⇒₁ [e ⇒ f]');
    // a set of two premises is split among Σ and Γ (each may be in both): 3^2 assignments
    expect(cs).toHaveLength(9);
    expect(cs.every((c) => c.unbound.length === 0)).toBe(true);
    const want = meta('[a ⇒ b] ⇒₁ [e ⇒ f]');
    expect(cs.some((c) => equalSequent(c.premises[0] as Sequent, want))).toBe(true);
  });

  it('a sequent variable binds a whole nested sequent', () => {
    const cs = run('wdown', '[a ⇒ b] ⇒₁ [e ⇒ f]');
    expect(cs).toHaveLength(1);
    expect(cs[0]?.subst.f.get('π')).toBeDefined();
    // the rule is guarded by notEmptySequent(π): it does not apply to the empty conclusion
    expect(run('wdown', '[a ⇒ b] ⇒₁ [⇒]')).toHaveLength(0);
  });

  it('level and anti flag must agree', () => {
    expect(run('tp_and_L', '[] ⇏₁ [p ∧ q ⇒ r]')).toHaveLength(0);
    expect(run('tp_and_L', '[a ⇒ b] ⇒₁ [c ⇒ d]')).toHaveLength(0);
  });
});

describe('the ⇒^{st} annotation of an inference item', () => {
  const pat = (t: string) => parseSequentPat(t, classicalSig);

  it('without a label prefix, the annotation is the label of the item', () => {
    const a = pat('Θ ⇒ Σ, (Γ ⇒^{xy} Δ)');
    const b = pat('Θ ⇒ Σ, xy:(Γ ⇒ Δ)');
    expect(a).toEqual(b);
    const c = parseSequent('⇒ (p ⇒^{st} q)', classicalSig, 'multiset');
    expect(printSequent(c, classicalSig, 'ascii')).toBe('=> st:(p => q)');
    expect(equalSequent(c, parseSequent('⇒ st:(p ⇒ q)', classicalSig, 'multiset'))).toBe(true);
    // ASCII spelling and a letters-only annotation
    expect(equalSequent(parseSequent('=> (p =>^st q)', classicalSig, 'multiset'), c)).toBe(true);
  });

  it('with a label prefix, the annotation must agree with it', () => {
    expect(() => pat('⇒ st:(Γ ⇒^{st} Δ)')).not.toThrow();
    expect(() => pat('⇒ st:(Γ ⇒^{ts} Δ)')).toThrow(ParseError);
    expect(() => pat('⇒ x:(Γ ⇒^{yz} Δ)')).toThrow(/contradicts/);
    expect(() => parseSequent('⇒ ts:(p ⇒^{st} q)', classicalSig, 'multiset')).toThrow(ParseError);
  });

  it('is only allowed on the main inference of the item', () => {
    expect(() => pat('⇒ ((p ⇒^{st} q) ⇒^{ts} r)')).toThrow(ParseError);
    // the depth of the label must match the depth of the inference
    expect(() => parseSequent('⇒ (p ⇒^{s} q)', classicalSig, 'multiset')).toThrow();
  });
});
