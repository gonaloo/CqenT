// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

/**
 * P6.1c: backward search with instantiation for first order (R7.1 point 5, R7.2). G3c and G3i of
 * first order, built in memory (Negri and von Plato 2001, ch. 4, p. 67; docs/fichas/primer-orden.md,
 * 4.1, 4.2 and 10). L∀ and R∃ take their terms from the free variables, the constants and the own
 * variables; R∀ and L∃ create a variable of their own. The search never claims completeness: with
 * quantifiers the answers are `proved` or `unknown`, never `refuted`. Every proof found is a kernel
 * `Proof` (only `infer` creates them), so the eigenvariable condition of R∀ and L∃ was checked.
 */
import { describe, expect, it } from 'vitest';
import { Proof } from '../../core/kernel';
import { search, searchLogic } from '../../core/search/backward';
import { registryFromTexts } from '../../loader/load';
import { readDefinitionTexts } from '../../loader/fs';
import type { Calculus, RuleSchema } from '../../core/rules/types';
import { parseSequent } from '../../core/sequents/parse';
import type { Sequent } from '../../core/sequents/types';
import { makeSignature } from '../../core/syntax/signature';
import type { ConnectiveDecl, PredicateDecl } from '../../core/syntax/signature';
import { mkCalculus, mkRule } from '../helpers/calc';

const cd = (
  id: string,
  arity: number,
  fixity: ConnectiveDecl['fixity'],
  prec: number,
  unicode: string,
  aliases: string[],
  latex: string,
  binder?: boolean,
): ConnectiveDecl => ({
  id,
  arity,
  fixity,
  prec,
  unicode,
  aliases,
  latex,
  ...(binder === true ? { binder } : {}),
});
const pd = (id: string, arity: number): PredicateDecl => ({
  id,
  arity,
  unicode: id,
  aliases: [],
  latex: id,
});

const sig = makeSignature(
  [
    cd('bot', 0, 'prefix', 0, '⊥', ['F'], '\\bot'),
    cd('neg', 1, 'prefix', 90, '¬', ['~'], '\\neg'),
    cd('imp', 2, 'infixr', 20, '⊃', ['->'], '\\supset'),
    cd('forall', 1, 'prefix', 90, '∀', ['forall'], '\\forall', true),
    cd('exists', 1, 'prefix', 90, '∃', ['exists'], '\\exists', true),
  ],
  {
    predicates: [pd('P', 1), pd('Q', 1), pd('R', 2)],
    variables: { names: new Set(['x', 'y', 'z', 'u', 'v', 'w']), indexed: true },
    functions: new Map([
      ['a', 0],
      ['f', 1],
    ]),
  },
);

const S = (t: string): Sequent => parseSequent(t, sig, 'multiset');
const inv = (r: RuleSchema): RuleSchema => ({ ...r, invertible: true });

// The quantifier rules are the same in G3c and G3i; the difference is in the sides.
const quantRules = (repeatR: boolean, right: string): RuleSchema[] => [
  mkRule(sig, {
    id: 'L∀',
    premises: [`A[t/x], ∀x A, Γ ⇒ ${right}`],
    conclusion: `∀x A, Γ ⇒ ${right}`,
  }),
  inv(
    mkRule(sig, {
      id: 'R∀',
      premises: [right === 'Δ' ? 'Γ ⇒ Δ, A[y/x]' : 'Γ ⇒ A[y/x]'],
      conclusion: right === 'Δ' ? 'Γ ⇒ Δ, ∀x A' : 'Γ ⇒ ∀x A',
      when: ['fresh(y)'],
    }),
  ),
  inv(
    mkRule(sig, {
      id: 'L∃',
      premises: [`A[y/x], Γ ⇒ ${right}`],
      conclusion: `∃x A, Γ ⇒ ${right}`,
      when: ['fresh(y)'],
    }),
  ),
  mkRule(sig, {
    id: 'R∃',
    premises: [
      right === 'Δ' ? (repeatR ? 'Γ ⇒ Δ, ∃x A, A[t/x]' : 'Γ ⇒ Δ, A[t/x]') : 'Γ ⇒ A[t/x]',
    ],
    conclusion: right === 'Δ' ? 'Γ ⇒ Δ, ∃x A' : 'Γ ⇒ ∃x A',
  }),
];

const G3C: Calculus = mkCalculus('fo-g3c-mem', sig, { fmt: 'two', ctx: 'multiset' }, [
  mkRule(sig, { id: 'Ax', conclusion: 'C, Γ ⇒ Δ, C', when: ['is(C, atomic)'] }),
  mkRule(sig, { id: 'L⊥', conclusion: '⊥, Γ ⇒ Δ' }),
  inv(mkRule(sig, { id: 'R⊃', premises: ['A, Γ ⇒ Δ, B'], conclusion: 'Γ ⇒ Δ, A ⊃ B' })),
  inv(
    mkRule(sig, {
      id: 'L⊃',
      premises: ['Γ ⇒ Δ, A', 'B, Γ ⇒ Δ'],
      conclusion: 'A ⊃ B, Γ ⇒ Δ',
    }),
  ),
  ...quantRules(true, 'Δ'),
]);

const G3I: Calculus = mkCalculus(
  'fo-g3i-mem',
  sig,
  { fmt: 'two', ctx: 'multiset', maxRight: 1 },
  [
    mkRule(sig, { id: 'Ax', conclusion: 'C, Γ ⇒ C', when: ['is(C, atomic)'] }),
    mkRule(sig, { id: 'L⊥', conclusion: '⊥, Γ ⇒ C' }),
    inv(mkRule(sig, { id: 'R⊃', premises: ['A, Γ ⇒ B'], conclusion: 'Γ ⇒ A ⊃ B' })),
    // L⊃ repeats A ⊃ B in the first premise (Kleene, according to NvP p. 28)
    mkRule(sig, {
      id: 'L⊃',
      premises: ['A ⊃ B, Γ ⇒ A', 'B, Γ ⇒ C'],
      conclusion: 'A ⊃ B, Γ ⇒ C',
    }),
    ...quantRules(false, 'C'),
  ],
);

const opts = { maxNodes: 20_000, maxDepth: 30 };

describe('first-order search (P6.1c)', () => {
  // FO-G3C-01: ∀xP(x) ⇒ ∃xP(x) [D], docs/fichas/primer-orden.md section 10.1, NvP01 p. 67
  it('FO-G3C-01: ∀xP(x) ⇒ ∃xP(x) is found in G3c (a term of its own: the language is empty)', () => {
    const r = search(G3C, S('∀x P(x) ⇒ ∃x P(x)'), opts);
    expect(r.status).toBe('proved');
    if (r.status === 'proved') expect(r.proof.conclusion).toEqual(S('∀x P(x) ⇒ ∃x P(x)'));
  });

  it('the proof found is a kernel Proof that uses the quantifier rules', () => {
    const r = search(G3C, S('∀x P(x) ⇒ ∃x P(x)'), opts);
    if (r.status !== 'proved') throw new Error('not found');
    const rules: string[] = [];
    const walk = (q: Proof): void => {
      if (q.rule !== null) rules.push(q.rule);
      q.premises.forEach(walk);
    };
    expect(Proof.isProof(r.proof)).toBe(true);
    walk(r.proof);
    expect(rules).toEqual(expect.arrayContaining(['L∀', 'R∃', 'Ax']));
  });

  it('uses the free variables and the constants of the goal', () => {
    expect(search(G3C, S('∀x P(x) ⇒ P(a)'), opts).status).toBe('proved');
    expect(search(G3C, S('∀x R(x, x) ⇒ ∃y R(y, z)'), opts).status).toBe('proved');
    expect(search(G3C, S('P(a) ⇒ ∃x P(x)'), opts).status).toBe('proved');
  });

  // FO-G3C-02 (drinker): derivable, needs R∃ twice with R∀ in between [D]
  it('FO-G3C-02: the drinker ⇒ ∃x(P(x) ⊃ ∀yP(y)) is found, with R∃ repeated', () => {
    const r = search(G3C, S('⇒ ∃x (P(x) ⊃ ∀y P(y))'), opts);
    expect(r.status).toBe('proved');
  });

  it('R∀ and L∃ create their own variable: ∀xP(x) ⇒ ∀xP(x), ∃xP(x) ⇒ ∃xP(x)', () => {
    expect(search(G3C, S('∀x P(x) ⇒ ∀x P(x)'), opts).status).toBe('proved');
    expect(search(G3C, S('∃x P(x) ⇒ ∃x P(x)'), opts).status).toBe('proved');
    // R∀ on a goal where y is free: the eigenvariable is a different one (fresh holds)
    expect(search(G3C, S('P(y), ∀x R(x, y) ⇒ ∀x R(x, y)'), opts).status).toBe('proved');
  });

  // FO-G3I-01 and 02 [D], section 10.2 of the sheet (¬A is A ⊃ ⊥)
  it('FO-G3I-01: ∃xP(x) ⇒ ¬∀x¬P(x) is found in G3i', () => {
    const r = search(G3I, S('∃x P(x) ⇒ (∀x (P(x) ⊃ ⊥)) ⊃ ⊥'), opts);
    expect(r.status).toBe('proved');
  });

  it('FO-G3I-02: ∀x(P(x)⊃Q(x)), ∀xP(x) ⇒ ∀xQ(x) is found in G3i', () => {
    const r = search(G3I, S('∀x (P(x) ⊃ Q(x)), ∀x P(x) ⇒ ∀x Q(x)'), opts);
    expect(r.status).toBe('proved');
  });

  it('G3i (R∃ does not repeat) still finds ∀xP(x) ⇒ ∃xP(x): one instance suffices', () => {
    expect(search(G3I, S('∀x P(x) ⇒ ∃x P(x)'), opts).status).toBe('proved');
  });

  // Never «refuted» with quantifiers: the pool of terms and the instances are finite.
  it('an underivable sequent gives «unknown», never «refuted»', () => {
    for (const g of ['∃x P(x) ⇒ ∀x P(x)', '⇒ ∀x P(x)', 'P(a) ⇒ P(f(a))', '⇒ ∃x (P(x) ⊃ Q(x))']) {
      const r = search(G3C, S(g), { ...opts, complete: true });
      expect(r.status).toBe('unknown');
    }
    const r = search(G3I, S('∃x P(x) ⇒ ∀x P(x)'), { ...opts, complete: true });
    expect(r.status).toBe('unknown');
  });

  it('function terms are instantiated only with termDepth >= 1', () => {
    const g = S('∀x (P(x) ⊃ P(f(x))), P(a) ⇒ P(f(a))');
    expect(search(G3C, g, opts).status).toBe('proved'); // x := a, found as a free constant
    // P(f(f(a))) needs the instance x := f(a), a term of depth 1
    const g2 = S('∀x (P(x) ⊃ P(f(x))), P(a) ⇒ P(f(f(a)))');
    expect(search(G3C, g2, opts).status).toBe('unknown');
    expect(search(G3C, g2, { ...opts, instances: { termDepth: 1 } }).status).toBe('proved');
  });

  it('perFormula bounds the instances of one formula along a branch', () => {
    // P(f(f(a))) needs two instances of the same ∀ on one branch (x := a, then x := f(a))
    const g = S('∀x (P(x) ⊃ P(f(x))), P(a) ⇒ P(f(f(a)))');
    const t1 = { termDepth: 1 };
    expect(search(G3C, g, { ...opts, instances: { ...t1, perFormula: 2 } }).status).toBe('proved');
    expect(search(G3C, g, { ...opts, instances: { ...t1, perFormula: 1 } }).status).toBe('unknown');
  });

  it('a proposicional goal in a first-order calculus is searched as before', () => {
    expect(search(G3C, S('⇒ P(a) ⊃ P(a)'), opts).status).toBe('proved');
  });
});

describe('searchLogic passes the `search.instances` of the logic (R13.2)', () => {
  const lib = readDefinitionTexts('logics');
  const goal = '∀x (P(x) ⊃ P(f(x))), P(a) ⇒ P(f(f(a)))';
  const withDepth = (depth: number) => {
    const fo = lib['fo.yaml'] as string;
    const reg = registryFromTexts({
      ...lib,
      'fo.yaml': fo.replaceAll('term_depth: 0', `term_depth: ${depth}`),
    });
    const c = reg.logic('fo-g3c').calculus;
    return { reg, seq: parseSequent(goal, c.signature, c.format.ctx) };
  };

  it('a proof that needs term_depth 1 declared in the logic is found', () => {
    const { reg, seq } = withDepth(1);
    expect(searchLogic(reg, 'fo-g3c', seq).status).toBe('proved');
    const zero = withDepth(0);
    expect(searchLogic(zero.reg, 'fo-g3c', zero.seq).status).toBe('unknown');
  });

  it('explicit options take precedence over the logic', () => {
    const { reg, seq } = withDepth(1);
    expect(searchLogic(reg, 'fo-g3c', seq, { instances: { termDepth: 0 } }).status).toBe('unknown');
  });
});
