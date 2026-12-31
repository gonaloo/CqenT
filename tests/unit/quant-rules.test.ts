// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

/**
 * P6.1a2: rules with quantifiers (R7.2, R7.3). `qpat` (a bound-variable metavariable), `subst`
 * (A[t/x]), `Subst.v`, the class `atomic` and the condition `fresh`. G3c of first order is built in
 * memory (Negri and von Plato 2001, ch. 4, p. 67; the sheet docs/fichas/primer-orden.md, 4.1) and
 * checked by the kernel, which must reject the two violations of the eigenvariable condition
 * (FO-D-01 and FO-D-02).
 */
import fc from 'fast-check';
import { describe, expect, it } from 'vitest';
import { assume, infer, KernelError } from '../../core/kernel';
import type { Proof } from '../../core/kernel';
import { fromJSON, toJSON } from '../../core/export/json';
import type { Registry } from '../../core/definitions/registry';
import { checkCondition, inClass } from '../../core/rules/conditions';
import { instantiate, instantiatePremises, InstantiationError } from '../../core/rules/instantiate';
import { allCandidates, ruleCandidates } from '../../core/rules/match';
import type { Candidate } from '../../core/rules/match';
import { parseCondition, parseSequentPat } from '../../core/rules/parsePattern';
import type { Calculus, Subst } from '../../core/rules/types';
import { equalSequent } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import type { Sequent } from '../../core/sequents/types';
import { appPat, fnTerm, pred, quant, varTerm } from '../../core/syntax/formula';
import type { Formula, FormulaPat, Term } from '../../core/syntax/formula';
import { formulaKey } from '../../core/syntax/formulas';
import { parseFormula, parseFormulaPat } from '../../core/syntax/parse';
import { alphaEq, substFormula } from '../../core/syntax/quant';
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
    cd('neg', 1, 'prefix', 90, '¬', ['~'], '\\neg'),
    cd('and', 2, 'infixl', 40, '∧', ['/\\'], '\\wedge'),
    cd('imp', 2, 'infixr', 20, '⊃', ['->'], '\\supset'),
    cd('forall', 1, 'prefix', 90, '∀', ['forall'], '\\forall', true),
    cd('exists', 1, 'prefix', 90, '∃', ['exists'], '\\exists', true),
  ],
  {
    predicates: [pd('P', 1), pd('Q', 1), pd('R', 2)],
    variables: { names: new Set(['x', 'y', 'z', 'u', 'v', 'w']), indexed: true },
    functions: new Map([
      ['a', 0],
      ['b', 0],
      ['f', 1],
    ]),
  },
);

const F = (t: string): Formula => parseFormula(t, sig);
const FP = (t: string): FormulaPat => parseFormulaPat(t, sig, { vars: true });
const S = (t: string): Sequent => parseSequent(t, sig, 'multiset');
const FC = { seed: 20261221, numRuns: 200 };

// G3c with quantifiers, as in memory (the Calculus of P6.1d will come from YAML).
const G3C: Calculus = mkCalculus('fo-g3c-mem', sig, { fmt: 'two', ctx: 'multiset' }, [
  mkRule(sig, { id: 'Ax', conclusion: 'C, Γ ⇒ Δ, C', when: ['is(C, atomic)'] }),
  mkRule(sig, { id: 'R⊃', premises: ['A, Γ ⇒ Δ, B'], conclusion: 'Γ ⇒ Δ, A ⊃ B' }),
  mkRule(sig, {
    id: 'L∀',
    premises: ['A[t/x], ∀x A, Γ ⇒ Δ'],
    conclusion: '∀x A, Γ ⇒ Δ',
  }),
  mkRule(sig, {
    id: 'R∀',
    premises: ['Γ ⇒ Δ, A[y/x]'],
    conclusion: 'Γ ⇒ Δ, ∀x A',
    when: ['fresh(y)'],
  }),
  mkRule(sig, {
    id: 'L∃',
    premises: ['A[y/x], Γ ⇒ Δ'],
    conclusion: '∃x A, Γ ⇒ Δ',
    when: ['fresh(y)'],
  }),
  mkRule(sig, {
    id: 'R∃',
    premises: ['Γ ⇒ Δ, ∃x A, A[t/x]'],
    conclusion: 'Γ ⇒ Δ, ∃x A',
  }),
]);

/**
 * Apply `ruleId` to the goal: the candidates come from `match`, the term variables of the premises
 * (`t`, `y`) are given in `extra`, and the premises are proved by `subproofs`. Goes through
 * `infer`, so it throws a KernelError when the kernel rejects the step.
 */
function step(
  ruleId: string,
  goal: string,
  extra: Record<string, Term>,
  ...subproofs: Proof[]
): Proof {
  const rule = G3C.rules.get(ruleId);
  if (rule === undefined) throw new Error(`no rule ${ruleId}`);
  const g = S(goal);
  const cands: Candidate[] = [...ruleCandidates(G3C, rule, g)];
  // candidates whose conditions are only pending (fresh of an unchosen variable) are kept
  const cand = cands[0];
  if (cand === undefined) throw new Error(`rule ${ruleId} does not match ${goal}`);
  const s: Subst = { ...cand.subst, f: new Map([...cand.subst.f, ...Object.entries(extra)]) };
  return infer(G3C, ruleId, s, subproofs);
}

const T = (name: string): Term => varTerm(name);

describe('patterns: parsing', () => {
  it('reads ∀x A as qpat and A[t/x] as subst with term metavariables', () => {
    expect(FP('∀x A')).toEqual({ kind: 'qpat', q: 'forall', v: 'x', body: { kind: 'fvar', name: 'A' } });
    expect(FP('A[t/x]')).toEqual({
      kind: 'subst',
      body: { kind: 'fvar', name: 'A' },
      v: 'x',
      term: { kind: 'tvar', name: 't' },
    });
    // a declared variable inside [ / ] is a metavariable too (`y` of the eigenvariable rules)
    expect(FP('A[f(y)/x]')).toMatchObject({
      term: { kind: 'fn', op: 'f', args: [{ kind: 'tvar', name: 'y' }] },
    });
    expect(FP('∃y B')).toMatchObject({ kind: 'qpat', q: 'exists', v: 'y' });
  });

  it('keeps a variable in the body as a concrete var term (it follows the binding by name)', () => {
    expect(FP('∀x P(x)')).toEqual({
      kind: 'qpat',
      q: 'forall',
      v: 'x',
      body: { kind: 'pred', op: 'P', args: [{ kind: 'var', name: 'x' }] },
    });
  });

  it('concrete input still gives quant, and refuses substitutions and metavariables', () => {
    expect(F('∀x P(x)')).toEqual(quant('forall', 'x', pred('P', varTerm('x'))));
    expect(() => F('A[t/x]')).toThrow();
  });

  it('parses the classes and conditions', () => {
    expect(parseCondition('is(C, atomic)', sig)).toEqual({ kind: 'is', fvar: 'C', cls: ['atomic'] });
    expect(parseCondition('fresh(y)', sig)).toEqual({ kind: 'fresh', tvar: 'y' });
    expect(() => parseCondition('fresh(y, z)', sig)).toThrow();
  });

  it('parses a sequent pattern with substitutions among its items', () => {
    const p = parseSequentPat('A[t/x], ∀x A, Γ ⇒ Δ', sig, { vars: true });
    expect(p.fmt).toBe('two');
    if (p.fmt !== 'two') return;
    expect(p.left.map((i) => (i.kind === 'one' ? i.pat.kind : i.kind))).toEqual([
      'subst',
      'qpat',
      'cvar',
    ]);
  });
});

describe('match and instantiate: qpat and subst', () => {
  const rule = G3C.rules.get('L∀');
  if (rule === undefined) throw new Error('rule L∀');

  it('matches ∀x A against ∀z B: x := z in Subst.v and A := B, with z free', () => {
    const goal = S('∀z R(z, y) ⇒ Q(a)');
    const [c] = [...ruleCandidates(G3C, rule, goal)];
    expect(c?.subst.v?.get('x')).toBe('z');
    expect(formulaKey(c?.subst.f.get('A') as Formula)).toBe(formulaKey(F('R(z, y)')));
    expect(c?.unbound).toEqual(['t']);
  });

  it('computes A[t/x] on instantiation (capture-avoiding), after matching the conclusion', () => {
    const goal = S('∀z R(z, y) ⇒ Q(a)');
    const [c] = [...ruleCandidates(G3C, rule, goal)];
    if (c === undefined) throw new Error('no candidate');
    const s: Subst = { ...c.subst, f: new Map([...c.subst.f, ['t', fnTerm('f', varTerm('w'))]]) };
    const [premise] = instantiatePremises(rule.premises, s, sig, 'multiset');
    expect(equalSequent(premise as Sequent, S('R(f(w), y), ∀z R(z, y) ⇒ Q(a)'))).toBe(true);
    // t with a free variable that the binder would capture: the binder is renamed
    const s2: Subst = { ...c.subst, f: new Map([...c.subst.f, ['t', varTerm('y')]]) };
    const [p2] = instantiatePremises(rule.premises, s2, sig, 'multiset');
    expect(equalSequent(p2 as Sequent, S('R(y, y), ∀z R(z, y) ⇒ Q(a)'))).toBe(true);
  });

  it('match never solves a subst: a conclusion with one is a MatchError', () => {
    const bad = mkRule(sig, { id: 'bad', conclusion: 'A[t/x] ⇒ Δ', premises: [] });
    expect(() => [...ruleCandidates(G3C, bad, S('P(a) ⇒ Q(a)'))]).toThrow();
  });

  it('a bound-variable metavariable that nothing binds is an instantiation error', () => {
    const s: Subst = { f: new Map([['A', F('P(x)')]]), c: new Map(), l: new Map() };
    const pat = parseSequentPat('∀x A ⇒', sig, { vars: true });
    expect(() => instantiate(pat, s, sig, 'multiset')).toThrow(InstantiationError);
    const pat2 = parseSequentPat('A[a/x] ⇒', sig, { vars: true });
    expect(() => instantiate(pat2, s, sig, 'multiset')).toThrow(InstantiationError);
  });

  it('a Subst.v value that is not a declared variable is refused', () => {
    const s: Subst = {
      f: new Map([['A', F('P(x)')]]),
      c: new Map(),
      l: new Map(),
      v: new Map([['x', 'k']]),
    };
    const pat = parseSequentPat('∀x A ⇒', sig, { vars: true });
    expect(() => instantiate(pat, s, sig, 'multiset')).toThrow(InstantiationError);
  });

  it('matches modulo alpha: a concrete quantifier pattern and a repeated metavariable', () => {
    const concrete: FormulaPat = quant('forall', 'x', pred('P', varTerm('x')));
    // the concrete pattern `∀x P(x)` (kind quant) against ∀z P(z) and against ∀z P(w)
    const goalOk = S('∀z P(z) ⇒');
    const goalNo = S('∀z P(w) ⇒');
    const mk = (pat: FormulaPat) => ({
      ...G3C.rules.get('L∀')!,
      conclusion: {
        fmt: 'two' as const,
        left: [{ kind: 'one' as const, pat }, { kind: 'cvar' as const, name: 'Γ' }],
        right: [{ kind: 'cvar' as const, name: 'Δ' }],
      },
      premises: [],
    });
    expect([...ruleCandidates(G3C, mk(concrete), goalOk)].length).toBe(1);
    expect([...ruleCandidates(G3C, mk(concrete), goalNo)].length).toBe(0);
    // ∀x A, ∀x B: the same x is bound to the first variable and the second formula is renamed to it
    const two = parseSequentPat('∀x A, ∀x B, Γ ⇒ Δ', sig, { vars: true });
    const both = { ...mk(concrete), conclusion: two };
    const goal = S('∀z P(z), ∀w Q(w) ⇒');
    const cs = [...ruleCandidates(G3C, both, goal)];
    expect(cs.length).toBeGreaterThan(0);
    for (const c of cs) {
      expect(equalSequent(instantiate(two, c.subst, sig, 'multiset'), goal)).toBe(true);
    }
    // a second binder whose body mentions the first variable free cannot be renamed to it
    expect([...ruleCandidates(G3C, both, S('∀z R(z, w), ∀w R(w, z) ⇒'))].length).toBe(0);
  });

  it('round trip: match the conclusion, instantiate it again (random quantified formulas)', () => {
    const atoms = ['P(x)', 'P(y)', 'Q(z)', 'R(x, y)', 'R(z, w)', 'P(a)', 'Q(f(u))'];
    const body = fc.constantFrom(...atoms).chain((s) =>
      fc.constantFrom(...atoms).map((t) => `(${s} ⊃ ${t})`),
    );
    const prop = fc.tuple(
      fc.constantFrom('x', 'y', 'z', 'w'),
      fc.constantFrom('∀', '∃'),
      body,
      fc.constantFrom('P(a)', 'Q(b)', 'R(a, b)'),
    );
    fc.assert(
      fc.property(prop, ([v, q, b, ctx]) => {
        const goal = S(`${q}${v} ${b}, ${ctx} ⇒ P(b)`);
        const r = G3C.rules.get(q === '∀' ? 'L∀' : 'L∃');
        if (r === undefined) throw new Error('rule');
        const cs = [...ruleCandidates(G3C, r, goal)];
        expect(cs.length).toBeGreaterThan(0);
        for (const c of cs) {
          expect(c.subst.v?.get('x')).toBe(v);
          const back = instantiate(r.conclusion, c.subst, sig, 'multiset');
          expect(equalSequent(back, goal)).toBe(true);
        }
      }),
      FC,
    );
  });

  it('A[t/x] on instantiation is substFormula of the matched body', () => {
    const subs: Term[] = [varTerm('y'), fnTerm('a'), fnTerm('f', varTerm('z')), varTerm('x')];
    const bodies = ['P(x)', 'R(x, y)', 'Q(x) ⊃ ∀y R(x, y)', '∃z R(z, x)', '∀x P(x)'];
    fc.assert(
      fc.property(fc.constantFrom(...bodies), fc.constantFrom(...subs), (b, t) => {
        const f = F(b);
        const pat = FP('A[t/x]');
        const s: Subst = {
          f: new Map<string, Formula | Term>([
            ['A', f],
            ['t', t],
          ]),
          c: new Map(),
          l: new Map(),
          v: new Map([['x', 'x']]),
        };
        const seq = instantiate(
          { fmt: 'two', left: [{ kind: 'one', pat }], right: [] },
          s,
          sig,
          'multiset',
        );
        if (seq.fmt !== 'two') throw new Error('format');
        expect(alphaEq(seq.left[0] as Formula, substFormula(f, 'x', t))).toBe(true);
      }),
      FC,
    );
  });
});

describe('the class atomic', () => {
  it('holds for atoms and declared predicates, not for compounds or quantifiers', () => {
    expect(inClass(F('p'), 'atomic', sig)).toBe(true);
    expect(inClass(F('P(x)'), 'atomic', sig)).toBe(true);
    expect(inClass(F('R(a, f(y))'), 'atomic', sig)).toBe(true);
    expect(inClass(F('P(x) ⊃ Q(x)'), 'atomic', sig)).toBe(false);
    expect(inClass(F('∀x P(x)'), 'atomic', sig)).toBe(false);
    expect(inClass(F('¬p'), 'atomic', sig)).toBe(false);
  });

  it('the axiom of G3c only accepts atomic principal formulas', () => {
    const ax = G3C.rules.get('Ax');
    if (ax === undefined) throw new Error('rule Ax');
    expect([...ruleCandidates(G3C, ax, S('P(y), ∀x Q(x) ⇒ P(y)'))].length).toBeGreaterThan(0);
    expect([...ruleCandidates(G3C, ax, S('∀x Q(x) ⇒ ∀x Q(x)'))].length).toBe(0);
  });
});

describe('fresh', () => {
  const rAll = G3C.rules.get('R∀');
  if (rAll === undefined) throw new Error('rule R∀');
  const cond = rAll.conditions[0];
  if (cond === undefined) throw new Error('condition');

  it('holds when the variable is not free in the conclusion, fails when it is', () => {
    const goal = S('P(a), Q(y) ⇒ ∀x R(x, w)');
    const [c] = [...ruleCandidates(G3C, rAll, goal)];
    if (c === undefined) throw new Error('no candidate');
    const check = (name: string) =>
      checkCondition(cond, { ...c.subst, f: new Map([...c.subst.f, ['y', T(name)]]) }, G3C);
    expect(check('z')).toBe(true); // new
    expect(check('x')).toBe(true); // the bound variable itself is not free in ∀x …
    expect(check('y')).toBe(false); // free in the context
    expect(check('w')).toBe(false); // free in ∀x R(x, w)
  });

  it('requires a variable term: a function term or a name is not an eigenvariable', () => {
    const [c] = [...ruleCandidates(G3C, rAll, S('⇒ ∀x P(x)'))];
    if (c === undefined) throw new Error('no candidate');
    const withT = (t: Term) =>
      checkCondition(cond, { ...c.subst, f: new Map([...c.subst.f, ['y', t]]) }, G3C);
    expect(withT(fnTerm('a'))).toBe(false);
    expect(withT(fnTerm('f', varTerm('z')))).toBe(false);
  });

  it('is pending (not failed) in a candidate whose variable is still to be chosen', () => {
    const cs = [...ruleCandidates(G3C, rAll, S('P(y) ⇒ ∀x Q(x)'))];
    expect(cs.length).toBe(1);
    expect(cs[0]?.unbound).toEqual(['y']);
    expect(cs[0]?.premises).toEqual([]);
  });

  it('every rule of the calculus gives candidates without exceptions on a quantified goal', () => {
    expect(() => allCandidates(G3C, S('∀x P(x) ⇒ ∃x P(x)'))).not.toThrow();
  });
});

describe('FO-G3C: derivations checked by the kernel', () => {
  // FO-G3C-01 (docs/fichas/primer-orden.md, 10.1; NvP01 p. 67): ∀xP(x) ⇒ ∃xP(x)
  const derive01 = (): Proof => {
    const ax = step('Ax', 'P(y), ∀x P(x) ⇒ ∃x P(x), P(y)', {});
    const rEx = step('R∃', 'P(y), ∀x P(x) ⇒ ∃x P(x)', { t: T('y') }, ax);
    return step('L∀', '∀x P(x) ⇒ ∃x P(x)', { t: T('y') }, rEx);
  };

  it('FO-G3C-01: ∀xP(x) ⇒ ∃xP(x) is derived (L∀ and R∃ with t = y)', () => {
    const p = derive01();
    expect(equalSequent(p.conclusion, S('∀x P(x) ⇒ ∃x P(x)'))).toBe(true);
    expect(p.hypotheses.length).toBe(0);
  });

  it('the same derivation for the alpha-variant ∀zP(z) ⇒ ∃wP(w)', () => {
    const ax = step('Ax', 'P(y), ∀z P(z) ⇒ ∃w P(w), P(y)', {});
    const rEx = step('R∃', 'P(y), ∀z P(z) ⇒ ∃w P(w)', { t: T('y') }, ax);
    const p = step('L∀', '∀z P(z) ⇒ ∃w P(w)', { t: T('y') }, rEx);
    expect(equalSequent(p.conclusion, S('∀x P(x) ⇒ ∃x P(x)'))).toBe(true); // modulo alpha
  });

  // FO-G3C-02 (drinker, same sheet): ⇒ ∃x(P(x) ⊃ ∀yP(y)); needs R∃ twice, with R∀ in between
  it('FO-G3C-02: the drinker formula is derived (R∃ repeated; R∀ with a new variable z)', () => {
    const D = '∃x (P(x) ⊃ ∀y P(y))';
    const ax = step('Ax', `P(z), P(a) ⇒ ${D}, P(z), ∀y P(y)`, {});
    const i2 = step('R⊃', `P(a) ⇒ ${D}, P(z), P(z) ⊃ ∀y P(y)`, {}, ax);
    const e2 = step('R∃', `P(a) ⇒ ${D}, P(z)`, { t: T('z') }, i2);
    const u = step('R∀', `P(a) ⇒ ${D}, ∀y P(y)`, { y: T('z') }, e2);
    const i1 = step('R⊃', `⇒ ${D}, P(a) ⊃ ∀y P(y)`, {}, u);
    const p = step('R∃', `⇒ ${D}`, { t: fnTerm('a') }, i1);
    expect(equalSequent(p.conclusion, S(`⇒ ${D}`))).toBe(true);
  });

  it('R∀ and L∃ with a new eigenvariable are accepted: ∀xP(x) ⇒ ∀xP(x) and ∃xP(x) ⇒ ∃xP(x)', () => {
    const ax = step('Ax', 'P(y), ∀x P(x) ⇒ P(y)', {});
    const l = step('L∀', '∀x P(x) ⇒ P(y)', { t: T('y') }, ax);
    const p = step('R∀', '∀x P(x) ⇒ ∀x P(x)', { y: T('y') }, l);
    expect(equalSequent(p.conclusion, S('∀x P(x) ⇒ ∀x P(x)'))).toBe(true);
    const ax2 = step('Ax', 'P(y) ⇒ ∃x P(x), P(y)', {});
    const r = step('R∃', 'P(y) ⇒ ∃x P(x)', { t: T('y') }, ax2);
    const q = step('L∃', '∃x P(x) ⇒ ∃x P(x)', { y: T('y') }, r);
    expect(equalSequent(q.conclusion, S('∃x P(x) ⇒ ∃x P(x)'))).toBe(true);
  });

  // FO-D-01 (R7.3): ∃xP(x) ⇒ ∀xP(x), with R∀ on a variable that is free in the conclusion
  it('FO-D-01: R∀ with y free in Γ is rejected (the unsound derivation of ∃xP(x) ⇒ ∀xP(x))', () => {
    const ax = step('Ax', 'P(y) ⇒ P(y)', {});
    expect(() => step('R∀', 'P(y) ⇒ ∀x P(x)', { y: T('y') }, ax)).toThrow(KernelError);
    // R∀ with y free in the principal formula ∀x R(x, y) is rejected as well
    const ax2 = step('Ax', 'R(y, y) ⇒ R(y, y)', {});
    expect(() => step('R∀', 'R(y, y) ⇒ ∀x R(x, y)', { y: T('y') }, ax2)).toThrow(KernelError);
    const ax3 = step('Ax', 'Q(a) ⇒ R(y, y), Q(a)', {});
    expect(() => step('R∀', 'Q(a) ⇒ ∀x R(x, y), Q(a)', { y: T('y') }, ax3)).toThrow(KernelError);
  });

  // FO-D-02 (R7.3): L∃ with a variable that occurs in the context
  it('FO-D-02: L∃ with y in the context is rejected, with a new variable it is accepted', () => {
    const ax = step('Ax', 'Q(y), P(y) ⇒ P(y)', {});
    expect(() => step('L∃', '∃x Q(x), P(y) ⇒ P(y)', { y: T('y') }, ax)).toThrow(KernelError);
    const ax2 = step('Ax', 'Q(w), P(y) ⇒ P(y)', {});
    const ok = step('L∃', '∃x Q(x), P(y) ⇒ P(y)', { y: T('w') }, ax2);
    expect(equalSequent(ok.conclusion, S('∃x Q(x), P(y) ⇒ P(y)'))).toBe(true);
    // free in the right-hand side
    const ax3 = step('Ax', 'Q(y), P(a) ⇒ P(y), P(a)', {});
    expect(() => step('L∃', '∃x Q(x), P(a) ⇒ P(y), P(a)', { y: T('y') }, ax3)).toThrow(KernelError);
  });

  it('the kernel refuses an eigenvariable that is not a variable term', () => {
    const ax = step('Ax', 'P(a) ⇒ P(a)', {});
    expect(() => step('R∀', 'P(a) ⇒ ∀x P(x)', { y: fnTerm('a') }, ax)).toThrow(KernelError);
  });

  it('a premise that does not follow the substitution is refused (A[t/x] is computed, not claimed)', () => {
    const ax = step('Ax', 'P(z), ∀x P(x) ⇒ ∃x P(x), P(z)', {});
    expect(() => step('R∃', 'P(y), ∀x P(x) ⇒ ∃x P(x)', { t: T('y') }, ax)).toThrow(KernelError);
  });

  it('a hypothesis can stand in a premise (derived rules with quantifiers)', () => {
    const h2 = assume(G3C, S('⇒ ∃x P(x), P(y)'));
    const p = step('R∃', '⇒ ∃x P(x)', { t: T('y') }, h2);
    expect(p.hypotheses.length).toBe(1);
  });
});

describe('JSON of proofs with Subst.v and variable terms', () => {
  it('a derivation exported to JSON and read back is checked again by the kernel', () => {
    // (R∃ with t = f(y) is also a valid use of the rule: the premise has A[f(y)/x])
    const ax = step('Ax', 'P(f(y)), ∀x P(x) ⇒ ∃x P(x), P(f(y))', {});
    const p = step('R∃', 'P(f(y)), ∀x P(x) ⇒ ∃x P(x)', { t: fnTerm('f', varTerm('y')) }, ax);
    const reg = {
      hasLogic: (id: string) => id === 'mem',
      logic: () => ({ calculus: G3C }),
    } as unknown as Registry;
    const json = toJSON(p);
    expect(JSON.stringify(json)).toContain('"v":{"x":"x"}');
    const back = fromJSON(JSON.parse(JSON.stringify({ ...json, logic: 'mem' })), reg);
    expect(equalSequent(back.conclusion, p.conclusion)).toBe(true);
    expect(back.subst?.v?.get('x')).toBe('x');
    expect(back.subst?.f.get('t')).toEqual(fnTerm('f', varTerm('y')));
  });

  it('the bound variable of the exported proof is kept when it is not x', () => {
    const ax = step('Ax', 'P(y), ∀z P(z) ⇒ ∃w P(w), P(y)', {});
    const rEx = step('R∃', 'P(y), ∀z P(z) ⇒ ∃w P(w)', { t: T('y') }, ax);
    const text = JSON.stringify(toJSON(rEx));
    expect(text).toContain('"v":{"x":"w"}');
  });
});

describe('qpat and subst through the term syntax', () => {
  it('app of a binder and a formula pattern keep their kinds under normalisation', () => {
    const p = FP('¬∀x A');
    expect(p.kind).toBe('app');
    expect(p).toEqual(
      appPat('neg', { kind: 'qpat', q: 'forall', v: 'x', body: { kind: 'fvar', name: 'A' } }),
    );
  });
});
