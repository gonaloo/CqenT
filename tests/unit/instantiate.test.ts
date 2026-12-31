// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { describe, expect, it } from 'vitest';
import { checkCondition } from '../../core/rules/conditions';
import { instantiate, instantiatePremises, InstantiationError } from '../../core/rules/instantiate';
import { parseCondition, parsePremisePat, parseSequentPat } from '../../core/rules/parsePattern';
import type { Condition } from '../../core/rules/types';
import { sequentKey } from '../../core/sequents/equal';
import { inf, litem } from '../../core/sequents/construct';
import { pairLabel, S, T } from '../../core/sequents/labels';
import { parseSequent } from '../../core/sequents/parse';
import { app, atom, cst } from '../../core/syntax/formula';
import { makeSignature } from '../../core/syntax/signature';
import { classicalSig, cllSig, DECLS } from '../helpers/signatures';
import { fm, mkCalculus, mkRule, subst } from '../helpers/calc';

const p = atom('p');
const q = atom('q');
const r = atom('r');
const inst = (
  pat: string,
  s = subst(),
  sig = classicalSig,
  ctx: 'multiset' | 'sequence' | 'set' = 'multiset',
) => instantiate(parseSequentPat(pat, sig), s, sig, ctx);
const seq = (t: string, sig = classicalSig) => parseSequent(t, sig, 'multiset');

describe('instantiate', () => {
  it('replaces formula and context variables', () => {
    const s = subst({ A: p, B: q }, { Γ: [r], Δ: [] });
    expect(sequentKey(inst('A, Γ ⇒ Δ, A ∨ B', s))).toBe(sequentKey(seq('p, r ⇒ p ∨ q')));
  });

  it('keeps the multiset canonical form', () => {
    const s = subst({ A: p }, { Γ: [q, p] });
    expect(sequentKey(inst('Γ, A ⇒', s))).toBe(sequentKey(seq('p, p, q ⇒')));
    expect(sequentKey(inst('Γ, A ⇒', s, classicalSig, 'sequence'))).not.toBe(
      sequentKey(parseSequent('p, p, q ⇒', classicalSig, 'sequence')),
    );
  });

  it('expands copies A{n}', () => {
    const s = subst({ A: p }, { Γ: [] });
    expect(sequentKey(inst('A{3}, Γ ⇒', s))).toBe(sequentKey(seq('p, p, p ⇒')));
    expect(sequentKey(inst('A{0}, Γ ⇒', s))).toBe(sequentKey(seq('⇒')));
  });

  it('rejects unbound variables and ill-typed bindings', () => {
    expect(() => inst('A ⇒ A')).toThrow(InstantiationError);
    expect(() => inst('Γ ⇒ A', subst({ A: p }))).toThrow(InstantiationError);
    expect(() => inst('A ⇒', subst({ A: seq('p ⇒ q') }))).toThrow(InstantiationError);
    expect(() => inst('Γ ⇒', subst({}, { Γ: [seq('p ⇒ q')] }))).toThrow(InstantiationError);
    // a substituted formula must be well formed over the signature
    expect(() => inst('A ⇒', subst({ A: app('tensor', p, q) }))).toThrow(InstantiationError);
  });

  it('applies dual with the signature duals (CLL)', () => {
    const s = subst({ A: app('tensor', p, q), P: p });
    const got = inst('⊢ A^⊥, P^⊥', s, cllSig);
    expect(sequentKey(got)).toBe(sequentKey(parseSequent('⊢ p^⊥ ⅋ q^⊥, p^⊥', cllSig, 'multiset')));
    // dualising twice is the identity
    expect(sequentKey(inst('⊢ A^⊥^⊥', subst({ A: app('tensor', p, q) }), cllSig))).toBe(
      sequentKey(parseSequent('⊢ p ⊗ q', cllSig, 'multiset')),
    );
    const noDuals = makeSignature([DECLS['lneg']!, DECLS['and']!], { atomNegation: 'lneg' });
    expect(() => inst('⊢ A^⊥', subst({ A: app('and', p, q) }), noDuals)).toThrow(
      InstantiationError,
    );
  });

  it('expands lcvar and computes the bar of labels', () => {
    const s = subst({ B: q }, { Γ: [p, r] }, { l: new Map([['x', S]]) });
    const got = inst('x:Γ ⇒ x̄:B', s);
    expect(got).toEqual(
      expect.objectContaining({
        fmt: 'labelled',
        left: [litem(S, p), litem(S, r)],
        right: [litem(T, q)],
      }),
    );
    // bar(pair(a, b)) = pair(b, a)
    const s2 = subst({}, { Γ: [] }, { l: new Map([['x', pairLabel(S, T)]]) });
    expect(sequentKey(inst('⇒ x̄:(Γ ⇒ )', s2))).toBe(
      sequentKey(inst('⇒ ts:(Γ ⇒ )', subst({}, { Γ: [] }))),
    );
    expect(() => inst('x:Γ ⇒', subst({}, { Γ: [p] }))).toThrow(InstantiationError);
  });

  it('instantiates inferences with variables inside labelled items', () => {
    const s = subst({ A: p, B: q }, { Γ: [r] });
    const got = inst('st:(A, Γ ⇒ B) ⇒', s);
    expect(got).toEqual(
      expect.objectContaining({ left: [litem(pairLabel(S, T), inf([p, r], [q]))] }),
    );
  });

  it('expands variadic premises (each)', () => {
    const prem = parsePremisePat({ each: { bind: 'A', over: 'Γ' }, seq: '⇒ A' }, classicalSig);
    const s = subst({}, { Γ: [p, q, r] });
    const out = instantiatePremises(
      [prem, parseSequentPat('⇒', classicalSig)],
      s,
      classicalSig,
      'multiset',
    );
    expect(out.map(sequentKey)).toEqual(['⇒ p', '⇒ q', '⇒ r', '⇒'].map((t) => sequentKey(seq(t))));
    expect(instantiatePremises([prem], subst({}, { Γ: [] }), classicalSig, 'multiset')).toEqual([]);
    expect(() => instantiatePremises([prem], subst(), classicalSig, 'multiset')).toThrow(
      InstantiationError,
    );
  });

  it('instantiates metasequent patterns of level 1 and 2', () => {
    const cut = '[Γ ⇒ Δ, A ; A, Π ⇒ Σ] ⇒₁ [Γ, Π ⇒ Δ, Σ]';
    const s = subst({ A: p }, { Γ: [q], Δ: [], Π: [], Σ: [r] });
    expect(sequentKey(inst(cut, s))).toBe(sequentKey(seq('[q ⇒ p ; p ⇒ r] ⇒₁ [q ⇒ r]')));
    // sequent variables and context variables of sequents
    const pat = '[Π ; π] ⇒₁ [π]';
    const e = seq('p ⇒ q');
    const s1 = subst({ π: e }, { Π: [seq('q ⇒ r'), e] });
    expect(sequentKey(inst(pat, s1))).toBe(sequentKey(seq('[q ⇒ r ; p ⇒ q] ⇒₁ [p ⇒ q]')));
    // level 2
    const m = seq('[p ⇒ q] ⇒₁ [q ⇒ r]');
    const s2 = subst({ π: m });
    expect(sequentKey(inst('[π] ⇒₂ [π]', s2))).toBe(
      sequentKey(seq('[[p ⇒ q] ⇒₁ [q ⇒ r]] ⇒₂ [[p ⇒ q] ⇒₁ [q ⇒ r]]')),
    );
    // mixing levels is rejected by the constructor
    expect(() => inst('[π] ⇒₂ []', subst({ π: seq('p ⇒ q') }))).toThrow();
    // anti flag
    expect(inst('[π] ⇏₁ []', subst({ π: e }))).toMatchObject({ fmt: 'meta', level: 1, anti: true });
  });
});

describe('conditions', () => {
  const calc = mkCalculus('toy', classicalSig, { fmt: 'two', ctx: 'multiset' }, []);
  const ck = (text: string, s = subst()): boolean =>
    checkCondition(parseCondition(text, classicalSig), s, calc);

  it('classifies formulas', () => {
    expect(ck('atom(P)', subst({ P: p }))).toBe(true);
    expect(ck('atom(P)', subst({ P: fm('p ∧ q', classicalSig) }))).toBe(false);
    expect(ck('const(P)', subst({ P: cst('top') }))).toBe(true);
    expect(ck('is(P, head:and|atom)', subst({ P: fm('p ∧ q', classicalSig) }))).toBe(true);
    expect(ck('is(P, const:top)', subst({ P: cst('bot') }))).toBe(false);
    expect(ck('is(P, negConst:top)', subst({ P: app('neg', cst('top')) }))).toBe(true);
    expect(ck('each(Γ, literal|const)', subst({}, { Γ: [p, cst('bot')] }))).toBe(true);
    expect(ck('each(Γ, atom)', subst({}, { Γ: [p, fm('¬p', classicalSig)] }))).toBe(false);
  });

  it('tests contexts', () => {
    expect(ck('empty(Γ)', subst({}, { Γ: [] }))).toBe(true);
    expect(ck('nonempty(Γ)', subst({}, { Γ: [] }))).toBe(false);
    expect(ck('disjoint(Γ, Δ)', subst({}, { Γ: [p], Δ: [q] }))).toBe(true);
    expect(ck('disjoint(Γ, Δ)', subst({}, { Γ: [p, q], Δ: [q] }))).toBe(false);
    expect(ck('noComplementary(Γ)', subst({}, { Γ: [p, q, fm('¬r', classicalSig)] }))).toBe(true);
    expect(ck('noComplementary(Γ)', subst({}, { Γ: [p, fm('¬p', classicalSig)] }))).toBe(false);
    expect(
      ck('contains(Γ, A ∧ B)', subst({ A: p, B: q }, { Γ: [fm('p ∧ q', classicalSig)] })),
    ).toBe(true);
    expect(ck('lacks(Δ, ⊤)', subst({}, { Δ: [p] }))).toBe(true);
    expect(ck('lacks(Δ, ⊤)', subst({}, { Δ: [cst('top')] }))).toBe(false);
    expect(() => ck('empty(Γ)')).toThrow();
  });

  it('combines conditions and tests sequent variables', () => {
    expect(ck('not(empty(Γ))', subst({}, { Γ: [p] }))).toBe(true);
    expect(ck('any(empty(Γ), atom(P))', subst({ P: fm('¬p', classicalSig) }, { Γ: [] }))).toBe(
      true,
    );
    expect(ck('notEmptySequent(π)', subst({ π: seq('⇒') }))).toBe(false);
    expect(ck('notEmptySequent(π)', subst({ π: seq('p ⇒') }))).toBe(true);
  });

  it('without atom_negation the negation of an atom is neg(p); with it, the declared connective', () => {
    expect(ck('literal(P)', subst({ P: fm('¬p', classicalSig) }))).toBe(true);
    expect(ck('negAtom(P)', subst({ P: fm('¬p', classicalSig) }))).toBe(true);
    expect(ck('negAtom(P)', subst({ P: p }))).toBe(false);
    expect(ck('literal(P)', subst({ P: fm('¬¬p', classicalSig) }))).toBe(false);
    expect(ck('literal(P)', subst({ P: fm('¬(p ∧ q)', classicalSig) }))).toBe(false);
    // one-sided linear logic: only lneg(p) is the negation of an atom
    const cll = mkCalculus('cll', cllSig, { fmt: 'one', ctx: 'multiset' }, []);
    const ckc = (text: string, sb: ReturnType<typeof subst>): boolean =>
      checkCondition(parseCondition(text, cllSig), sb, cll);
    expect(ckc('negAtom(P)', subst({ P: fm('p^⊥', cllSig) }))).toBe(true);
    expect(ckc('negAtom(P)', subst({ P: app('neg', p) }))).toBe(false);
  });

  it('notEmptySequent follows ∅₀ = ⇒ and ∅ₙ₊₁ = [] ⇒ₙ₊₁ [∅ₙ]', () => {
    expect(ck('notEmptySequent(π)', subst({ π: seq('[] ⇒₁ [⇒]') }))).toBe(false);
    expect(ck('notEmptySequent(π)', subst({ π: seq('[] ⇒₁ []') }))).toBe(true);
    expect(ck('notEmptySequent(π)', subst({ π: seq('[⇒] ⇒₁ [⇒]') }))).toBe(true);
    expect(ck('notEmptySequent(π)', subst({ π: seq('[] ⇒₂ [[] ⇒₁ [⇒]]') }))).toBe(false);
  });

  it('axiomInstances compares the instantiated witnesses with the claimed set', () => {
    const base = mkCalculus('base', classicalSig, { fmt: 'two', ctx: 'multiset' }, [
      mkRule(classicalSig, { id: 'id', conclusion: 'A ⇒ A' }),
    ]);
    const meta = mkCalculus('meta', classicalSig, { fmt: 'meta', ctx: 'set' }, [], [base]);
    const cond: Condition = { kind: 'axiomInstances', cvar: 'Σ', calculus: 'base' };
    const w = (...fs: ReturnType<typeof atom>[]) =>
      new Map([['Σ', fs.map((f) => ({ rule: 'id', subst: subst({ A: f }) }))]]);
    const good = subst({}, { Σ: [seq('p ⇒ p'), seq('q ⇒ q')] }, { w: w(q, p) });
    expect(checkCondition(cond, good, meta)).toBe(true);
    const wrong = subst({}, { Σ: [seq('p ⇒ p'), seq('q ⇒ q')] }, { w: w(p, r) });
    expect(checkCondition(cond, wrong, meta)).toBe(false);
    const fewer = subst({}, { Σ: [seq('p ⇒ p'), seq('q ⇒ q')] }, { w: w(p) });
    expect(checkCondition(cond, fewer, meta)).toBe(false);
    expect(() => checkCondition(cond, subst({}, { Σ: [] }), meta)).toThrow();
    expect(() => checkCondition({ ...cond, calculus: 'nope' }, good, meta)).toThrow();
  });
});
