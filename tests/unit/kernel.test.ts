// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { describe, expect, it } from 'vitest';
import { assume, infer, KernelError, Proof } from '../../core/kernel';
import type { Calculus } from '../../core/rules/types';
import { equalSequent } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import { atom } from '../../core/syntax/formula';
import { classicalSig, cllSig } from '../helpers/signatures';
import { fm, mkCalculus, mkRule, subst } from '../helpers/calc';

const sig = classicalSig;
const p = atom('p');
const q = atom('q');
const r = atom('r');

const rules = [
  mkRule(sig, { id: 'id', conclusion: 'A ⇒ A' }),
  mkRule(sig, { id: 'axAtom', conclusion: 'P, Γ ⇒ Δ, P', when: ['atom(P)'] }),
  mkRule(sig, { id: 'orR1', premises: ['Γ ⇒ Δ, A'], conclusion: 'Γ ⇒ Δ, A ∨ B' }),
  mkRule(sig, { id: 'andR', premises: ['Γ ⇒ Δ, A', 'Γ ⇒ Δ, B'], conclusion: 'Γ ⇒ Δ, A ∧ B' }),
  mkRule(sig, { id: 'wR', premises: ['Γ ⇒ Δ'], conclusion: 'Γ ⇒ Δ, A' }),
  mkRule(sig, {
    id: 'cut',
    premises: ['Γ ⇒ Δ, A', 'A, Π ⇒ Σ'],
    conclusion: 'Γ, Π ⇒ Δ, Σ',
  }),
  mkRule(sig, { id: 'cL', premises: ['A{2}, Γ ⇒ Δ'], conclusion: 'A, Γ ⇒ Δ', role: 'structural' }),
  mkRule(sig, {
    id: 'topR',
    conclusion: 'Γ ⇒ Δ, A',
    when: ['is(A, const:top)'],
  }),
];
const calc = mkCalculus('toy', sig, { fmt: 'two', ctx: 'multiset' }, rules);
const lj = mkCalculus('toy-lj', sig, { fmt: 'two', ctx: 'multiset', maxRight: 1 }, rules);
const seq = (t: string) => parseSequent(t, sig, 'multiset');

const idProof = (c: Calculus, f = p) => infer(c, 'id', subst({ A: f }), []);

describe('kernel: valid derivations', () => {
  it('derives p ⇒ p ∨ q with toy rules', () => {
    const ax = idProof(calc);
    expect(ax.rule).toBe('id');
    const pr = infer(calc, 'orR1', subst({ A: p, B: q }, { Γ: [p], Δ: [] }), [ax]);
    expect(equalSequent(pr.conclusion, seq('p ⇒ p ∨ q'))).toBe(true);
    expect(pr.premises).toEqual([ax]);
    expect(pr.hypotheses).toEqual([]);
    expect(Object.isFrozen(pr)).toBe(true);
    expect(Object.isFrozen(pr.conclusion)).toBe(true);
    expect(Proof.isProof(pr)).toBe(true);
  });

  it('checks a two-premise rule and a bounded contraction', () => {
    const l = infer(calc, 'orR1', subst({ A: p, B: q }, { Γ: [p], Δ: [] }), [idProof(calc)]);
    const rr = infer(calc, 'orR1', subst({ A: p, B: r }, { Γ: [p], Δ: [] }), [idProof(calc)]);
    // andR needs the same A-less shape; use two instances of a shared conclusion
    const a = infer(
      calc,
      'andR',
      subst({ A: fm('p ∨ q', sig), B: fm('p ∨ r', sig) }, { Γ: [p], Δ: [] }),
      [l, rr],
    );
    expect(equalSequent(a.conclusion, seq('p ⇒ (p ∨ q) ∧ (p ∨ r)'))).toBe(true);
    const c = infer(calc, 'cL', subst({ A: p }, { Γ: [], Δ: [p] }), [
      infer(calc, 'axAtom', subst({ P: p }, { Γ: [p], Δ: [] }), []),
    ]);
    expect(equalSequent(c.conclusion, seq('p ⇒ p'))).toBe(true);
  });

  it('accepts an axiom with context under a true condition', () => {
    const ax = infer(calc, 'axAtom', subst({ P: p }, { Γ: [q], Δ: [r] }), []);
    expect(equalSequent(ax.conclusion, seq('p, q ⇒ r, p'))).toBe(true);
  });

  it('Cut with split contexts', () => {
    const left = infer(calc, 'orR1', subst({ A: p, B: q }, { Γ: [p], Δ: [] }), [idProof(calc)]);
    const right = infer(calc, 'id', subst({ A: fm('p ∨ q', sig) }), []);
    const cut = infer(
      calc,
      'cut',
      subst({ A: fm('p ∨ q', sig) }, { Γ: [p], Δ: [], Π: [], Σ: [fm('p ∨ q', sig)] }),
      [left, right],
    );
    expect(equalSequent(cut.conclusion, seq('p ⇒ p ∨ q'))).toBe(true);
  });

  it('assume creates hypotheses that accumulate through inferences', () => {
    const h = assume(calc, seq('p ⇒ q'));
    expect(h.rule).toBeNull();
    expect(h.hypotheses).toHaveLength(1);
    const w = infer(calc, 'wR', subst({ A: r }, { Γ: [p], Δ: [q] }), [h]);
    expect(w.hypotheses).toEqual(h.hypotheses);
    const w2 = infer(calc, 'wR', subst({ A: r }, { Γ: [p], Δ: [q] }), [h]);
    const both = infer(calc, 'andR', subst({ A: r, B: r }, { Γ: [p], Δ: [q] }), [w, w2]);
    expect(both.hypotheses).toHaveLength(1);
  });
});

describe('kernel: rejections', () => {
  const expectReject = (f: () => unknown, re?: RegExp) => {
    let err: unknown;
    try {
      f();
    } catch (e) {
      err = e;
    }
    expect(err).toBeInstanceOf(KernelError);
    if (re) expect((err as KernelError).reason).toMatch(re);
  };

  it('rejects a wrong substitution', () => {
    const ax = idProof(calc, p);
    // the premise would be q ⇒ q ∨ ... : substitution does not reproduce the premise
    expectReject(
      () => infer(calc, 'orR1', subst({ A: q, B: r }, { Γ: [p], Δ: [] }), [ax]),
      /Premise 1/,
    );
    expectReject(
      () => infer(calc, 'orR1', subst({ A: p }, { Γ: [p], Δ: [] }), [ax]),
      /unbound|Unbound/i,
    );
  });

  it('rejects a premise proving the wrong sequent and a wrong number of premises', () => {
    const wrong = idProof(calc, q);
    expectReject(
      () => infer(calc, 'orR1', subst({ A: p, B: q }, { Γ: [p], Δ: [] }), [wrong]),
      /Premise 1/,
    );
    expectReject(
      () => infer(calc, 'orR1', subst({ A: p, B: q }, { Γ: [p], Δ: [] }), []),
      /expects 1 premise/,
    );
    expectReject(() => infer(calc, 'id', subst({ A: p }), [idProof(calc)]), /expects 0 premise/);
  });

  it('rejects an unknown rule and a premise of another calculus', () => {
    expectReject(() => infer(calc, 'nope', subst(), []), /Unknown rule/);
    const other = mkCalculus('toy', sig, { fmt: 'two', ctx: 'multiset' }, rules); // same content, other object
    expectReject(
      () => infer(calc, 'orR1', subst({ A: p, B: q }, { Γ: [p], Δ: [] }), [idProof(other)]),
      /different calculus/,
    );
    expectReject(() => assume(lj, seq('p ⇒ q, r')), /format/);
  });

  it('rejects a violation of max_right', () => {
    const ok = infer(lj, 'orR1', subst({ A: p, B: q }, { Γ: [p], Δ: [] }), [idProof(lj)]);
    expect(ok.conclusion).toBeDefined();
    expectReject(
      () => infer(lj, 'wR', subst({ A: q }, { Γ: [p], Δ: [p] }), [idProof(lj)]),
      /succedent|Premise/,
    );
  });

  it('rejects a false side condition', () => {
    expectReject(
      () => infer(calc, 'axAtom', subst({ P: fm('p ∨ q', sig) }, { Γ: [], Δ: [] }), []),
      /side condition/,
    );
    expectReject(
      () => infer(calc, 'topR', subst({ A: p }, { Γ: [], Δ: [] }), []),
      /side condition/,
    );
    expect(infer(calc, 'topR', subst({ A: fm('⊤', sig) }, { Γ: [], Δ: [] }), []).rule).toBe('topR');
  });

  it('rejects a substitution with ill-formed formulas', () => {
    expectReject(
      () => infer(calc, 'id', subst({ A: { kind: 'app', op: 'tensor', args: [p, q] } }), []),
      /Unknown connective/,
    );
    expectReject(
      () => infer(calc, 'id', subst({ A: { kind: 'app', op: 'and', args: [p] } }), []),
      /arity/,
    );
  });

  it('rejects a falsified axiomInstances witness', () => {
    const base = mkCalculus('base', sig, { fmt: 'two', ctx: 'multiset' }, [
      mkRule(sig, { id: 'id', conclusion: 'A ⇒ A' }),
    ]);
    const m = mkCalculus(
      'meta',
      sig,
      { fmt: 'meta', ctx: 'set', level: 1 },
      [
        mkRule(sig, {
          id: 'ax',
          conclusion: '[] ⇒₁ [Σ]',
          when: ['axiomInstances(Σ, base)'],
        }),
      ],
      [base],
    );
    const sigma = [seq('p ⇒ p'), seq('q ⇒ q')];
    const wit = (fs: (typeof p)[]) =>
      new Map([['Σ', fs.map((f) => ({ rule: 'id', subst: subst({ A: f }) }))]]);
    const ok = infer(m, 'ax', subst({}, { Σ: sigma }, { w: wit([p, q]) }), []);
    expect(ok.conclusion).toMatchObject({ fmt: 'meta', level: 1 });
    expectReject(
      () => infer(m, 'ax', subst({}, { Σ: sigma }, { w: wit([p, r]) }), []),
      /side condition/,
    );
    expectReject(() => infer(m, 'ax', subst({}, { Σ: sigma }), []), /witnesses/);
  });
});

describe('kernel: only the kernel mints proofs', () => {
  it('Object.create(Proof.prototype) is not a Proof', () => {
    const fake = Object.create(Proof.prototype) as unknown;
    expect(Proof.isProof(fake)).toBe(false);
    expect(Proof.isProof({})).toBe(false);
    expect(Proof.isProof(null)).toBe(false);
  });

  it('constructing a Proof with a foreign token throws', () => {
    // Reflect.construct keeps the literal constructor-call syntax out of this file on purpose:
    // scripts/check-boundaries.mjs forbids it outside core/kernel.
    const forge = () =>
      Reflect.construct(Proof, [Symbol('forged'), calc, seq('⇒'), null, null, [], []]);
    expect(forge).toThrow(KernelError);
  });

  it('infer rejects a forged premise', () => {
    const real = idProof(calc);
    const copy = { ...real } as unknown as Proof;
    expect(Proof.isProof(copy)).toBe(false);
    const prototypeFake = Object.assign(Object.create(Proof.prototype), real) as Proof;
    const args = subst({ A: p, B: q }, { Γ: [p], Δ: [] });
    expect(() => infer(calc, 'orR1', args, [copy])).toThrow(KernelError);
    expect(() => infer(calc, 'orR1', args, [prototypeFake])).toThrow(KernelError);
    expect(() =>
      infer(calc, 'orR1', args, [{ conclusion: seq('p ⇒ p') } as unknown as Proof]),
    ).toThrow(KernelError);
  });

  it('works with another signature (CLL one-sided with duals)', () => {
    const c = mkCalculus('cll', cllSig, { fmt: 'one', ctx: 'multiset' }, [
      mkRule(cllSig, { id: 'ax', conclusion: '⊢ A^⊥, A' }),
      mkRule(cllSig, { id: 'par', premises: ['⊢ Γ, A, B'], conclusion: '⊢ Γ, A ⅋ B' }),
    ]);
    const a = fm('p ⊗ q', cllSig);
    const ax = infer(c, 'ax', subst({ A: a }), []);
    expect(
      equalSequent(ax.conclusion, parseSequent('⊢ p^⊥ ⅋ q^⊥, p ⊗ q', cllSig, 'multiset')),
    ).toBe(true);
    const pr = infer(c, 'par', subst({ A: fm('p^⊥ ⅋ q^⊥', cllSig), B: a }, { Γ: [] }), [ax]);
    expect(
      equalSequent(pr.conclusion, parseSequent('⊢ (p^⊥ ⅋ q^⊥) ⅋ (p ⊗ q)', cllSig, 'multiset')),
    ).toBe(true);
  });
});
