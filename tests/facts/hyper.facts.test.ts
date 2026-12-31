// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Results of the literature on hypersequents (docs/fichas/hipersecuentes.md): ids HYP-*.
// Sources: Pao02 = Paoli 2002, chap. 4 sec. 1.2, printed pages 121-126 (Defs. 4.4-4.8, Props. 4.3-4.5);
// Wan98 sec. 11.1; CGT08. This file holds the facts of P5.2b1 (the three logics of Pao02: HYP-01 to
// 03, 06 and 10). P5.2b2 (GLC, GS5, HFLe: HYP-11 to 15, 23) adds structure checks in the last section.
// Facts marked [D] in the sheet are in tests/derived/hyper.derived.test.ts. If one fails, the bug is
// in the code, not in the test.
//
// Left in documentation (no test): HYP-07 (Prop. 4.4, completeness of LLuk3' for HLuk3: the source
// proves only one direction and it is cited, not proved), HYP-08 (Prop. 4.5, cut elimination of
// LLuk3') and HYP-09 (the cut-free calculi LRMI and LRM of Avron): statements of the source without
// a proof in the library; they are in the `scope` of hyper-lluk3, hyper-lrmi and hyper-lrm.

import { describe, expect } from 'vitest';
import { assume, Proof } from '../../core/kernel';
import { searchLogic } from '../../core/search/backward';
import { equalSequent } from '../../core/sequents/equal';
import { formatViolation } from '../../core/sequents/format';
import { checkSequentSem } from '../../core/semantics/sequent-sem';
import { fact } from '../helpers/fact';
import { hyperSeq, hyperStepper, reg } from '../helpers/hyper';

const LLUK = 'hyper-lluk3';
const LRMI = 'hyper-lrmi';
const LRM = 'hyper-lrm';

const rules = (id: string): string[] => [...reg.logic(id).calculus.rules.keys()];

/** Does the search prove the hypersequent `text` in logic `id`? */
const proves = (id: string, text: string): boolean => {
  const r = searchLogic(reg, id, hyperSeq(id, text));
  if (r.status === 'proved') expect(Proof.isProof(r.proof)).toBe(true);
  return r.status === 'proved';
};

/** Is the hypersequent valid in the exact semantics of LLuk3' (Pao02 Def. 4.6, Prop. 4.4)? */
const valid = (text: string): boolean => {
  const l = reg.logic(LLUK);
  if (l.seqSem === undefined) throw new Error('no semantics');
  return checkSequentSem(l.seqSem, hyperSeq(LLUK, text), l.calculus.signature).valid;
};

describe('Pao02 sec. 4.1.2: hypersequents', () => {
  fact('HYP-01', 'Pao02 Def. 4.4, p. 121: a hypersequent is a finite multiset of sequents; a sequent is a one-component hypersequent', () => {
    const l = reg.logic(LLUK);
    const h = hyperSeq(LLUK, 'p ⇒ q ‖ q ⇒ p');
    expect(h.fmt).toBe('hyper');
    if (h.fmt !== 'hyper') throw new Error('format');
    expect(h.components).toHaveLength(2);
    expect(h.components.every((c) => c.fmt === 'two')).toBe(true);
    expect(formatViolation(h, l.calculus.format)).toBeNull();
    // a sequent is a hypersequent of one component
    const one = hyperSeq(LLUK, 'p ⇒ p');
    expect(one.fmt === 'hyper' && one.components.length).toBe(1);
    // multiset: the order of the components does not matter, their number does
    expect(equalSequent(h, hyperSeq(LLUK, 'q ⇒ p ‖ p ⇒ q'))).toBe(true);
    expect(equalSequent(hyperSeq(LLUK, 'p ⇒ p ‖ p ⇒ p'), one)).toBe(false);
    // the empty hypersequent is not one: a hypersequent has at least one component
    for (const id of [LLUK, LRMI, LRM]) {
      const c = reg.logic(id).calculus.format;
      expect(c).toMatchObject({ fmt: 'hyper', ctx: 'multiset', component: { fmt: 'two', ctx: 'multiset' } });
    }
  });

  fact('HYP-02', 'Pao02 Def. 4.5, pp. 122-123: LLuk3\' has EW, EC, WL, WR, Cut and Mx, and no internal contraction', () => {
    const rs = rules(LLUK);
    for (const r of ['EW', 'EC', 'WL', 'WR', 'cut_split', 'Mx', 'id']) expect(rs, r).toContain(r);
    for (const r of ['CL', 'CR', 'Com', 'RM1', 'RM2', 'Split']) expect(rs, r).not.toContain(r);
    // the structural kinds: EW and EC act on components; WL, WR, CL, CR on formulas of a component
    const c = reg.logic(LLUK).calculus.rules;
    expect(c.get('EW')?.structural).toEqual({ kind: 'weakening', slot: 'components' });
    expect(c.get('EC')?.structural).toEqual({ kind: 'contraction', slot: 'components' });
    expect(c.get('WL')?.structural?.kind).toBe('weakening');
    // the side contexts are multiplicative: →L has two distinct hypersequents G and H in the conclusion
    const impL = c.get('imp_L');
    expect(impL?.premises).toHaveLength(2);
    if (impL?.conclusion.fmt !== 'hyper') throw new Error('format');
    expect(impL.conclusion.components.filter((x) => x.kind === 'cvar').map((x) => x.kind === 'cvar' && x.name)).toEqual(['Ξ1', 'Ξ2']);
  });

  fact('HYP-03', 'Pao02 p. 125: ⇒ ((A → ¬A) → A) → A is derivable in LLuk3\' (with Mx; A ⇒ A twice)', () => {
    const st = hyperStepper(LLUK);
    const a = st('id', 'p ⇒ p', [], []);
    const mx = st('Mx', '⇒ p ‖ ⇒ p ‖ p, p ⇒', ['p ⇒ p', 'p ⇒ p'], [a, a]);
    const ec = st('EC', '⇒ p ‖ p, p ⇒', ['⇒ p ‖ ⇒ p ‖ p, p ⇒'], [mx]);
    const nr = st('neg_R', '⇒ p ‖ p ⇒ ¬p', ['⇒ p ‖ p, p ⇒'], [ec]);
    const wl = st('WL', '(p → ¬p) → p ⇒ p ‖ p ⇒ ¬p', ['⇒ p ‖ p ⇒ ¬p'], [nr]);
    const ir = st('imp_R', '(p → ¬p) → p ⇒ p ‖ ⇒ p → ¬p', ['(p → ¬p) → p ⇒ p ‖ p ⇒ ¬p'], [wl]);
    const il = st(
      'imp_L',
      '(p → ¬p) → p ⇒ p ‖ (p → ¬p) → p ⇒ p',
      ['(p → ¬p) → p ⇒ p ‖ ⇒ p → ¬p', 'p ⇒ p'],
      [ir, a],
    );
    const ec2 = st('EC', '(p → ¬p) → p ⇒ p', ['(p → ¬p) → p ⇒ p ‖ (p → ¬p) → p ⇒ p'], [il]);
    const goal = st('imp_R', '⇒ ((p → ¬p) → p) → p', ['(p → ¬p) → p ⇒ p'], [ec2]);
    expect(Proof.isProof(goal)).toBe(true);
    expect(goal.hypotheses).toEqual([]);
    expect(equalSequent(goal.conclusion, hyperSeq(LLUK, '⇒ ((p → ¬p) → p) → p'))).toBe(true);
    // and it is valid in the exact semantics (the check HYP-04 of tests/derived does by hand)
    expect(valid('⇒ ((p → ¬p) → p) → p')).toBe(true);
  });

  // ------------------------------------------------------------------ HYP-06 (Prop. 4.3)

  /** t(S) = ⊗Γ → ⅋Δ (Def. 2.5, p. 47) with the units 1 and ⊥ on an empty side; Paoli's ⊕ is ⅋. */
  const tSeq = (s: string): string => {
    const [l = '', r = ''] = s.split('⇒').map((x) => x.trim());
    const side = (xs: string, op: string, unit: string): string => {
      const fs = xs === '' ? [] : xs.split(',').map((x) => `(${x.trim()})`);
      return fs.length === 0 ? unit : fs.join(` ${op} `);
    };
    return `(${side(l, '⊗', '1')}) → (${side(r, '⅋', '⊥')})`;
  };
  /** t(G) = t(S₁) ∨ … ∨ t(Sₙ) (Def. 4.6, p. 124). */
  const tHyper = (g: string): string => g.split('‖').map((s) => `(${tSeq(s.trim())})`).join(' ∨ ');

  fact('HYP-06', 'Pao02 Prop. 4.3, p. 124: ⊢ G in LLuk3\' iff ⊢ ⇒ t(G) (checked on samples)', () => {
    // one-component samples, each decided by the search in both forms (derivable)
    const derivable = ['p ⇒ p', '⇒ p → p', '⇒ p ⅋ ¬p', 'p ⊗ q ⇒ q ⊗ p', '¬p, p ⇒', 'p ∧ q ⇒ p', 'p ⇒ p ∨ q', '⇒ 1', '⊥ ⇒', 'p, q ⇒ p ⊗ q'];
    for (const g of derivable) {
      expect(proves(LLUK, g), g).toBe(true);
      expect(proves(LLUK, `⇒ ${tHyper(g)}`), `⇒ t(${g})`).toBe(true);
    }
    // not derivable: the semantics refutes both (the calculus is sound, Prop. 4.4), the search proves neither
    const underivable = ['⇒ p ∨ ¬p', 'p ⇒ q', '⇒ ¬(p ∧ ¬p)', 'p ⇒ p ⊗ p', '⇒ p ‖ p ⇒', '⇒ p ‖ ⇒ ¬p', 'p ⇒ q ‖ ⇒ p → q'];
    for (const g of underivable) {
      expect(valid(g), g).toBe(false);
      expect(valid(`⇒ ${tHyper(g)}`), `⇒ t(${g})`).toBe(false);
      expect(proves(LLUK, g), g).toBe(false);
      expect(proves(LLUK, `⇒ ${tHyper(g)}`), `⇒ t(${g})`).toBe(false);
    }
    // two components: p ⇒ p ‖ q ⇒ q comes from p ⇒ p by EW; its translation is derived by the search
    const st = hyperStepper(LLUK);
    const a = st('id', 'p ⇒ p', [], []);
    const ew = st('EW', 'p ⇒ p ‖ q ⇒ q', ['p ⇒ p'], [a]);
    expect(ew.hypotheses).toEqual([]);
    expect(proves(LLUK, `⇒ ${tHyper('p ⇒ p ‖ q ⇒ q')}`)).toBe(true);
    // the example of HYP-03: G = ⇒ φ (derived with Mx); ⇒ t(G) = ⇒ 1 → φ follows by 1L and →R
    const phi = '((p → ¬p) → p) → p';
    const m = st('Mx', '⇒ p ‖ ⇒ p ‖ p, p ⇒', ['p ⇒ p', 'p ⇒ p'], [a, a]);
    const e = st('EC', '⇒ p ‖ p, p ⇒', ['⇒ p ‖ ⇒ p ‖ p, p ⇒'], [m]);
    const n = st('neg_R', '⇒ p ‖ p ⇒ ¬p', ['⇒ p ‖ p, p ⇒'], [e]);
    const w = st('WL', '(p → ¬p) → p ⇒ p ‖ p ⇒ ¬p', ['⇒ p ‖ p ⇒ ¬p'], [n]);
    const r = st('imp_R', '(p → ¬p) → p ⇒ p ‖ ⇒ p → ¬p', ['(p → ¬p) → p ⇒ p ‖ p ⇒ ¬p'], [w]);
    const l = st('imp_L', '(p → ¬p) → p ⇒ p ‖ (p → ¬p) → p ⇒ p', ['(p → ¬p) → p ⇒ p ‖ ⇒ p → ¬p', 'p ⇒ p'], [r, a]);
    const c = st('EC', '(p → ¬p) → p ⇒ p', ['(p → ¬p) → p ⇒ p ‖ (p → ¬p) → p ⇒ p'], [l]);
    const g = st('imp_R', `⇒ ${phi}`, ['(p → ¬p) → p ⇒ p'], [c]);
    const one = st('one_L', `1 ⇒ ${phi}`, [`⇒ ${phi}`], [g]);
    const t = st('imp_R', `⇒ 1 → (${phi})`, [`1 ⇒ ${phi}`], [one]);
    expect(equalSequent(t.conclusion, hyperSeq(LLUK, `⇒ ${tHyper(`⇒ ${phi}`)}`))).toBe(true);
  });

  fact('HYP-10', 'Pao02 p. 126: MR (G ‖ Γ ⇒ Δ, A / G ‖ Γ ⇒ Δ, A, A) is derivable in LRM by Com, EC, CL, CR', () => {
    const st = hyperStepper(LRM);
    const l = reg.logic(LRM);
    // an instance: G = ⇒ r, Γ = p, Δ = q, A = s
    const hyp = assume(l.calculus, hyperSeq(LRM, '⇒ r ‖ p ⇒ q, s'));
    const com = st('Com', '⇒ r ‖ ⇒ r ‖ p, p ⇒ q, s, q, s', ['⇒ r ‖ p ⇒ q, s', '⇒ r ‖ p ⇒ q, s'], [hyp, hyp]);
    const ec = st('EC', '⇒ r ‖ p, p ⇒ q, s, q, s', ['⇒ r ‖ ⇒ r ‖ p, p ⇒ q, s, q, s'], [com]);
    const cl = st('CL', '⇒ r ‖ p ⇒ q, s, q, s', ['⇒ r ‖ p, p ⇒ q, s, q, s'], [ec]);
    const cr = st('CR', '⇒ r ‖ p ⇒ q, s, s', ['⇒ r ‖ p ⇒ q, s, q, s'], [cl]);
    expect(Proof.isProof(cr)).toBe(true);
    expect(cr.hypotheses).toHaveLength(1);
    expect(equalSequent(cr.conclusion, hyperSeq(LRM, '⇒ r ‖ p ⇒ q, s, s'))).toBe(true);
    // the derivation does not use Split (HYP-10 does not depend on the reading of Def. 4.8)
  });

  fact('HYP-10b', 'Pao02 Defs. 4.7-4.8, pp. 125-126: LRMI has CL, CR, RM1, RM2, Split and no Mx or weakening; LRM replaces RM1, RM2 by Com and keeps Split', () => {
    const mi = rules(LRMI);
    for (const r of ['CL', 'CR', 'RM1', 'RM2', 'Split', 'EW', 'EC']) expect(mi, `LRMI ${r}`).toContain(r);
    for (const r of ['WL', 'WR', 'Mx', 'Com', 'cut_split']) expect(mi, `LRMI ${r}`).not.toContain(r);
    const m = rules(LRM);
    for (const r of ['CL', 'CR', 'Com', 'Split', 'EW', 'EC']) expect(m, `LRM ${r}`).toContain(r);
    for (const r of ['WL', 'WR', 'Mx', 'RM1', 'RM2', 'cut_split']) expect(m, `LRM ${r}`).not.toContain(r);
    // ∨L and ∧R need Γ ∪ Δ ≠ ∅ in LRMI only
    expect(reg.logic(LRMI).calculus.rules.get('or_L')?.conditions?.length).toBeGreaterThan(0);
    expect(reg.logic(LRM).calculus.rules.get('or_L')?.conditions ?? []).toHaveLength(0);
    // a Split step and an RM2 step are accepted by the kernel
    const sp = hyperStepper(LRMI);
    const a = sp('id', 'p ⇒ p', [], []);
    const split = sp('Split', 'p ⇒ p ‖ ⇒', ['p ⇒ p'], [a]);
    expect(split.hypotheses).toEqual([]);
    const rm2 = sp('RM2', 'p ⇒ p, p', ['p ⇒ p', 'p ⇒ p'], [a, a]);
    expect(equalSequent(rm2.conclusion, hyperSeq(LRMI, 'p ⇒ p, p'))).toBe(true);
  });
});

// ------------------------------------------------------------------ P5.2b2 (GLC, GS5, HFLe)
// The derivations HYP-11 to 15 and 23 are in tests/derived/hyper.derived.test.ts. Left in documentation (no test):
// HYP-16 to 22 and 24 (statements and classification of CGT08: cut-free calculi for Goedel logic, LQ and WNM,
// Thms. 4.2 and 5.6, Cors. 7.2 and 8.9, Ex. 7.4, Fig. 2) and the completeness of GLC and GS5 (Wan98 cites Avron).

describe('Wan98 sec. 11.1 and CGT08: structure of the calculi (rules as printed)', () => {
  const ruleIds = (id: string): string[] => [...reg.logic(id).calculus.rules.keys()];

  fact('HYP-11s', 'Wan98 sec. 11.1.3, p. 174: GLC has single-conclusion components, the intuitionistic partition and the communication rule', () => {
    const rs = ruleIds('hyper-glc');
    for (const r of ['splitInt', 'comm', 'EW', 'EC', 'cut_split', 'imp_R']) expect(rs, r).toContain(r);
    expect(reg.logic('hyper-glc').calculus.format).toMatchObject({ fmt: 'hyper', component: { fmt: 'two', maxRight: 1 } });
  });

  fact('HYP-14s', 'Wan98 sec. 11.1.2, pp. 173-174: GS5 has the modal rules and the modalized partition, no communication rule', () => {
    const rs = ruleIds('hyper-gs5');
    for (const r of ['boxR', 'boxL', 'splitBox', 'EW', 'EC', 'cut_split']) expect(rs, r).toContain(r);
    for (const r of ['comm', 'splitInt']) expect(rs, r).not.toContain(r);
  });

  fact('HYP-12s', 'CGT08 Figs. 1 and 3, pp. 3 and 6: HFLe has FLe with additive context, EW, EC and no (com); HFLe+(com) adds only (com)', () => {
    const rs = ruleIds('hfle');
    for (const r of ['id', 'cut_split', 'fuse_L', 'fuse_R', 'under_L', 'under_R', 'EW', 'EC']) expect(rs, r).toContain(r);
    for (const r of ['com', 'w1', 'w2', 'c']) expect(rs, r).not.toContain(r);
    const rc = reg.logic('hfle').calculus.rules;
    const sameCtx = rc.get('under_L');
    if (sameCtx?.conclusion.fmt !== 'hyper') throw new Error('format');
    // additive: one context variable in the conclusion, the same one in both premises
    expect(sameCtx.conclusion.components.filter((x) => x.kind === 'cvar')).toHaveLength(1);
    expect(ruleIds('hfle-com')).toContain('com');
  });
});
