// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// P2.3: units of `derive.inverses`, of the class `built:val`, of the derivability from hypotheses and of the
// pool of `checkSchema`.

import { describe, expect, it } from 'vitest';
import { DefinitionError } from '../../core/definitions/types';
import { Proof } from '../../core/kernel';
import { checkSchema } from '../../core/meta/schemas';
import { inClass } from '../../core/rules/conditions';
import { parseFormula } from '../../core/syntax/parse';
import { deriveFromHypotheses } from '../../core/search/hyp';
import { SequentFormatError } from '../../core/search/backward';
import { cst } from '../../core/syntax/formula';
import { assume } from '../../core/kernel';
import { parseSequent } from '../../core/sequents/parse';
import { query, reg, stepIn } from '../helpers/truth';
import { hypQuery, kleenePlus, variant } from '../helpers/truth-meta';

describe('derive.inverses', () => {
  it('generates T_L_up and T_R_up of clnwtt: operational, outside the search, from the rules of T', () => {
    const calc = reg.logic('clnwtt').calculus;
    for (const [id, from] of [
      ['T_L_up', 'T_L'],
      ['T_R_up', 'T_R'],
    ] as const) {
      const r = calc.rules.get(id);
      const o = calc.rules.get(from);
      expect(r?.role).toBe('operational');
      expect(r?.search).toBe(false);
      expect(r?.premises).toEqual([o?.conclusion]);
      expect(r?.conclusion).toEqual(o?.premises[0]);
      expect(r?.source?.ref).toBe('DaRe21');
    }
  });

  it('labels the inverse with an arrow and numbers those of a rule with several premises', () => {
    const calc = reg.logic('lkr-plus').calculus;
    expect(calc.rules.get('neg_L_up')?.label.unicode).toBe('¬L↑');
    expect(calc.rules.get('and_R_up1')?.label.unicode).toBe('∧R↑₁');
    expect(calc.rules.get('and_R_up2')?.label.latex).toContain('_{2}');
  });

  it('refuses the inverse of a rule that forgets a subformula or splits contexts', () => {
    for (const id of ['and_L1', 'or_R2', 'imp_L']) {
      expect(() => variant('lkr', `lkr-bad-${id}`, { derive: { inverses: [id] } }), id).toThrow(
        DefinitionError,
      );
    }
  });

  it('refuses an unknown rule, a structural rule and a clash of ids', () => {
    expect(() => variant('lkr', 'lkr-bad-1', { derive: { inverses: ['nope'] } })).toThrow(
      DefinitionError,
    );
    expect(() => variant('lkr', 'lkr-bad-2', { derive: { inverses: ['CL'] } })).toThrow(
      DefinitionError,
    );
    const doc = reg.logicDoc('lkr');
    expect(() =>
      reg.compileDoc({
        ...doc,
        id: 'lkr-bad-3',
        derive: { inverses: ['neg_L'] },
        rules: [
          ...(doc.rules ?? []),
          {
            id: 'neg_L_up',
            role: 'operational',
            label: { unicode: 'x', latex: 'x' },
            premises: ['Γ ⇒ Δ'],
            conclusion: 'Γ ⇒ Δ',
          },
        ],
      }),
    ).toThrow(DefinitionError);
  });

  it('keeps the inverses of an explicit list in the logic that asks for them', () => {
    const l = variant('lkr', 'lkr-explicit', { derive: { inverses: ['neg_L', 'T_R'] } });
    expect([...l.calculus.rules.keys()].filter((k) => k.endsWith('_up')).sort()).toEqual([
      'T_R_up',
      'neg_L_up',
    ]);
  });
});

describe('the class built:val and the rules VL and VR', () => {
  const q = query('lkr-val');
  const sig = q.calc.signature;
  const f = (t: string) => parseFormula(t, sig);

  it('recognises the predications of Val and what is built from them with connectives', () => {
    const cls = { built: 'val' } as const;
    expect(inClass(f('Val(⌜p⌝, ⌜q⌝)'), cls, sig)).toBe(true);
    expect(inClass(f('¬Val(⌜p⌝, ⌜q⌝)'), cls, sig)).toBe(true);
    expect(inClass(f('Val(⌜p⌝, ⌜q⌝) ∧ (Val(⌜q⌝, ⌜p⌝) → Val(⌜p⌝, ⌜p⌝))'), cls, sig)).toBe(true);
    expect(inClass(f('p'), cls, sig)).toBe(false);
    expect(inClass(f('Val(⌜p⌝, ⌜q⌝) ∨ p'), cls, sig)).toBe(false);
    expect(inClass(f('T ⌜p⌝'), cls, sig)).toBe(false);
    expect(inClass(cst('bot'), cls, sig)).toBe(false);
  });

  it('VR applies when the contexts are V-logical and not otherwise', () => {
    const ok = assume(q.calc, q.seq('r, Val(⌜p⌝, ⌜q⌝) ⇒ s'));
    const proof = stepIn(q, 'V_R', 'Val(⌜p⌝, ⌜q⌝) ⇒ Val(⌜r⌝, ⌜s⌝)', [ok]);
    expect(Proof.isProof(proof)).toBe(true);
    const bad = assume(q.calc, q.seq('r, p ⇒ s'));
    expect(() => stepIn(q, 'V_R', 'p ⇒ Val(⌜r⌝, ⌜s⌝)', [bad])).toThrow();
    const badRight = assume(q.calc, q.seq('r ⇒ s, p'));
    expect(() => stepIn(q, 'V_R', '⇒ p, Val(⌜r⌝, ⌜s⌝)', [badRight])).toThrow();
  });

  it('VL has separate contexts: its premises hold different ones', () => {
    const p1 = assume(q.calc, q.seq('p ⇒ r'));
    const p2 = assume(q.calc, q.seq('s, q ⇒ q'));
    const proof = stepIn(q, 'V_L', 'Val(⌜r⌝, ⌜s⌝), p, q ⇒ q', [p1, p2]);
    expect(proof.hypotheses.length).toBe(2);
  });

  it('VP and VD of STTV take names and quotations alike', () => {
    const s = query('sttv', 'v-curry', { B: cst('bot') });
    const vd = stepIn(s, 'VD', 'p, Val(⌜p⌝, ⌜q⌝) ⇒ q', []);
    expect(vd.rule).toBe('VD');
    const premise = assume(s.calc, s.seq('p ⇒ q'));
    expect(stepIn(s, 'VP', '⇒ Val(⌜p⌝, ⌜q⌝)', [premise]).rule).toBe('VP');
    // VP has empty contexts: a context in the conclusion is not an instance of VP
    expect(() => stepIn(s, 'VP', 'r ⇒ Val(⌜p⌝, ⌜q⌝)', [premise])).toThrow();
  });
});

describe('deriveFromHypotheses', () => {
  const lkr = hypQuery('lkr');

  it('returns a kernel proof that carries the hypotheses it used', () => {
    const r = lkr.fromHyps(['p ⇒ p', 'q ⇒ q', 'r ⇒ r'], 'p, q ⇒ p ∧ q');
    expect(r.status).toBe('proved');
    if (r.status === 'proved') {
      expect(Proof.isProof(r.proof)).toBe(true);
      expect(r.proof.hypotheses.length).toBe(2);
    }
  });

  it('closes a goal that contains a hypothesis with weakenings, and only if the calculus has them', () => {
    expect(lkr.fromHyps(['p ⇒ p'], 'p, q ⇒ p, r').status).toBe('proved');
    const noW = hypQuery(
      variant('lkr', 'lkr-unit-now', {
        switches: { weakening_left: 'off', weakening_right: 'off' },
      }),
    );
    expect(noW.fromHyps(['p ⇒ p'], 'p, q ⇒ p').status).toBe('unknown');
    expect(noW.fromHyps(['p ⇒ p'], 'p ⇒ p').status).toBe('proved');
  });

  it('never answers «refuted»', () => {
    for (const goal of ['p ⇒ q', '⇒', 'p, q ⇒ r']) {
      expect(['proved', 'unknown']).toContain(lkr.fromHyps(['p ⇒ p'], goal).status);
    }
  });

  it('uses Cut only as often as allowed and on the formulas of the problem', () => {
    const h = ['⇒ p', 'p ⇒ q'];
    expect(lkr.fromHyps(h, '⇒ q', { maxCuts: 0 }).status).toBe('unknown');
    expect(lkr.fromHyps(h, '⇒ q', { maxCuts: 1 }).status).toBe('proved');
    expect(lkr.fromHyps(h, '⇒ q', { cutFormulas: [] }).status).toBe('unknown');
    expect(lkr.fromHyps(h, '⇒ q', { cutFormulas: [cst('top')] }).status).toBe('unknown');
  });

  it('chains two Cuts', () => {
    const r = lkr.fromHyps(['⇒ p', 'p ⇒ q', 'q ⇒ r'], '⇒ r');
    expect(r.status).toBe('proved');
  });

  it('asks for a sequent of the format of the calculus', () => {
    const calc = reg.logic('lkr').calculus;
    const three = parseSequent('p | q | r', reg.logic('3sk').calculus.signature, 'set');
    expect(() => deriveFromHypotheses(calc, [], three)).toThrow(SequentFormatError);
  });
});

describe('checkSchema with a pool', () => {
  const st = kleenePlus('st');
  const pool = [cst('top'), cst('half'), cst('bot')];

  it('instantiates the letters with the formulas of the pool, in every combination', () => {
    const v = checkSchema(st, '[A ⇒ B] ⇒₁ [A ⇒ B]', { notion: { kind: 'global' }, pool });
    expect(v.valid).toBe(true);
    expect(v.instances).toBe(9); // A and B, three values each
  });

  it('a counterexample is an instance with constants of the pool and a valuation', () => {
    const v = checkSchema(st, '[A ⇒ B ∧ ¬B] ⇒₁ [A ⇒ C]', { notion: { kind: 'global' }, pool });
    expect(v.valid).toBe(false);
    expect(v.counterexample?.instance.fmt).toBe('meta');
  });

  it('also instantiates the contexts, with up to one formula (two if on both sides of the arrow)', () => {
    const v = checkSchema(st, '[Γ, A ⇒ B] ⇒₁ [Γ ⇒ A → B]', { notion: { kind: 'global' }, pool });
    expect(v.instances).toBeGreaterThan(9);
    expect(v.valid).toBe(true);
  });
});
