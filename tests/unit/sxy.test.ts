// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The generated calculi S⁺_{X/Y} and S⁻_{X/Y}: their shape, what the kernel rejects, the global
// decision and the tactic's own errors.

import { describe, expect, it } from 'vitest';
import { infer, KernelError } from '../../core/kernel';
import { liftSxy, parseSpec, specKey, specLevel, SxyError, vars } from '../../core/meta/sxy';
import { check } from '../../core/meta/validity';
import type { Subst } from '../../core/rules/types';
import { checkCondition } from '../../core/rules/conditions';
import { toJSON } from '../../core/export/json';
import { toLatex } from '../../core/export/latex';
import { antiForm, isGloballyValid, proveSxy, SxyTacticError } from '../../core/search/tactics/sxy';
import { parseSequent } from '../../core/sequents/parse';
import { reg } from '../helpers/registry';
import { mixed } from '../helpers/meta';
import { calcs, minusAxiom, parseIn, step, witnessFor } from '../helpers/sxy';

describe('specifications', () => {
  it('parse, print and level', () => {
    expect(specKey(parseSpec('ST / TS'))).toBe('st/ts');
    expect(specKey(parseSpec('(ts/st)/(st/ts)'))).toBe('(ts/st)/(st/ts)');
    expect(specLevel(parseSpec('k3'))).toBe(0);
    expect(specLevel(parseSpec('k3/lp'))).toBe(1);
    expect(specLevel(parseSpec('(k3/lp)/(st/ts)'))).toBe(2);
    expect(() => parseSpec('st/(ts/st)')).toThrow(SxyError); // X and Y must have the same level
    expect(() => parseSpec('cl/st')).toThrow(SxyError);
  });
});

describe('the lifted calculi', () => {
  const cal = calcs('st/ts');

  it('have the shape of PD23 Defs. 8.2.5 and 8.2.10', () => {
    expect(cal.level).toBe(1);
    expect(cal.plus.format).toEqual({ fmt: 'meta', ctx: 'multiset', level: 1, maxConclusions: 1 });
    const plus = [...cal.plus.rules.keys()];
    // τ⁺ of the rules of S⁺_TS, τ⁻ of the rules of S⁻_ST, the two weakenings
    expect(plus).toEqual(expect.arrayContaining(['tp_and_L', 'tp_bot_top_L', 'tm_ax', 'tm_and_R1', 'wup', 'wdown']));
    expect(plus).not.toContain('tp_id_at'); // TS has no identity axiom
    const minus = [...cal.minus.rules.keys()];
    expect(minus).toEqual(
      expect.arrayContaining(['axpm_ax', 'axpm_eseq', 'rm_and_R1', 'rp_and_L', 'win', 'awup', 'awdown']),
    );
    expect(minus).not.toContain('rp_id_at'); // axioms of S⁺_X enter through axpm and Weakening Inside
    // the structural rules are not used by the generic search
    for (const id of ['wup', 'wdown', 'win', 'awup', 'awdown']) {
      const r = cal.plus.rules.get(id) ?? cal.minus.rules.get(id);
      expect(r?.role).toBe('structural');
      expect(r?.structural?.kind).toBe('other');
    }
    expect(cal.minus.subcalculi.get('s-plus-st')).toBe(calcs('st').plus);
  });

  it('level 2 is generated from level 1, with variables of its own level', () => {
    const c2 = calcs('(st/ts)/(ts/st)');
    expect(c2.level).toBe(2);
    expect(c2.plus.format.level).toBe(2);
    expect(c2.plus.rules.has('tp_tp_and_L')).toBe(true);
    expect(vars(2)).toEqual({ omega: 'Ω2', chi: 'χ2', xi: 'Ξ2' });
    // the conditions carried over from level 1 find their subcalculi at level 2
    expect(c2.minus.subcalculi.get(calcs('st/ts').plus.id)).toBeDefined();
    expect(() => liftSxy(calcs('st'), calcs('st/ts'))).toThrow(SxyError);
  });

  it('ids and the rules lifted from a calculus without rules of its own are stable', () => {
    expect(cal.plus.id).toBe('s-plus:st/ts');
    expect(cal.minus.id).toBe('s-minus:st/ts');
    expect(calcs('st/ts')).toBe(cal); // memoised per registry
  });
});

describe('what the kernel rejects', () => {
  const cal = calcs('st/st');
  const x = calcs('st');

  it('Weakening Down needs a non-empty conclusion (π ≠ ∅)', () => {
    const base = step(cal.plus, 'tm_ax', '[p ⇒ q] ⇒₁ [⇒]', []);
    const ok = step(cal.plus, 'wdown', '[p ⇒ q] ⇒₁ [r ⇒ r]', [base]);
    expect(ok.rule).toBe('wdown');
    const s: Subst = {
      f: new Map([['π', parseIn(x.plus, '⇒')]]),
      c: new Map([['Γ', [parseIn(x.plus, 'p ⇒ q')]]]),
      l: new Map(),
    };
    expect(() => infer(cal.plus, 'wdown', s, [base])).toThrow(KernelError);
  });

  it('the axiom of S⁻ needs witnesses that are really axiom instances of S⁺_X', () => {
    const ax = x.minus.rules.get('ax');
    expect(ax).toBeDefined();
    const good = minusAxiom(cal, x.plus, x.minus, 'ax', ['p ⇒ p'], 'r ⇏ q');
    expect(good.rule).toBe('axpm_ax');
    // no witnesses at all
    const nowit: Subst = { f: good.subst?.f ?? new Map(), c: good.subst?.c ?? new Map(), l: new Map() };
    expect(() => infer(cal.minus, 'axpm_ax', nowit, [])).toThrow(KernelError);
    // a claimed instance that is not produced by the witness
    const lie: Subst = {
      f: nowit.f,
      c: new Map(nowit.c).set('Ξ', [parseIn(x.plus, 'p ⇒ q')]),
      l: new Map(),
      w: good.subst?.w ?? new Map(),
    };
    expect(() => infer(cal.minus, 'axpm_ax', lie, [])).toThrow(KernelError);
    // a witness that is not an axiom (a rule)
    expect(() => witnessFor(x.plus, parseIn(x.plus, 'p ⇒ q'))).toThrow();
  });

  it('a side condition of a lifted rule is still checked (the axiom of S⁻_ST needs disjoint sides)', () => {
    const ax = x.minus.rules.get('ax');
    if (ax === undefined) throw new Error('no axiom');
    const sub = x.minus.signature;
    const bad = parseSequent('p ⇏ p', sub, 'multiset');
    const sub0: Subst = { f: new Map(), c: new Map([['Γ', bad.fmt === 'anti' ? bad.left : []], ['Δ', bad.fmt === 'anti' ? bad.right : []]]), l: new Map() };
    expect(ax.conditions.every((c) => checkCondition(c, sub0, x.minus))).toBe(false);
  });
});

describe('the tactic', () => {
  it('decides by the recursive global notion, which at level 1 is the global validity of PD23', () => {
    const o = parseSequent('[p ⇒ q ; q ⇒ r] ⇒₁ [p ⇒ r]', calcs('st').plus.signature, 'multiset');
    for (const [x, y] of [['st', 'st'], ['ts', 'lp'], ['k3', 'st']] as const) {
      expect(isGloballyValid(reg, parseSpec(`${x}/${y}`), o)).toBe(check(mixed(x, y), o, { kind: 'global' }).valid);
    }
  });

  it('refuses what is not a goal of the logic', () => {
    const sig = calcs('st').plus.signature;
    const two = parseSequent('[p ⇒ q ; q ⇒ r] ⇒₁ [p ⇒ r ; r ⇒ p]', sig, 'multiset');
    expect(() => proveSxy(reg, parseSpec('st/st'), two)).toThrow(SxyTacticError);
    const level2 = parseSequent('[] ⇒₂ [[] ⇒₁ [p ⇒ p]]', sig, 'multiset');
    expect(() => proveSxy(reg, parseSpec('st/st'), level2)).toThrow(SxyTacticError);
    expect(proveSxy(reg, parseSpec('(st/st)/(st/st)'), level2).status).toBe('proved');
  });

  it('level 0 goals go to the calculi of the registry', () => {
    const sig = calcs('st').plus.signature;
    expect(proveSxy(reg, parseSpec('st'), parseSequent('p ⇒ p', sig, 'multiset')).status).toBe('proved');
    expect(proveSxy(reg, parseSpec('ts'), parseSequent('p ⇒ p', sig, 'multiset')).status).toBe('refuted');
    expect(proveSxy(reg, parseSpec('ts'), parseSequent('p ⇏ p', sig, 'multiset')).status).toBe('proved');
  });

  it('every proof it returns is a kernel proof of the goal', () => {
    const sig = calcs('st').plus.signature;
    const g = parseSequent('[p ⇒ q ∧ r ; q ⇒ q ∨ s] ⇒₁ [r ⇒ r ∧ p]', sig, 'multiset');
    const r = proveSxy(reg, parseSpec('st/st'), g);
    expect(r.status).toBe('proved');
    if (r.status === 'proved') {
      expect(r.proof.hypotheses).toEqual([]);
      expect(r.proof.calculus).toBe(calcs('st/st').plus);
    }
  });
});

describe('the empty sequent ∅ₙ', () => {
  it('∅₀ = ⇒ and ∅ₙ₊₁ = [] ⇒ₙ₊₁ [∅ₙ]: the conditions of the weakenings follow it', () => {
    const c2 = calcs('(st/st)/(st/st)');
    const premise = parseIn(c2.plus, '[] ⇒₂ [[] ⇒₁ [⇒]]');
    const wd = c2.plus.rules.get('wdown');
    if (wd === undefined) throw new Error('no wdown');
    const cond = wd.conditions[0];
    if (cond === undefined) throw new Error('no condition');
    const test = (pi: string): boolean =>
      checkCondition(cond, { f: new Map([['π', parseIn(c2.plus, pi)]]), c: new Map(), l: new Map() }, c2.plus);
    expect(premise.fmt).toBe('meta');
    expect(test('[] ⇒₁ [⇒]')).toBe(false); // ∅₁
    expect(test('[] ⇒₁ []')).toBe(true); // empty, but not ∅₁
    expect(test('[p ⇒ q] ⇒₁ [⇒]')).toBe(true);
  });
});


describe('acceptance of T5', () => {
  it('a level-1 metasequent with 3 atoms is solved in under a second, by the kernel', () => {
    const sig = calcs('st').plus.signature;
    const g = parseSequent('[p ∧ q ⇒ r ; q ⇒ q ∨ ¬r ; r ⇒ p] ⇒₁ [p ∨ q ⇒ r ∧ ¬p]', sig, 'multiset');
    const t0 = performance.now();
    const spec = parseSpec('st/ts');
    const a = proveSxy(reg, spec, g);
    const b = proveSxy(reg, spec, antiForm(g));
    expect(performance.now() - t0).toBeLessThan(1000);
    expect([a.status, b.status].sort()).toEqual(['proved', 'refuted']);
  });

  it('metainferential proofs export to JSON and LaTeX', () => {
    const sig = calcs('st').plus.signature;
    const g = parseSequent('[p ⇒ q ∧ r ; q ⇒ q ∨ s] ⇒₁ [r ⇒ r ∧ p]', sig, 'multiset');
    const r = proveSxy(reg, parseSpec('st/st'), g);
    if (r.status !== 'proved') throw new Error('expected a proof');
    const json = toJSON(r.proof);
    expect(json.logic).toBe('s-plus:st/st');
    expect(JSON.stringify(json)).toContain('wdown');
    const tex = toLatex(r.proof, { style: 'bussproofs' });
    expect(tex.body).toContain('\\Rightarrow_{1}');
    expect(tex.body).toContain('\\mathrm{W}{\\downarrow}');
  });
});
