// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// P2.1: tables of names (kind: names), their compilation, den(n) matching and the kernel.

import { describe, expect, it } from 'vitest';
import { buildSignature } from '../../core/definitions/compile';
import { calculusWithNames, compileNames, signatureWithNames } from '../../core/definitions/names';
import { DefinitionError } from '../../core/definitions/types';
import type { LogicDoc, NamesDoc } from '../../core/definitions/types';
import { assume, infer, KernelError } from '../../core/kernel';
import { ruleCandidates } from '../../core/rules/match';
import { emptySubst } from '../../core/rules/types';
import { parseSequent } from '../../core/sequents/parse';
import { app, atom, cst, nameTerm, pred, quoteTerm } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { checkFormula, equalFormulas } from '../../core/syntax/formulas';
import { parseFormula } from '../../core/syntax/parse';
import { printFormula } from '../../core/syntax/print';
import { reg } from '../helpers/registry';

/** LK with the predicates T and Val, plus the two rules of the truth predicate on `den`. */
const lkt: LogicDoc = {
  cqent: 1,
  kind: 'logic',
  id: 'lk-t-test',
  extends: 'lk',
  language: { predicates: ['tr', 'val'] },
  rules: [
    { id: 'T_L', role: 'operational', label: { unicode: 'TL', latex: 'TL' }, premises: ['Γ, den(n) ⇒ Δ'], conclusion: 'Γ, T n ⇒ Δ' },
    { id: 'T_R', role: 'operational', label: { unicode: 'TR', latex: 'TR' }, premises: ['Γ ⇒ den(n), Δ'], conclusion: 'Γ ⇒ T n, Δ' },
    // the same premises read the other way: the conclusion holds den(n) with n unbound
    { id: 'den_R', role: 'operational', label: { unicode: 'dR', latex: 'dR' }, premises: ['Γ ⇒ T n, Δ'], conclusion: 'Γ ⇒ den(n), Δ' },
    // n is bound by one item and read through den in the other
    { id: 'T_den', role: 'axiom', label: { unicode: 'Td', latex: 'Td' }, conclusion: 'Γ, T n ⇒ den(n), Δ' },
  ],
} as unknown as LogicDoc;

const lktLogic = reg.compileDoc(lkt);
const baseSig = lktLogic.calculus.signature;
const names = (id: string): NamesDoc => reg.namesDoc(id);
const liarSig = signatureWithNames(baseSig, names('liar'));
const liarCalc = calculusWithNames(lktLogic.calculus, names('liar'));
const seq = (text: string, calc = liarCalc) => parseSequent(text, calc.signature, calc.format.ctx);

describe('the library of names', () => {
  it('has the tables of P2.1', () => {
    const ids = reg.namesDocs().map((d) => d.id).sort();
    expect(ids).toEqual(
      [
        'liar', 'simple-liar', 'truth-teller', 'liar-pair', 'no-no', 'cycle-3', 'iterated-liar',
        'curry', 'curry-contingent', 'v-curry', 'v-liar', 'tb25-var-star',
        // P3.1b: finite systems of sentences (logics/names/sentence-systems.yaml)
        'truth-teller-pair', 'nixon-jones', 'cycle-4', 'curry-free', 'curry-rrm13', 'lz11-fichas', 'kripke-12',
        'liar-excluded-middle', 'truth-teller-excluded-middle', 'gb-5d16', 'gb-5a3', 'gb-def9', 'gb-2d1', 'gb-2d8',
        'gb-2d7', 'gb-star-gap', 'yablo-3',
      ].sort(),
    );
    for (const d of reg.namesDocs()) expect(d.sources?.length, d.id).toBeGreaterThan(0);
  });

  it('every table compiles over a language with T, Val, ¬, ∧, ⊃ and →', () => {
    const bottom = cst('bot');
    for (const d of reg.namesDocs()) {
      const args = Object.fromEntries((d.params ?? []).map((p) => [p, bottom]));
      const sig = signatureWithNames(baseSig, d, args);
      expect([...sig.names.keys()].sort(), d.id).toEqual(Object.keys(d.names).sort());
      for (const f of sig.names.values()) expect(() => checkFormula(f, sig), d.id).not.toThrow();
    }
  });

  it('reads the denotations of the ficha (verdad-calculos, Anexo A)', () => {
    const den = (id: string, name: string, args: Record<string, Formula> = {}): Formula => {
      const t = compileNames(names(id), baseSig, args).get(name);
      if (t === undefined) throw new Error(`no name ${name}`);
      return t;
    };
    const tr = (n: string): Formula => pred('tr', nameTerm(n));
    expect(den('liar', 'λ')).toEqual(app('neg', tr('λ')));
    expect(den('truth-teller', 't')).toEqual(tr('t'));
    expect(den('liar-pair', 'm')).toEqual(tr('n'));
    expect(den('liar-pair', 'n')).toEqual(app('neg', tr('m')));
    expect(den('no-no', 'a')).toEqual(app('neg', tr('b')));
    expect(den('cycle-3', 'c')).toEqual(app('neg', tr('a')));
    expect(den('iterated-liar', 'ι')).toEqual(app('and', app('neg', tr('ι')), app('neg', tr('ι'))));
    expect(den('curry', 'c', { B: atom('q') })).toEqual(app('imp', tr('c'), atom('q')));
    expect(den('curry-contingent', 'n')).toEqual(
      app('and', app('imp', tr('n'), cst('bot')), atom('p')),
    );
    expect(den('v-curry', 'v', { B: cst('bot') })).toEqual(
      pred('val', nameTerm('v'), quoteTerm(cst('bot'))),
    );
    expect(den('v-liar', 'w')).toEqual(app('neg', pred('val', quoteTerm(cst('top')), nameTerm('w'))));
    expect(den('tb25-var-star', 'κ')).toEqual(app('imp', tr('κ'), cst('bot')));
  });

  it('V6 in a table: the simple liar says that the name m is true, and m abbreviates ¬s', () => {
    const t = compileNames(names('simple-liar'), baseSig);
    expect(t.get('s')).toEqual(pred('tr', nameTerm('m')));
    // m := ¬s with s in formula position, expanded one step: ¬T m
    expect(t.get('m')).toEqual(app('neg', pred('tr', nameTerm('m'))));
  });

  it('the parameters are required and checked', () => {
    expect(() => compileNames(names('curry'), baseSig)).toThrow(/missing the parameter 'B'/);
    expect(() => compileNames(names('curry'), baseSig, { B: cst('bot'), C: cst('top') })).toThrow(
      /unknown parameter 'C'/,
    );
    expect(() => compileNames(names('liar'), baseSig, { B: cst('bot') })).toThrow(DefinitionError);
  });

  it('a table written in the user language parses and prints back', () => {
    const f = parseFormula('λ ∨ ¬λ', liarSig);
    expect(printFormula(f, liarSig)).toBe('¬T λ ∨ ¬¬T λ');
    expect(equalFormulas(parseFormula(printFormula(f, liarSig), liarSig), f)).toBe(true);
  });
});

describe('V7: collisions are rejected with their message', () => {
  const doc = (nm: Record<string, string>, extra: Partial<NamesDoc> = {}): NamesDoc => ({
    cqent: 1,
    kind: 'names',
    id: 'bad',
    name: { es: 'x', en: 'x' },
    names: nm,
    ...extra,
  });

  it('a name spelled like the primary glyph of a connective', () => {
    expect(() => compileNames(doc({ '¬': 'p' }), baseSig)).toThrow(DefinitionError);
    expect(() => compileNames(doc({ '¬': 'p' }), baseSig)).toThrow(
      /Names 'bad': Name '¬' collides with the primary glyph '¬' of connective 'neg'/,
    );
    expect(() => compileNames(doc({ '⊥': 'p' }), baseSig)).toThrow(/connective 'bot'/);
  });

  it('a name spelled like the symbol of a predicate', () => {
    expect(() => compileNames(doc({ T: 'p' }), baseSig)).toThrow(
      /Name 'T' collides with the symbol of predicate 'tr'/,
    );
    expect(() => compileNames(doc({ Val: 'p' }), baseSig)).toThrow(/predicate 'val'/);
  });

  it('an open table: a denotation mentioning a name that is not declared', () => {
    expect(() => compileNames(doc({ a: 'T b' }), baseSig)).toThrow(/Names 'bad'.*denotation of 'a'/);
  });

  it('a name that abbreviates itself in formula position has no finite denotation', () => {
    expect(() => compileNames(doc({ a: '¬a' }), baseSig)).toThrow(/cannot abbreviate itself/);
    expect(() => compileNames(doc({ a: '¬b', b: 'a ∧ p' }), baseSig)).toThrow(
      /'a' -> 'b' -> 'a'|'b' -> 'a' -> 'b'/,
    );
  });

  it('the predicate may not be spelled like a glyph either (vocabulary level)', () => {
    const src = reg.logicDoc('lk');
    expect(() =>
      buildSignature(reg, { ...src, id: 'x', language: { ...src.language, predicates: ['nope'] } }),
    ).toThrow(/unknown predicate 'nope'/);
  });

  it('a table of names does not disturb a logic that has no predicates', () => {
    expect(() => signatureWithNames(reg.logic('lk').calculus.signature, names('liar'))).toThrow(
      DefinitionError,
    );
  });
});

describe('den(n) in the rules: matched in both directions', () => {
  const rule = (id: string) => {
    const r = liarCalc.rules.get(id);
    if (r === undefined) throw new Error(id);
    return r;
  };

  it('n bound by T n: the premise holds the denotation', () => {
    const goal = seq('T λ, p ⇒ q');
    const cs = [...ruleCandidates(liarCalc, rule('T_L'), goal)];
    expect(cs.length).toBe(1);
    expect(cs[0]?.premises).toEqual([seq('¬T λ, p ⇒ q')]);
    expect(cs[0]?.unbound).toEqual([]);
    // the other side
    const cr = [...ruleCandidates(liarCalc, rule('T_R'), seq('p ⇒ T λ, q'))];
    expect(cr[0]?.premises).toEqual([seq('p ⇒ ¬T λ, q')]);
  });

  it('n unbound in the conclusion: every name with that denotation, and the quotation', () => {
    const goal = seq('p ⇒ ¬T λ');
    const cs = [...ruleCandidates(liarCalc, rule('den_R'), goal)];
    const prems = cs.flatMap((c) => c.premises.map((s) => printSeq(s)));
    expect(prems).toContain(printSeq(seq('p ⇒ T λ')));
    expect(prems).toContain(printSeq(seq('p ⇒ T⌜¬T λ⌝')));
    expect(cs.length).toBe(2); // λ and ⌜¬T λ⌝
    // with a second formula in the slot, den(n) may also take it (as its own quotation)
    expect([...ruleCandidates(liarCalc, rule('den_R'), seq('p ⇒ ¬T λ, q'))].length).toBe(3);
  });

  it('with several names of the same denotation each one is a solution', () => {
    const sig = signatureWithNames(baseSig, {
      ...names('liar'),
      names: { λ: '¬T λ', μ: '¬T λ' },
    });
    const calc = calculusWithNames(lktLogic.calculus, { ...names('liar'), names: { λ: '¬T λ', μ: '¬T λ' } });
    expect(sig.names.size).toBe(2);
    const cs = [...ruleCandidates(calc, calc.rules.get('den_R')!, seq('⇒ ¬T λ', calc))];
    expect(cs.length).toBe(3); // λ, μ and the quotation
  });

  it('n bound by one item and read through den in the other', () => {
    const ax = rule('T_den');
    expect([...ruleCandidates(liarCalc, ax, seq('T λ ⇒ ¬T λ'))].length).toBe(1);
    expect([...ruleCandidates(liarCalc, ax, seq('T λ ⇒ p'))].length).toBe(0);
    expect([...ruleCandidates(liarCalc, ax, seq('T⌜p⌝ ⇒ p'))].length).toBe(1);
    expect([...ruleCandidates(liarCalc, ax, seq('T⌜p⌝ ⇒ q'))].length).toBe(0);
  });

  it('a quotation denotes its body: T⌜A⌝ reduces to A', () => {
    const cs = [...ruleCandidates(liarCalc, rule('T_L'), seq('T⌜p ∧ q⌝ ⇒ r'))];
    expect(cs[0]?.premises).toEqual([seq('p ∧ q ⇒ r')]);
  });
});

function printSeq(s: ReturnType<typeof seq>): string {
  return JSON.stringify(s);
}

describe('the kernel checks the rules of T', () => {
  it('accepts T_L with the denotation and rejects a wrong one', () => {
    const calc = liarCalc;
    const premise = assume(calc, seq('¬T λ ⇒ p'));
    const cand = [...ruleCandidates(calc, calc.rules.get('T_L')!, seq('T λ ⇒ p'))][0];
    expect(cand).toBeDefined();
    const ok = infer(calc, 'T_L', cand!.subst, [premise]);
    expect(printSeq(ok.conclusion)).toBe(printSeq(seq('T λ ⇒ p')));
    // premise with another denotation
    const wrong = assume(calc, seq('T λ ⇒ p'));
    expect(() => infer(calc, 'T_L', cand!.subst, [wrong])).toThrow(KernelError);
    // a term variable that is not bound
    expect(() => infer(calc, 'T_L', emptySubst, [premise])).toThrow(KernelError);
  });

  it('refuses a name that is not declared in the calculus of the proof', () => {
    // λ is not declared in the base calculus: its sequents do not even parse
    expect(() => parseSequent('T λ ⇒ p', baseSig, lktLogic.calculus.format.ctx)).toThrow();
  });
});
