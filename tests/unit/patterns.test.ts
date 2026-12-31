// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { describe, expect, it } from 'vitest';
import {
  parseCondition,
  parseLabelPat,
  parsePremisePat,
  parseSequentPat,
} from '../../core/rules/parsePattern';
import { premiseVars, sequentVars } from '../../core/rules/patterns';
import { ParseError } from '../../core/syntax/parse';
import { classicalSig, cllSig } from '../helpers/signatures';

const A = { kind: 'fvar', name: 'A' } as const;

describe('sequent patterns', () => {
  it('parses two-sided patterns with context variables', () => {
    expect(parseSequentPat('A, Γ ⇒ Δ, A ∨ B', classicalSig)).toEqual({
      fmt: 'two',
      left: [
        { kind: 'one', pat: A },
        { kind: 'cvar', name: 'Γ' },
      ],
      right: [
        { kind: 'cvar', name: 'Δ' },
        {
          kind: 'one',
          pat: { kind: 'app', op: 'or', args: [A, { kind: 'fvar', name: 'B' }] },
        },
      ],
    });
  });

  it('parses antisequents, one-sided and three-sided patterns', () => {
    expect(parseSequentPat('Γ ⇏ Δ', classicalSig).fmt).toBe('anti');
    expect(parseSequentPat('⊢ Γ, A', cllSig)).toEqual({
      fmt: 'one',
      items: [
        { kind: 'cvar', name: 'Γ' },
        { kind: 'one', pat: A },
      ],
    });
    expect(parseSequentPat('Γ | Σ | Δ, A', classicalSig)).toMatchObject({ fmt: 'three' });
  });

  it('parses copies A{n}, with symbolic counts', () => {
    expect(parseSequentPat('A{2}, Γ ⇒ Δ', classicalSig)).toMatchObject({
      left: [{ kind: 'copies', n: 2 }, { kind: 'cvar' }],
    });
    const p = parseSequentPat('A{n+1}, Γ ⇒ Δ', classicalSig, { vars: true, params: { n: 3 } });
    expect(p).toMatchObject({ left: [{ kind: 'copies', n: 4 }, { kind: 'cvar' }] });
    expect(() => parseSequentPat('A{n}, Γ ⇒ Δ', classicalSig)).toThrow(ParseError);
  });

  it('parses labels, labelled items and lcvar', () => {
    expect(parseLabelPat('st')).toEqual({ kind: 'pair', prem: { kind: 's' }, conc: { kind: 't' } });
    expect(parseLabelPat('(st)t')).toMatchObject({ kind: 'pair', prem: { kind: 'pair' } });
    expect(parseLabelPat('x̄')).toEqual({ kind: 'bar', arg: { kind: 'lvar', name: 'x' } });
    expect(parseLabelPat('~y')).toEqual({ kind: 'bar', arg: { kind: 'lvar', name: 'y' } });
    expect(() => parseLabelPat('stt')).toThrow(ParseError);
    const p = parseSequentPat('x:Γ, s:A ⇒ x̄:(Δ ⇒ B)', classicalSig);
    expect(p).toMatchObject({
      fmt: 'labelled',
      left: [
        { kind: 'lcvar', name: 'Γ', label: { kind: 'lvar', name: 'x' } },
        { kind: 'one', pat: { label: { kind: 's' }, body: A } },
      ],
      right: [{ kind: 'one', pat: { label: { kind: 'bar' }, body: { kind: 'inf' } } }],
    });
  });

  it('parses level-1 and level-2 metasequent patterns with sequent variables', () => {
    const p = parseSequentPat('[Π ; π] ⇒₁ [Γ ⇒ Δ ; σ]', classicalSig);
    expect(p).toMatchObject({
      fmt: 'meta',
      level: 1,
      anti: false,
      premises: [
        { kind: 'cvar', name: 'Π' },
        { kind: 'one', pat: { fmt: 'svar', name: 'π' } },
      ],
      conclusions: [
        { kind: 'one', pat: { fmt: 'two' } },
        { kind: 'one', pat: { fmt: 'svar', name: 'σ' } },
      ],
    });
    const q = parseSequentPat('[[Γ ⇒ Δ] ⇒₁ [Γ ⇒ Δ]] ⇒₂ []', classicalSig);
    expect(q).toMatchObject({
      fmt: 'meta',
      level: 2,
      premises: [{ kind: 'one', pat: { fmt: 'meta', level: 1 } }],
    });
    expect(sequentVars(p)).toMatchObject({ cvars: new Set(['Π', 'Γ', 'Δ']) });
  });

  it('collects variables and parses variadic premises', () => {
    const prem = parsePremisePat({ each: { bind: 'π', over: 'Γ' }, seq: 'π' }, classicalSig);
    expect(prem).toMatchObject({ fmt: 'each', bind: 'π', over: 'Γ' });
    expect([...premiseVars(prem).cvars]).toEqual(['Γ']);
  });

  it('parses side conditions', () => {
    const c = (t: string) => parseCondition(t, classicalSig);
    expect(c('atom(P)')).toEqual({ kind: 'is', fvar: 'P', cls: ['atom'] });
    expect(c('each(Γ, literal|const)')).toEqual({
      kind: 'each',
      cvar: 'Γ',
      cls: ['literal', 'const'],
    });
    expect(c('each(Γ, const:top|head:and)')).toEqual({
      kind: 'each',
      cvar: 'Γ',
      cls: [{ const: 'top' }, { head: 'and' }],
    });
    expect(c('disjoint(Γ, Δ)')).toEqual({ kind: 'disjoint', a: 'Γ', b: 'Δ' });
    expect(c('lacks(Δ, ⊤)')).toEqual({
      kind: 'lacks',
      cvar: 'Δ',
      pat: { kind: 'const', id: 'top' },
    });
    expect(c('not(empty(Γ))')).toEqual({ kind: 'not', c: { kind: 'empty', cvar: 'Γ' } });
    expect(c('any(atom(P), nonempty(Γ))')).toMatchObject({ kind: 'any' });
    expect(c('axiomInstances(Σ, s-plus-k3)')).toEqual({
      kind: 'axiomInstances',
      cvar: 'Σ',
      calculus: 's-plus-k3',
    });
    expect(c('notEmptySequent(π)')).toEqual({ kind: 'notEmptySequent', svar: 'π' });
    expect(() => c('frobnicate(P)')).toThrow(ParseError);
    expect(() => c('atom(P, Q)')).toThrow(ParseError);
  });
});

describe('arrow level suffix disambiguation', () => {
  const parse = (s: string) => parseSequentPat(s, cllSig, { vars: false });
  it('treats glued ASCII digits as a level only with bracketed sides or both sides empty', () => {
    expect(parse('[p ⇒ q] =>1 [q ⇒ r]')).toMatchObject({ fmt: 'meta', level: 1 });
    expect(parse('=>1')).toMatchObject({ fmt: 'meta', level: 1 });
    // otherwise the digit is the constant 1 (as in linear logic)
    expect(parse('p =>1')).toMatchObject({
      fmt: 'two',
      right: [{ kind: 'one', pat: { kind: 'const', id: 'one' } }],
    });
  });

  it('accepts =>_n and subscripts as unambiguous levels', () => {
    expect(parse('[p ⇒ q] =>_1 [q ⇒ r]')).toMatchObject({ fmt: 'meta', level: 1 });
    expect(parse('[[p ⇒ q] ⇒₁ []] =>_{2} []')).toMatchObject({ fmt: 'meta', level: 2 });
    expect(() => parse('p =>_1 q')).toThrow(ParseError);
  });
});
