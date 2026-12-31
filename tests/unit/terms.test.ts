// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// P2.1: terms (names and quotations), the predicates T and Val, and their syntax (V5-V9).

import fc from 'fast-check';
import { describe, expect, it } from 'vitest';
import { app, atom, cst, nameTerm, pred, quoteTerm } from '../../core/syntax/formula';
import type { Formula, Term } from '../../core/syntax/formula';
import {
  atoms,
  checkFormula,
  denotation,
  equalFormulas,
  formulaKey,
  subformulas,
} from '../../core/syntax/formulas';
import { ParseError, parseFormula, parseFormulaPat } from '../../core/syntax/parse';
import { printFormula } from '../../core/syntax/print';
import { makeSignature, SignatureError, withNames } from '../../core/syntax/signature';
import type { PredicateDecl, Signature } from '../../core/syntax/signature';
import { classicalSig, DECLS } from '../helpers/signatures';

const TR: PredicateDecl = { id: 'tr', arity: 1, unicode: 'T', aliases: ['Tr'], latex: '\\mathrm{T}' };
const VAL: PredicateDecl = { id: 'val', arity: 2, unicode: 'Val', aliases: [], latex: '\\mathrm{Val}' };

const p = atom('p');
const q = atom('q');
const lam = nameTerm('λ');
const tr = (t: Term): Formula => pred('tr', t);

const base = makeSignature(
  ['neg', 'and', 'or', 'imp', 'top', 'bot', 'half'].map((i) => DECLS[i] as NonNullable<(typeof DECLS)[string]>),
  { predicates: [TR, VAL] },
);
/** λ := ¬T λ, ι := ¬T ι ∧ ¬T ι, n := T m, m := ¬T n  (names in term position only). */
const sig: Signature = withNames(
  base,
  new Map<string, Formula>([
    ['λ', app('neg', tr(lam))],
    ['ι', app('and', app('neg', tr(nameTerm('ι'))), app('neg', tr(nameTerm('ι'))))],
    ['n', tr(nameTerm('m'))],
    ['m', app('neg', tr(nameTerm('n')))],
  ]),
);

describe('V7: glyphs of T, ⊤ and names', () => {
  it('with the predicate tr declared, the ASCII T is the predicate and ⊤ is written ⊤ or top', () => {
    expect(parseFormula('T λ', sig)).toEqual(tr(lam));
    expect(parseFormula('⊤', sig)).toEqual(cst('top'));
    expect(sig.connectives.get('top')?.aliases).toEqual([]);
    expect(() => parseFormula('T', sig)).toThrow(ParseError);
  });

  it('without the predicate, T stays an alias of ⊤ (nothing changes for the other logics)', () => {
    expect(parseFormula('T', classicalSig)).toEqual(cst('top'));
    expect(classicalSig.predicates.size).toBe(0);
    expect(classicalSig.names.size).toBe(0);
  });

  it('a declared name takes over an alias: λ is no longer ½, but ½ still is', () => {
    expect(parseFormula('½', sig)).toEqual(cst('half'));
    expect(sig.connectives.get('half')?.aliases).toEqual(['1/2']);
    const noNames = makeSignature([DECLS['half'] as NonNullable<(typeof DECLS)[string]>]);
    expect(parseFormula('λ', noNames)).toEqual(cst('half'));
  });
});

describe('parser: predicates and terms', () => {
  it('reads T and Val over names and quotations', () => {
    expect(parseFormula('¬T λ', sig)).toEqual(app('neg', tr(lam)));
    expect(parseFormula('Tλ', sig)).toEqual(tr(lam));
    expect(parseFormula('T(λ)', sig)).toEqual(tr(lam));
    expect(parseFormula('Tr λ', sig)).toEqual(tr(lam));
    expect(parseFormula('T⌜p ∧ q⌝', sig)).toEqual(tr(quoteTerm(app('and', p, q))));
    expect(parseFormula('T[[p]]', sig)).toEqual(tr(quoteTerm(p)));
    expect(parseFormula('Val(⌜p⌝, λ)', sig)).toEqual(pred('val', quoteTerm(p), lam));
    expect(parseFormula('T λ ∧ p', sig)).toEqual(app('and', tr(lam), p));
    expect(parseFormula('T⌜T⌜p⌝⌝', sig)).toEqual(tr(quoteTerm(tr(quoteTerm(p)))));
  });

  it('V6: a name in formula position abbreviates its denotation; inside T it is the name', () => {
    expect(parseFormula('λ ∨ ¬λ', sig)).toEqual(
      app('or', app('neg', tr(lam)), app('neg', app('neg', tr(lam)))),
    );
    expect(parseFormula('T λ ∨ p', sig)).toEqual(app('or', tr(lam), p));
    // one step only: the denotation of n is T m, and m is not expanded again
    expect(parseFormula('n', sig)).toEqual(tr(nameTerm('m')));
  });

  it('rejects arguments that are not terms, wrong arities and undeclared names', () => {
    expect(() => parseFormula('T p', sig)).toThrow(ParseError);
    expect(() => parseFormula('T(p ∧ q)', sig)).toThrow(ParseError);
    expect(() => parseFormula('Val λ', sig)).toThrow(/parentheses/);
    expect(() => parseFormula('Val(λ)', sig)).toThrow(/arity 2/);
    expect(() => parseFormula('T(λ, λ)', sig)).toThrow(/arity 1/);
    expect(() => parseFormula('T ⌜p', sig)).toThrow(ParseError);
    expect(() => parseFormula('T zz', sig)).toThrow(ParseError);
  });

  it('pattern mode: term variables, den(·) and quotations of patterns', () => {
    expect(parseFormulaPat('T n', base)).toEqual({
      kind: 'pred',
      op: 'tr',
      args: [{ kind: 'tvar', name: 'n' }],
    });
    expect(parseFormulaPat('den(n)', base)).toEqual({ kind: 'den', term: { kind: 'tvar', name: 'n' } });
    expect(parseFormulaPat('¬den(n) ∧ A', base)).toEqual({
      kind: 'app',
      op: 'and',
      args: [
        { kind: 'app', op: 'neg', args: [{ kind: 'den', term: { kind: 'tvar', name: 'n' } }] },
        { kind: 'fvar', name: 'A' },
      ],
    });
    expect(parseFormulaPat('T⌜A ∧ B⌝', base)).toEqual({
      kind: 'pred',
      op: 'tr',
      args: [
        {
          kind: 'quote',
          body: { kind: 'app', op: 'and', args: [{ kind: 'fvar', name: 'A' }, { kind: 'fvar', name: 'B' }] },
        },
      ],
    });
    // a user formula has no metavariables
    expect(() => parseFormula('T n', base)).toThrow(ParseError);
    expect(() => parseFormula('den(λ)', sig)).toThrow(ParseError);
  });
});

describe('printer', () => {
  it('prints in the three styles', () => {
    const f = app('imp', tr(lam), pred('val', quoteTerm(app('and', p, q)), nameTerm('ι')));
    expect(printFormula(f, sig, 'unicode')).toBe('T λ ⊃ Val(⌜p ∧ q⌝, ι)');
    expect(printFormula(f, sig, 'ascii')).toBe('T λ ⊃ Val([[p ∧ q]], ι)'.replace('∧', '/\\').replace('⊃', '->'));
    expect(printFormula(f, sig, 'latex')).toBe(
      '\\mathrm{T} \\lambda \\supset \\mathrm{Val}(\\ulcorner p \\wedge q \\urcorner, \\iota)',
    );
    expect(printFormula(tr(quoteTerm(p)), sig)).toBe('T⌜p⌝');
    expect(printFormula(app('neg', tr(lam)), sig)).toBe('¬T λ');
  });
});

// ---------------------------------------------------------------- syntax services

describe('formulas with predicates', () => {
  const f = app('imp', tr(quoteTerm(app('and', p, q))), tr(lam));

  it('has injective keys that tell names from quotations and from applications', () => {
    const keys = [
      tr(lam),
      tr(quoteTerm(p)),
      tr(nameTerm('p')),
      pred('val', lam, lam),
      app('neg', p),
      p,
    ].map(formulaKey);
    expect(new Set(keys).size).toBe(keys.length);
    expect(equalFormulas(tr(lam), tr(nameTerm('λ')))).toBe(true);
  });

  it('atoms and subformulas look inside quotations; names are leaves', () => {
    expect(atoms(f)).toEqual(['p', 'q']);
    const subs = subformulas(f).map(formulaKey);
    expect(subs).toContain(formulaKey(app('and', p, q)));
    expect(subs).toContain(formulaKey(p));
    expect(subs).toContain(formulaKey(tr(lam)));
  });

  it('checkFormula checks predicates, arities and declared names', () => {
    expect(() => checkFormula(f, sig)).not.toThrow();
    expect(() => checkFormula(tr(nameTerm('zz')), sig)).toThrow(/Unknown name/);
    expect(() => checkFormula(pred('nope', lam), sig)).toThrow(/Unknown predicate/);
    expect(() => checkFormula(pred('val', lam), sig)).toThrow(/arity 2/);
    expect(() => checkFormula(tr(quoteTerm(app('xx', p))), sig)).toThrow(/Unknown connective/);
  });

  it('denotation of a name is τ, that of a quotation its body', () => {
    expect(denotation(lam, sig)).toEqual(app('neg', tr(lam)));
    expect(denotation(quoteTerm(p), sig)).toEqual(p);
    expect(() => denotation(nameTerm('zz'), sig)).toThrow(/Unknown name/);
  });
});

// ---------------------------------------------------------------- parse <-> print by property

const termArb = (self: fc.Arbitrary<Formula>): fc.Arbitrary<Term> =>
  fc.oneof(
    fc.constantFrom('λ', 'ι', 'n', 'm').map(nameTerm),
    self.map(quoteTerm),
  );

const formulaArb: fc.Arbitrary<Formula> = fc.letrec<{ f: Formula }>((tie) => ({
  f: fc.oneof(
    { maxDepth: 4, depthSize: 'small' },
    fc.constantFrom('p', 'q', 'r').map(atom),
    fc.constantFrom('top', 'bot').map(cst),
    tie('f').map((a) => app('neg', a)),
    fc.tuple(tie('f'), tie('f')).map(([a, b]) => app('and', a, b)),
    fc.tuple(tie('f'), tie('f')).map(([a, b]) => app('or', a, b)),
    fc.tuple(tie('f'), tie('f')).map(([a, b]) => app('imp', a, b)),
    termArb(tie('f')).map(tr),
    fc.tuple(termArb(tie('f')), termArb(tie('f'))).map(([a, b]) => pred('val', a, b)),
  ),
})).f;

describe('parse <-> print round trip (properties)', () => {
  for (const style of ['unicode', 'ascii'] as const) {
    it(`parse(print(f)) = f in the ${style} style`, () => {
      fc.assert(
        fc.property(formulaArb, (f) => {
          const text = printFormula(f, sig, style);
          return equalFormulas(parseFormula(text, sig), f);
        }),
        { numRuns: 300 },
      );
    });
  }

  it('print(parse(print(f))) is stable', () => {
    fc.assert(
      fc.property(formulaArb, (f) => {
        const t1 = printFormula(f, sig);
        return printFormula(parseFormula(t1, sig), sig) === t1;
      }),
      { numRuns: 200 },
    );
  });
});

// ---------------------------------------------------------------- signature collisions (V7)

describe('V7: collisions of the vocabulary', () => {
  it('a predicate spelled like the primary glyph of a connective is rejected', () => {
    const clash: PredicateDecl = { id: 'tr', arity: 1, unicode: '¬', aliases: [], latex: '' };
    expect(() => makeSignature([DECLS['neg'] as NonNullable<(typeof DECLS)[string]>], { predicates: [clash] })).toThrow(
      /Predicate 'tr' collides with the primary glyph '¬' of connective 'neg'/,
    );
  });

  it('two predicates cannot share an id or a symbol', () => {
    expect(() => makeSignature([], { predicates: [TR, TR] })).toThrow(/Duplicate predicate id 'tr'/);
    const other: PredicateDecl = { id: 'tt', arity: 1, unicode: 'Tr', aliases: [], latex: '' };
    expect(() => makeSignature([], { predicates: [TR, other] })).toThrow(/used by both/);
  });

  it('a name spelled like the glyph of a connective is rejected', () => {
    expect(() => withNames(base, new Map([['¬', p]]))).toThrow(SignatureError);
    expect(() => withNames(base, new Map([['¬', p]]))).toThrow(
      /Name '¬' collides with the primary glyph '¬' of connective 'neg'/,
    );
    expect(() => withNames(base, new Map([['½', p]]))).toThrow(/primary glyph '½' of connective 'half'/);
    expect(() => withNames(base, new Map([['⊤', p]]))).toThrow(/connective 'top'/);
  });

  it('a name spelled like a predicate symbol is rejected', () => {
    expect(() => withNames(base, new Map([['T', p]]))).toThrow(
      /Name 'T' collides with the symbol of predicate 'tr'/,
    );
    expect(() => withNames(base, new Map([['Val', p]]))).toThrow(/predicate 'val'/);
    expect(() => withNames(base, new Map([['Tr', p]]))).toThrow(/predicate 'tr'/);
  });

  it('a name cannot contain blanks, parentheses, commas or quotation marks', () => {
    for (const bad of ['a b', 'a(', 'a,b', '⌜a', '']) {
      expect(() => withNames(base, new Map([[bad, p]]))).toThrow(/Invalid name/);
    }
  });

  it('the table is closed: a denotation may only mention declared names', () => {
    expect(() => withNames(base, new Map([['a', tr(nameTerm('b'))]]))).toThrow(
      /denotation of 'a' mentions the undeclared name 'b'/,
    );
    expect(() => withNames(base, new Map([['a', tr(quoteTerm(tr(nameTerm('b'))))]]))).toThrow(
      /undeclared name 'b'/,
    );
    expect(() => withNames(base, new Map([['a', tr(nameTerm('a'))]]))).not.toThrow();
  });

  it('names shadow aliases, not the other way round (T stays a predicate)', () => {
    const s = withNames(base, new Map([['λ', tr(nameTerm('λ'))]]));
    expect(parseFormula('λ', s)).toEqual(tr(nameTerm('λ')));
    expect(parseFormula('T λ', s)).toEqual(tr(nameTerm('λ')));
  });
});

// ---------------------------------------------------------------- V9: the class `pred`

describe('V9: identity on predicate formulas is declared apart from atoms', () => {
  it('parses the classes pred and pred:id', async () => {
    const { parseCondition } = await import('../../core/rules/parsePattern');
    expect(parseCondition('is(P, atom|pred)', base)).toEqual({
      kind: 'is',
      fvar: 'P',
      cls: ['atom', 'pred'],
    });
    expect(parseCondition('is(P, pred:tr)', base)).toEqual({
      kind: 'is',
      fvar: 'P',
      cls: [{ pred: 'tr' }],
    });
  });

  it('atom(P) does not change meaning: a predicate formula is not an atom', async () => {
    const { inClass } = await import('../../core/rules/conditions');
    const f = tr(lam);
    expect(inClass(f, 'atom', sig)).toBe(false);
    expect(inClass(f, 'literal', sig)).toBe(false);
    expect(inClass(f, 'pred', sig)).toBe(true);
    expect(inClass(f, { pred: 'tr' }, sig)).toBe(true);
    expect(inClass(f, { pred: 'val' }, sig)).toBe(false);
    expect(inClass(p, 'pred', sig)).toBe(false);
    expect(inClass(app('neg', f), 'negAtom', sig)).toBe(false);
  });
});
