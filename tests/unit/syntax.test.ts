// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import fc from 'fast-check';
import { describe, expect, it } from 'vitest';
import { app, atom, cst } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { atoms, dualize, equalFormulas, formulaKey, subformulas } from '../../core/syntax/formulas';
import { ParseError, parseFormula, parseFormulaPat } from '../../core/syntax/parse';
import { printFormula } from '../../core/syntax/print';
import { classicalSig, cllSig, DECLS, fullSig, kleeneSig } from '../helpers/signatures';

const p = atom('p');
const q = atom('q');
const r = atom('r');
const lneg = (f: Formula): Formula => app('lneg', f);

describe('formula parser', () => {
  it('respects precedence and associativity', () => {
    expect(parseFormula('p ∧ q ∨ r', classicalSig)).toEqual(app('or', app('and', p, q), r));
    expect(parseFormula('p ∨ q ∧ r', classicalSig)).toEqual(app('or', p, app('and', q, r)));
    expect(parseFormula('p ⊃ q ⊃ r', classicalSig)).toEqual(app('imp', p, app('imp', q, r)));
    expect(parseFormula('p ∧ q ∧ r', classicalSig)).toEqual(app('and', app('and', p, q), r));
    expect(parseFormula('¬p ∧ q', classicalSig)).toEqual(app('and', app('neg', p), q));
    expect(parseFormula('¬(p ∧ q)', classicalSig)).toEqual(app('neg', app('and', p, q)));
  });

  it('accepts the ASCII notation of the plan', () => {
    expect(parseFormula('~p /\\ q \\/ r -> T', classicalSig)).toEqual(
      app('imp', app('or', app('and', app('neg', p), q), r), cst('top')),
    );
    expect(parseFormula('F', classicalSig)).toEqual(cst('bot'));
    expect(parseFormula('1/2', kleeneSig)).toEqual(cst('half'));
    expect(parseFormula('λ', kleeneSig)).toEqual(cst('half'));
    expect(parseFormula('p -o q', fullSig)).toEqual(app('lolli', p, q));
    expect(parseFormula('p par q', fullSig)).toEqual(app('par', p, q));
  });

  it('expands abbreviations while parsing', () => {
    expect(parseFormula('p ⊃ q', kleeneSig)).toEqual(app('or', app('neg', p), q));
    expect(parseFormula('p ⊸ q', cllSig)).toEqual(app('par', lneg(p), q));
    expect(parseFormula('(p ⊗ q) ⊸ r', cllSig)).toEqual(
      app('par', app('par', lneg(p), lneg(q)), r),
    );
  });

  it('computes A^⊥ through duals (negative normal form)', () => {
    expect(parseFormula('(p ⊗ q)^⊥', cllSig)).toEqual(app('par', lneg(p), lneg(q)));
    expect(parseFormula('p^⊥^⊥', cllSig)).toEqual(p);
    expect(parseFormula('(!p)^', cllSig)).toEqual(app('whynot', lneg(p)));
    expect(parseFormula('(1 & 0)^⊥', cllSig)).toEqual(app('plus', cst('bot'), cst('top')));
    expect(parseFormula('p^⊥ ⅋ q', cllSig)).toEqual(app('par', lneg(p), q));
    expect(dualize(app('with', p, cst('top')), cllSig)).toEqual(app('plus', lneg(p), cst('zero')));
  });

  it('refuses to mix / and \\ without parentheses (Lambek)', () => {
    expect(() => parseFormula('a / b \\ c', fullSig)).toThrow(ParseError);
    expect(() => parseFormula('a \\ b / c', fullSig)).toThrow(ParseError);
    expect(parseFormula('(a / b) \\ c', fullSig)).toEqual(
      app('under', app('over', atom('a'), atom('b')), atom('c')),
    );
    expect(parseFormula('a / b / c', fullSig)).toEqual(
      app('over', app('over', atom('a'), atom('b')), atom('c')),
    );
    expect(parseFormula('a \\ b \\ c', fullSig)).toEqual(
      app('under', atom('a'), app('under', atom('b'), atom('c'))),
    );
  });

  it('reports syntax errors', () => {
    for (const bad of ['p ∧', '(p', 'p q', '∧ p', 'A ∧ p', '', 'p ∧ )', 'p $ q']) {
      expect(() => parseFormula(bad, classicalSig), bad).toThrow(ParseError);
    }
  });

  it('parses patterns with metavariables', () => {
    expect(parseFormulaPat('A ∧ B′', classicalSig)).toEqual({
      kind: 'app',
      op: 'and',
      args: [
        { kind: 'fvar', name: 'A' },
        { kind: 'fvar', name: 'B′' },
      ],
    });
    expect(parseFormulaPat('A^⊥', cllSig)).toEqual({
      kind: 'dual',
      arg: { kind: 'fvar', name: 'A' },
    });
    // the dual of an explicit atom is the explicit negative atom
    expect(parseFormulaPat('p^⊥', cllSig)).toEqual(lneg(p));
  });

  it('computes atoms and subformulas', () => {
    const f = parseFormula('(p ∧ q) ∨ ¬p', classicalSig);
    expect(atoms(f)).toEqual(['p', 'q']);
    expect(subformulas(f).length).toBe(5);
    expect(equalFormulas(f, parseFormula('(p∧q)∨¬p', classicalSig))).toBe(true);
  });
});

const atomArb = fc.constantFrom('p', 'q', 'r', 'p1', "q'").map(atom);
const constArb = fc.constantFrom('top', 'bot', 'one', 'zero', 'half').map(cst);
const binOps = [
  'and',
  'with',
  'tensor',
  'fuse',
  'or',
  'plus',
  'par',
  'imp',
  'lolli',
  'over',
  'under',
];
const formulaArb: fc.Arbitrary<Formula> = fc.letrec<{ f: Formula }>((tie) => ({
  f: fc.oneof(
    { depthSize: 'small', maxDepth: 4 },
    atomArb,
    constArb,
    atomArb.map(lneg),
    fc.tuple(fc.constantFrom('neg', 'bang', 'whynot'), tie('f')).map(([op, a]) => app(op, a)),
    fc.tuple(fc.constantFrom(...binOps), tie('f'), tie('f')).map(([op, a, b]) => app(op, a, b)),
  ),
})).f;

describe('print / parse round trip', () => {
  for (const style of ['unicode', 'ascii'] as const) {
    it(`parse(print(f)) = f (${style})`, () => {
      fc.assert(
        fc.property(formulaArb, (f) => {
          const text = printFormula(f, fullSig, style);
          return equalFormulas(parseFormula(text, fullSig), f);
        }),
        { numRuns: 500, seed: 20260101 },
      );
    });
  }

  it('prints LaTeX', () => {
    const f = parseFormula('¬p ∧ (q ∨ r)', classicalSig);
    expect(printFormula(f, classicalSig, 'latex')).toBe('\\neg p \\wedge (q \\vee r)');
    expect(printFormula(parseFormula('p^⊥ ⅋ q', cllSig), cllSig, 'latex')).toBe(
      'p^{\\perp} \\parr q',
    );
    expect(printFormula(cst('top'), classicalSig, 'latex')).toBe('\\top');
    expect(printFormula(atom('p_1'), classicalSig, 'latex')).toBe('p\\_1');
  });

  it('adds only the necessary parentheses', () => {
    const s = (t: string): string => printFormula(parseFormula(t, classicalSig), classicalSig);
    expect(s('(p ∧ q) ∨ r')).toBe('p ∧ q ∨ r');
    expect(s('p ∧ (q ∨ r)')).toBe('p ∧ (q ∨ r)');
    expect(s('(p ⊃ q) ⊃ r')).toBe('(p ⊃ q) ⊃ r');
    expect(s('p ⊃ (q ⊃ r)')).toBe('p ⊃ q ⊃ r');
    expect(s('p ∧ (q ∧ r)')).toBe('p ∧ (q ∧ r)');
  });

  it('keeps formula keys injective on a sample', () => {
    const a = parseFormula('p ∧ q', classicalSig);
    expect(formulaKey(a)).not.toBe(formulaKey(parseFormula('q ∧ p', classicalSig)));
    expect(DECLS['and']).toBeDefined();
  });
});
