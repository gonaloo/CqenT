// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// P6.1a1: first-order syntax (variables, function terms, quantifiers). Round trip of parsing and
// printing, alpha-canonical keys and capture-avoiding substitution (R7.3, without the semantic
// lemma, which goes with P6.1b).

import fc from 'fast-check';
import { describe, expect, it } from 'vitest';
import { equalSequent } from '../../core/sequents/equal';
import { two } from '../../core/sequents/construct';
import { sequentFreeVars } from '../../core/sequents/vars';
import { app, atom, cst, fnTerm, pred, quant, varTerm } from '../../core/syntax/formula';
import type { Formula, Term } from '../../core/syntax/formula';
import { checkFormula, equalFormulas, formulaKey, FormulaError } from '../../core/syntax/formulas';
import { ParseError, parseFormula } from '../../core/syntax/parse';
import { printFormula } from '../../core/syntax/print';
import {
  alphaEq,
  freeVars,
  freshVariable,
  isClosed,
  substFormula,
} from '../../core/syntax/quant';
import { isVariable, makeSignature, SignatureError } from '../../core/syntax/signature';
import type { ConnectiveDecl, PredicateDecl } from '../../core/syntax/signature';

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

const DECLS = [
  cd('neg', 1, 'prefix', 90, '¬', ['~'], '\\neg'),
  cd('and', 2, 'infixl', 40, '∧', ['/\\'], '\\wedge'),
  cd('or', 2, 'infixl', 30, '∨', ['\\/'], '\\vee'),
  cd('imp', 2, 'infixr', 20, '⊃', ['->'], '\\supset'),
  cd('bot', 0, 'prefix', 0, '⊥', ['F'], '\\bot'),
  cd('forall', 1, 'prefix', 90, '∀', ['forall'], '\\forall', true),
  cd('exists', 1, 'prefix', 90, '∃', ['exists'], '\\exists', true),
];

const sig = makeSignature(DECLS, {
  predicates: [pd('P', 1), pd('Q', 1), pd('R', 2)],
  variables: { names: new Set(['x', 'y', 'z', 'u', 'v', 'w']), indexed: true },
  functions: new Map([
    ['a', 0],
    ['b', 0],
    ['f', 1],
    ['g', 2],
  ]),
});

const parse = (t: string): Formula => parseFormula(t, sig);
const X = varTerm('x');
const Y = varTerm('y');
const Px = pred('P', X);
const Py = pred('P', Y);
const Rxy = pred('R', X, Y);

// ------------------------------------------------------------------ generators

const varName = (names: readonly string[]): fc.Arbitrary<string> => fc.constantFrom(...names);

function termArb(names: readonly string[], depth: number): fc.Arbitrary<Term> {
  const leaf = fc.oneof(
    varName(names).map(varTerm),
    fc.constantFrom(fnTerm('a'), fnTerm('b')),
  );
  if (depth <= 0) return leaf;
  const sub = termArb(names, depth - 1);
  return fc.oneof(
    leaf,
    sub.map((t) => fnTerm('f', t)),
    fc.tuple(sub, sub).map(([s, t]) => fnTerm('g', s, t)),
  );
}

function formulaArb(names: readonly string[], depth: number): fc.Arbitrary<Formula> {
  const t = termArb(names, 1);
  const leaf: fc.Arbitrary<Formula> = fc.oneof(
    fc.constantFrom(atom('p'), atom('q'), cst('bot')),
    t.map((s) => pred('P', s)),
    t.map((s) => pred('Q', s)),
    fc.tuple(t, t).map(([s, u]) => pred('R', s, u)),
  );
  if (depth <= 0) return leaf;
  const sub = formulaArb(names, depth - 1);
  return fc.oneof(
    leaf,
    sub.map((f) => app('neg', f)),
    fc.tuple(fc.constantFrom('and', 'or', 'imp'), sub, sub).map(([op, l, r]) => app(op, l, r)),
    fc
      .tuple(fc.constantFrom('forall', 'exists'), varName(names), sub)
      .map(([q, v, b]) => quant(q, v, b)),
  );
}

const POOL = ['x', 'y', 'z'];
const smallArb = formulaArb(POOL, 3);

// ------------------------------------------------------------------ parsing and printing

describe('first-order parsing and printing', () => {
  it('reads and prints the quantifiers as in NvP', () => {
    expect(parse('∀x P(x)')).toEqual(quant('forall', 'x', Px));
    expect(parse('∀xP(x)')).toEqual(quant('forall', 'x', Px));
    // the body of a quantifier is the next unary formula: ∀x P(x) ⊃ Q(x) is (∀x P(x)) ⊃ Q(x)
    expect(parse('∀x P(x) ⊃ Q(x)')).toEqual(
      app('imp', quant('forall', 'x', Px), pred('Q', X)),
    );
    expect(parse('∀x (P(x) ⊃ Q(x))')).toEqual(
      quant('forall', 'x', app('imp', Px, pred('Q', X))),
    );
    expect(parse('¬∃y ∀x R(x, y)')).toEqual(
      app('neg', quant('exists', 'y', quant('forall', 'x', Rxy))),
    );
    expect(parse('∀x1 P(x1)')).toEqual(quant('forall', 'x1', pred('P', varTerm('x1'))));
    // the ASCII prime is read as the prime ′
    expect(parse("∃x' P(x')")).toEqual(quant('exists', 'x′', pred('P', varTerm('x′'))));
  });

  it('reads function terms and constants', () => {
    expect(parse('P(f(a))')).toEqual(pred('P', fnTerm('f', fnTerm('a'))));
    expect(parse('R(g(x, a), b)')).toEqual(
      pred('R', fnTerm('g', X, fnTerm('a')), fnTerm('b')),
    );
    expect(() => parse('P(f(a, b))')).toThrow(ParseError);
    expect(() => parse('P(f)')).toThrow(ParseError);
    expect(() => parse('P(zz)')).toThrow(ParseError);
    expect(() => parse('∀ P(x)')).toThrow(ParseError);
  });

  it('prints in the three styles', () => {
    const f = parse('∀x (P(x) ⊃ ∃y R(x, f(y)))');
    expect(printFormula(f, sig, 'unicode')).toBe('∀x (P(x) ⊃ ∃y R(x, f(y)))');
    expect(printFormula(f, sig, 'ascii')).toBe('forall x (P(x) -> exists y R(x, f(y)))');
    expect(printFormula(f, sig, 'latex')).toBe(
      '\\forall x\\, (P(x) \\supset \\exists y\\, R(x, f(y)))',
    );
    const g = quant('forall', 'x1', pred('P', varTerm("x′")));
    expect(printFormula(g, sig, 'latex')).toBe("\\forall x_{1}\\, P(x')");
    expect(printFormula(g, sig, 'ascii')).toBe("forall x1 P(x')");
  });

  it('round-trips through the Unicode and ASCII notation', () => {
    const names = ['x', 'y', 'z', 'x1', 'y2', 'x′', 'x′′'];
    fc.assert(
      fc.property(formulaArb(names, 3), (f) => {
        expect(parse(printFormula(f, sig, 'unicode'))).toEqual(f);
        expect(parse(printFormula(f, sig, 'ascii'))).toEqual(f);
      }),
      { numRuns: 300 },
    );
  });

  it('round-trips the LaTeX output of closed examples to a stable string', () => {
    fc.assert(
      fc.property(smallArb, (f) => {
        const a = printFormula(f, sig, 'latex');
        const b = printFormula(parse(printFormula(f, sig, 'unicode')), sig, 'latex');
        expect(b).toBe(a);
      }),
      { numRuns: 200 },
    );
  });

  it('parenthesises a quantifier under a postfix connective', () => {
    const post = makeSignature(
      [...DECLS, cd('lneg', 1, 'postfix', 90, '^⊥', ['^'], '^{\\perp}')],
      {
        predicates: [pd('P', 1)],
        variables: { names: new Set(['x']), indexed: false },
      },
    );
    const f = app('lneg', quant('forall', 'x', Px));
    expect(parseFormula(printFormula(f, post), post)).toEqual(f);
  });
});

describe('signature of first order', () => {
  it('recognises indexed variables only when asked', () => {
    expect(isVariable(sig, 'x')).toBe(true);
    expect(isVariable(sig, 'x12')).toBe(true);
    expect(isVariable(sig, 'x′')).toBe(true);
    expect(isVariable(sig, 'p')).toBe(false);
    const flat = makeSignature(DECLS, { variables: { names: new Set(['x']), indexed: false } });
    expect(isVariable(flat, 'x1')).toBe(false);
  });

  it('rejects clashes and malformed binders', () => {
    expect(() =>
      makeSignature(DECLS, {
        predicates: [pd('P', 1)],
        variables: { names: new Set(['P']), indexed: false },
      }),
    ).toThrow(SignatureError);
    expect(() =>
      makeSignature(DECLS, { functions: new Map([['∀', 1]]) }),
    ).toThrow(SignatureError);
    expect(() =>
      makeSignature(DECLS, {
        variables: { names: new Set(['x']), indexed: false },
        functions: new Map([['x', 0]]),
      }),
    ).toThrow(SignatureError);
    expect(() =>
      makeSignature([cd('bad', 2, 'infixl', 10, '@@', [], '@', true)]),
    ).toThrow(SignatureError);
  });

  it('checks formulas over the signature', () => {
    expect(() => checkFormula(parse('∀x ∃y R(x, g(y, a))'), sig)).not.toThrow();
    expect(() => checkFormula(quant('forall', 'q', Px), sig)).toThrow(FormulaError);
    expect(() => checkFormula(quant('neg', 'x', Px), sig)).toThrow(FormulaError);
    expect(() => checkFormula(pred('P', fnTerm('f')), sig)).toThrow(FormulaError);
    expect(() => checkFormula(pred('P', fnTerm('h')), sig)).toThrow(FormulaError);
  });
});

// ------------------------------------------------------------------ alpha-equivalence

/** Naive reference: rename every binder, from the root, to a fresh `#n` by substitution. */
function canon(f: Formula, n = 0): Formula {
  switch (f.kind) {
    case 'quant': {
      const w = `#${n}`;
      const body = substFormula(f.body, f.v, varTerm(w));
      return quant(f.q, w, canon(body, n + 1));
    }
    case 'app':
      return { kind: 'app', op: f.op, args: f.args.map((a) => canon(a, n)) };
    default:
      return f;
  }
}
const naiveAlpha = (a: Formula, b: Formula): boolean =>
  JSON.stringify(canon(a)) === JSON.stringify(canon(b));

/** Rename the bound variables of `f` consistently, each binder to a name from `to`. */
function renameBound(f: Formula, to: readonly string[], i = { n: 0 }): Formula {
  switch (f.kind) {
    case 'quant': {
      const w = to[i.n++ % to.length] as string;
      // rename only when w is free neither in the body nor captured: use the avoiding substitution
      const body = f.body;
      if (freeVars(body).has(w) && w !== f.v) return quant(f.q, f.v, renameBound(body, to, i));
      return quant(f.q, w, renameBound(substFormula(body, f.v, varTerm(w)), to, i));
    }
    case 'app':
      return { kind: 'app', op: f.op, args: f.args.map((a) => renameBound(a, to, i)) };
    default:
      return f;
  }
}

describe('alpha-equivalence and the alpha-canonical key', () => {
  it('identifies the renamings of bound variables and nothing else', () => {
    const a = parse('∀x ∃y R(x, y)');
    const b = parse('∀y ∃x R(y, x)');
    const c = parse('∀x ∃y R(y, x)');
    const d = parse('∀x ∃x R(x, x)');
    expect(formulaKey(a)).toBe(formulaKey(b));
    expect(formulaKey(a)).not.toBe(formulaKey(c));
    expect(formulaKey(c)).not.toBe(formulaKey(d));
    expect(equalFormulas(a, b)).toBe(true);
    expect(alphaEq(a, b)).toBe(true);
    expect(alphaEq(a, c)).toBe(false);
    // a free variable is not a bound one with the same name
    expect(formulaKey(parse('∀x P(x)'))).not.toBe(formulaKey(parse('∀y P(x)')));
    expect(formulaKey(parse('∀x P(y)'))).toBe(formulaKey(parse('∀z P(y)')));
    // different quantifiers
    expect(alphaEq(parse('∀x P(x)'), parse('∃x P(x)'))).toBe(false);
  });

  it('renaming bound variables keeps the key (property)', () => {
    fc.assert(
      fc.property(smallArb, fc.array(fc.constantFrom('u', 'v', 'w', 'x1', 'y1'), { minLength: 1 }), (f, to) => {
        const g = renameBound(f, to);
        expect(formulaKey(g)).toBe(formulaKey(f));
        expect(alphaEq(f, g)).toBe(true);
        expect(naiveAlpha(f, g)).toBe(true);
      }),
      { numRuns: 300 },
    );
  });

  it('same key iff alpha-equivalent, against a naive reference (property)', () => {
    fc.assert(
      fc.property(smallArb, smallArb, (f, g) => {
        const sameKey = formulaKey(f) === formulaKey(g);
        expect(sameKey).toBe(naiveAlpha(f, g));
        expect(sameKey).toBe(alphaEq(f, g));
      }),
      { numRuns: 500 },
    );
  });

  it('the key is stable and cached under binders', () => {
    fc.assert(
      fc.property(smallArb, (f) => {
        expect(formulaKey(f)).toBe(formulaKey(f));
        expect(alphaEq(f, f)).toBe(true);
      }),
      { numRuns: 100 },
    );
  });
});

// ------------------------------------------------------------------ substitution

describe('capture-avoiding substitution', () => {
  it('substitutes free occurrences and respects binders', () => {
    expect(substFormula(Px, 'x', fnTerm('a'))).toEqual(pred('P', fnTerm('a')));
    // x is bound inside: nothing changes
    const bound = quant('forall', 'x', Px);
    expect(substFormula(bound, 'x', fnTerm('a'))).toBe(bound);
    expect(substFormula(parse('P(x) ∧ ∀x P(x)'), 'x', Y)).toEqual(
      app('and', Py, bound),
    );
  });

  it('renames the binder to avoid capture', () => {
    const f = parse('∀y R(x, y)');
    const g = substFormula(f, 'x', Y);
    expect(g).toEqual(quant('forall', 'y′', pred('R', Y, varTerm('y′'))));
    expect(alphaEq(g, parse('∀z R(y, z)'))).toBe(true);
    expect(alphaEq(g, parse('∀y R(y, y)'))).toBe(false);
    // a candidate name already in use is skipped
    const h = substFormula(parse('∀y R(x, y′)'), 'x', Y);
    expect(h).toEqual(quant('forall', 'y1', pred('R', Y, varTerm('y′'))));
    expect(freshVariable('x', new Set(['x′', 'x1']))).toBe('x2');
    expect(freshVariable('x2', new Set())).toBe('x′');
  });

  it('free variables of a substitution (property)', () => {
    fc.assert(
      fc.property(smallArb, varName(POOL), termArb(POOL, 1), (f, x, t) => {
        const fv = freeVars(f);
        const tv = freeVars(pred('P', t));
        const expected = new Set(fv);
        expected.delete(x);
        if (fv.has(x)) tv.forEach((v) => expected.add(v));
        expect(freeVars(substFormula(f, x, t))).toEqual(expected);
      }),
      { numRuns: 400 },
    );
  });

  it('is the identity for a variable that is not free, and f[x/x] = f (property)', () => {
    fc.assert(
      fc.property(smallArb, varName(POOL), termArb(POOL, 1), (f, x, t) => {
        if (!freeVars(f).has(x)) expect(alphaEq(substFormula(f, x, t), f)).toBe(true);
        expect(alphaEq(substFormula(f, x, varTerm(x)), f)).toBe(true);
      }),
      { numRuns: 300 },
    );
  });

  it('respects alpha-equivalence (property)', () => {
    fc.assert(
      fc.property(
        smallArb,
        fc.array(fc.constantFrom('u', 'v', 'w'), { minLength: 1 }),
        varName(POOL),
        termArb(POOL, 1),
        (f, to, x, t) => {
          const g = renameBound(f, to);
          expect(alphaEq(substFormula(f, x, t), substFormula(g, x, t))).toBe(true);
          expect(formulaKey(substFormula(f, x, t))).toBe(formulaKey(substFormula(g, x, t)));
        },
      ),
      { numRuns: 300 },
    );
  });

  it('composes: f[s/x][u/y] = f[u/y][s[u/y]/x] when x is not free in u (property)', () => {
    fc.assert(
      fc.property(smallArb, termArb(POOL, 1), termArb(['u', 'v', 'z'], 1), (f, s, u) => {
        // x and y are different variables; u does not mention x
        const lhs = substFormula(substFormula(f, 'x', s), 'y', u);
        const sU = substFormula(pred('P', s), 'y', u);
        const s2 = (sU as { args: readonly Term[] }).args[0] as Term;
        const rhs = substFormula(substFormula(f, 'y', u), 'x', s2);
        expect(alphaEq(lhs, rhs)).toBe(true);
        expect(formulaKey(lhs)).toBe(formulaKey(rhs));
      }),
      { numRuns: 400 },
    );
  });
});

describe('free variables and sequents', () => {
  it('computes the free variables of formulas', () => {
    expect([...freeVars(parse('∀x R(x, y) ∧ P(z)'))].sort()).toEqual(['y', 'z']);
    expect(isClosed(parse('∀x ∃y R(x, y)'))).toBe(true);
    expect(isClosed(parse('∀x R(x, y)'))).toBe(false);
    expect([...freeVars(parse('P(g(x, f(y)))'))].sort()).toEqual(['x', 'y']);
  });

  it('sequents compare modulo alpha and report their free variables', () => {
    const s1 = two('multiset', [parse('∀x P(x)')], [parse('∃y Q(y)')]);
    const s2 = two('multiset', [parse('∀z P(z)')], [parse('∃w Q(w)')]);
    const s3 = two('multiset', [parse('∀z P(z)')], [parse('∃w Q(z)')]);
    expect(equalSequent(s1, s2)).toBe(true);
    expect(equalSequent(s1, s3)).toBe(false);
    expect([...sequentFreeVars(s3)]).toEqual(['z']);
    expect(sequentFreeVars(s1).size).toBe(0);
  });
});
