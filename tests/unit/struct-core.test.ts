// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// P5.3a: core of `Struct` without holes (V25). The `ac` canonicalisation is part of the trust
// base: it decides what equality means, so it is tested by properties. Signatures, operators and
// rules are fixtures of the test (nothing is read from logics/).

import fc from 'fast-check';
import { describe, expect, it } from 'vitest';
import { assume, infer } from '../../core/kernel';
import type { Registry } from '../../core/definitions/registry';
import { fromJSON, toJSON } from '../../core/export/json';
import { instantiate } from '../../core/rules/instantiate';
import { ruleCandidates } from '../../core/rules/match';
import { parsePremisePat, parseSequentPat } from '../../core/rules/parsePattern';
import type { Calculus, RuleSchema } from '../../core/rules/types';
import { structSeq, three } from '../../core/sequents/construct';
import { equalSequent, sequentKey } from '../../core/sequents/equal';
import { formatViolation } from '../../core/sequents/format';
import { parseSequent } from '../../core/sequents/parse';
import { printSequent } from '../../core/sequents/print';
import { canonStruct, leaf, node, structKey } from '../../core/sequents/struct';
import type { Struct } from '../../core/sequents/struct';
import type { Sequent } from '../../core/sequents/types';
import { app, atom } from '../../core/syntax/formula';
import { makeSignature, SignatureError } from '../../core/syntax/signature';
import type { StructOpSpec } from '../../core/syntax/signature';
import { DECLS } from '../helpers/signatures';
import { mkCalculus, subst } from '../helpers/calc';

const decl = (id: string) => {
  const d = DECLS[id];
  if (d === undefined) throw new Error(id);
  return d;
};

const OPS: StructOpSpec[] = [
  { id: 'unit', arity: 0, unicode: 'I', latex: 'I', fixity: 'nullary', prec: 0 },
  { id: 'star', arity: 1, unicode: '*', latex: '^{*}', fixity: 'postfix', prec: 5 },
  {
    id: 'mark',
    arity: 1,
    unicode: '•',
    aliases: ['@'],
    latex: '\\bullet',
    fixity: 'prefix',
    prec: 5,
  },
  {
    id: 'comp',
    arity: 2,
    unicode: '∘',
    aliases: ['%'],
    latex: '\\circ',
    fixity: 'infixl',
    prec: 2,
  },
  { id: 'sc', arity: 2, unicode: ';', latex: ';', fixity: 'infixl', prec: 1, ac: 'multiset' },
  {
    id: 'cup',
    arity: 2,
    unicode: '∪',
    aliases: ['cup'],
    latex: '\\cup',
    fixity: 'infixl',
    prec: 1,
    ac: 'set',
  },
];
const sig = makeSignature([decl('neg'), decl('and')], { structOps: OPS });
const ops = sig.structOps;

const p = atom('p');
const q = atom('q');
const r = atom('r');
const L = (f = p): Struct => leaf(f);
const N = (op: string, ...args: Struct[]): Struct => node(ops, op, args);
const ss = (t: string): Sequent => parseSequent(t, sig, 'multiset', undefined, { struct: true });
const show = (s: Sequent, style: 'unicode' | 'ascii' = 'unicode'): string =>
  printSequent(s, sig, style);

// ---------------------------------------------------------------- arbitraries

const leafArb: fc.Arbitrary<Struct> = fc.constantFrom(p, q, r, app('neg', p)).map((f) => leaf(f));
const raw = (op: string, args: Struct[]): Struct => ({ kind: 'node', op, args });

/** Raw (non-canonical) structures: nested `;` and `∪`, repeated children, any order. */
const rawStruct: fc.Arbitrary<Struct> = fc.letrec<{ s: Struct }>((tie) => ({
  s: fc.oneof(
    { depthSize: 'small', maxDepth: 3 },
    leafArb,
    fc.constant(raw('unit', [])),
    tie('s').map((x) => raw('star', [x])),
    tie('s').map((x) => raw('mark', [x])),
    fc.tuple(tie('s'), tie('s')).map(([a, b]) => raw('comp', [a, b])),
    fc.array(tie('s'), { minLength: 2, maxLength: 3 }).map((xs) => raw('sc', xs)),
    fc.array(tie('s'), { minLength: 2, maxLength: 3 }).map((xs) => raw('cup', xs)),
  ),
})).s;
const canonArb = rawStruct.map((s) => canonStruct(ops, s));
const seqArb = fc.tuple(canonArb, canonArb).map(([l, rr]) => structSeq(ops, l, rr));

const shuffled = <T>(xs: readonly T[]): fc.Arbitrary<T[]> =>
  fc.shuffledSubarray([...xs], { minLength: xs.length, maxLength: xs.length });

function nestedAc(s: Struct): boolean {
  if (s.kind === 'leaf') return false;
  const spec = ops.get(s.op);
  const flat = spec?.ac !== undefined && s.args.some((a) => a.kind === 'node' && a.op === s.op);
  return flat || s.args.some(nestedAc);
}

// ---------------------------------------------------------------- the quick check on `|`

describe('three-sided sequents with an empty middle (after P5.2a)', () => {
  const side = fc.array(fc.constantFrom(p, q, r), { maxLength: 2 });
  it('print → parse is the identity in ASCII and Unicode, and never prints `||`', () => {
    fc.assert(
      fc.property(side, side, side, (z, h, o) => {
        const t = three('multiset', z, h, o);
        const rebuilt = parseSequent(printSequent(t, sig, 'ascii'), sig, 'multiset');
        for (const style of ['ascii', 'unicode'] as const) {
          const text = printSequent(t, sig, style);
          expect(text).not.toContain('||');
          expect(text).not.toContain('‖');
          const back = parseSequent(text, sig, 'multiset');
          expect(back.fmt).toBe('three');
          expect(printSequent(back, sig, style)).toBe(text);
        }
        expect(rebuilt.fmt).toBe('three');
      }),
    );
  });
  it('the empty middle is written with spaces', () => {
    const s = parseSequent('p |  | q', sig, 'multiset');
    expect(s.fmt === 'three' && s.half).toEqual([]);
    expect(printSequent(s, sig, 'ascii')).toBe('p |  | q');
  });
});

// ---------------------------------------------------------------- ac canonicalisation

describe('Struct: ac canonicalisation (properties)', () => {
  it('is idempotent and is the identity on canonical structures', () => {
    fc.assert(
      fc.property(rawStruct, (s) => {
        const c = canonStruct(ops, s);
        expect(structKey(canonStruct(ops, c))).toBe(structKey(c));
        expect(canonStruct(ops, c)).toEqual(c);
      }),
    );
  });

  it('yields flat nodes with sorted children (no nested node of the same ac operator)', () => {
    fc.assert(
      fc.property(rawStruct, (s) => {
        const c = canonStruct(ops, s);
        expect(nestedAc(c)).toBe(false);
        const check = (x: Struct): void => {
          if (x.kind === 'leaf') return;
          if (ops.get(x.op)?.ac !== undefined) {
            const ks = x.args.map(structKey);
            expect(ks).toEqual([...ks].sort());
            expect(x.args.length).toBeGreaterThanOrEqual(2);
          }
          x.args.forEach(check);
        };
        check(c);
      }),
    );
  });

  it('does not depend on the order or on the association', () => {
    fc.assert(
      fc.property(fc.array(canonArb, { minLength: 2, maxLength: 5 }), fc.nat(), (xs, seed) => {
        for (const op of ['sc', 'cup']) {
          const flat = N(op, ...xs);
          const left = xs.slice(1).reduce((acc, x) => N(op, acc, x), xs[0] as Struct);
          const right = xs
            .slice(0, -1)
            .reduceRight((acc, x) => N(op, x, acc), xs[xs.length - 1] as Struct);
          const rot = xs.map((_, i) => xs[(i + seed) % xs.length] as Struct);
          const rev = [...xs].reverse();
          for (const other of [left, right, N(op, ...rot), N(op, ...rev)]) {
            expect(structKey(other)).toBe(structKey(flat));
          }
        }
      }),
    );
    fc.assert(
      fc.property(fc.array(canonArb, { minLength: 2, maxLength: 5 }).chain(shuffled), (xs) => {
        const sorted = [...xs].sort((a, b) => (structKey(a) < structKey(b) ? -1 : 1));
        expect(structKey(N('sc', ...xs))).toBe(structKey(N('sc', ...sorted)));
      }),
    );
  });

  it('`set` removes duplicates and `multiset` does not', () => {
    fc.assert(
      fc.property(canonArb, canonArb, (x, y) => {
        fc.pre(!(x.kind === 'node' && x.op === 'sc')); // x;x would flatten x itself
        // idempotence of the set operator
        expect(structKey(N('cup', x, x))).toBe(structKey(x));
        expect(structKey(N('cup', x, y, x))).toBe(structKey(N('cup', x, y)));
        // multiplicity counts in a multiset: x;x is a node with two children, never x
        const two = N('sc', x, x);
        expect(structKey(two)).not.toBe(structKey(x));
        expect(two.kind === 'node' && two.op === 'sc' && two.args.length).toBe(2);
      }),
    );
  });

  it('without `ac` nothing is identified: ∘ is neither commutative nor associative, I is not a unit', () => {
    fc.assert(
      fc.property(canonArb, canonArb, canonArb, (x, y, z) => {
        if (structKey(x) !== structKey(y)) {
          expect(structKey(N('comp', x, y))).not.toBe(structKey(N('comp', y, x)));
        }
        expect(structKey(N('comp', N('comp', x, y), z))).not.toBe(
          structKey(N('comp', x, N('comp', y, z))),
        );
        expect(structKey(N('comp', x, x))).not.toBe(structKey(x));
        expect(structKey(N('comp', x, N('unit')))).not.toBe(structKey(x));
        expect(structKey(N('sc', x, N('unit')))).not.toBe(structKey(x)); // no unit rewriting
        expect(structKey(N('star', N('star', x)))).not.toBe(structKey(x));
      }),
    );
  });

  it('a one-child ac node collapses to the child; arities are checked', () => {
    expect(structKey(N('cup', L(p), L(p)))).toBe(structKey(L(p)));
    expect(() => N('star', L(p), L(q))).toThrow();
    expect(() => N('comp', L(p))).toThrow();
    expect(() => N('nope', L(p))).toThrow();
    expect(() => N('sc')).toThrow();
  });

  it('sequents are canonical by construction and sequent equality follows', () => {
    const a = structSeq(ops, raw('sc', [L(q), raw('sc', [L(p), L(r)])]), L(p));
    const b = structSeq(ops, raw('sc', [raw('sc', [L(r), L(q)]), L(p)]), L(p));
    expect(equalSequent(a, b)).toBe(true);
    expect(equalSequent(ss('p ; q ⇒ p'), ss('q ; p ⇒ p'))).toBe(true);
    expect(equalSequent(ss('p ; p ⇒ p'), ss('p ⇒ p'))).toBe(false);
    expect(equalSequent(ss('p ∪ p ⇒ p'), ss('p ⇒ p'))).toBe(true);
    expect(equalSequent(ss('p ∘ q ⇒ p'), ss('q ∘ p ⇒ p'))).toBe(false);
    // a struct sequent is not a two-sided one
    expect(sequentKey(ss('p ⇒ q'))).not.toBe(sequentKey(parseSequent('p ⇒ q', sig, 'multiset')));
  });
});

// ---------------------------------------------------------------- signature

describe('Struct: structural operators of the signature', () => {
  const mk = (specs: StructOpSpec[]) =>
    makeSignature([decl('neg'), decl('and')], { structOps: specs });
  const op = (id: string, unicode: string, extra: Partial<StructOpSpec> = {}): StructOpSpec => ({
    id,
    arity: 2,
    unicode,
    latex: unicode,
    fixity: 'infixl',
    prec: 1,
    ...extra,
  });

  it('rejects a glyph shared with a connective (glyph or alias)', () => {
    expect(() => mk([op('x', '∧')])).toThrow(SignatureError);
    expect(() => mk([op('x', 'z', { aliases: ['/\\'] })])).toThrow(SignatureError);
    expect(() => mk([op('x', '¬', { arity: 1, fixity: 'prefix' })])).toThrow(SignatureError);
  });

  it('rejects duplicate ids, a shared glyph, a non-binary ac operator and arity/fixity mismatch', () => {
    expect(() => mk([op('x', '∘'), op('x', '⋆')])).toThrow(SignatureError);
    expect(() => mk([op('x', '∘'), op('y', '∘')])).toThrow(SignatureError);
    expect(() => mk([op('x', '∘', { arity: 1, fixity: 'prefix', ac: 'multiset' })])).toThrow(
      SignatureError,
    );
    expect(() => mk([op('x', 'I', { arity: 0 })])).toThrow(SignatureError);
    expect(() => mk([op('x', '∘', { ac: 'multiset' })])).not.toThrow();
  });

  it('a signature without structural operators has an empty table', () => {
    expect(makeSignature([decl('neg')]).structOps.size).toBe(0);
  });
});

// ---------------------------------------------------------------- syntax

describe('Struct: syntax and printing', () => {
  it('parses precedence, postfix, prefix, units and parenthesised formulas', () => {
    const s = ss('(p ∧ q) ; I ∘ r* ⇒ •p ∘ (q ; r)');
    expect(s.fmt).toBe('struct');
    // `;` binds looser than `∘`
    expect(show(s)).toBe('(p ∧ q) ; (I ∘ r*) ⇒ •p ∘ (q ; r)');
    expect(equalSequent(ss('p ∘ q* ⇒ r'), ss('p ∘ (q)* ⇒ r'))).toBe(true);
  });

  it('prints the three styles and the ASCII spelling parses back', () => {
    const s = ss('p ∘ q ; r ⇒ •p*');
    expect(show(s, 'ascii')).toContain('%');
    expect(show(s, 'ascii')).not.toContain('∘');
    expect(printSequent(s, sig, 'latex')).toContain('\\circ');
    expect(equalSequent(ss(show(s, 'ascii')), s)).toBe(true);
  });

  it('rejects stray operators, variables in concrete input, rests and empty sides', () => {
    expect(() => ss('p ∘ ⇒ q')).toThrow();
    expect(() => ss('∘ p ⇒ q')).toThrow();
    expect(() => ss('X ⇒ q')).toThrow();
    expect(() => ss('p ; …R ⇒ q')).toThrow();
    expect(() => ss('⇒ q')).toThrow();
    expect(() => ss('p ⇒ q ⇒ r')).toThrow();
  });

  it('print → parse is the identity (properties, Unicode and ASCII)', () => {
    fc.assert(
      fc.property(seqArb, (s) => {
        for (const style of ['unicode', 'ascii'] as const) {
          expect(equalSequent(ss(show(s, style)), s)).toBe(true);
        }
      }),
      { numRuns: 300 },
    );
  });

  it('patterns: `X`..`V` are structure variables, other capitals are formula variables', () => {
    const pat = parseSequentPat('X ; A ⇒ Z∘Y*', sig, { vars: true, struct: true });
    expect(pat.fmt).toBe('struct');
    if (pat.fmt !== 'struct') return;
    expect(pat.left).toMatchObject({ kind: 'snode', op: 'sc' });
    if (pat.left.kind !== 'snode') return;
    expect(pat.left.args.map((a) => a.kind)).toEqual(['svar', 'sleaf']);
    const rest = parseSequentPat('X ; …R ⇒ Z', sig, { vars: true, struct: true });
    expect(rest.fmt === 'struct' && rest.left.kind === 'snode' && rest.left.rest).toBe('R');
    // nested nodes of one ac operator are flattened in the pattern too
    const flat = parseSequentPat('(X ; Y) ; Z ⇒ W', sig, { vars: true, struct: true });
    expect(flat.fmt === 'struct' && flat.left.kind === 'snode' && flat.left.args.length).toBe(3);
  });
});

// ---------------------------------------------------------------- format

describe('Struct: format', () => {
  it('rightFormula demands a single formula as succedent', () => {
    const f = { fmt: 'struct', ctx: 'multiset', rightFormula: true } as const;
    expect(formatViolation(ss('p ; q ⇒ r'), f)).toBeNull();
    expect(formatViolation(ss('p ⇒ q ; r'), f)).toMatch(/succedent/);
    expect(formatViolation(ss('p ⇒ q ; r'), { fmt: 'struct', ctx: 'multiset' })).toBeNull();
    expect(formatViolation(parseSequent('p ⇒ q', sig, 'multiset'), f)).toMatch(/struct/);
  });
});

// ---------------------------------------------------------------- rules (match, instantiate, kernel)

type Spec = { id: string; premises?: string[]; conclusion: string };
const specs: Spec[] = [
  { id: 'split', premises: ['X ⇒ Z', 'Y ⇒ Z'], conclusion: 'X ; Y ⇒ Z' },
  { id: 'one', premises: ['X ⇒ Z'], conclusion: 'X ; …R ⇒ Z' },
  { id: 'dsp', premises: ['X ⇒ Y* ∘ Z'], conclusion: 'X ∘ Y ⇒ Z' },
  { id: 'ax', conclusion: 'A ⇒ A' },
  { id: 'sets', premises: ['X ⇒ Z'], conclusion: 'X ∪ Y ⇒ Z' },
];
function calculus(): Calculus {
  const opts = { vars: true, struct: true } as const;
  const rules: RuleSchema[] = specs.map((s) => ({
    id: s.id,
    label: { unicode: s.id, latex: s.id },
    premises: (s.premises ?? []).map((t) => parsePremisePat(t, sig, opts)),
    conclusion: parseSequentPat(s.conclusion, sig, opts),
    conditions: [],
    role: s.premises === undefined ? 'axiom' : 'operational',
  }));
  return mkCalculus('struct-core', sig, { fmt: 'struct', ctx: 'multiset' }, rules);
}
const calc = calculus();
const rule = (id: string): RuleSchema => {
  const x = calc.rules.get(id);
  if (x === undefined) throw new Error(id);
  return x;
};
const cands = (id: string, goal: Sequent) => [...ruleCandidates(calc, rule(id), goal)];

describe('Struct: matching', () => {
  it('an ac node matches its children as a multiset, with the exact arity without `rest`', () => {
    // two children: both assignments of X and Y
    const two = cands('split', ss('p ; q ⇒ r'));
    expect(two.map((c) => c.premises.map((x) => show(x)).join(' / ')).sort()).toEqual([
      'p ⇒ r / q ⇒ r',
      'q ⇒ r / p ⇒ r',
    ]);
    // three children: the exact arity does not match
    expect(cands('split', ss('p ; q ; r ⇒ r'))).toHaveLength(0);
    // equal children are interchangeable (no duplicated candidates)
    expect(cands('split', ss('p ; p ⇒ r'))).toHaveLength(1);
    // a leaf is not a node
    expect(cands('split', ss('p ⇒ r'))).toHaveLength(0);
  });

  it('`rest` collects the other children', () => {
    const cs = cands('one', ss('p ; q ; r ⇒ r'));
    expect(cs).toHaveLength(3);
    for (const c of cs) expect(c.subst.c.get('R')).toHaveLength(2);
    expect(cands('one', ss('p ; q ⇒ r'))).toHaveLength(2);
    for (const c of cands('one', ss('p ; q ⇒ r'))) expect(c.subst.c.get('R')).toHaveLength(1);
  });

  it('a non-ac node matches in order; svars repeated must agree', () => {
    expect(cands('dsp', ss('p ∘ q ⇒ r'))).toHaveLength(1);
    expect(cands('dsp', ss('p ; q ⇒ r'))).toHaveLength(0);
    expect(cands('ax', ss('p ⇒ p'))).toHaveLength(1);
    expect(cands('ax', ss('p ⇒ q'))).toHaveLength(0);
    expect(cands('ax', ss('p ; q ⇒ p'))).toHaveLength(0);
  });

  it('the instance of a `set` node deduplicates when built', () => {
    // X = Y = p: the conclusion p ∪ p is p
    const s = subst({}, {});
    const sub = {
      ...s,
      f: new Map([
        ['X', L(p)],
        ['Y', L(p)],
        ['Z', L(q)],
      ]),
    };
    const concl = instantiate(rule('sets').conclusion, sub, sig, 'multiset');
    expect(equalSequent(concl, ss('p ⇒ q'))).toBe(true);
  });
});

describe('Struct: match → instantiate → infer (properties)', () => {
  it('every candidate rebuilds the goal and the kernel accepts it', () => {
    fc.assert(
      fc.property(seqArb, (g) => {
        for (const id of ['split', 'one', 'dsp', 'ax', 'sets']) {
          for (const cand of cands(id, g)) {
            const concl = instantiate(rule(id).conclusion, cand.subst, sig, 'multiset');
            expect(equalSequent(concl, g)).toBe(true);
            const prems = cand.premises.map((x) => assume(calc, x));
            expect(equalSequent(infer(calc, id, cand.subst, prems).conclusion, g)).toBe(true);
          }
        }
      }),
      { numRuns: 200 },
    );
  });

  it('the kernel checks the premises against the substitution (a wrong one is refused)', () => {
    const [cand] = cands('split', ss('p ; q ⇒ r'));
    if (cand === undefined) throw new Error('candidate');
    expect(() =>
      infer(calc, 'split', cand.subst, [assume(calc, ss('q ⇒ r')), assume(calc, ss('q ⇒ r'))]),
    ).toThrow();
  });
});

describe('Struct: JSON', () => {
  it('a proof with structures in the substitution survives the round trip', () => {
    const ax1 = infer(calc, 'ax', subst({ A: p }), []);
    const sBind = new Map([
      ['X', L(p)],
      ['Y', N('sc', L(q), L(r))],
      ['Z', N('star', L(p))],
    ]);
    const s = { ...subst(), f: sBind };
    const pr = infer(calc, 'dsp', s, [
      assume(
        calc,
        structSeq(ops, L(p), N('comp', N('star', N('sc', L(q), L(r))), N('star', L(p)))),
      ),
    ]);
    const reg = {
      hasLogic: (id: string) => id === calc.id,
      logic: () => ({ calculus: calc }),
    } as unknown as Registry;
    for (const proof of [ax1, pr]) {
      const back = (json: unknown) => fromJSON(json, reg);
      const j = JSON.parse(JSON.stringify(toJSON(proof)));
      // hypotheses are replayed through `assume`, so the conclusions agree
      expect(equalSequent(back(j).conclusion, proof.conclusion)).toBe(true);
    }
  });

  it('property: every struct sequent survives JSON as a hypothesis', () => {
    fc.assert(
      fc.property(seqArb, (g) => {
        const reg = {
          hasLogic: () => true,
          logic: () => ({ calculus: calc }),
        } as unknown as Registry;
        const j = JSON.parse(JSON.stringify(toJSON(assume(calc, g))));
        expect(equalSequent(fromJSON(j, reg).conclusion, g)).toBe(true);
      }),
      { numRuns: 100 },
    );
  });
});
