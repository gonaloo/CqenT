// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// P5.4a: holes (`StructCtx`, `plug`) and matching of `Y⟦fill⟧` (V25). Plugging and the
// instantiation of a context are part of the trust base (the kernel only instantiates), so they
// are tested by properties and by tampering. Signatures and rules are fixtures of the test.

import fc from 'fast-check';
import { describe, expect, it } from 'vitest';
import { assume, infer } from '../../core/kernel';
import type { Registry } from '../../core/definitions/registry';
import { fromJSON, toJSON } from '../../core/export/json';
import { instantiate } from '../../core/rules/instantiate';
import { ruleCandidates } from '../../core/rules/match';
import type { Candidate } from '../../core/rules/match';
import { parsePremisePat, parseSequentPat } from '../../core/rules/parsePattern';
import { ctxNameClashes } from '../../core/rules/patterns';
import type { Calculus, RuleSchema, Subst } from '../../core/rules/types';
import { structSeq } from '../../core/sequents/construct';
import { equalSequent, sequentKey } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import { printSequent } from '../../core/sequents/print';
import {
  canonStruct,
  ctxBindingKey,
  ctxKey,
  HOLE,
  holeCount,
  isStruct,
  isStructCtx,
  leaf,
  node,
  plug,
  structKey,
  validateCtx,
} from '../../core/sequents/struct';
import type { Struct, StructCtx } from '../../core/sequents/struct';
import type { Sequent } from '../../core/sequents/types';
import { app, atom } from '../../core/syntax/formula';
import { makeSignature } from '../../core/syntax/signature';
import type { StructOpSpec } from '../../core/syntax/signature';
import { DECLS } from '../helpers/signatures';
import { mkCalculus } from '../helpers/calc';

const decl = (id: string) => {
  const d = DECLS[id];
  if (d === undefined) throw new Error(id);
  return d;
};

const OPS: StructOpSpec[] = [
  { id: 'unit', arity: 0, unicode: 'I', latex: 'I', fixity: 'nullary', prec: 0 },
  { id: 'star', arity: 1, unicode: '*', latex: '^{*}', fixity: 'postfix', prec: 5 },
  { id: 'comp', arity: 2, unicode: '∘', aliases: ['%'], latex: '\\circ', fixity: 'infixl', prec: 2 },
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
const show = (s: Sequent): string => printSequent(s, sig, 'unicode');
const keys = (xs: readonly Sequent[]): string[] => xs.map(sequentKey).sort();

// ---------------------------------------------------------------- arbitraries

const leafArb: fc.Arbitrary<Struct> = fc.constantFrom(p, q, r, app('neg', p)).map((f) => leaf(f));
const raw = (op: string, args: Struct[]): Struct => ({ kind: 'node', op, args });
const rawStruct: fc.Arbitrary<Struct> = fc.letrec<{ s: Struct }>((tie) => ({
  s: fc.oneof(
    { depthSize: 'small', maxDepth: 3 },
    leafArb,
    fc.constant(raw('unit', [])),
    tie('s').map((x) => raw('star', [x])),
    fc.tuple(tie('s'), tie('s')).map(([a, b]) => raw('comp', [a, b])),
    fc.array(tie('s'), { minLength: 2, maxLength: 3 }).map((xs) => raw('sc', xs)),
    fc.array(tie('s'), { minLength: 2, maxLength: 3 }).map((xs) => raw('cup', xs)),
  ),
})).s;
const canonArb = rawStruct.map((s) => canonStruct(ops, s));
const seqArb = fc.tuple(canonArb, canonArb).map(([l, rr]) => structSeq(ops, l, rr));

// ---------------------------------------------------------------- rules

const popts = { vars: true, struct: true, holes: true } as const;
type Spec = { id: string; premises?: string[]; conclusion: string };
const specs: Spec[] = [
  { id: 'any', premises: ['X ⇒ W'], conclusion: 'Y⟦X⟧ ⇒ W' },
  { id: 'leafy', premises: ['Y⟦A ∘ A⟧ ⇒ W'], conclusion: 'Y⟦A⟧ ⇒ W' },
  { id: 'swap', premises: ['Y⟦Z ∘ X⟧ ⇒ W'], conclusion: 'Y⟦X ∘ Z⟧ ⇒ W' },
  { id: 'drop', premises: ['Y⟦X⟧ ⇒ W'], conclusion: 'Y⟦X ; Z⟧ ⇒ W' },
  { id: 'dropset', premises: ['Y⟦X⟧ ⇒ W'], conclusion: 'Y⟦X ∪ Z⟧ ⇒ W' },
  { id: 'both', premises: ['A ⇒ B'], conclusion: 'Y⟦A⟧ ⇒ Y⟦B⟧' },
  { id: 'ascii', premises: ['Y[[X]] ⇒ W'], conclusion: 'Y[[X ; …R]] ⇒ W' },
];
const calc: Calculus = mkCalculus(
  'struct-holes',
  sig,
  { fmt: 'struct', ctx: 'multiset' },
  specs.map(
    (s): RuleSchema => ({
      id: s.id,
      label: { unicode: s.id, latex: s.id },
      premises: (s.premises ?? []).map((t) => parsePremisePat(t, sig, popts)),
      conclusion: parseSequentPat(s.conclusion, sig, popts),
      conditions: [],
      role: 'operational',
    }),
  ),
);
const rule = (id: string): RuleSchema => {
  const x = calc.rules.get(id);
  if (x === undefined) throw new Error(id);
  return x;
};
const cands = (id: string, goal: Sequent): Candidate[] => [
  ...ruleCandidates(calc, rule(id), goal),
];
const ctxOf = (c: Candidate, name = 'Y'): StructCtx => {
  const v = c.subst.f.get(ctxBindingKey(name));
  if (!isStructCtx(v)) throw new Error('no context bound');
  return v;
};
const conclusionOf = (id: string, c: Candidate): Sequent =>
  instantiate(rule(id).conclusion, c.subst, sig, 'multiset');

// ---------------------------------------------------------------- plug and validation

describe('StructCtx: plug and validation', () => {
  it('plug rebuilds canonically (flattening and sorting around the hole)', () => {
    const c: StructCtx = { kind: 'node', op: 'sc', args: [L(r), HOLE] };
    expect(structKey(plug(ops, c, N('sc', L(q), L(p))))).toBe(structKey(N('sc', L(p), L(q), L(r))));
    expect(plug(ops, HOLE, L(p))).toEqual(L(p));
    const nested: StructCtx = { kind: 'node', op: 'star', args: [HOLE] };
    expect(structKey(plug(ops, nested, L(q)))).toBe(structKey(N('star', L(q))));
  });

  it('a context needs exactly one hole and declared operators with their arity', () => {
    expect(() => validateCtx(ops, L(p))).toThrow(/exactly one hole/);
    const two: StructCtx = { kind: 'node', op: 'comp', args: [HOLE, HOLE] };
    expect(() => validateCtx(ops, two)).toThrow(/exactly one hole/);
    expect(() => plug(ops, two, L(p))).toThrow();
    expect(() => validateCtx(ops, { kind: 'node', op: 'nope', args: [HOLE] })).toThrow(/Unknown/);
    expect(() => validateCtx(ops, { kind: 'node', op: 'comp', args: [HOLE] })).toThrow(/argument/);
    expect(() => validateCtx(ops, { kind: 'node', op: 'sc', args: [HOLE] })).not.toThrow();
    expect(holeCount(two)).toBe(2);
    expect(isStructCtx(two)).toBe(true);
    expect(isStructCtx({ kind: 'nope' })).toBe(false);
    expect(isStructCtx(null)).toBe(false);
  });
});

// ---------------------------------------------------------------- matching: positions

describe('Y⟦fill⟧: positions', () => {
  it('a bare structure variable enumerates every substructure, the root included', () => {
    const cs = cands('any', ss('p ∘ (q ∘ r) ⇒ s'));
    expect(cs).toHaveLength(5); // root, p, q∘r, q, r
    const root = cs.find((c) => ctxKey(ctxOf(c)) === ctxKey(HOLE));
    expect(root).toBeDefined();
    for (const c of cs) {
      expect(holeCount(ctxOf(c))).toBe(1);
      expect(c.premises).toHaveLength(1);
    }
    // a leaf goal: only the root
    expect(cands('any', ss('p ⇒ s'))).toHaveLength(1);
  });

  it('a leaf pattern fills only the leaves, in every place', () => {
    const cs = cands('leafy', ss('p ∘ (q ∘ r) ⇒ s'));
    expect(cs).toHaveLength(3);
    expect(cands('leafy', ss('(p ∘ q) ; I ⇒ s'))).toHaveLength(2);
  });

  it('a non-ac node matches in order, at any depth', () => {
    const cs = cands('swap', ss('p ∘ (q ∘ r) ⇒ s'));
    expect(keys(cs.map((c) => c.premises[0] as Sequent))).toEqual(
      keys([ss('(q ∘ r) ∘ p ⇒ s'), ss('p ∘ (r ∘ q) ⇒ s')]),
    );
  });

  it('with an ac node, X;Z matches sub-multisets and the context keeps the rest', () => {
    const cs = cands('drop', ss('p ; q ; r ⇒ s'));
    expect(cs).toHaveLength(6); // 3 pairs x 2 assignments; the whole node has arity 3: no match
    expect(keys(cs.map((c) => c.premises[0] as Sequent))).toEqual(
      keys(['p ; q', 'p ; r', 'q ; p', 'q ; r', 'r ; p', 'r ; q'].map((t) => ss(`${t} ⇒ s`))),
    );
    // the pair {p, q} leaves r in the context
    const withR = cs.filter((c) => ctxKey(ctxOf(c)) === ctxKey({ kind: 'node', op: 'sc', args: [L(r), HOLE] }));
    expect(withR).toHaveLength(2);
    // two children: the root is the only position (the pair is the whole node)
    const two = cands('drop', ss('p ; q ⇒ s'));
    expect(two).toHaveLength(2);
    for (const c of two) expect(ctxKey(ctxOf(c))).toBe(ctxKey(HOLE));
  });

  it('equal children do not duplicate candidates', () => {
    // {p,p} (one assignment) and {p,q} (two): 3, not the 6 of the three index pairs
    expect(cands('drop', ss('p ; p ; q ⇒ s'))).toHaveLength(3);
    // inside a node with equal children the position under one of them is listed once
    expect(cands('leafy', ss('(p ∘ q) ; (p ∘ q) ⇒ s'))).toHaveLength(2);
  });

  it('`rest` after the sub-multiset: the fill keeps the other children it names', () => {
    // fill X;…R over p;q;r: X = one child, R = the others of the chosen sub-multiset (size 2 only)
    const cs = cands('ascii', ss('p ; q ; r ⇒ s'));
    // positions: root (3 children: X=each, R = the other two) = 3; the 3 pairs: X in the pair, R = the other = 6
    expect(cs).toHaveLength(9);
    for (const c of cs) expect(equalSequent(conclusionOf('ascii', c), ss('p ; q ; r ⇒ s'))).toBe(true);
  });

  it('a set operator: partitions only, equal to the original once plugged', () => {
    const cs = cands('dropset', ss('p ∪ q ∪ r ⇒ s'));
    expect(cs).toHaveLength(6);
    for (const c of cs) expect(equalSequent(conclusionOf('dropset', c), ss('p ∪ q ∪ r ⇒ s'))).toBe(true);
    expect(cands('dropset', ss('p ∪ p ⇒ s'))).toHaveLength(0); // p ∪ p is p: a leaf
  });

  it('the same context name on both sides must bind the same context', () => {
    // Y⟦A⟧ ⇒ Y⟦B⟧ against (p ∘ q) ⇒ (r ∘ q): context ⟦⟧ ∘ q, A = p, B = r (and the whole sides: no leaf)
    const cs = cands('both', ss('p ∘ q ⇒ r ∘ q'));
    expect(cs).toHaveLength(1);
    expect(ctxKey(ctxOf(cs[0] as Candidate))).toBe(ctxKey({ kind: 'node', op: 'comp', args: [HOLE, L(q)] }));
    expect(show(cs[0]?.premises[0] as Sequent)).toBe('p ⇒ r');
    expect(cands('both', ss('p ∘ q ⇒ r ∘ p'))).toHaveLength(0);
    expect(cands('both', ss('p ⇒ q'))).toHaveLength(1); // the root context on both sides
  });
});

// ---------------------------------------------------------------- properties and kernel

describe('Y⟦fill⟧: match → instantiate → infer (properties)', () => {
  it('plug(match) = original, and the kernel accepts every candidate', () => {
    fc.assert(
      fc.property(seqArb, (g) => {
        for (const id of ['any', 'leafy', 'swap', 'drop', 'dropset', 'both', 'ascii']) {
          for (const cand of cands(id, g)) {
            expect(holeCount(ctxOf(cand))).toBe(1);
            expect(equalSequent(conclusionOf(id, cand), g)).toBe(true);
            const prems = cand.premises.map((x) => assume(calc, x));
            expect(equalSequent(infer(calc, id, cand.subst, prems).conclusion, g)).toBe(true);
          }
        }
      }),
      { numRuns: 150 },
    );
  });

  it('the context of the `any` rule plugged with its X gives back the left side', () => {
    fc.assert(
      fc.property(canonArb, (left) => {
        const g = structSeq(ops, left, L(q));
        const cs = cands('any', g);
        expect(cs.length).toBeGreaterThanOrEqual(1);
        for (const c of cs) {
          const x = c.subst.f.get('X');
          if (x === undefined || !isStruct(x) || holeCount(x) > 0) throw new Error('X');
          expect(structKey(plug(ops, ctxOf(c), x))).toBe(structKey(left));
        }
      }),
      { numRuns: 200 },
    );
  });

  it('every position of a goal is listed exactly once (no duplicated candidate)', () => {
    fc.assert(
      fc.property(seqArb, (g) => {
        for (const id of ['any', 'drop', 'swap']) {
          const ks = cands(id, g).map((c) => `${ctxKey(ctxOf(c))}|${sequentKey(c.premises[0] as Sequent)}`);
          expect(new Set(ks).size).toBe(ks.length);
        }
      }),
      { numRuns: 150 },
    );
  });
});

describe('regression: a set node whose canonical form collapses the premise lists each inference once', () => {
  // Counterexamples found by fast-check (seeds 423454377, 1143969419, -1446515265): `X ; Z`
  // against `p ; r` inside a `∪` gives X=p and X=r the same context and the same premise.
  const goals = [
    'p ∪ r ∪ (p ; p) ∪ (p ; r) ∪ I ⇒ (p ; p) ∘ p',
    'p ∪ q ∪ (¬p) ∪ (p ∘ q) ∪ (q ∘ r) ∪ (p ; q) ⇒ I',
    'p ∪ (¬p) ∪ (p ; p) ∪ (p ; ¬p) ⇒ I',
  ];
  for (const t of goals) {
    it(`no duplicated candidate for ${t}`, () => {
      const g = ss(t);
      for (const id of ['any', 'drop', 'swap', 'dropset']) {
        const ks = cands(id, g).map((c) => `${ctxKey(ctxOf(c))}|${sequentKey(c.premises[0] as Sequent)}`);
        expect(new Set(ks).size).toBe(ks.length);
      }
    });
  }

  it('the collapsed candidate is still offered once', () => {
    const cs = cands('drop', ss('p ∪ q ∪ (p ; q) ⇒ I'));
    // the pair p;q at the hole of the ∪, whichever way X and Z are chosen: one inference
    const holed = cs.filter((c) => ctxKey(ctxOf(c)) === ctxKey({ kind: 'node', op: 'cup', args: [L(p), L(q), HOLE] }));
    expect(holed).toHaveLength(1);
  });
});

describe('the kernel refuses a bad context', () => {
  const [cand] = cands('any', ss('p ∘ q ⇒ s'));
  if (cand === undefined) throw new Error('candidate');
  const withCtx = (c: unknown): Subst => ({
    ...cand.subst,
    f: new Map(cand.subst.f).set(ctxBindingKey('Y'), c as StructCtx),
  });
  const run = (s: Subst): void => {
    infer(calc, 'any', s, cand.premises.map((x) => assume(calc, x)));
  };
  it('accepts the honest substitution', () => {
    expect(() => run(cand.subst)).not.toThrow();
  });
  it('zero holes, two holes, an unknown operator, a wrong arity, a missing or foreign binding', () => {
    expect(() => run(withCtx(L(p)))).toThrow();
    expect(() => run(withCtx({ kind: 'node', op: 'comp', args: [HOLE, HOLE] }))).toThrow();
    expect(() => run(withCtx({ kind: 'node', op: 'nope', args: [HOLE] }))).toThrow();
    expect(() => run(withCtx({ kind: 'node', op: 'comp', args: [HOLE] }))).toThrow();
    expect(() => run(withCtx({ kind: 'oops' }))).toThrow();
    const f = new Map(cand.subst.f);
    f.delete(ctxBindingKey('Y'));
    expect(() => run({ ...cand.subst, f })).toThrow();
  });
  it('a context cannot stand in for a structure variable', () => {
    const f = new Map(cand.subst.f).set('X', { kind: 'node', op: 'star', args: [HOLE] } as unknown as Struct);
    expect(() => run({ ...cand.subst, f })).toThrow();
  });
});

// ---------------------------------------------------------------- parser

describe('Y⟦…⟧: syntax', () => {
  it('the ASCII alias Y[[…]] parses to the same pattern', () => {
    const a = parseSequentPat('Y⟦X ; Z⟧ ⇒ W', sig, popts);
    const b = parseSequentPat('Y[[X ; Z]] ⇒ W', sig, popts);
    expect(b).toEqual(a);
    expect(a.fmt === 'struct' && a.left).toMatchObject({ kind: 'ctx', name: 'Y' });
    // nested, next to other structures, with spaces
    const c = parseSequentPat('X ; Z⟦ Y⟦A⟧ ∘ I ⟧ ⇒ W', sig, popts);
    expect(c.fmt === 'struct' && c.left).toMatchObject({ kind: 'snode', op: 'sc' });
    expect(() => parseSequentPat('X[[ U[[A]] ]] ⇒ W', sig, popts)).not.toThrow();
  });

  it('errors: no `holes` option, concrete input, malformed brackets', () => {
    expect(() => parseSequentPat('Y⟦X⟧ ⇒ W', sig, { vars: true, struct: true })).toThrow(/holes/);
    expect(() => parseSequentPat('Y[[X]] ⇒ W', sig, { vars: true, struct: true })).toThrow(/holes/);
    expect(() => parseSequentPat('Y⟦p⟧ ⇒ q', sig, { vars: false, struct: true, holes: true })).toThrow(
      /concrete/,
    );
    expect(() => ss('Y⟦p⟧ ⇒ q')).toThrow();
    expect(() => ss('p ⇒ Y[[q]]')).toThrow();
    expect(() => parseSequentPat('Y⟦X ⇒ W', sig, popts)).toThrow();
    expect(() => parseSequentPat('Y⟦X⟧Z ⇒ W', sig, popts)).toThrow();
    expect(() => parseSequentPat('Y⟦⟧ ⇒ W', sig, popts)).toThrow();
  });

  it('a name used as context and as structure variable is an error', () => {
    expect(() => parseSequentPat('Y⟦Y⟧ ⇒ W', sig, popts)).toThrow(/both/);
    expect(() => parseSequentPat('Y⟦X⟧ ⇒ Y', sig, popts)).toThrow(/both/);
    const concl = parseSequentPat('Y⟦X⟧ ⇒ W', sig, popts);
    const prem = parsePremisePat('Y ⇒ W', sig, popts);
    expect(ctxNameClashes(concl, [prem])).toEqual(['Y']);
    expect(ctxNameClashes(concl, [parsePremisePat('Y⟦U⟧ ⇒ W', sig, popts)])).toEqual([]);
    expect(ctxNameClashes(concl, [])).toEqual([]);
  });
});

// ---------------------------------------------------------------- JSON

describe('Y⟦…⟧: JSON', () => {
  const reg = {
    hasLogic: (id: string) => id === calc.id,
    logic: () => ({ calculus: calc }),
  } as unknown as Registry;
  const proof = (() => {
    const [c] = cands('drop', ss('p ; q ; r ⇒ s'));
    if (c === undefined) throw new Error('candidate');
    return infer(calc, 'drop', c.subst, c.premises.map((x) => assume(calc, x)));
  })();
  const tamper = (f: (ctx: Record<string, unknown>) => void): unknown => {
    const j = JSON.parse(JSON.stringify(toJSON(proof))) as {
      proof: { subst: { f: Record<string, Record<string, unknown>> } };
    };
    const slot = j.proof.subst.f[ctxBindingKey('Y')];
    if (slot === undefined) throw new Error('no ctx in JSON');
    f(slot);
    return j;
  };

  it('a proof with a context in the substitution survives the round trip', () => {
    const j = JSON.parse(JSON.stringify(toJSON(proof)));
    expect(j.proof.subst.f[ctxBindingKey('Y')]).toBeDefined();
    const back = fromJSON(j, reg);
    expect(equalSequent(back.conclusion, proof.conclusion)).toBe(true);
    expect(back.subst === null ? null : ctxKey(ctxOfSubst(back.subst))).toBe(
      ctxKey(ctxOfSubst(proof.subst as Subst)),
    );
  });

  it('refuses contexts with zero or two holes, unknown operators and bad arities', () => {
    const hole = { kind: 'hole' };
    const pLeaf = { kind: 'leaf', f: { kind: 'atom', name: 'p' } };
    const bad = (f: (c: Record<string, unknown>) => void): void => {
      expect(() => fromJSON(tamper(f), reg)).toThrow();
    };
    bad((c) => {
      c['args'] = [pLeaf]; // zero holes
    });
    bad((c) => {
      c['args'] = [hole, hole]; // two holes
    });
    bad((c) => {
      c['op'] = 'nope'; // unknown operator
    });
    bad((c) => {
      c['kind'] = 'oops';
    });
    bad((c) => {
      c['op'] = 'star'; // arity 1 with two arguments
      c['args'] = [hole, pLeaf];
    });
    bad((c) => {
      c['args'] = [{ kind: 'leaf', f: { kind: 'atom' } }, hole]; // malformed leaf
    });
  });

  it('a context under an ordinary key is not accepted', () => {
    const j = JSON.parse(JSON.stringify(toJSON(proof))) as {
      proof: { subst: { f: Record<string, unknown> } };
    };
    j.proof.subst.f['X'] = { kind: 'node', op: 'star', args: [{ kind: 'hole' }] };
    expect(() => fromJSON(j, reg)).toThrow();
  });
});

function ctxOfSubst(s: Subst): StructCtx {
  const v = s.f.get(ctxBindingKey('Y'));
  if (!isStructCtx(v)) throw new Error('no context bound');
  return v;
}
