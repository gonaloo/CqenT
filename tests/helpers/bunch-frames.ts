// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Fixtures of the ternary-frame tests (P5.4d): the catalogue of docs/fichas/marcos-ternarios.md
// §7.1, the structural rules of the Table 2.4 of Res99 written as in-memory `RuleSchema`s with the
// names of the table (the real `bn-*` logics are P5.4b), and a tiny signature of bunches.

import type { CatalogueFrame } from '../../core/search/frame-search';
import type { RuleSchema, StructPat } from '../../core/rules/types';
import type { TernarySpec, TernarySyntax } from '../../core/semantics/ternary';
import { leaf, node } from '../../core/sequents/struct';
import type { Struct } from '../../core/sequents/struct';
import type { StructSequent } from '../../core/sequents/types';
import { app, atom, cst } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { makeSignature } from '../../core/syntax/signature';
import type { ConnectiveDecl, StructOpSpec } from '../../core/syntax/signature';

// ------------------------------------------------------------------ signature

const decl = (id: string, arity: number, unicode: string, latex: string): ConnectiveDecl => ({
  id,
  arity,
  fixity: arity === 0 ? 'prefix' : 'infixr',
  prec: arity === 0 ? 0 : 20,
  unicode,
  aliases: [],
  latex,
});

const OPS: StructOpSpec[] = [
  { id: 'zero', arity: 0, unicode: '0', latex: '0', fixity: 'nullary', prec: 0 },
  { id: 'semi', arity: 2, unicode: ';', latex: ';', fixity: 'infixl', prec: 1 },
  { id: 'comma', arity: 2, unicode: ',', latex: ',', fixity: 'infixl', prec: 2, ac: 'multiset' },
];

export const BUNCH_SIG = makeSignature(
  [
    decl('imp', 2, '→', '\\to'),
    decl('lpm', 2, '←', '\\leftarrow'),
    decl('fuse', 2, '∘', '\\circ'),
    decl('and', 2, '∧', '\\wedge'),
    decl('or', 2, '∨', '\\vee'),
    decl('t', 0, 't', 't'),
    decl('top', 0, '⊤', '\\top'),
    decl('bot', 0, '⊥', '\\bot'),
  ],
  { structOps: OPS },
);

export const SYN: TernarySyntax = {
  seq: 'semi',
  comma: 'comma',
  unit: 'zero',
  imp: 'imp',
  lpm: 'lpm',
  fuse: 'fuse',
  and: 'and',
  or: 'or',
  t: 't',
  top: 'top',
  bot: 'bot',
};

// ------------------------------------------------------------------ formulas and sequents

export const A = atom('A');
export const B = atom('B');
export const C = atom('C');
export const imp = (x: Formula, y: Formula): Formula => app('imp', x, y);
export const fuse = (x: Formula, y: Formula): Formula => app('fuse', x, y);
export const T = cst('t');

const ops = BUNCH_SIG.structOps;
export const L = (f: Formula): Struct => leaf(f);
export const semi = (x: Struct, y: Struct): Struct => node(ops, 'semi', [x, y]);
export const comma = (x: Struct, y: Struct): Struct => node(ops, 'comma', [x, y]);
export const zero: Struct = node(ops, 'zero', []);

/** `X ⇒ F` with a bunch on the left. */
export const seqOf = (left: Struct, right: Formula): StructSequent => ({
  fmt: 'struct',
  left,
  right: leaf(right),
});
/** `F ⇒ G` with formulas. */
export const seqFF = (l: Formula, r: Formula): StructSequent => seqOf(leaf(l), r);

// ------------------------------------------------------------------ structural rules (Table 2.4 names)

const sv = (name: string): StructPat => ({ kind: 'svar', name });
const sq = (a: StructPat, b: StructPat): StructPat => ({ kind: 'snode', op: 'semi', args: [a, b] });
const un: StructPat = { kind: 'snode', op: 'zero', args: [] };
const X = sv('X');
const Y = sv('Y');
const Z = sv('Z');
const succ: StructPat = { kind: 'sleaf', pat: { kind: 'fvar', name: 'A' } };

/** The rule `L ⇐ R`: from `W⟦L⟧ ⇒ A` to `W⟦R⟧ ⇒ A` (context variable `W`, the other ones are X, Y, Z). */
function rule(id: string, l: StructPat, r: StructPat): RuleSchema {
  const ctx = (fill: StructPat): StructPat => ({ kind: 'ctx', name: 'W', fill });
  return {
    id,
    label: { unicode: id, latex: id },
    premises: [{ fmt: 'struct', left: ctx(l), right: succ }],
    conclusion: { fmt: 'struct', left: ctx(r), right: succ },
    conditions: [],
    role: 'structural',
    structural: { kind: 'other' },
  };
}

/** Res99 Table 2.4 (pp. 24-25, 31-32), rules `L ⇐ R` of `docs/fichas/bunches.md` §4.3. */
export const RULES: Readonly<Record<string, RuleSchema>> = {
  B: rule('B', sq(X, sq(Y, Z)), sq(sq(X, Y), Z)),
  "B'": rule("B'", sq(X, sq(Y, Z)), sq(sq(Y, X), Z)),
  Bc: rule('Bc', sq(sq(X, Y), Z), sq(X, sq(Y, Z))),
  C: rule('C', sq(sq(X, Y), Z), sq(sq(X, Z), Y)),
  CI: rule('CI', sq(X, Y), sq(Y, X)),
  W: rule('W', sq(sq(X, Y), Y), sq(X, Y)),
  WI: rule('WI', sq(X, X), X),
  M: rule('M', X, sq(X, X)),
  K: rule('K', X, sq(X, Y)),
  "K'": rule("K'", X, sq(Y, X)),
  // Push and Pop (§5.3 [D]): left/right, push = X ⇐ 0;X / X ⇐ X;0, pop = 0;X ⇐ X / X;0 ⇐ X
  lPu: rule('lPu', X, sq(un, X)),
  lPo: rule('lPo', sq(un, X), X),
  rPu: rule('rPu', X, sq(X, un)),
  rPo: rule('rPo', sq(X, un), X),
};

export const rulesOf = (...ids: string[]): RuleSchema[] =>
  ids.map((i) => {
    const r = RULES[i];
    if (r === undefined) throw new Error(`no rule ${i}`);
    return r;
  });

/** Structural rules of the logics of Res99 Table 2.4 (ficha marcos-ternarios §5.4; `lP` = lPu + lPo). */
export const LOGIC_RULES: Readonly<Record<string, readonly string[]>> = {
  'bn-bsub': [],
  'bn-dbsub': [],
  'bn-l': ['B', 'Bc'],
  'bn-li': ['B', 'Bc', 'lPu', 'lPo', 'rPu', 'rPo'],
  'bn-tw': ['B', "B'", 'lPu', 'lPo'],
  'bn-t': ['B', "B'", 'lPu', 'lPo', 'W'],
  'bn-e': ['B', "B'", 'lPu', 'lPo', 'rPu', 'W'],
  'bn-r': ['B', 'C', 'W'],
  'bn-rm': ['B', 'C', 'W', 'M'],
  'bn-mall': ['B', 'C'],
  'bn-bck': ['B', 'C', 'K'],
  'bn-j': ['B', 'C', 'W', 'K'],
  'bn-min': ['B', 'C', 'W', 'K'],
};
export const logicRules = (id: string): RuleSchema[] => rulesOf(...(LOGIC_RULES[id] ?? []));

// ------------------------------------------------------------------ the catalogue (ficha §7.1)

type Tri = [string, string, string];

/** The triples (x, y, z) of `points` with `pred(x, y, z)`. */
const triples = (points: readonly string[], pred: (x: string, y: string, z: string) => boolean): Tri[] =>
  points.flatMap((x) =>
    points.flatMap((y) => points.filter((z) => pred(x, y, z)).map((z): Tri => [x, y, z])),
  );

const M3_PTS = ['1', 'a', '0'] as const;
// the monoid of M3: 1 neutral, a·a = 0, 0 absorbing; the order is 1 ⊑ a ⊑ 0
const m3rank = (p: string): number => M3_PTS.indexOf(p as (typeof M3_PTS)[number]);
const m3prod = (x: string, y: string): string =>
  x === '1' ? y : y === '1' ? x : '0';

export const FRAMES: Readonly<Record<string, TernarySpec>> = {
  'F-tres': { points: ['a', 'b', 'c'], r: [['a', 'b', 'c']], t: [] },
  'F-cinco': {
    points: ['x', 'y', 'z', 'u', 'v'],
    r: [
      ['x', 'y', 'z'],
      ['z', 'u', 'v'],
    ],
    t: [],
  },
  LZ: {
    points: ['a', 'b'],
    r: [
      ['a', 'a', 'a'],
      ['a', 'b', 'a'],
      ['b', 'a', 'b'],
      ['b', 'b', 'b'],
    ],
    t: [],
  },
  NC: {
    points: ['e', 'a'],
    r: [
      ['e', 'e', 'e'],
      ['e', 'a', 'a'],
      ['a', 'a', 'a'],
    ],
    t: ['e'],
  },
  PM2: {
    points: ['e', 'a'],
    r: [
      ['e', 'e', 'e'],
      ['e', 'a', 'a'],
      ['a', 'e', 'a'],
    ],
    t: ['e'],
  },
  SL: {
    points: ['e', 'a'],
    r: [
      ['e', 'e', 'e'],
      ['e', 'a', 'a'],
      ['a', 'e', 'a'],
      ['a', 'a', 'a'],
    ],
    t: ['e'],
  },
  NIL: {
    points: ['a', 'b'],
    r: [
      ['a', 'a', 'b'],
      ['a', 'b', 'b'],
      ['b', 'a', 'b'],
      ['b', 'b', 'b'],
    ],
    t: [],
  },
  M3: {
    points: [...M3_PTS],
    order: [
      ['1', 'a'],
      ['a', '0'],
    ],
    r: triples(M3_PTS, (x, y, z) => m3rank(m3prod(x, y)) <= m3rank(z)),
    t: [...M3_PTS],
  },
  KJ: {
    points: ['p0', 'p1'],
    order: [['p0', 'p1']],
    r: triples(['p0', 'p1'], (x, y, z) => (x === 'p0' || z === 'p1') && (y === 'p0' || z === 'p1')),
    t: ['p0', 'p1'],
  },
};

export const CATALOGUE: readonly CatalogueFrame[] = Object.entries(FRAMES).map(([id, spec]) => ({
  id,
  spec,
}));

/** Ficha §7.1, columns «Apto para» and «No cumple» (rules by id of `RULES`; lP = lPu + lPo). */
export const FIT_TABLE: Readonly<Record<string, { fits: string[]; fails: string[] }>> = {
  LZ: { fits: ['B', 'Bc', 'C', 'W', 'WI', 'M', 'K'], fails: ['CI', "B'", "K'"] },
  NC: { fits: ['B', "B'", 'W', 'WI', 'M', 'lPu', 'lPo', 'rPu'], fails: ['Bc', 'C', 'CI', 'K', 'rPo'] },
  PM2: {
    fits: ['B', "B'", 'Bc', 'C', 'CI', 'M', 'lPu', 'lPo', 'rPu', 'rPo'],
    fails: ['W', 'WI', 'K', "K'"],
  },
  SL: {
    fits: ['B', "B'", 'Bc', 'C', 'CI', 'W', 'WI', 'M', 'lPu', 'lPo', 'rPu', 'rPo'],
    fails: ['K', "K'"],
  },
  NIL: { fits: ['B', 'Bc', 'C', 'W', "B'", 'CI'], fails: ['WI', 'M', 'K'] },
  M3: {
    fits: ['B', "B'", 'Bc', 'C', 'CI', 'M', 'K', "K'", 'lPu', 'lPo', 'rPu', 'rPo'],
    fails: ['W', 'WI'],
  },
  KJ: {
    fits: ['B', "B'", 'Bc', 'C', 'CI', 'W', 'WI', 'M', 'K', "K'", 'lPu', 'lPo', 'rPu', 'rPo'],
    fails: [],
  },
};
