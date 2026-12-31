// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Validity of metainferential SCHEMAS (decision D21): every formula metavariable becomes a fresh
// atom, every context 0 or 1 fresh atoms (0 to 2 when it occurs on both sides of an arrow) and
// every sequent variable a generic inference; the schema is valid when all those instances are.
// The verdict is exact for local validity when every leaf of the standard uses one matrix and
// its designated set is upward closed, contains the top value and excludes the bottom value
// (a context then behaves like its minimum on the left and its maximum on the right). Otherwise
// the verdict has `exact: false` and random instances are searched as well. A counterexample is
// always genuine; only "valid" can be inexact.

import { instantiate } from '../rules/instantiate';
import { parseSequentPat } from '../rules/parsePattern';
import type { Item, SequentPat, Subst } from '../rules/types';
import { meta, two } from '../sequents/construct';
import type { Sequent } from '../sequents/types';
import { stdLeaves } from '../semantics/standard';
import type { Notion, SemLogic, Std, Valuation } from '../semantics/standard';
import { atom, app, cst } from '../syntax/formula';
import type { Formula, FormulaPat } from '../syntax/formula';
import type { Signature } from '../syntax/signature';
import { atLevel } from './levels';
import { check } from './validity';

export class SchemaError extends Error {}

export type SchemaVerdict = {
  readonly valid: boolean;
  /** true when `valid` is certain (always true for `valid: false`). */
  readonly exact: boolean;
  readonly instances: number;
  /** Which instances were considered (see `SchemaOptions.scope`). */
  readonly scope: 'all' | 'atomic';
  readonly counterexample?: { readonly instance: Sequent; readonly valuation?: Valuation };
};

export type SchemaOptions = {
  readonly notion?: Notion;
  /**
   * 'all' (default): instances with logical vocabulary count too. 'atomic': only instances whose
   * formulas are propositional letters, the reading of [PD23 Facts 6.4-6.5, pp. 73-74] for the hybrid
   * logics; there the verdict is exact under the D21 criterion without the single-matrix condition.
   */
  readonly scope?: 'all' | 'atomic';
  /** Random instances tried when the verdict is not exact. */
  readonly randomInstances?: number;
  readonly seed?: number;
  /** Cap on the number of generic instances. */
  readonly maxInstances?: number;
  /**
   * Substitutional validity [CERvR20 n. 8, p. 1063]: the letters of the schema (formula variables, formula
   * contexts and the formulas of the objects of level 0) are replaced by the formulas of the pool, in every
   * combination, instead of by fresh atoms. With the `global` notion this is the «global-substitutional»
   * validity. The verdict `valid` is exact only when [CERvR20 Thm. 1, p. 1065] applies: the standard is ST at
   * every level over a three-valued matrix and the pool holds the three constants `⊤`, `½` (λ) and `⊥`;
   * otherwise it is inexact (the counterexamples are always genuine).
   */
  readonly pool?: readonly Formula[];
};

// ------------------------------------------------------------------ variables

type Occ = { left: boolean; right: boolean };
type Vars = {
  readonly fvars: Set<string>;
  readonly fctx: Map<string, Occ>; // formula contexts, with the sides they occur on
  readonly mctx: Map<string, number>; // contexts of inferences, with the level of their elements
  readonly svars: Map<string, number>; // sequent variables, with their level
};

function collectFormula(p: FormulaPat, v: Vars): void {
  if (p.kind === 'fvar') v.fvars.add(p.name);
  else if (p.kind === 'app') p.args.forEach((a) => collectFormula(a, v));
  else if (p.kind === 'dual') collectFormula(p.arg, v);
  else if (p.kind === 'quant') collectFormula(p.body, v);
}

function collect(p: SequentPat, v: Vars): void {
  const side = (items: readonly Item<FormulaPat>[], which: 'left' | 'right'): void => {
    for (const it of items) {
      if (it.kind === 'cvar') {
        const o = v.fctx.get(it.name) ?? { left: false, right: false };
        o[which] = true;
        v.fctx.set(it.name, o);
      } else if (it.kind === 'one' || it.kind === 'copies') collectFormula(it.pat, v);
      else if (it.kind === 'mapped') {
        throw new SchemaError(`Mapped items (${it.op} ${it.name}) are not supported in schemas`);
      } else throw new SchemaError('Labelled items are not supported in schemas');
    }
  };
  switch (p.fmt) {
    case 'two':
      side(p.left, 'left');
      side(p.right, 'right');
      return;
    case 'meta':
      for (const it of [...p.premises, ...p.conclusions]) {
        if (it.kind === 'cvar') v.mctx.set(it.name, p.level - 1);
        else if (it.kind === 'one' || it.kind === 'copies') {
          if (it.pat.fmt === 'svar') v.svars.set(it.pat.name, p.level - 1);
          else collect(it.pat, v);
        } else if (it.kind === 'mapped') {
          throw new SchemaError(`Mapped items (${it.op} ${it.name}) are not supported in schemas`);
        } else throw new SchemaError('Labelled items are not supported in schemas');
      }
      return;
    default:
      throw new SchemaError(`Schemas over '${p.fmt}' sequents are not supported`);
  }
}

// ------------------------------------------------------------------ pool (substitutional validity)

function* poolSubsts(v: Vars, pool: readonly Formula[], cap: number): Generator<Subst> {
  const pools: Pools = { next: 0 };
  const names: string[] = [];
  const options: (readonly (Formula | readonly Formula[] | readonly Sequent[] | Sequent)[])[] = [];
  const kinds: ('f' | 'c' | 's')[] = [];
  const pairs = pool.flatMap((x, i) => pool.slice(i).map((y): readonly Formula[] => [x, y]));
  for (const name of [...v.fvars].sort()) {
    names.push(name);
    kinds.push('f');
    options.push(pool);
  }
  for (const [name, occ] of [...v.fctx].sort(([a], [b]) => (a < b ? -1 : 1))) {
    names.push(name);
    kinds.push('c');
    options.push([
      [],
      ...pool.map((x): readonly Formula[] => [x]),
      ...(occ.left && occ.right ? pairs : []),
    ]);
  }
  for (const [name, k] of [...v.mctx].sort(([a], [b]) => (a < b ? -1 : 1))) {
    names.push(name);
    kinds.push('c');
    options.push([
      [],
      ...(k === 0
        ? levelZero(pool).map((o): readonly Sequent[] => [o])
        : [[genericObject(k, pools)]]),
    ]);
  }
  for (const [name, k] of [...v.svars].sort(([a], [b]) => (a < b ? -1 : 1))) {
    names.push(name);
    kinds.push('s');
    options.push(k === 0 ? levelZero(pool) : [genericObject(k, pools)]);
  }
  const sizes = options.map((o) => o.length);
  let count = 0;
  for (const choice of product(sizes.map((n) => Array.from({ length: n }, (_, i) => i)))) {
    if (count++ >= cap) return;
    const f = new Map<string, Formula | Sequent>();
    const c = new Map<string, readonly (Formula | Sequent)[]>();
    names.forEach((n, i) => {
      const o = options[i]?.[choice[i] ?? 0];
      if (o === undefined) return;
      if (kinds[i] === 'c') c.set(n, o as readonly (Formula | Sequent)[]);
      else f.set(n, o as Formula | Sequent);
    });
    yield { f, c, l: new Map() };
  }
}

/** The inferences with at most one formula of the pool on each side. */
function levelZero(pool: readonly Formula[]): Sequent[] {
  const side = [[] as readonly Formula[], ...pool.map((x): readonly Formula[] => [x])];
  return side.flatMap((l) => side.map((r) => two('set', l, r)));
}

/**
 * The exactness condition of the Theorem 1 of CERvR20 (p. 1065): every standard of the level is the pair
 * (strict, tolerant) over one three-valued matrix (ST at every level) and the pool has the constants of
 * the three values, so that the substitutions of the proof (each letter by the constant of its value)
 * are among the instances.
 */
function exactForPool(logic: SemLogic, level: number, pool: readonly Formula[]): boolean {
  if (
    logic.space !== undefined &&
    (logic.space.base !== 'atoms' || logic.space.fixpoint !== undefined)
  ) {
    return false;
  }
  const std = atLevel(logic.std, level);
  const isST = (s: Std): boolean => {
    if (s.kind === 'leaf') return false;
    if (s.prem.kind === 'leaf' && s.conc.kind === 'leaf') {
      const size = s.prem.matrix.domain.length;
      const top = size - 1;
      const strict = s.prem.designated.size === 1 && s.prem.designated.has(top);
      const tolerant =
        s.conc.designated.size === 2 &&
        s.conc.designated.has(top) &&
        s.conc.designated.has(top - 1);
      return size === 3 && s.conc.matrix === s.prem.matrix && strict && tolerant;
    }
    return s.prem.kind === 'pair' && s.conc.kind === 'pair' && isST(s.prem) && isST(s.conc);
  };
  const has = (id: string): boolean => pool.some((f) => f.kind === 'const' && f.id === id);
  return isST(std) && has('top') && has('half') && has('bot');
}

// ------------------------------------------------------------------ instances

type Pools = { next: number };
const fresh = (pools: Pools): Formula => atom(`a${pools.next++}`);

/** A generic object of level k: x ⇒ y for k = 0, otherwise [g] ⇒ₖ [g'] (fresh atoms). */
function genericObject(k: number, pools: Pools): Sequent {
  if (k === 0) return two('set', [fresh(pools)], [fresh(pools)]);
  return meta(k, false, [genericObject(k - 1, pools)], [genericObject(k - 1, pools)]);
}

function* product<T>(lists: readonly (readonly T[])[]): Generator<T[]> {
  if (lists.length === 0) {
    yield [];
    return;
  }
  const [head = [], ...rest] = lists;
  for (const h of head) for (const t of product(rest)) yield [h, ...t];
}

function* genericSubsts(v: Vars, cap: number): Generator<Subst> {
  const pools: Pools = { next: 0 };
  const f = new Map<string, Formula>();
  for (const name of [...v.fvars].sort()) f.set(name, fresh(pools));
  // options per variable
  const names: string[] = [];
  const options: (readonly (readonly (Formula | Sequent)[])[])[] = [];
  const kinds: ('c' | 's')[] = [];
  for (const [name, occ] of [...v.fctx].sort(([a], [b]) => (a < b ? -1 : 1))) {
    const x = fresh(pools);
    const y = fresh(pools);
    names.push(name);
    kinds.push('c');
    options.push(occ.left && occ.right ? [[], [x], [x, y]] : [[], [x]]);
  }
  for (const [name] of [...v.mctx].sort(([a], [b]) => (a < b ? -1 : 1))) {
    names.push(name);
    kinds.push('c');
    options.push([[], [genericObject(v.mctx.get(name) ?? 0, pools)]]);
  }
  const svNames = [...v.svars.keys()].sort();
  const svOptions: Sequent[][] = svNames.map((name) => {
    const k = v.svars.get(name) ?? 0;
    if (k === 0) {
      const x = fresh(pools);
      const y = fresh(pools);
      return [two('set', [], []), two('set', [x], []), two('set', [], [y]), two('set', [x], [y])];
    }
    return [genericObject(k, pools)];
  });
  let count = 0;
  for (const choice of product([
    ...options.map((o) => o.map((_, i) => i)),
    ...svOptions.map((o) => o.map((_, i) => i)),
  ])) {
    if (count++ >= cap) return;
    const c = new Map<string, readonly (Formula | Sequent)[]>();
    names.forEach((n, i) => c.set(n, options[i]?.[choice[i] ?? 0] ?? []));
    const fAll = new Map<string, Formula | Sequent>(f);
    svNames.forEach((n, j) => {
      const o = svOptions[j]?.[choice[names.length + j] ?? 0];
      if (o !== undefined) fAll.set(n, o);
    });
    yield { f: fAll, c, l: new Map() };
  }
}

/** mulberry32: a small deterministic PRNG. */
function prng(seed: number): () => number {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function randomFormula(sig: Signature, rnd: () => number, depth: number): Formula {
  const letters = ['p', 'q', 'r'];
  const pick = <T>(xs: readonly T[]): T => xs[Math.floor(rnd() * xs.length)] as T;
  const ops = [...sig.connectives.values()].filter(
    (d) => d.arity > 0 && sig.abbreviations.get(d.id) === undefined,
  );
  const consts = [...sig.connectives.values()].filter((d) => d.arity === 0);
  if (depth === 0 || rnd() < 0.35 || ops.length === 0) {
    if (consts.length > 0 && rnd() < 0.15) return cst(pick(consts).id);
    return atom(pick(letters));
  }
  const d = pick(ops);
  return app(d.id, ...Array.from({ length: d.arity }, () => randomFormula(sig, rnd, depth - 1)));
}

function randomSubst(v: Vars, sig: Signature, rnd: () => number): Subst {
  const f = new Map<string, Formula | Sequent>();
  for (const n of v.fvars) f.set(n, randomFormula(sig, rnd, 2));
  const c = new Map<string, readonly (Formula | Sequent)[]>();
  const size = (): number => Math.floor(rnd() * 3);
  for (const n of v.fctx.keys()) {
    c.set(
      n,
      Array.from({ length: size() }, () => randomFormula(sig, rnd, 2)),
    );
  }
  const pools: Pools = { next: 100 };
  for (const [n, k] of v.mctx) c.set(n, rnd() < 0.5 ? [] : [genericObject(k, pools)]);
  for (const [n, k] of v.svars) {
    f.set(
      n,
      k === 0
        ? two(
            'set',
            Array.from({ length: size() }, () => randomFormula(sig, rnd, 2)),
            Array.from({ length: size() }, () => randomFormula(sig, rnd, 2)),
          )
        : genericObject(k, pools),
    );
  }
  return { f, c, l: new Map() };
}

// ------------------------------------------------------------------ exactness

/** The condition of D21 on the standard that evaluates the schema's level. */
export function exactForLocal(
  logic: SemLogic,
  level: number,
  scope: 'all' | 'atomic' = 'all',
): boolean {
  // the D21 argument orders the values and lets an atom stand for any formula: it does not hold
  // when a space of legal or uniform valuations decides the value of each compound formula
  if (logic.space !== undefined && logic.space.base !== 'atoms') return false;
  const leaves = stdLeaves(atLevel(logic.std, level));
  const first = leaves[0];
  if (first === undefined) return false;
  const size = first.matrix.domain.length;
  return leaves.every((l) => {
    if (scope === 'all' && l.matrix !== first.matrix) return false;
    const d = l.designated;
    if (!d.has(size - 1) || d.has(0)) return false;
    return [...d].every((x) => x + 1 >= size || d.has(x + 1));
  });
}

// ------------------------------------------------------------------ main entry

/** Is the schema (a pattern text) valid in `logic`? */
export function checkSchema(
  logic: SemLogic,
  pattern: string | SequentPat,
  opts: SchemaOptions = {},
): SchemaVerdict {
  const sig = logic.signature;
  const pat = typeof pattern === 'string' ? parseSequentPat(pattern, sig, { vars: true }) : pattern;
  if (pat.fmt !== 'meta') throw new SchemaError('A schema must be a metainference pattern');
  const notion = opts.notion ?? { kind: 'local' };
  const scope = opts.scope ?? 'all';
  const vars: Vars = { fvars: new Set(), fctx: new Map(), mctx: new Map(), svars: new Map() };
  collect(pat, vars);

  let instances = 0;
  const run = (s: Subst): { instance: Sequent; valuation?: Valuation } | null => {
    const instance = instantiate(pat, s, sig, 'set');
    instances++;
    const verdict = check(logic, instance, notion);
    if (verdict.valid) return null;
    const ce = verdict.counterexample;
    return ce.kind === 'valuation' || ce.kind === 'global'
      ? { instance, valuation: ce.v }
      : { instance };
  };

  const pool = opts.pool;
  const substs =
    pool !== undefined
      ? poolSubsts(vars, pool, opts.maxInstances ?? 20000)
      : genericSubsts(vars, opts.maxInstances ?? 20000);
  for (const s of substs) {
    const bad = run(s);
    if (bad !== null) return { valid: false, exact: true, instances, scope, counterexample: bad };
  }
  const exact =
    pool !== undefined
      ? notion.kind === 'global' && exactForPool(logic, pat.level, pool)
      : notion.kind === 'local' && exactForLocal(logic, pat.level, scope);
  if (!exact && scope === 'all') {
    const rnd = prng(opts.seed ?? 20260216);
    const n = opts.randomInstances ?? 300;
    for (let i = 0; i < n; i++) {
      const bad = run(randomSubst(vars, sig, rnd));
      if (bad !== null) return { valid: false, exact: true, instances, scope, counterexample: bad };
    }
  }
  return { valid: true, exact, instances, scope };
}

/** `n` pseudo-random instances of a schema (formulas of depth <= 2 over p, q, r), for cross-checks. */
export function randomInstances(
  logic: SemLogic,
  pattern: string,
  n: number,
  seed = 20260216,
): Sequent[] {
  const sig = logic.signature;
  const pat = parseSequentPat(pattern, sig, { vars: true });
  if (pat.fmt !== 'meta') throw new SchemaError('A schema must be a metainference pattern');
  const vars: Vars = { fvars: new Set(), fctx: new Map(), mctx: new Map(), svars: new Map() };
  collect(pat, vars);
  const rnd = prng(seed);
  return Array.from({ length: n }, () => instantiate(pat, randomSubst(vars, sig, rnd), sig, 'set'));
}
