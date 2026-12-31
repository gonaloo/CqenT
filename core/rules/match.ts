// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Backward application of rule schemas: one-way matching of a rule's conclusion against a
// goal sequent. This module only *proposes* substitutions; the kernel checks them.
// Supported goal formats: two-sided, antisequent, one-sided, three-sided, labelled (items
// `l:A`, inferences with label trees, label variables and bars) and metasequents of any level
// (premises and conclusions are sets of nested sequents, matched recursively).

import { anti, one, three, two } from '../sequents/construct';
import { infKey, litemKey, sequentKey } from '../sequents/equal';
import {
  ctxBindingKey,
  ctxKey,
  HOLE,
  holeCount,
  isStruct,
  isStructCtx,
  node,
  structKey,
} from '../sequents/struct';
import type { Struct, StructCtx } from '../sequents/struct';
import { formatViolation } from '../sequents/format';
import { barLabel, equalLabels } from '../sequents/labels';
import type { ContextKind, Inf, Label, LItem, Sequent, TwoSequent } from '../sequents/types';
import { app, isFormula, isTerm } from '../syntax/formula';
import type { Formula, FormulaPat, Term, TermPat } from '../syntax/formula';
import { denotation, dualize, formulaKey, termKey } from '../syntax/formulas';
import { freeVars, substFormula } from '../syntax/quant';
import type { Signature } from '../syntax/signature';
import { checkCondition, ConditionError } from './conditions';
import { instantiate, instantiatePremises, InstantiationError } from './instantiate';
import { emptyVars, premiseVars } from './patterns';
import type {
  Calculus,
  InfPat,
  Item,
  LabelPat,
  LItemPat,
  RuleSchema,
  SequentPat,
  StructPat,
  Subst,
} from './types';

export class MatchError extends Error {}

// ------------------------------------------------------------------ values and environments

type Val = Formula | LItem | Inf | Sequent | Struct;
// what a formula, sequent, term or context variable holds (a context under `ctxBindingKey`)
type FVal = Formula | Inf | Sequent | Term | Struct | StructCtx;

type Env = {
  readonly f: ReadonlyMap<string, FVal>;
  readonly c: ReadonlyMap<string, readonly Val[]>;
  readonly l: ReadonlyMap<string, Label>;
  /** Bound-variable metavariables (`Subst.v`). */
  readonly v?: ReadonlyMap<string, string>;
};

const emptyEnv: Env = { f: new Map(), c: new Map(), l: new Map() };

function valKey(x: Val | Term | StructCtx): string {
  if (isStructCtx(x) && holeCount(x) > 0) return ctxKey(x);
  const v = x as Val | Term; // not a context with a hole
  if (isStruct(v)) return structKey(v);
  if (isTerm(v)) return termKey(v);
  if ('fmt' in v) return sequentKey(v);
  if ('label' in v && 'body' in v) return litemKey(v);
  if (v.kind === 'inf') return infKey(v);
  return formulaKey(v);
}

const withC = (env: Env, name: string, xs: readonly Val[]): Env => ({
  ...env,
  c: new Map(env.c).set(name, xs),
});

const withV = (env: Env, name: string, variable: string): Env => ({
  ...env,
  v: new Map(env.v).set(name, variable),
});

function bindF(env: Env, name: string, v: FVal): Env | null {
  const b = env.f.get(name);
  if (b !== undefined) return valKey(b) === valKey(v) ? env : null;
  return { ...env, f: new Map(env.f).set(name, v) };
}

// ------------------------------------------------------------------ matching of objects

/** Match a term pattern against a term. */
function matchTerm(pat: TermPat, t: Term, env: Env, sig: Signature): readonly Env[] {
  switch (pat.kind) {
    case 'name':
      return t.kind === 'name' && t.id === pat.id ? [env] : [];
    case 'quote':
      return t.kind === 'quote' ? matchFormula(pat.body, t.body, env, sig) : [];
    case 'tvar': {
      const r = bindF(env, pat.name, t);
      return r === null ? [] : [r];
    }
    case 'var': {
      // a variable named like a bound-variable metavariable stands for its binding
      const want = env.v?.get(pat.name) ?? pat.name;
      return t.kind === 'var' && t.name === want ? [env] : [];
    }
    case 'fn': {
      if (t.kind !== 'fn' || t.op !== pat.op || t.args.length !== pat.args.length) return [];
      let es: readonly Env[] = [env];
      for (let i = 0; i < pat.args.length && es.length > 0; i++) {
        const p = pat.args[i] as TermPat;
        const a = t.args[i] as Term;
        es = es.flatMap((e) => matchTerm(p, a, e, sig));
      }
      return es;
    }
  }
}

/**
 * `den(t)` against a formula, in both directions: with `t` bound (or a name, or a quotation)
 * the denotation is computed and compared; with `t` unbound every name whose denotation is `f`
 * is a solution, and so is the quotation of `f` itself.
 */
function matchDen(term: TermPat, f: Formula, env: Env, sig: Signature): readonly Env[] {
  if (term.kind === 'quote') return matchFormula(term.body, f, env, sig);
  if (term.kind === 'name') {
    const d = sig.names.get(term.id);
    return d !== undefined && formulaKey(d) === formulaKey(f) ? [env] : [];
  }
  if (term.kind !== 'tvar') return []; // a variable or a function term denotes no formula
  const bound = env.f.get(term.name);
  if (bound !== undefined) {
    if (!('kind' in bound) || (bound.kind !== 'name' && bound.kind !== 'quote')) return [];
    let d: Formula;
    try {
      d = denotation(bound, sig);
    } catch {
      return [];
    }
    return formulaKey(d) === formulaKey(f) ? [env] : [];
  }
  const out: Env[] = [];
  const key = formulaKey(f);
  for (const [id, d] of sig.names) {
    if (formulaKey(d) !== key) continue;
    const e = bindF(env, term.name, { kind: 'name', id });
    if (e !== null) out.push(e);
  }
  const q = bindF(env, term.name, { kind: 'quote', body: f });
  if (q !== null) out.push(q);
  return out;
}

/**
 * The body of the quantified formula `f` with its bound variable renamed to `to`; null when `to`
 * is free in the body (renaming would capture it: the formulas are not alpha-equivalent that way).
 */
function renameBound(f: Extract<Formula, { kind: 'quant' }>, to: string): Formula | null {
  if (f.v === to) return f.body;
  if (freeVars(f.body).has(to)) return null;
  return substFormula(f.body, f.v, { kind: 'var', name: to });
}

/** Every way of matching `pat` against `f` (empty: no match). */
function matchFormula(pat: FormulaPat, f: Formula, env: Env, sig: Signature): readonly Env[] {
  const all = <A, B>(
    ps: readonly A[],
    xs: readonly B[],
    one: (p: A, x: B, e: Env) => readonly Env[],
  ): readonly Env[] => {
    if (ps.length !== xs.length) return [];
    let es: readonly Env[] = [env];
    for (let i = 0; i < ps.length && es.length > 0; i++) {
      const p = ps[i] as A;
      const x = xs[i] as B;
      es = es.flatMap((e) => one(p, x, e));
    }
    return es;
  };
  switch (pat.kind) {
    case 'atom':
      return f.kind === 'atom' && f.name === pat.name ? [env] : [];
    case 'const':
      return f.kind === 'const' && f.id === pat.id ? [env] : [];
    case 'fvar': {
      const r = bindF(env, pat.name, f);
      return r === null ? [] : [r];
    }
    case 'dual': {
      let d: Formula;
      try {
        d = dualize(f, sig);
      } catch {
        return [];
      }
      return matchFormula(pat.arg, d, env, sig);
    }
    case 'app':
      if (f.kind !== 'app' || f.op !== pat.op) return [];
      return all(pat.args, f.args, (p, a, e) => matchFormula(p, a, e, sig));
    case 'pred':
      if (f.kind !== 'pred' || f.op !== pat.op) return [];
      return all(pat.args, f.args, (p, a, e) => matchTerm(p, a, e, sig));
    case 'den':
      return matchDen(pat.term, f, env, sig);
    case 'quant': {
      // a concrete bound variable, matched modulo alpha: the body of `f` is renamed to `pat.v`
      if (f.kind !== 'quant' || f.q !== pat.q) return [];
      const body = renameBound(f, pat.v);
      return body === null ? [] : matchFormula(pat.body, body, env, sig);
    }
    case 'qpat': {
      // `∀x A` against `∀z B`: x := z (in `v`) and A := B, the body with z free; when x is already
      // bound the body of `f` is renamed to that variable (alpha)
      if (f.kind !== 'quant' || f.q !== pat.q) return [];
      const bound = env.v?.get(pat.v);
      if (bound === undefined) return matchFormula(pat.body, f.body, withV(env, pat.v, f.v), sig);
      const body = renameBound(f, bound);
      return body === null ? [] : matchFormula(pat.body, body, env, sig);
    }
    case 'subst':
      // `A[t/x]` is computed on instantiation, never solved
      throw new MatchError('A substitution pattern A[t/x] cannot occur where a rule is matched');
  }
}

function matchLabel(p: LabelPat, l: Label, env: Env): Env | null {
  switch (p.kind) {
    case 's':
      return l.kind === 's' ? env : null;
    case 't':
      return l.kind === 't' ? env : null;
    case 'lvar': {
      const b = env.l.get(p.name);
      if (b !== undefined) return equalLabels(b, l) ? env : null;
      return { ...env, l: new Map(env.l).set(p.name, l) };
    }
    case 'bar':
      // the bar is an involution: `bar(x)` against l binds x to bar(l)
      return matchLabel(p.arg, barLabel(l), env);
    case 'pair': {
      if (l.kind !== 'pair') return null;
      const e = matchLabel(p.prem, l.prem, env);
      return e === null ? null : matchLabel(p.conc, l.conc, e);
    }
  }
}

type Ops<E extends Val, P> = {
  /** Every way of matching one pattern against one element. */
  readonly one: (p: P, e: E, env: Env) => readonly Env[];
  readonly key: (e: E) => string;
  /** The argument of `op(x)` when `e` has that shape (formula slots only: `mapped` items). */
  readonly mapArg?: (op: string, e: E) => Val | null;
  /** The key of the element `op(x)` (formula slots only). */
  readonly mapKey?: (op: string, x: Val) => string | null;
};

const formulaOps = (sig: Signature): Ops<Formula, FormulaPat> => ({
  one: (p, e, env) => matchFormula(p, e, env, sig),
  key: formulaKey,
  mapArg: (op, e) =>
    e.kind === 'app' && e.op === op && e.args.length === 1 ? (e.args[0] ?? null) : null,
  mapKey: (op, x) => (isFormula(x) ? formulaKey(app(op, x)) : null),
});

function requireMapOps<E extends Val, P>(
  ops: Ops<E, P>,
): { arg: (op: string, e: E) => Val | null; key: (op: string, x: Val) => string | null } {
  if (ops.mapArg === undefined || ops.mapKey === undefined)
    throw new MatchError('Mapped contexts are only matched in formula slots');
  return { arg: ops.mapArg, key: ops.mapKey };
}

function matchInf(p: InfPat, e: Inf, env: Env, sig: Signature): readonly Env[] {
  if (p.kind === 'inf') {
    if (e.kind !== 'inf') return [];
    const ops = infOps(sig);
    const out: Env[] = [];
    for (const a of slotGen(p.left, e.left, 'set', env, ops, false)) {
      for (const b of slotGen(p.right, e.right, 'set', a.env, ops, false)) out.push(b.env);
    }
    return out;
  }
  if (p.kind === 'fvar') {
    const r = bindF(env, p.name, e);
    return r === null ? [] : [r];
  }
  if (!isFormula(e)) return [];
  return matchFormula(p, e, env, sig);
}

const infOps = (sig: Signature): Ops<Inf, InfPat> => ({
  one: (p, e, env) => matchInf(p, e, env, sig),
  key: infKey,
});

const litemOps = (sig: Signature): Ops<LItem, LItemPat> => ({
  one: (p, e, env) => {
    const e1 = matchLabel(p.label, e.label, env);
    return e1 === null ? [] : matchInf(p.body, e.body, e1, sig);
  },
  key: litemKey,
});

/** Nested sequents (premises of a metasequent): matched recursively. */
function seqOps(ctx: ContextKind, sig: Signature): Ops<Sequent, SequentPat> {
  return {
    one: (p, e, env) => matchNested(p, e, env, ctx, sig),
    key: sequentKey,
  };
}

function matchNested(
  p: SequentPat,
  s: Sequent,
  env: Env,
  ctx: ContextKind,
  sig: Signature,
): readonly Env[] {
  if (p.fmt === 'svar') {
    const r = bindF(env, p.name, s);
    return r === null ? [] : [r];
  }
  const runners = runnersFor(p, s, ctx, sig);
  if (runners === null) return [];
  const out: Env[] = [];
  for (const st of chain(runners, 0, { env, main: [], leftover: [] }, undefined)) out.push(st.env);
  return out;
}

// ------------------------------------------------------------------ structures (V25)

/**
 * Every way of matching a structure pattern. A node of an `ac` operator is matched against the
 * children as a multiset: every injective assignment of the argument patterns; without `rest`
 * no child may be left over; with `rest` the others are bound (as a list) to its name.
 */
function matchStruct(pat: StructPat, s: Struct, env: Env, sig: Signature): readonly Env[] {
  switch (pat.kind) {
    case 'sleaf':
      return s.kind === 'leaf' ? matchFormula(pat.pat, s.f, env, sig) : [];
    case 'svar': {
      const r = bindF(env, pat.name, s);
      return r === null ? [] : [r];
    }
    case 'ctx':
      return matchCtx(pat.name, pat.fill, s, env, sig);
    case 'snode': {
      if (s.kind !== 'node' || s.op !== pat.op) return [];
      const spec = sig.structOps.get(pat.op);
      if (spec === undefined) throw new MatchError(`Unknown structural operator '${pat.op}'`);
      if (spec.ac === undefined) {
        if (pat.rest !== undefined) throw new MatchError(`'rest' needs an ac operator, not '${pat.op}'`);
        if (pat.args.length !== s.args.length) return [];
        let es: readonly Env[] = [env];
        for (let i = 0; i < pat.args.length && es.length > 0; i++) {
          const p = pat.args[i] as StructPat;
          const x = s.args[i] as Struct;
          es = es.flatMap((e) => matchStruct(p, x, e, sig));
        }
        return es;
      }
      return matchAc(pat.args, pat.rest, s.args, env, sig);
    }
  }
}

type Position = { readonly ctx: StructCtx; readonly sub: Struct };

/** Subsets of `xs` with between `lo` and `hi` elements, as index lists. */
function* indexSubsets(n: number, lo: number, hi: number): Generator<number[]> {
  const go = function* (from: number, acc: number[]): Generator<number[]> {
    if (acc.length >= lo) yield acc;
    if (acc.length === hi) return;
    for (let i = from; i < n; i++) yield* go(i + 1, [...acc, i]);
  };
  yield* go(0, []);
}

/**
 * Every position of `s`, as a context with one hole and the substructure at the hole. The root
 * is a position (context = hole). Under an `ac` node whose operator heads `fill`, every proper
 * sub-multiset of at least two children is also a position: the context keeps the other
 * children next to the hole. Equal children of an `ac` node give one position, not several.
 * For a `set` operator the sub-multiset and the retained children never overlap.
 */
function* positions(s: Struct, fill: StructPat, sig: Signature): Generator<Position> {
  yield { ctx: HOLE, sub: s };
  if (s.kind === 'leaf') return;
  const spec = sig.structOps.get(s.op);
  if (spec === undefined) throw new MatchError(`Unknown structural operator '${s.op}'`);
  if (spec.ac === undefined) {
    for (let i = 0; i < s.args.length; i++) {
      for (const p of positions(s.args[i] as Struct, fill, sig)) {
        const args: StructCtx[] = s.args.map((a, j) => (j === i ? p.ctx : a));
        yield { ctx: { kind: 'node', op: s.op, args }, sub: p.sub };
      }
    }
    return;
  }
  const seen = new Set<string>();
  for (let i = 0; i < s.args.length; i++) {
    const child = s.args[i] as Struct;
    const k = structKey(child);
    if (seen.has(k)) continue;
    seen.add(k);
    const others = s.args.filter((_, j) => j !== i);
    for (const p of positions(child, fill, sig)) {
      yield { ctx: { kind: 'node', op: s.op, args: [...others, p.ctx] }, sub: p.sub };
    }
  }
  if (fill.kind !== 'snode' || fill.op !== s.op) return;
  const seenSub = new Set<string>();
  for (const idx of indexSubsets(s.args.length, 2, s.args.length - 1)) {
    const chosen = idx.map((i) => s.args[i] as Struct);
    const key = chosen.map(structKey).join(',');
    if (seenSub.has(key)) continue; // children are sorted, so equal multisets have equal keys
    seenSub.add(key);
    const others = s.args.filter((_, j) => !idx.includes(j));
    yield {
      ctx: { kind: 'node', op: s.op, args: [...others, HOLE] },
      sub: node(sig.structOps, s.op, chosen),
    };
  }
}

/**
 * `Y⟦fill⟧`: every position where `fill` matches, binding the context to `Y` (a second
 * occurrence of the same name must find the same context). A `fill` that is a bare structure
 * variable matches at every position (nodes and leaves) and no sub-multiset.
 */
function matchCtx(
  name: string,
  fill: StructPat,
  s: Struct,
  env: Env,
  sig: Signature,
): readonly Env[] {
  const key = ctxBindingKey(name);
  const bound = env.f.get(key);
  const out: Env[] = [];
  for (const pos of positions(s, fill, sig)) {
    if (bound !== undefined && !(isStructCtx(bound) && ctxKey(bound) === ctxKey(pos.ctx))) continue;
    for (const e of matchStruct(fill, pos.sub, env, sig)) {
      out.push(bound !== undefined ? e : { ...e, f: new Map(e.f).set(key, pos.ctx) });
    }
  }
  return out;
}

function matchAc(
  pats: readonly StructPat[],
  rest: string | undefined,
  children: readonly Struct[],
  env: Env,
  sig: Signature,
): readonly Env[] {
  const go = (i: number, remaining: readonly Struct[], e: Env): readonly Env[] => {
    const p = pats[i];
    if (p === undefined) {
      if (rest === undefined) return remaining.length === 0 ? [e] : [];
      const b = e.c.get(rest);
      if (b === undefined) return [withC(e, rest, remaining)];
      const ks = (xs: readonly Val[]): string => xs.map(valKey).sort().join(',');
      return ks(b) === ks(remaining) ? [e] : [];
    }
    const out: Env[] = [];
    const seen = new Set<string>();
    remaining.forEach((c, idx) => {
      const k = structKey(c);
      if (seen.has(k)) return; // equal children are interchangeable
      seen.add(k);
      const left = [...remaining.slice(0, idx), ...remaining.slice(idx + 1)];
      for (const e2 of matchStruct(p, c, e, sig)) out.push(...go(i + 1, left, e2));
    });
    return out;
  };
  return go(0, children, env);
}

// ------------------------------------------------------------------ one slot

type SlotResult<E> = { readonly env: Env; readonly main: E[]; readonly leftover: E[] };

function sameList<E extends Val>(
  a: readonly E[],
  b: readonly Val[],
  key: (e: E) => string,
): boolean {
  return (
    a.length === b.length && a.every((x, i) => b[i] !== undefined && key(x) === valKey(b[i] as Val))
  );
}

function* sequenceSlot<E extends Val, P>(
  items: readonly Item<P>[],
  i: number,
  goal: readonly E[],
  pos: number,
  env: Env,
  ops: Ops<E, P>,
  main: readonly E[],
): Generator<SlotResult<E>> {
  const it = items[i];
  if (it === undefined) {
    if (pos === goal.length) yield { env, main: [...main], leftover: [] };
    return;
  }
  switch (it.kind) {
    case 'one':
    case 'copies': {
      const n = it.kind === 'copies' ? it.n : 1;
      let es: readonly Env[] = [env];
      const taken: E[] = [];
      for (let k = 0; k < n; k++) {
        const g = goal[pos + k];
        if (g === undefined) return;
        es = es.flatMap((e) => ops.one(it.pat, g, e));
        taken.push(g);
      }
      for (const e of es)
        yield* sequenceSlot(items, i + 1, goal, pos + n, e, ops, [...main, ...taken]);
      return;
    }
    case 'cvar': {
      const b = env.c.get(it.name);
      if (b !== undefined) {
        if (sameList(goal.slice(pos, pos + b.length), b, ops.key)) {
          yield* sequenceSlot(items, i + 1, goal, pos + b.length, env, ops, main);
        }
        return;
      }
      for (let len = 0; pos + len <= goal.length; len++) {
        yield* sequenceSlot(
          items,
          i + 1,
          goal,
          pos + len,
          withC(env, it.name, goal.slice(pos, pos + len)),
          ops,
          main,
        );
      }
      return;
    }
    case 'lcvar':
      throw new MatchError('Labelled context variables are not matched in a conclusion pattern');
    case 'mapped': {
      // In a sequence the mapped item takes the maximal run of `op(·)` formulas at this point.
      const mo = requireMapOps(ops);
      const b = env.c.get(it.name);
      if (b !== undefined) {
        const ok =
          pos + b.length <= goal.length &&
          b.every((x, k) => ops.key(goal[pos + k] as E) === mo.key(it.op, x));
        if (ok) yield* sequenceSlot(items, i + 1, goal, pos + b.length, env, ops, main);
        return;
      }
      const args: Val[] = [];
      for (let k = pos; k < goal.length; k++) {
        const a = mo.arg(it.op, goal[k] as E);
        if (a === null) break;
        args.push(a);
      }
      yield* sequenceSlot(
        items,
        i + 1,
        goal,
        pos + args.length,
        withC(env, it.name, args),
        ops,
        main,
      );
      return;
    }
  }
}

/** Compositions of `count` into `k` non-negative parts. */
function compositions(count: number, k: number): number[][] {
  if (k === 1) return [[count]];
  const out: number[][] = [];
  for (let first = 0; first <= count; first++) {
    for (const rest of compositions(count - first, k - 1)) out.push([first, ...rest]);
  }
  return out;
}

function* multisetSlot<E extends Val, P>(
  items: readonly Item<P>[],
  goal: readonly E[],
  ctx: ContextKind,
  env0: Env,
  ops: Ops<E, P>,
  absorb: boolean,
): Generator<SlotResult<E>> {
  const singles: Item<P>[] = [];
  const cvars: string[] = [];
  const mappeds: { readonly op: string; readonly name: string }[] = [];
  for (const it of items) {
    if (it.kind === 'lcvar')
      throw new MatchError('Labelled context variables are not matched in a conclusion pattern');
    if (it.kind === 'cvar') cvars.push(it.name);
    else if (it.kind === 'mapped') mappeds.push(it);
    else singles.push(it);
  }

  /**
   * Mapped items (`□Δ`), after the single items have picked theirs. Unbound: take MAXIMAL, i.e.
   * every remaining formula `op(x)` (bind the name to the x). Bound: take exactly `op(x)` for
   * each bound x. `covered` (set contexts) lists the keys they consumed.
   */
  function takeMapped(
    avail: readonly E[],
    picked: readonly E[],
    env0: Env,
  ): { rest: E[]; env: Env; covered: string[] } | null {
    const rest = [...avail];
    const covered: string[] = [];
    let env = env0;
    const seen = new Set<string>();
    for (const m of mappeds) {
      const mo = requireMapOps(ops);
      const b = env.c.get(m.name);
      if (b !== undefined) {
        for (const x of b) {
          const k = mo.key(m.op, x);
          if (k === null) return null;
          if (ctx === 'multiset') {
            const ix = rest.findIndex((y) => ops.key(y) === k);
            if (ix < 0) return null;
            rest.splice(ix, 1);
          } else if (!goal.some((y) => ops.key(y) === k)) return null;
          covered.push(k);
        }
        continue;
      }
      if (seen.has(m.name))
        throw new MatchError(`Context variable '${m.name}' repeated inside one slot`);
      seen.add(m.name);
      const args: Val[] = [];
      if (ctx === 'multiset') {
        for (let i = rest.length - 1; i >= 0; i--) {
          const a = mo.arg(m.op, rest[i] as E);
          if (a === null) continue;
          args.unshift(a);
          rest.splice(i, 1);
        }
      } else {
        const pickedKeys = new Set(picked.map(ops.key));
        const done = new Set<string>();
        for (const y of goal) {
          const k = ops.key(y);
          const a = mo.arg(m.op, y);
          if (a === null || pickedKeys.has(k) || done.has(k)) continue;
          done.add(k);
          args.push(a);
          covered.push(k);
        }
      }
      env = withC(env, m.name, args);
    }
    return { rest, env, covered };
  }

  function* finish(avail: readonly E[], picked: E[], env0: Env): Generator<SlotResult<E>> {
    const tm = takeMapped(avail, picked, env0);
    if (tm === null) return;
    const env = tm.env;
    if (ctx === 'multiset') {
      const rest = tm.rest;
      const unbound: string[] = [];
      for (const name of cvars) {
        const b = env.c.get(name);
        if (b !== undefined) {
          for (const x of b) {
            const kx = valKey(x);
            const ix = rest.findIndex((y) => ops.key(y) === kx);
            if (ix < 0) return;
            rest.splice(ix, 1);
          }
        } else if (unbound.includes(name)) {
          throw new MatchError(`Context variable '${name}' repeated inside one slot`);
        } else unbound.push(name);
      }
      if (unbound.length === 0) {
        if (rest.length === 0) yield { env, main: picked, leftover: [] };
        else if (absorb) yield { env, main: picked, leftover: rest };
        return;
      }
      const groups = new Map<string, { f: E; n: number }>();
      for (const x of rest) {
        const g = groups.get(ops.key(x));
        if (g === undefined) groups.set(ops.key(x), { f: x, n: 1 });
        else g.n++;
      }
      const gs = [...groups.values()];
      function* dist(gi: number, parts: E[][]): Generator<SlotResult<E>> {
        const g = gs[gi];
        if (g === undefined) {
          let e = env;
          unbound.forEach((name, i) => {
            e = withC(e, name, parts[i] ?? []);
          });
          yield { env: e, main: picked, leftover: [] };
          return;
        }
        for (const comp of compositions(g.n, unbound.length)) {
          yield* dist(
            gi + 1,
            parts.map((p, i) => [...p, ...Array<E>(comp[i] ?? 0).fill(g.f)]),
          );
        }
      }
      yield* dist(
        0,
        unbound.map(() => []),
      );
      return;
    }
    // set context: contexts may overlap and may retain the principal items
    const distinct = new Map<string, E>();
    for (const x of goal) distinct.set(ops.key(x), x);
    const pickedKeys = new Set(picked.map(ops.key));
    const covered = new Set<string>(tm.covered);
    const unbound: string[] = [];
    for (const name of cvars) {
      const b = env.c.get(name);
      if (b !== undefined) {
        for (const x of b) {
          if (!distinct.has(valKey(x))) return;
          covered.add(valKey(x));
        }
      } else if (!unbound.includes(name)) unbound.push(name);
    }
    const elems = [...distinct.entries()];
    const k = unbound.length;
    function* assign(ei: number, cur: E[][], left: E[]): Generator<SlotResult<E>> {
      const el = elems[ei];
      if (el === undefined) {
        let e = env;
        unbound.forEach((name, i) => {
          e = withC(e, name, cur[i] ?? []);
        });
        yield { env: e, main: picked, leftover: left };
        return;
      }
      const [key, f] = el;
      const free = pickedKeys.has(key) || covered.has(key);
      if (k === 0) {
        // no unbound context variable: a leftover element can only be absorbed (weakening)
        if (free) yield* assign(ei + 1, cur, left);
        else if (absorb) yield* assign(ei + 1, cur, [...left, f]);
        return;
      }
      for (let mask = free ? 0 : 1; mask < 1 << k; mask++) {
        yield* assign(
          ei + 1,
          cur.map((xs, i) => (mask & (1 << i) ? [...xs, f] : xs)),
          left,
        );
      }
    }
    yield* assign(
      0,
      unbound.map(() => []),
      [],
    );
  }

  function* pick(ki: number, avail: readonly E[], picked: E[], env: Env): Generator<SlotResult<E>> {
    const it = singles[ki];
    if (it === undefined || it.kind === 'cvar' || it.kind === 'lcvar' || it.kind === 'mapped') {
      yield* finish(avail, picked, env);
      return;
    }
    const n = it.kind === 'copies' && ctx === 'multiset' ? it.n : 1;
    const seen = new Set<string>();
    for (const g of ctx === 'set' ? goal : avail) {
      const key = ops.key(g);
      if (seen.has(key)) continue;
      seen.add(key);
      if (ctx === 'multiset' && avail.filter((x) => ops.key(x) === key).length < n) continue;
      for (const e of ops.one(it.pat, g, env)) {
        let next: readonly E[] = avail;
        if (ctx === 'multiset') {
          const arr = [...avail];
          for (let r = 0; r < n; r++) {
            arr.splice(
              arr.findIndex((x) => ops.key(x) === key),
              1,
            );
          }
          next = arr;
        }
        yield* pick(ki + 1, next, [...picked, g], e);
      }
    }
  }

  yield* pick(0, goal, [], env0);
}

function* slotGen<E extends Val, P>(
  items: readonly Item<P>[],
  goal: readonly E[],
  ctx: ContextKind,
  env: Env,
  ops: Ops<E, P>,
  absorb: boolean,
): Generator<SlotResult<E>> {
  if (ctx === 'sequence') yield* sequenceSlot(items, 0, goal, 0, env, ops, []);
  else yield* multisetSlot(items, goal, ctx, env, ops, absorb);
}

// ------------------------------------------------------------------ sequents (all formats)

type Runner = {
  readonly name: string;
  readonly hasCvar: boolean;
  /** Only slots of formulas can absorb leftovers (weakening at an axiom). */
  readonly absorbable: boolean;
  readonly run: (env: Env, absorb: boolean) => Generator<SlotResult<Formula>>;
};

function formulaRunner(
  name: string,
  items: readonly Item<FormulaPat>[],
  goal: readonly Formula[],
  ctx: ContextKind,
  sig: Signature,
): Runner {
  const ops = formulaOps(sig);
  return {
    name,
    hasCvar: items.some((it) => it.kind === 'cvar'),
    absorbable: true,
    run: (env, absorb) => slotGen(items, goal, ctx, env, ops, absorb),
  };
}

/** A slot over elements that are not formulas: results carry no `main`/`leftover` formulas. */
function otherRunner<E extends Val, P>(
  name: string,
  items: readonly Item<P>[],
  goal: readonly E[],
  ctx: ContextKind,
  ops: Ops<E, P>,
): Runner {
  return {
    name,
    hasCvar: items.some((it) => it.kind === 'cvar'),
    absorbable: false,
    run: function* (env) {
      for (const r of slotGen(items, goal, ctx, env, ops, false)) {
        yield { env: r.env, main: [], leftover: [] };
      }
    },
  };
}

/** The slots of `pat` paired with those of `goal`, or null when the formats differ. */
function runnersFor(
  pat: SequentPat,
  goal: Sequent,
  ctx: ContextKind,
  sig: Signature,
): Runner[] | null {
  switch (pat.fmt) {
    case 'two':
    case 'anti':
      if (goal.fmt !== pat.fmt) return null;
      return [
        formulaRunner('left', pat.left, goal.left, ctx, sig),
        formulaRunner('right', pat.right, goal.right, ctx, sig),
      ];
    case 'one':
      if (goal.fmt !== 'one') return null;
      return [formulaRunner('items', pat.items, goal.items, ctx, sig)];
    case 'three':
      if (goal.fmt !== 'three') return null;
      return [
        formulaRunner('zero', pat.zero, goal.zero, ctx, sig),
        formulaRunner('half', pat.half, goal.half, ctx, sig),
        formulaRunner('one', pat.one, goal.one, ctx, sig),
      ];
    case 'labelled': {
      if (goal.fmt !== 'labelled') return null;
      const ops = litemOps(sig);
      return [
        otherRunner('left', pat.left, goal.left, ctx, ops),
        otherRunner('right', pat.right, goal.right, ctx, ops),
      ];
    }
    case 'meta': {
      if (goal.fmt !== 'meta' || goal.level !== pat.level || goal.anti !== pat.anti) return null;
      const ops = seqOps(ctx, sig);
      // premises and conclusions are always sets; `ctx` is the context kind of the nested sequents
      return [
        otherRunner('premises', pat.premises, goal.premises, 'set', ops),
        otherRunner('conclusions', pat.conclusions, goal.conclusions, 'set', ops),
      ];
    }
    case 'struct': {
      if (goal.fmt !== 'struct') return null;
      const side = (name: string, p: StructPat, g: Struct): Runner => ({
        name,
        hasCvar: false,
        absorbable: false,
        run: function* (env) {
          for (const e of matchStruct(p, g, env, sig)) yield { env: e, main: [], leftover: [] };
        },
      });
      return [side('left', pat.left, goal.left), side('right', pat.right, goal.right)];
    }
    case 'hyper': {
      if (goal.fmt !== 'hyper') return null;
      // components are matched as a multiset (or set) of two-sided sequents, each under its own context
      const ops: Ops<TwoSequent, SequentPat> = {
        one: (p, e, env) => matchNested(p, e, env, e.ctx, sig),
        key: sequentKey,
      };
      return [otherRunner('components', pat.components, goal.components, ctx, ops)];
    }
    case 'svar':
      return null;
  }
}

type State = {
  readonly env: Env;
  readonly main: readonly { readonly slot: string; readonly formula: Formula }[];
  readonly leftover: readonly { readonly slot: string; readonly formulas: readonly Formula[] }[];
};

function* chain(
  runners: readonly Runner[],
  i: number,
  state: State,
  absorbSlots: ReadonlySet<string> | undefined,
): Generator<State> {
  const r = runners[i];
  if (r === undefined) {
    yield state;
    return;
  }
  const absorb = r.absorbable && absorbSlots?.has(r.name) === true && !r.hasCvar;
  for (const res of r.run(state.env, absorb)) {
    yield* chain(
      runners,
      i + 1,
      {
        env: res.env,
        main: [...state.main, ...res.main.map((formula) => ({ slot: r.name, formula }))],
        leftover:
          res.leftover.length > 0
            ? [...state.leftover, { slot: r.name, formulas: res.leftover }]
            : state.leftover,
      },
      absorbSlots,
    );
  }
}

// ------------------------------------------------------------------ editing formula slots

function goalSlots(s: Sequent): { name: string; xs: readonly Formula[] }[] | null {
  switch (s.fmt) {
    case 'two':
    case 'anti':
      return [
        { name: 'left', xs: s.left },
        { name: 'right', xs: s.right },
      ];
    case 'one':
      return [{ name: 'items', xs: s.items }];
    case 'three':
      return [
        { name: 'zero', xs: s.zero },
        { name: 'half', xs: s.half },
        { name: 'one', xs: s.one },
      ];
    default:
      return null;
  }
}

/** Formulas of a named slot of a sequent. */
export function slotFormulas(s: Sequent, slot: string): readonly Formula[] {
  return goalSlots(s)?.find((x) => x.name === slot)?.xs ?? [];
}

function rebuild(s: Sequent, slot: string, xs: readonly Formula[]): Sequent {
  const cur = (name: string): readonly Formula[] => slotFormulas(s, name);
  const pick = (name: string): readonly Formula[] => (name === slot ? xs : cur(name));
  switch (s.fmt) {
    case 'two':
      return two(s.ctx, pick('left'), pick('right'));
    case 'anti':
      return anti(s.ctx, pick('left'), pick('right'));
    case 'one':
      return one(s.ctx, pick('items'));
    case 'three':
      return three(s.ctx, pick('zero'), pick('half'), pick('one'));
    default:
      throw new MatchError(`Cannot edit a '${s.fmt}' sequent`);
  }
}

/** The sequent with one more copy of `f` in `slot`. */
export function withFormula(s: Sequent, slot: string, f: Formula): Sequent {
  return rebuild(s, slot, [...slotFormulas(s, slot), f]);
}

// ------------------------------------------------------------------ rules

export type MatchOpts = {
  /** Slots whose unmatched formulas may be absorbed (weakening at an axiom). */
  readonly absorb?: ReadonlySet<string>;
};

export type Candidate = {
  readonly ruleId: string;
  readonly subst: Subst;
  /** Premises to prove (empty when `unbound` is non-empty). */
  readonly premises: readonly Sequent[];
  /** Formulas matched by single (non-context) items of the conclusion (formula slots only). */
  readonly main: readonly { readonly slot: string; readonly formula: Formula }[];
  /** Variables of the premises not determined by the conclusion (e.g. the cut formula). */
  readonly unbound: readonly string[];
  /** Formulas of the goal not covered by the conclusion (only with `absorb`). */
  readonly leftover: readonly { readonly slot: string; readonly formulas: readonly Formula[] }[];
};

/** All ways of applying `rule` backwards to `goal` (substitution + premises). */
export function* ruleCandidates(
  calc: Calculus,
  rule: RuleSchema,
  goal: Sequent,
  opts: MatchOpts = {},
): Generator<Candidate> {
  const pat = rule.conclusion;
  if (pat.fmt === 'svar')
    throw new MatchError('A rule conclusion cannot be a bare sequent variable');
  if (pat.fmt !== goal.fmt) return;
  // a metasequent: the nested sequents use the context kind of the calculus
  const ctx = goal.fmt === 'meta' || goal.fmt === 'struct' ? calc.format.ctx : goal.ctx;
  const sig = calc.signature;
  const runners = runnersFor(pat, goal, ctx, sig);
  if (runners === null) return;
  const vars = emptyVars();
  for (const p of rule.premises) {
    premiseVars(p, vars);
    if (p.fmt === 'each') {
      vars.fvars.delete(p.bind);
      vars.lvars.delete(p.bind);
    }
  }
  const start: State = { env: emptyEnv, main: [], leftover: [] };
  const seenInst = new Set<string>();
  for (const m of chain(runners, 0, start, opts.absorb)) {
    const subst: Subst = {
      f: m.env.f,
      c: m.env.c,
      l: m.env.l,
      ...(m.env.v !== undefined ? { v: m.env.v } : {}),
    };
    const unbound = [
      ...[...vars.fvars].filter((v) => !m.env.f.has(v)),
      ...[...vars.cvars].filter((v) => !m.env.c.has(v)),
      ...[...vars.lvars].filter((v) => !m.env.l.has(v)),
      ...[...vars.vvars].filter((v) => !m.env.v?.has(v)),
    ];
    let ok = true;
    for (const c of rule.conditions) {
      // `fresh(y)` of a variable still to be chosen is checked when the variable is bound
      if (c.kind === 'fresh' && unbound.includes(c.tvar)) continue;
      try {
        if (!checkCondition(c, subst, calc)) ok = false;
      } catch (e) {
        if (e instanceof ConditionError || e instanceof InstantiationError) ok = false;
        else throw e;
      }
      if (!ok) break;
    }
    if (!ok) continue;
    let premises: Sequent[] = [];
    if (unbound.length === 0) {
      try {
        premises = instantiatePremises(rule.premises, subst, sig, ctx);
        // sanity: the instantiated conclusion must conform to the format
        const concl = instantiate(rule.conclusion, subst, sig, ctx);
        if (formatViolation(concl, calc.format) !== null) continue;
      } catch (e) {
        if (e instanceof InstantiationError) continue;
        throw e;
      }
      if (premises.some((q) => formatViolation(q, calc.format) !== null)) continue;
      if (goal.fmt === 'struct') {
        // Two matches that differ only in what is bound inside the matched piece (`X ; Z` against
        // `p ; q` as X=p,Z=q or X=q,Z=p) are the same inference when the canonical form of a set
        // node collapses the premise: list it once.
        const ctxs = [...m.env.f]
          .filter(([, v]) => isStructCtx(v) && holeCount(v) > 0)
          .map(([k, v]) => `${k}=${valKey(v)}`)
          .sort();
        const key = [...premises.map(sequentKey), ...ctxs].join('|');
        if (seenInst.has(key)) continue;
        seenInst.add(key);
      }
    }
    yield {
      ruleId: rule.id,
      subst,
      premises,
      main: m.main,
      unbound,
      leftover: m.leftover,
    };
  }
}

/** Candidates of every rule of the calculus (for the interface and for tests). */
export function allCandidates(calc: Calculus, goal: Sequent): Candidate[] {
  const out: Candidate[] = [];
  for (const rule of calc.rules.values()) out.push(...ruleCandidates(calc, rule, goal));
  return out;
}
