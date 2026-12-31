// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Structures of display calculi and bunches (V25): formulas combined by structural operators
// declared in the signature (`Signature.structOps`). Operators marked `ac` (associative and
// commutative) are canonicalised when the structure is BUILT: nested nodes of the same operator
// are flattened, the children are sorted, and for `set` duplicates are removed. Equality is then
// plain structural equality. There is NO rewriting of units (laws of unit are rules).
//
// Holes (P5.4a): a `StructCtx` is a `Struct` with one extra `hole` variant. It only lives in a
// `Subst` (the binding of a `Y⟦…⟧` pattern), never inside a `Sequent`. `plug` re-builds through
// `node`, so the result is canonical.

import type { Formula } from '../syntax/formula';
import { formulaKey } from '../syntax/formulas';
import type { StructOpSpec } from '../syntax/signature';

export type StructOps = ReadonlyMap<string, StructOpSpec>;

export type Struct =
  | { readonly kind: 'leaf'; readonly f: Formula }
  | { readonly kind: 'node'; readonly op: string; readonly args: readonly Struct[] };

export class StructError extends Error {}

export const leaf = (f: Formula): Struct => ({ kind: 'leaf', f });

export const isStruct = (x: unknown): x is Struct => {
  if (typeof x !== 'object' || x === null) return false;
  const k = (x as { kind?: unknown }).kind;
  return k === 'leaf' || k === 'node';
};

/** Canonical key; key equality is structural equality of canonical structures. */
export function structKey(s: Struct): string {
  return s.kind === 'leaf' ? `L(${formulaKey(s.f)})` : `${s.op}(${s.args.map(structKey).join(',')})`;
}

const byKey = (a: readonly [string, Struct], b: readonly [string, Struct]): number =>
  a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0;

/** Canonical form under the operators `ops` (idempotent; leaves are untouched). */
export function canonStruct(ops: StructOps, s: Struct): Struct {
  if (s.kind === 'leaf') return s;
  const spec = ops.get(s.op);
  if (spec === undefined) throw new StructError(`Unknown structural operator '${s.op}'`);
  const args = s.args.map((a) => canonStruct(ops, a));
  if (spec.ac === undefined) {
    if (args.length !== spec.arity) {
      throw new StructError(`Operator '${s.op}' expects ${spec.arity} argument(s), got ${args.length}`);
    }
    return { kind: 'node', op: s.op, args };
  }
  if (spec.arity !== 2) throw new StructError(`The ac operator '${s.op}' must be binary`);
  // flatten (children are canonical, hence already flat) and sort
  const flat = args.flatMap((a) => (a.kind === 'node' && a.op === s.op ? a.args : [a]));
  let keyed = flat.map((a) => [structKey(a), a] as const).sort(byKey);
  if (spec.ac === 'set') keyed = keyed.filter(([k], i) => i === 0 || keyed[i - 1]?.[0] !== k);
  const [first] = keyed;
  if (first === undefined) throw new StructError(`Operator '${s.op}' applied to no arguments`);
  if (keyed.length === 1) return first[1];
  return { kind: 'node', op: s.op, args: keyed.map(([, a]) => a) };
}

/** A node, canonical under `ops`. A single remaining child of an `ac` node is returned as is. */
export function node(ops: StructOps, op: string, args: readonly Struct[]): Struct {
  return canonStruct(ops, { kind: 'node', op, args });
}

export const equalStruct = (a: Struct, b: Struct): boolean => structKey(a) === structKey(b);

// ------------------------------------------------------------------ contexts (holes)

/** A structure with exactly one hole (checked by `validateCtx`; the type cannot express it). */
export type StructCtx =
  | { readonly kind: 'hole' }
  | { readonly kind: 'leaf'; readonly f: Formula }
  | { readonly kind: 'node'; readonly op: string; readonly args: readonly StructCtx[] };

export const HOLE: StructCtx = { kind: 'hole' };

/** The key under which the binding of the context variable `name` lives in `Subst.f`. */
export const ctxBindingKey = (name: string): string => `⟦${name}⟧`;

/** Type guard: the shape of a context (any number of holes; see `holeCount`). */
export function isStructCtx(x: unknown): x is StructCtx {
  if (typeof x !== 'object' || x === null) return false;
  const o = x as { kind?: unknown; args?: unknown; op?: unknown; f?: unknown };
  if (o.kind === 'hole') return true;
  if (o.kind === 'leaf') return typeof o.f === 'object' && o.f !== null;
  if (o.kind === 'node')
    return typeof o.op === 'string' && Array.isArray(o.args) && o.args.every(isStructCtx);
  return false;
}

export function holeCount(c: StructCtx): number {
  if (c.kind === 'hole') return 1;
  if (c.kind === 'leaf') return 0;
  return c.args.reduce((n, a) => n + holeCount(a), 0);
}

/** Key of a context (the hole is written `⟦⟧`); contexts built by `match` are canonical. */
export function ctxKey(c: StructCtx): string {
  if (c.kind === 'hole') return '⟦⟧';
  return c.kind === 'leaf' ? `L(${formulaKey(c.f)})` : `${c.op}(${c.args.map(ctxKey).join(',')})`;
}

/**
 * Throws `StructError` unless `c` has exactly one hole and every node names a declared operator
 * with the right arity (an `ac` node may keep any number of children >= 1 around the hole).
 */
export function validateCtx(ops: StructOps, c: StructCtx): void {
  const n = holeCount(c);
  if (n !== 1) throw new StructError(`A context must have exactly one hole, found ${n}`);
  const go = (x: StructCtx): void => {
    if (x.kind !== 'node') return;
    const spec = ops.get(x.op);
    if (spec === undefined) throw new StructError(`Unknown structural operator '${x.op}'`);
    if (spec.ac === undefined ? x.args.length !== spec.arity : x.args.length < 1) {
      throw new StructError(`Operator '${x.op}' with ${x.args.length} argument(s) in a context`);
    }
    x.args.forEach(go);
  };
  go(c);
}

/** The context filled with `s`, canonical under `ops` (the context needs exactly one hole). */
export function plug(ops: StructOps, c: StructCtx, s: Struct): Struct {
  validateCtx(ops, c);
  const go = (x: StructCtx): Struct => {
    if (x.kind === 'hole') return s;
    if (x.kind === 'leaf') return x;
    return node(ops, x.op, x.args.map(go));
  };
  return go(c);
}
