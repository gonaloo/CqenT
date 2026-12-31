// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import type { Formula } from '../syntax/formula';
import { formulaKey } from '../syntax/formulas';
import { infKey, litemKey, sequentKey } from './equal';
import { labelDepth } from './labels';
import { canonStruct } from './struct';
import type { Struct, StructOps } from './struct';
import type { ContextKind, Inf, LItem, Sequent, TwoSequent } from './types';

export class SequentError extends Error {}

function dedupeSorted<T>(items: readonly T[], key: (t: T) => string): T[] {
  const m = new Map<string, T>();
  for (const it of items) if (!m.has(key(it))) m.set(key(it), it);
  return [...m.entries()].sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0)).map(([, v]) => v);
}

/** Canonical form of a list of items under a context kind. */
export function canonList<T>(
  ctx: ContextKind,
  items: readonly T[],
  key: (t: T) => string,
): readonly T[] {
  switch (ctx) {
    case 'sequence':
      return [...items];
    case 'set':
      return dedupeSorted(items, key);
    case 'multiset': {
      const keyed = items.map((it) => [key(it), it] as const);
      keyed.sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0));
      return keyed.map(([, v]) => v);
    }
  }
}

/** Inference between inference objects; both sides are canonicalised as sets. */
export function inf(left: readonly Inf[], right: readonly Inf[]): Inf {
  const depths = new Set([...left, ...right].map(infDepth));
  if (depths.size > 1) {
    throw new SequentError('Inference elements must all have the same depth');
  }
  return {
    kind: 'inf',
    left: dedupeSorted(left, infKey),
    right: dedupeSorted(right, infKey),
  };
}

function normInf(i: Inf): Inf {
  return i.kind === 'inf' ? inf(i.left.map(normInf), i.right.map(normInf)) : i;
}

/**
 * Depth of an inference object: formulas are 0, an inference is 1 + the depth of its elements.
 * Note: depth = D9 level + 1 (an inference between formulas has depth 1 and is a level-0
 * inference in the numbering of [PD23]). Inferences are homogeneous (see `inf`).
 */
export function infDepth(i: Inf): number {
  if (i.kind !== 'inf') return 0;
  const first = i.left[0] ?? i.right[0];
  return first === undefined ? 1 : 1 + infDepth(first);
}

export function litem(label: LItem['label'], body: Inf): LItem {
  const b = normInf(body);
  if (labelDepth(label) !== infDepth(b)) {
    throw new SequentError(
      `Label depth ${labelDepth(label)} does not match inference depth ${infDepth(b)}`,
    );
  }
  return { label, body: b };
}

export function two(
  ctx: ContextKind,
  left: readonly Formula[],
  right: readonly Formula[],
): Sequent {
  return {
    fmt: 'two',
    ctx,
    left: canonList(ctx, left, formulaKey),
    right: canonList(ctx, right, formulaKey),
  };
}

export function anti(
  ctx: ContextKind,
  left: readonly Formula[],
  right: readonly Formula[],
): Sequent {
  return {
    fmt: 'anti',
    ctx,
    left: canonList(ctx, left, formulaKey),
    right: canonList(ctx, right, formulaKey),
  };
}

export function one(ctx: ContextKind, items: readonly Formula[]): Sequent {
  return { fmt: 'one', ctx, items: canonList(ctx, items, formulaKey) };
}

export function three(
  ctx: ContextKind,
  zero: readonly Formula[],
  half: readonly Formula[],
  oneSide: readonly Formula[],
): Sequent {
  return {
    fmt: 'three',
    ctx,
    zero: canonList(ctx, zero, formulaKey),
    half: canonList(ctx, half, formulaKey),
    one: canonList(ctx, oneSide, formulaKey),
  };
}

export function labelled(
  ctx: ContextKind,
  left: readonly LItem[],
  right: readonly LItem[],
): Sequent {
  const norm = (xs: readonly LItem[]): readonly LItem[] =>
    canonList(
      ctx,
      xs.map((x) => litem(x.label, x.body)),
      litemKey,
    );
  return { fmt: 'labelled', ctx, left: norm(left), right: norm(right) };
}

/** Level-n sequent over level n-1 objects (n >= 1). Both sides are sets. */
export function meta(
  level: number,
  isAnti: boolean,
  premises: readonly Sequent[],
  conclusions: readonly Sequent[],
): Sequent {
  if (!Number.isInteger(level) || level < 1) throw new SequentError(`Invalid level ${level}`);
  for (const s of [...premises, ...conclusions]) {
    const ok = level === 1 ? s.fmt !== 'meta' : s.fmt === 'meta' && s.level === level - 1;
    if (!ok)
      throw new SequentError(`Element of a level-${level} sequent must have level ${level - 1}`);
  }
  return {
    fmt: 'meta',
    level,
    anti: isAnti,
    premises: dedupeSorted(premises, sequentKey),
    conclusions: dedupeSorted(conclusions, sequentKey),
  };
}

/** Struct sequent `X ⇒ Y`; both structures are canonicalised under the `ac` operators `ops`. */
export function structSeq(ops: StructOps, left: Struct, right: Struct): Sequent {
  return { fmt: 'struct', left: canonStruct(ops, left), right: canonStruct(ops, right) };
}

/**
 * Hypersequent: the components are canonicalised under `ctx` (multiset: sorted; set: also
 * deduplicated). A hypersequent of one component is NOT the two-sided sequent.
 */
export function hyper(ctx: ContextKind, components: readonly Sequent[]): Sequent {
  for (const c of components) {
    if (c.fmt !== 'two') throw new SequentError('A component of a hypersequent must be two-sided');
  }
  return {
    fmt: 'hyper',
    ctx,
    components: canonList(ctx, components as readonly TwoSequent[], sequentKey),
  };
}

/** The same sequent with every context rebuilt for another context kind (nested sequents too). */
export function recontext(s: Sequent, ctx: ContextKind): Sequent {
  switch (s.fmt) {
    case 'two':
      return two(ctx, s.left, s.right);
    case 'anti':
      return anti(ctx, s.left, s.right);
    case 'one':
      return one(ctx, s.items);
    case 'three':
      return three(ctx, s.zero, s.half, s.one);
    case 'labelled':
      return labelled(ctx, s.left, s.right);
    case 'meta':
      return meta(
        s.level,
        s.anti,
        s.premises.map((p) => recontext(p, ctx)),
        s.conclusions.map((p) => recontext(p, ctx)),
      );
    case 'struct':
      return s;
    case 'hyper':
      // the components keep their own context kind
      return hyper(ctx, s.components);
  }
}
