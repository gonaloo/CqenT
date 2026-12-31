// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import type { Signature } from '../syntax/signature';
import type { SourceRef } from '../rules/types';
import { atomChoices } from './matrix';
import type { Matrix, ValueIx } from './matrix';
import type { ValSpace } from './space';

export type Leaf = {
  readonly kind: 'leaf';
  readonly matrix: Matrix;
  readonly designated: ReadonlySet<ValueIx>;
  readonly tag: string;
};
/** Standard tree. `pair(leaf, leaf)` is the standard of a level-0 inference (D9). */
export type Std = Leaf | { readonly kind: 'pair'; readonly prem: Std; readonly conc: Std };
export type StdSpec = Std | { readonly kind: 'omega'; readonly at: (level: number) => Std };

export type Valuation = ReadonlyMap<string, ValueIx>;

export type Notion =
  | { readonly kind: 'local' }
  | { readonly kind: 'global' }
  | { readonly kind: 'global2' }
  | {
      readonly kind: 'absGlobal';
      readonly family: 'powerset' | readonly (readonly Valuation[])[];
    };

export type Counterexample =
  | { readonly kind: 'valuation'; readonly v: Valuation }
  | { readonly kind: 'global'; readonly v: Valuation }
  | { readonly kind: 'global2'; readonly invalidPremises: readonly number[]; readonly note: string }
  | { readonly kind: 'absGlobal'; readonly set: readonly Valuation[]; readonly v?: Valuation }
  /** Empty space of valuations: nothing refutes the object and nothing proves it (R3 point 8). */
  | { readonly kind: 'vacuous' };

export type Verdict =
  | { readonly valid: true; readonly method: 'exhaustive' | { readonly theorem: SourceRef } }
  | { readonly valid: false; readonly counterexample: Counterexample };

/**
 * The space of valuations is empty (a fixpoint space without solutions, e.g. classical two values
 * with a liar [R12 p. 359]): every inference holds vacuously, but nothing is shown valid [R3 point
 * 8]. It is an invalid verdict (`valid: false`) whose «counterexample» is `{kind: 'vacuous'}`, so
 * no consumer ever counts it as valid.
 */
export const VACUOUS: Verdict = { valid: false, counterexample: { kind: 'vacuous' } };

/** Is this the vacuous verdict? */
export const isVacuous = (v: Verdict): boolean =>
  !v.valid && v.counterexample.kind === 'vacuous';

export type SemLogic = {
  readonly id: string;
  readonly name: { readonly es: string; readonly en: string };
  readonly signature: Signature;
  readonly std: StdSpec;
  readonly defaultNotion: Notion;
  readonly sources: readonly SourceRef[];
  readonly tags: readonly string[];
  /** `true`: the semantics only refutes (a sound but not complete reading, V19). */
  readonly soundOnly?: boolean;
  /** Citation of the definition of the semantics, when it is not the one of the source (V19). */
  readonly semanticSource?: SourceRef;
  /** Space of valuations (V16); `atoms` when absent. Other spaces need a single matrix (V17). */
  readonly space?: ValSpace;
};

export const leaf = (matrix: Matrix, designated: Iterable<ValueIx>, tag: string): Leaf => ({
  kind: 'leaf',
  matrix,
  designated: new Set(designated),
  tag,
});
export const pairStd = (prem: Std, conc: Std): Std => ({ kind: 'pair', prem, conc });

export class StandardError extends Error {}

/** Depth of a standard tree: a leaf is 0, `pair(leaf, leaf)` is 1 (a level-0 logic). */
export function stdDepth(s: Std): number {
  if (s.kind === 'leaf') return 0;
  const p = stdDepth(s.prem);
  const c = stdDepth(s.conc);
  if (p !== c) throw new StandardError('Malformed standard: premise and conclusion depths differ');
  return 1 + p;
}

/** Level of the logic a standard belongs to (D9): `pair(leaf, leaf)` is level 0. */
export function stdLevel(s: Std): number {
  const d = stdDepth(s);
  if (d < 1) throw new StandardError('A bare leaf is a standard of formulas, not of a logic');
  return d - 1;
}

/** The leaves of a standard, left to right (shared subtrees are visited once). */
export function stdLeaves(s: Std): Leaf[] {
  const seen = new Set<Std>();
  const out: Leaf[] = [];
  const go = (x: Std): void => {
    if (seen.has(x)) return;
    seen.add(x);
    if (x.kind === 'leaf') out.push(x);
    else {
      go(x.prem);
      go(x.conc);
    }
  };
  go(s);
  return out;
}

/**
 * Values each atom may take under a standard: the intersection over its leaves of their
 * `atomValues`; `undefined` when no leaf restricts atoms.
 */
export function atomChoicesOf(s: Std): ((name: string) => readonly ValueIx[]) | undefined {
  const leaves = stdLeaves(s);
  if (leaves.every((l) => l.matrix.atomValues === undefined)) return undefined;
  return (name) => {
    let acc: readonly ValueIx[] | undefined;
    for (const l of leaves) {
      const c = atomChoices(l.matrix, name);
      acc = acc === undefined ? c : acc.filter((x) => c.includes(x));
    }
    return acc ?? [];
  };
}

/** The matrix shared by every leaf; throws if two leaves use different ones (V17). */
export function singleMatrix(s: Std): Matrix {
  const [first, ...rest] = stdLeaves(s);
  if (first === undefined) throw new StandardError('Empty standard');
  if (rest.some((l) => l.matrix !== first.matrix && l.matrix.id !== first.matrix.id)) {
    throw new StandardError('This space of valuations needs a standard with a single matrix (V17)');
  }
  return first.matrix;
}

const domainCache = new WeakMap<Std, readonly string[]>();

/** The value names shared by every leaf; throws if two leaves use different domains. */
export function commonDomain(s: Std): readonly string[] {
  const hit = domainCache.get(s);
  if (hit !== undefined) return hit;
  const [first, ...rest] = stdLeaves(s);
  if (first === undefined) throw new StandardError('Empty standard');
  for (const l of rest) {
    const same =
      l.matrix.domain.length === first.matrix.domain.length &&
      l.matrix.domain.every((v, i) => v === first.matrix.domain[i]);
    if (!same) throw new StandardError('The leaves of a standard must share the same domain');
  }
  domainCache.set(s, first.matrix.domain);
  return first.matrix.domain;
}
