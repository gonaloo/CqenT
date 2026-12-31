// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Helpers of the tests on the matrix logics of v1.1 (docs/fichas/matrices-varias.md): evaluation of
// formulas and of operations by value NAMES, validity and counter-valuations by logic id, the fold
// semantics of the Lukasiewicz logics, and pools of formulas.

import { infer } from '../../core/kernel';
import type { Proof } from '../../core/kernel';
import { check } from '../../core/meta/validity';
import { ruleCandidates } from '../../core/rules/match';
import { equalSequent } from '../../core/sequents/equal';
import { evalFormula } from '../../core/semantics/evaluate';
import { foldSatisfies, refuteByFold } from '../../core/semantics/fold-reading';
import type { FoldVerdict } from '../../core/semantics/fold-reading';
import { tableIndex } from '../../core/semantics/matrix';
import type { Valuation } from '../../core/semantics/standard';
import { parseSequent } from '../../core/sequents/parse';
import type { Sequent } from '../../core/sequents/types';
import { parseFormula } from '../../core/syntax/parse';
import { atoms } from '../../core/syntax/formulas';
import { counterOf, matrixOf, refutesObj, valuationOf } from './nmatrix';
import { reg } from './registry';
import { obj } from './meta';

export { reg };

/** The value of the operation `op` of matrix `matrixId` on arguments given by value name. */
export function opValue(matrixId: string, op: string, ...args: readonly string[]): string {
  const m = reg.matrix(matrixId);
  const t = m.ops.get(op);
  if (t === undefined || t.kind !== 'det') throw new Error(`no deterministic operation '${op}' in ${matrixId}`);
  const ix = args.map((a) => {
    const i = m.domain.indexOf(a);
    if (i < 0) throw new Error(`value '${a}' is not in ${matrixId}`);
    return i;
  });
  const out = t.out[tableIndex(ix, m.domain.length)];
  const name = out === undefined ? undefined : m.domain[out];
  if (name === undefined) throw new Error(`bad table '${op}' in ${matrixId}`);
  return name;
}

/** Names of the designated values of the first leaf of the logic's standard (premises). */
export function designatedNames(id: string): string[] {
  const l = reg.semLogic(id);
  const std = l.std.kind === 'omega' ? l.std.at(0) : l.std;
  const leaf = std.kind === 'pair' ? std.prem : std;
  if (leaf.kind !== 'leaf') throw new Error('not a level-0 standard');
  return [...leaf.designated].sort((a, b) => a - b).map((i) => leaf.matrix.domain[i] ?? '?');
}

/** Is `text` (a sequent with sets of formulas) valid in the matrix logic `id`? */
export function validIn(id: string, text: string): boolean {
  const l = reg.semLogic(id);
  return check(l, obj(l, text)).valid;
}

/** The counter-valuation (by value name) of an invalid sequent, `undefined` when it is valid. */
export function cmIn(id: string, text: string): Record<string, string> | undefined {
  const l = reg.semLogic(id);
  const v = counterOf(l, obj(l, text));
  if (v === undefined) return undefined;
  const dom = matrixOf(l).domain;
  return Object.fromEntries([...v].map(([k, ix]) => [k, dom[ix] ?? '?']));
}

/** Does the valuation given by atom name -> value name refute the sequent in `id`? */
export function refutedBy(id: string, text: string, assignment: Readonly<Record<string, string>>): boolean {
  const l = reg.semLogic(id);
  return refutesObj(l, obj(l, text), valuationOf(l, Object.entries(assignment)));
}

/** Value name of a formula of logic `id` under an assignment of its atoms. */
export function valueIn(id: string, text: string, assignment: Readonly<Record<string, string>> = {}): string {
  const l = reg.semLogic(id);
  const m = matrixOf(l);
  const v: Valuation = new Map(
    Object.entries(assignment).map(([k, name]) => {
      const i = m.domain.indexOf(name);
      if (i < 0) throw new Error(`value '${name}' is not in ${m.id}`);
      return [k, i] as const;
    }),
  );
  return m.domain[evalFormula(m, parseFormula(text, l.signature), v)] ?? '?';
}

/** All assignments of `names` to the values of the matrix of `id` (first atom slowest). */
export function assignments(id: string, names: readonly string[]): Record<string, string>[] {
  const dom = matrixOf(reg.semLogic(id)).domain;
  let out: Record<string, string>[] = [{}];
  for (const n of names) out = out.flatMap((a) => dom.map((d) => ({ ...a, [n]: d })));
  return out;
}

/** The atom names of a formula text, sorted. */
export function atomsOf(id: string, text: string): string[] {
  return [...atoms(parseFormula(text, reg.semLogic(id).signature))].sort();
}

/** Do the two formula texts take the same value under every assignment of their atoms? */
export function sameValues(id: string, a: string, b: string): boolean {
  const names = [...new Set([...atomsOf(id, a), ...atomsOf(id, b)])].sort();
  return assignments(id, names).every((x) => valueIn(id, a, x) === valueIn(id, b, x));
}

// ------------------------------------------------------------------ fold semantics (Lukasiewicz)

/** A sequent of a fold-semantics logic (contexts are multisets: the copies matter). */
export function foldSeq(id: string, text: string): Sequent {
  return parseSequent(text, reg.logic(id).calculus.signature, 'multiset');
}

export function foldVerdict(id: string, text: string): FoldVerdict {
  const f = reg.logic(id).fold;
  if (f === undefined) throw new Error(`logic '${id}' has no fold semantics`);
  return refuteByFold(f, foldSeq(id, text));
}

/** Is the sequent valid for the (exact) fold semantics of `id`? */
export const foldValid = (id: string, text: string): boolean => !foldVerdict(id, text).refuted;

/** The counter-valuation of an invalid sequent by value name, `undefined` when it is valid. */
export function foldCm(id: string, text: string): Record<string, string> | undefined {
  const v = foldVerdict(id, text);
  if (!v.refuted) return undefined;
  const dom = reg.logic(id).fold?.matrix.domain ?? [];
  return Object.fromEntries([...v.v].map(([k, ix]) => [k, dom[ix] ?? '?']));
}

/** Does the valuation (atom name -> value name) satisfy the sequent under the fold semantics of `id`? */
export function foldSatisfiedBy(id: string, text: string, assignment: Readonly<Record<string, string>>): boolean {
  const f = reg.logic(id).fold;
  if (f === undefined) throw new Error(`logic '${id}' has no fold semantics`);
  const v: Valuation = new Map(
    Object.entries(assignment).map(([k, name]) => {
      const i = f.matrix.domain.indexOf(name);
      if (i < 0) throw new Error(`value '${name}' is not in ${f.matrix.id}`);
      return [k, i] as const;
    }),
  );
  return foldSatisfies(f, foldSeq(id, text), v);
}

/** Every assignment of the atoms of `names` to the values of the fold matrix of `id`. */
export function foldAssignments(id: string, names: readonly string[]): Record<string, string>[] {
  const dom = reg.logic(id).fold?.matrix.domain ?? [];
  let out: Record<string, string>[] = [{}];
  for (const n of names) out = out.flatMap((a) => dom.map((d) => ({ ...a, [n]: d })));
  return out;
}

// ------------------------------------------------------------------ pools of formulas (as text)

/**
 * Formulas over `atomNames` with the unary `un` and the binary `bin` connectives (given as
 * functions that build text), by levels: level 0 are the atoms; level k adds `un(f)` and `bin(f, g)`
 * for f, g of level < k. Deduplicated, in order of first appearance.
 */
export function formulaPool(
  atomNames: readonly string[],
  un: readonly ((f: string) => string)[],
  bin: readonly ((f: string, g: string) => string)[],
  depth: number,
): string[] {
  let pool = [...atomNames];
  for (let k = 0; k < depth; k++) {
    const next = new Set(pool);
    for (const f of pool) for (const u of un) next.add(u(f));
    for (const f of pool) for (const g of pool) for (const b of bin) next.add(b(f, g));
    pool = [...next];
  }
  return pool;
}

/** Multisets (as sorted tuples with repetitions) of at most `max` elements of `fs`. */
export function multisetsUpTo(fs: readonly string[], max: number): string[][] {
  const out: string[][] = [[]];
  const go = (start: number, cur: string[]): void => {
    if (cur.length === max) return;
    for (let i = start; i < fs.length; i++) {
      const next = [...cur, fs[i] as string];
      out.push(next);
      go(i, next);
    }
  };
  go(0, []);
  return out;
}

// ------------------------------------------------------------------ derivations by hand

/** Apply rule `ruleId` of logic `id` to `premises` with the conclusion `goal` (the kernel checks the step). */
export function step(id: string, ruleId: string, goal: string, premises: readonly Proof[]): Proof {
  const calc = reg.logic(id).calculus;
  const rule = calc.rules.get(ruleId);
  if (rule === undefined) throw new Error(`no rule '${ruleId}' in ${id}`);
  const g = foldSeq(id, goal);
  for (const c of ruleCandidates(calc, rule, g)) {
    try {
      const p = infer(calc, ruleId, c.subst, premises);
      if (equalSequent(p.conclusion, g)) return p;
    } catch {
      // try the next candidate
    }
  }
  throw new Error(`'${ruleId}' does not give '${goal}' from the given premises`);
}
