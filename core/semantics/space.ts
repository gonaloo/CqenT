// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Spaces of valuations (V16). A valuation is a PARTIAL map: atoms by name, compound formulas by
// `formulaKey`; `evalFormula` consults the map first and the deterministic table afterwards. A
// space says which valuations count:
//   - `atoms`   an assignment to the atoms, extended through the tables (every matrix of v1);
//   - `legal`   every assignment to the subformulas that respects the tables, also the
//               non-deterministic ones [AL05 Def. 3.1] (Schütte tables [TB25 Def. 3.2.12]);
//   - `uniform` the legal ones where the value of a compound formula depends only on the values
//               of its arguments [TB25 Def. 3.2.16].
//
// A `fixpoint` filter (V10) keeps, over the `atoms` base, the valuations that also give a value to
// `T n` for every name `n` of the closure of the formulas under denotation, with v(T n) = v(τ(n))
// [R12 Def. 3.1, Rip13 Def. 1]; `T⌜A⌝` takes the value of A directly (see `evalFormula`). The
// closure does not depend on the rest of the language, so the enumeration is exact in the finite
// fragment. The space may be EMPTY (classical two values with a liar [R12 p. 359]): that is a
// «vacuous» answer, never a «valid» one.

import type { Formula } from '../syntax/formula';
import { nameTerm, pred } from '../syntax/formula';
import { atoms, formulaKey } from '../syntax/formulas';
import type { Signature } from '../syntax/signature';
import { evalFormula } from './evaluate';
import { atomChoices } from './matrix';
import type { Matrix, ValueIx } from './matrix';
import { legalValuations } from './nmatrix';

export type ValSpace = {
  readonly base: 'atoms' | 'legal' | 'uniform';
  /** Id of the truth predicate whose fixpoints are kept (V10); only over the `atoms` base. */
  readonly fixpoint?: string;
};

export const ATOMS_SPACE: ValSpace = { base: 'atoms' };

export class SpaceError extends Error {}

/** A valuation of the atoms of a standard: name -> value (compound formulas may be present). */
export type SpaceValuation = ReadonlyMap<string, ValueIx>;

/**
 * All assignments of `names` over a domain of `size` values; the first atom varies slowest.
 * `choices` restricts the values of each atom (ascending lists; see `AtomValues`).
 */
export function* atomValuations(
  names: readonly string[],
  size: number,
  choices?: (name: string) => readonly ValueIx[],
): Generator<SpaceValuation> {
  const lists = names.map((n) => choices?.(n) ?? Array.from({ length: size }, (_, i) => i));
  if (lists.some((l) => l.length === 0)) return;
  const ix = names.map(() => 0);
  for (;;) {
    yield new Map(names.map((n, i) => [n, lists[i]?.[ix[i] ?? 0] ?? 0]));
    let k = names.length - 1;
    while (k >= 0 && (ix[k] ?? 0) + 1 === (lists[k]?.length ?? 0)) {
      ix[k] = 0;
      k--;
    }
    if (k < 0) return;
    ix[k] = (ix[k] ?? 0) + 1;
  }
}

/** Names `n` of the arguments `T n` of the predicate `predId` in `f`, also inside quotations. */
function truthNames(f: Formula, predId: string, out: Set<string>): void {
  if (f.kind === 'app') f.args.forEach((a) => truthNames(a, predId, out));
  else if (f.kind === 'quant') truthNames(f.body, predId, out);
  else if (f.kind === 'pred') {
    for (const t of f.args) {
      if (t.kind === 'quote') truthNames(t.body, predId, out);
      else if (f.op === predId && t.kind === 'name') out.add(t.id);
    }
  }
}

/**
 * The names of the closure under denotation of the table of names of the signature (the language
 * of the query is that finite system, V5; R12 p. 359: with two classical values a liar leaves no
 * model at all, whatever the sequent says) and of the names of `fs`, with the formulas whose atoms
 * the valuation has to cover. First the names of `fs`, then the rest of the table in order.
 */
function nameClosure(
  fs: readonly Formula[],
  predId: string,
  sig: Signature | undefined,
): { readonly names: readonly string[]; readonly formulas: readonly Formula[] } {
  const found = new Set<string>();
  for (const f of fs) truthNames(f, predId, found);
  // the table is closed (every denotation mentions declared names): its names are its own closure
  const ordered = [...[...found].sort(), ...[...(sig?.names.keys() ?? [])].filter((n) => !found.has(n))];
  const names: string[] = [];
  const formulas: Formula[] = [...fs];
  for (const n of ordered) {
    const den = sig?.names.get(n);
    if (den === undefined) throw new SpaceError(`Name '${n}' has no denotation in the signature`);
    names.push(n);
    formulas.push(den);
  }
  return { names, formulas };
}

/**
 * Fixpoint space (V10): assignments to the atoms and to `T n` for the names of the closure with
 * v(T n) = v(τ(n)). Lazy; the order is: atoms (first one slowest), then the names.
 */
function* fixpointValuations(
  predId: string,
  m: Matrix,
  fs: readonly Formula[],
  choices: ((name: string) => readonly ValueIx[]) | undefined,
  sig: Signature | undefined,
): Generator<SpaceValuation> {
  const { names, formulas } = nameClosure(fs, predId, sig);
  const atomNames = [...new Set(formulas.flatMap(atoms))].sort();
  const keys = names.map((n) => formulaKey(pred(predId, nameTerm(n))));
  const dens = names.map((n) => sig?.names.get(n) as Formula);
  const pick = choices ?? ((name: string) => atomChoices(m, name));
  const lists = keys.map((k) => pick(k));
  if (lists.some((l) => l.length === 0)) return;
  for (const base of atomValuations(atomNames, m.domain.length, choices)) {
    const ix = keys.map(() => 0);
    for (;;) {
      const v = new Map(base);
      keys.forEach((k, i) => v.set(k, lists[i]?.[ix[i] ?? 0] ?? 0));
      if (dens.every((d, i) => evalFormula(m, d, v) === v.get(keys[i] ?? ''))) yield v;
      let k = keys.length - 1;
      while (k >= 0 && (ix[k] ?? 0) + 1 === (lists[k]?.length ?? 0)) {
        ix[k] = 0;
        k--;
      }
      if (k < 0) break;
      ix[k] = (ix[k] ?? 0) + 1;
    }
  }
}

/**
 * The valuations of `space` that matter for the formulas `fs` (the subformulas of an object),
 * evaluated with the matrix `m`. `choices` restricts the atoms. `sig` gives the table of names
 * (fixpoint spaces only). Lazy, in a fixed order.
 */
export function* spaceValuations(
  space: ValSpace | undefined,
  m: Matrix,
  fs: readonly Formula[],
  choices?: (name: string) => readonly ValueIx[],
  sig?: Signature,
): Generator<SpaceValuation> {
  const base = space?.base ?? 'atoms';
  if (space?.fixpoint !== undefined) {
    if (base !== 'atoms') {
      throw new SpaceError("The 'fixpoint' filter needs the 'atoms' base (V17: one matrix, no Nmatrix)");
    }
    yield* fixpointValuations(space.fixpoint, m, fs, choices, sig);
    return;
  }
  if (base === 'atoms') {
    const names = [...new Set(fs.flatMap(atoms))].sort();
    yield* atomValuations(names, m.domain.length, choices);
    return;
  }
  yield* legalValuations(m, fs, {
    uniform: base === 'uniform',
    atomChoices: choices ?? ((name) => atomChoices(m, name)),
  });
}
