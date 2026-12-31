// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Legal valuations of (possibly non-deterministic) matrices [AL05 Def. 3.1]: an assignment of
// values to the subformulas of a set of formulas that respects every operation table. Atoms are
// keyed by their name (as in every valuation); compound formulas by `formulaKey`.
//
// A partial legal valuation over a set of formulas closed under subformulas always extends to a
// total one, because every output set is non-empty (this is what lets validity be decided on the
// subformulas of the object alone). The same holds for uniform valuations [TB25 Def. 3.2.16]:
// a function from tuples of argument values to values, chosen once per connective, is extended
// by any legal choice on the tuples that do not occur.

import type { Formula } from '../syntax/formula';
import { formulaKey } from '../syntax/formulas';
import { atomChoices, tableIndex } from './matrix';
import type { Matrix, ValueIx } from './matrix';

export class NMatrixError extends Error {}

/** Values of every subformula: atoms by name, compound formulas by `formulaKey`. */
export type LegalValuation = ReadonlyMap<string, ValueIx>;

export type LegalOptions = {
  /**
   * Uniform valuations: the value of `#(φ₁…φₙ)` depends only on the values of the φᵢ [TB25
   * Def. 3.2.16], so two occurrences of a connective on equal argument values get equal values.
   */
  readonly uniform?: boolean;
  /** Values each atom may take (default: `atomChoices` of the matrix). */
  readonly atomChoices?: (name: string) => readonly ValueIx[];
};

/** Subformulas in post-order (children before parents), without duplicates. */
function postOrder(fs: readonly Formula[]): Formula[] {
  const seen = new Set<string>();
  const out: Formula[] = [];
  const go = (f: Formula): void => {
    const k = formulaKey(f);
    if (seen.has(k)) return;
    seen.add(k);
    if (f.kind === 'app') f.args.forEach(go);
    out.push(f);
  };
  fs.forEach(go);
  return out;
}

/** Key under which a valuation stores the value of `f`: the name of an atom, else `formulaKey`. */
export const valuationKey = (f: Formula): string => (f.kind === 'atom' ? f.name : formulaKey(f));

/** Number of legal valuations is exponential: this is a lazy generator. */
export function* legalValuations(
  m: Matrix,
  formulas: readonly Formula[],
  opts: LegalOptions = {},
): Generator<LegalValuation> {
  const order = postOrder(formulas);
  const size = m.domain.length;
  const cur = new Map<string, ValueIx>();
  const chosen = new Map<string, ValueIx>(); // uniform: (connective, argument values) -> value
  const choicesOf = opts.atomChoices ?? ((name: string) => atomChoices(m, name));

  function* go(i: number): Generator<LegalValuation> {
    const f = order[i];
    if (f === undefined) {
      yield new Map(cur);
      return;
    }
    const key = valuationKey(f);
    let options: readonly ValueIx[];
    let tupleKey: string | undefined;
    switch (f.kind) {
      case 'atom':
        options = choicesOf(f.name);
        break;
      case 'const': {
        const c = m.constants.get(f.id);
        if (c === undefined) throw new NMatrixError(`Matrix '${m.id}' has no constant '${f.id}'`);
        options = [c];
        break;
      }
      case 'pred':
      case 'quant':
        // a predicate or quantified formula is a free leaf (a fixed-point filter constrains it)
        options = choicesOf(key);
        break;
      case 'app': {
        const t = m.ops.get(f.op);
        if (t === undefined) throw new NMatrixError(`Matrix '${m.id}' has no operation '${f.op}'`);
        const args = f.args.map((a) => cur.get(valuationKey(a)) ?? -1);
        const cell = t.out[tableIndex(args, size)];
        if (cell === undefined) throw new NMatrixError(`Bad table for '${f.op}'`);
        options = typeof cell === 'number' ? [cell] : cell;
        if (opts.uniform === true) {
          tupleKey = `${f.op}:${args.join(',')}`;
          const forced = chosen.get(tupleKey);
          if (forced !== undefined) options = [forced];
        }
        break;
      }
    }
    const fresh = tupleKey !== undefined && !chosen.has(tupleKey);
    for (const o of options) {
      cur.set(key, o);
      if (fresh && tupleKey !== undefined) chosen.set(tupleKey, o);
      yield* go(i + 1);
    }
    if (fresh && tupleKey !== undefined) chosen.delete(tupleKey);
    cur.delete(key);
  }
  yield* go(0);
}
