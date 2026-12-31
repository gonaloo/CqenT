// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Derivability from hypotheses [Fre16 §4, p. 120]: a metasequent `S ⇒ s` is valid in a calculus when
// `s` has a derivation whose leaves are all in `S` (the leaves are the kernel's `assume` proofs, so the
// proof carries its hypotheses). The search is the backward search of `search`, with the hypotheses as
// closed leaves, the generated inverses (`derive.inverses`) and Cut on the subformulas of the problem.
// It never answers "refuted": a failure only says that nothing was found (a semantic argument or a
// completeness theorem has to show non-derivability).

import type { Calculus } from '../rules/types';
import type { Sequent } from '../sequents/types';
import type { Formula, Term } from '../syntax/formula';
import { formulaKey } from '../syntax/formulas';
import { search } from './backward';
import type { SearchOptions, SearchResult } from './result';

export type HypSearchOptions = Omit<SearchOptions, 'hyp'> & {
  /** Cut formulas to try (default: the subformulas of the hypotheses and of the goal). */
  readonly cutFormulas?: readonly Formula[];
  /** Cut applications allowed along one branch (default 2). */
  readonly maxCuts?: number;
};

function termFormulas(
  t: Term,
  out: Map<string, Formula>,
  names: ReadonlyMap<string, Formula>,
): void {
  if (t.kind === 'quote') subformulas(t.body, out, names);
  else if (t.kind === 'name') {
    const d = names.get(t.id);
    if (d !== undefined) subformulas(d, out, names);
  } else if (t.kind === 'fn') t.args.forEach((a) => termFormulas(a, out, names));
}

function subformulas(
  f: Formula,
  out: Map<string, Formula>,
  names: ReadonlyMap<string, Formula>,
): void {
  const k = formulaKey(f);
  if (out.has(k)) return;
  out.set(k, f);
  if (f.kind === 'app') f.args.forEach((a) => subformulas(a, out, names));
  else if (f.kind === 'quant') subformulas(f.body, out, names);
  else if (f.kind === 'pred') f.args.forEach((t) => termFormulas(t, out, names));
}

function sequentFormulas(
  s: Sequent,
  out: Map<string, Formula>,
  names: ReadonlyMap<string, Formula>,
): void {
  switch (s.fmt) {
    case 'two':
    case 'anti':
      [...s.left, ...s.right].forEach((f) => subformulas(f, out, names));
      return;
    case 'one':
      s.items.forEach((f) => subformulas(f, out, names));
      return;
    case 'three':
      [...s.zero, ...s.half, ...s.one].forEach((f) => subformulas(f, out, names));
      return;
    default:
      return;
  }
}

/** The subformulas (quotations and denotations of the declared names included) of the formulas of the given sequents. */
export function subformulasOf(
  seqs: readonly Sequent[],
  names: ReadonlyMap<string, Formula> = new Map(),
): Formula[] {
  const out = new Map<string, Formula>();
  seqs.forEach((s) => sequentFormulas(s, out, names));
  return [...out.values()];
}

/**
 * Search a derivation of `goal` from `hypotheses` in `calc`. `proved` carries a kernel proof whose
 * `hypotheses` are the ones used; anything else is `unknown`.
 */
export function deriveFromHypotheses(
  calc: Calculus,
  hypotheses: readonly Sequent[],
  goal: Sequent,
  opts: HypSearchOptions = {},
): SearchResult {
  const { cutFormulas, maxCuts, ...rest } = opts;
  const cuts = cutFormulas ?? subformulasOf([goal, ...hypotheses], calc.signature.names);
  // iterative deepening on the number of Cuts: a derivation with few of them is found before the
  // search drowns in the many Cut formulas
  let last: SearchResult | null = null;
  for (let c = 0; c <= (maxCuts ?? 2); c++) {
    last = search(calc, goal, {
      maxDepth: 10,
      maxNodes: 30_000,
      contractionBudget: 1,
      ...rest,
      complete: false,
      hyp: { hypotheses, cutFormulas: cuts, maxCuts: c },
    });
    if (last.status === 'proved') return last;
  }
  return last as SearchResult;
}
