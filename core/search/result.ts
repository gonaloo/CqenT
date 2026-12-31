// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import type { Proof } from '../kernel';
import type { Counterexample } from '../semantics/standard';
import type { Sequent } from '../sequents/types';
import type { Formula } from '../syntax/formula';

/**
 * Derivation from hypotheses (core/search/hyp.ts): a leaf may be one of `hypotheses` (also with weakenings
 * on the formulas it does not mention), the rules with `search: false` that are operational (generated
 * inverses) are used, and the Cut rules of the calculus are tried on the formulas of `cutFormulas`, at
 * most `maxCuts` of them along one branch.
 */
export type HypOptions = {
  readonly hypotheses: readonly Sequent[];
  readonly cutFormulas: readonly Formula[];
  readonly maxCuts: number;
};

export type SearchOptions = {
  readonly hyp?: HypOptions;
  readonly maxNodes?: number;
  readonly maxDepth?: number;
  /** Extra copies of formulas that contraction may introduce along one branch. */
  readonly contractionBudget?: number;
  /** The calculus is declared decidable by this search (no contraction). */
  readonly complete?: boolean;
  /** Loop check identifies sequents that differ only in repeated formulas (contraction is admissible). */
  readonly loopModuloContraction?: boolean;
  /**
   * First order: the terms that L∀ and R∃ instantiate. termDepth 0 = variables and constants,
   * 1 = also one application of a declared function (default 0); perFormula = instances of one
   * principal formula along a branch (default 2). Never a completeness claim.
   */
  readonly instances?: { readonly termDepth?: number; readonly perFormula?: number };
};

export type SearchResult =
  | { readonly status: 'proved'; readonly proof: Proof }
  | {
      readonly status: 'refuted';
      readonly basis: 'exhaustive-cut-free' | 'equivalence';
      readonly via?: string;
      readonly countermodel?: Counterexample;
    }
  | {
      readonly status: 'unknown';
      readonly reason: 'budget' | 'incomplete-search';
      /** Why the search could not conclude non-derivability (shown by the interface). */
      readonly detail: UnknownDetail;
    };

/**
 * Reason code of an «unknown» answer.
 *   - `contraction-active`: a contraction rule is available, so the exploration is never
 *     exhaustive (and the budget ran out): non-derivability cannot be concluded;
 *   - `node-limit` / `depth-limit`: the search was cut by the node or depth limit;
 *   - `no-completeness-theorem`: the exploration finished without a proof, but nothing proves
 *     the cut-free search complete for this calculus (e.g. 3SK, doubt D14);
 *   - `no-search`: the logic declares `search.strategy: none` (no proof search is run).
 */
export type UnknownDetail =
  'contraction-active' | 'node-limit' | 'depth-limit' | 'no-completeness-theorem' | 'no-search';
