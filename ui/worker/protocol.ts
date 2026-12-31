// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Messages between the interface and the compute worker. Everything is plain data (it must
// survive structured cloning): kernel `Proof` objects never cross; proofs travel as ProofJSON
// and are replayed through `infer` (core/export/json `fromJSON`) on the receiving side.

import type { ProofJSON } from '../../core/export/json';
import type { UnknownDetail } from '../../core/search/result';
import type { Sequent } from '../../core/sequents/types';
import type { Group, ModelView } from '../lib/describe';
import type { NamesEnv } from '../lib/names';

export type Extras = Readonly<Record<string, string>>;

/** `globalSubst`: global validity of a schema, with the formulas of a pool put for its letters [CERvR20]. */
export type NotionChoice =
  'default' | 'local' | 'global' | 'global2' | 'absGlobal' | 'globalSubst';

export type SearchRequest = {
  readonly kind: 'search';
  readonly extras: Extras;
  /** Names (V5) declared in the signature of the logic before the search. */
  readonly names?: NamesEnv;
  readonly logicId: string;
  readonly goal: Sequent;
  readonly maxNodes?: number;
};

/** Derivability from hypotheses [Fre16 §4]: the search never answers «not derivable». */
export type HypRequest = {
  readonly kind: 'hyp';
  readonly extras: Extras;
  readonly names?: NamesEnv;
  readonly logicId: string;
  /** The hypotheses, as typed (one sequent each). */
  readonly hypotheses: readonly string[];
  readonly goal: Sequent;
};

export type TableRequest = {
  readonly kind: 'table';
  readonly extras: Extras;
  readonly names?: NamesEnv;
  /** The inference or metainference as typed by the user. */
  readonly text: string;
  /** The logic whose signature parses the text. */
  readonly language: string;
  readonly notion: NotionChoice;
  readonly maxLevel: number;
  readonly tags?: readonly string[];
};

export type ComputeRequest = SearchRequest | TableRequest | HypRequest;

export type ErrorView = {
  readonly kind: 'format' | 'match' | 'inconsistency' | 'parse' | 'definition' | 'names' | 'other';
  readonly message: string;
};

/** The three honest states of a search, plus failures. */
export type SearchView =
  | { readonly status: 'proved'; readonly proof: ProofJSON }
  | {
      readonly status: 'refuted';
      readonly basis: 'exhaustive-cut-free' | 'equivalence';
      readonly via?: string;
      readonly citation?: string;
      readonly model?: ModelView;
      readonly refuteOnly?: boolean;
    }
  | {
      readonly status: 'unknown';
      readonly reason: 'budget' | 'incomplete-search';
      /** Reason code: why non-derivability cannot be concluded. */
      readonly detail: UnknownDetail;
      /** Citation from the definition of the logic (e.g. why no completeness theorem is known). */
      readonly citation?: string;
    }
  | { readonly status: 'error'; readonly error: ErrorView };

export type CellStatus =
  | 'valid'
  | 'invalid'
  /** The space of valuations is empty: neither valid nor invalid (never counts as valid). */
  | 'vacuous'
  | 'derivable'
  | 'not-derivable'
  | 'unknown'
  | 'out-of-language';

export type RowView = {
  readonly logicId: string;
  readonly name: { readonly es: string; readonly en: string };
  readonly group: Group;
  /** Tags of the logic (the filter of the table). */
  readonly tags: readonly string[];
  /**
   * `semantic`: matrices and standards. `calculus`: proof search. `theorem`: the answer comes from a
   * cited theorem (`rule_derivability`: derivable in the calculus iff valid in a semantics); there
   * is no proof object, so it is never shown as «verified by the kernel».
   */
  readonly kind: 'semantic' | 'calculus' | 'theorem';
  readonly status: CellStatus;
  /** Where the answer comes from. */
  readonly how?:
    | 'exhaustive'
    | 'theorem'
    | 'search-exhaustive'
    | 'equivalence'
    | 'budget'
    | 'incomplete'
    | 'calculus-decision';
  readonly via?: string;
  readonly citation?: string;
  /** Reason code of an «unknown» cell. */
  readonly detail?: UnknownDetail;
  readonly model?: ModelView;
  /** The counter-model comes from a sound-only semantics (it refutes, it never validates). */
  readonly refuteOnly?: boolean;
  readonly proof?: ProofJSON;
  /** Indented text of a proof (always present for derivable rows). */
  readonly outline?: readonly string[];
  readonly missing?: readonly string[];
  readonly notion?: string;
  /** «Valid» of a schema that is not exact: no counter-instance was found, which proves nothing. */
  readonly inexact?: true;
  readonly note?: 'D16';
  readonly encodedAs?: string;
};

export type TableView = {
  readonly parsed: string;
  readonly level: number | null;
  readonly atoms: number;
  readonly rows: readonly RowView[];
};

export type ComputeResponse =
  | { readonly kind: 'search'; readonly result: SearchView }
  | { readonly kind: 'table'; readonly table: TableView }
  | { readonly kind: 'error'; readonly error: ErrorView };
