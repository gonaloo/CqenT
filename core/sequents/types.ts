// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import type { Formula } from '../syntax/formula';
import type { Struct } from './struct';

export type ContextKind = 'sequence' | 'multiset' | 'set';

export type Label =
  | { readonly kind: 's' }
  | { readonly kind: 't' }
  | { readonly kind: 'pair'; readonly prem: Label; readonly conc: Label };

/** An inference object: a formula or an inference between inference objects. Sides are sets. */
export type Inf =
  Formula | { readonly kind: 'inf'; readonly left: readonly Inf[]; readonly right: readonly Inf[] };

/** Labelled item. Invariant: level(label) = level(body). */
export type LItem = { readonly label: Label; readonly body: Inf };

export type Sequent =
  | {
      readonly fmt: 'two';
      readonly ctx: ContextKind;
      readonly left: readonly Formula[];
      readonly right: readonly Formula[];
    }
  | {
      readonly fmt: 'anti';
      readonly ctx: ContextKind;
      readonly left: readonly Formula[];
      readonly right: readonly Formula[];
    }
  | { readonly fmt: 'one'; readonly ctx: ContextKind; readonly items: readonly Formula[] }
  | {
      readonly fmt: 'three';
      readonly ctx: ContextKind;
      readonly zero: readonly Formula[];
      readonly half: readonly Formula[];
      readonly one: readonly Formula[];
    }
  | {
      readonly fmt: 'labelled';
      readonly ctx: ContextKind;
      readonly left: readonly LItem[];
      readonly right: readonly LItem[];
    }
  | {
      readonly fmt: 'meta';
      readonly level: number /* >= 1 */;
      readonly anti: boolean;
      readonly premises: readonly Sequent[];
      readonly conclusions: readonly Sequent[];
    } // premises and conclusions are always sets
  // Display calculi and bunches (V25): both sides are structures; there is no context kind
  // (the `ac` operators of the signature canonicalise the structures when they are built).
  | { readonly fmt: 'struct'; readonly left: Struct; readonly right: Struct }
  // Hypersequent (V24): a multiset (or set) of two-sided components, `S₁ ‖ … ‖ Sₙ`.
  | {
      readonly fmt: 'hyper';
      readonly ctx: ContextKind;
      readonly components: readonly TwoSequent[];
    };

export type StructSequent = Extract<Sequent, { fmt: 'struct' }>;
export type TwoSequent = Extract<Sequent, { fmt: 'two' }>;

/** Glyphs accepted as the arrow of a two-sided format (see `arrowText`). */
export type SequentArrow = '⇒' | '⊢' | '|∼';

export type SequentFormat = {
  readonly fmt: Sequent['fmt'];
  readonly ctx: ContextKind;
  readonly minLeft?: number;
  readonly maxLeft?: number;
  readonly maxRight?: number;
  /** Minimum number of succedent formulas (Hilbert systems: 1). */
  readonly minRight?: number;
  /** Turnstile written between the sides of a two-sided sequent (default `⇒`; Hilbert `⊢`, KLM `|∼`). */
  readonly arrow?: SequentArrow;
  readonly level?: number;
  readonly maxConclusions?: number;
  /** Format of every component of a hypersequent (its own context, `maxRight`, ...). */
  readonly component?: SequentFormat;
  /** Minimum number of components of a hypersequent (default 1). */
  readonly minComponents?: number;
  /** `struct` sequents (bunches): the succedent is a single formula (a leaf). */
  readonly rightFormula?: boolean;
};
