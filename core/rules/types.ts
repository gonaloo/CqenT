// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import type { Formula, FormulaPat, Term } from '../syntax/formula';
import type { Signature } from '../syntax/signature';
import type { Struct, StructCtx } from '../sequents/struct';
import type { ContextKind, Inf, Label, LItem, Sequent, SequentFormat } from '../sequents/types';

export type Item<P> =
  | { readonly kind: 'one'; readonly pat: P }
  | { readonly kind: 'cvar'; readonly name: string } // Γ Δ Π Σ Θ
  | { readonly kind: 'copies'; readonly pat: P; readonly n: number } // A{n}: bounded contraction
  | { readonly kind: 'lcvar'; readonly label: LabelPat; readonly name: string } // l:Γ (G3SKω)
  // □Δ: the formulas `op(x)` of a side, with Δ bound to their arguments x (V23). Formula slots only.
  | { readonly kind: 'mapped'; readonly op: string; readonly name: string };

export type LabelPat =
  | { readonly kind: 's' }
  | { readonly kind: 't' }
  | { readonly kind: 'lvar'; readonly name: string }
  | { readonly kind: 'bar'; readonly arg: LabelPat }
  | { readonly kind: 'pair'; readonly prem: LabelPat; readonly conc: LabelPat };

export type InfPat =
  | FormulaPat
  | {
      readonly kind: 'inf';
      readonly left: readonly Item<InfPat>[];
      readonly right: readonly Item<InfPat>[];
    };

export type LItemPat = { readonly label: LabelPat; readonly body: InfPat };

export type SequentPat =
  | {
      readonly fmt: 'two' | 'anti';
      readonly left: readonly Item<FormulaPat>[];
      readonly right: readonly Item<FormulaPat>[];
    }
  | { readonly fmt: 'one'; readonly items: readonly Item<FormulaPat>[] }
  | {
      readonly fmt: 'three';
      readonly zero: readonly Item<FormulaPat>[];
      readonly half: readonly Item<FormulaPat>[];
      readonly one: readonly Item<FormulaPat>[];
    }
  | {
      readonly fmt: 'labelled';
      readonly left: readonly Item<LItemPat>[];
      readonly right: readonly Item<LItemPat>[];
    }
  | {
      readonly fmt: 'meta';
      readonly level: number;
      readonly anti: boolean;
      readonly premises: readonly Item<SequentPat>[];
      readonly conclusions: readonly Item<SequentPat>[];
    }
  | {
      // Ξ ‖ Γ ⇒ Δ ‖ …: components are two-sided patterns; Ξ-like items bind lists of sequents.
      // `componentCtx`: context kind of the instantiated components (default: that of the hypersequent).
      readonly fmt: 'hyper';
      readonly components: readonly Item<TwoPat>[];
      readonly componentCtx?: ContextKind;
    }
  | { readonly fmt: 'struct'; readonly left: StructPat; readonly right: StructPat }
  | { readonly fmt: 'svar'; readonly name: string }; // π, δ: a whole sequent

/**
 * Pattern of a structure (V25). `snode` of an `ac` operator matches its children as a multiset
 * (or set), with the EXACT arity unless `rest` names the list that collects the other children.
 * `ctx` (`Y⟦fill⟧`, P5.4a) matches every position of the structure where `fill` matches; its
 * binding is a `StructCtx` stored in `Subst.f` under `ctxBindingKey(name)`.
 */
export type StructPat =
  | { readonly kind: 'sleaf'; readonly pat: FormulaPat }
  | { readonly kind: 'svar'; readonly name: string } // X Y Z W U V
  | { readonly kind: 'ctx'; readonly name: string; readonly fill: StructPat } // Y⟦fill⟧
  | {
      readonly kind: 'snode';
      readonly op: string;
      readonly args: readonly StructPat[];
      readonly rest?: string;
    };

/** A two-sided pattern (the `two` variant of `SequentPat` also stands for antisequents). */
export type TwoPat = {
  readonly fmt: 'two';
  readonly left: readonly Item<FormulaPat>[];
  readonly right: readonly Item<FormulaPat>[];
};

export type PremisePat =
  | SequentPat
  | {
      readonly fmt: 'each';
      readonly bind: string;
      readonly over: string;
      /** The element must be `op(…)`; its immediate subformulas are bound to `into` (SR⊃ of G3LC). */
      readonly split?: { readonly op: string; readonly into: readonly string[] };
      /**
       * Binds the context variable `name` to the rest of `over` (without this element) followed by
       * the formulas of `from` whose head is `only` (a projection onto one connective).
       */
      readonly rest?: { readonly name: string; readonly from: string; readonly only: string };
      readonly pat: SequentPat;
    }; // variadic premises (L⇒)

export type FormulaClass =
  | 'atom'
  | 'negAtom'
  | 'literal'
  | 'const'
  | 'atomic' // an atom or a predication of a declared predicate (P(x)): identities of G3 and G0
  | 'pred' // a predicate formula (T t, Val(t, u)): the identity of logics with T (V9)
  | { readonly pred: string }
  | { readonly const: string }
  | { readonly negConst: string }
  | { readonly head: string }
  | { readonly built: string }; // built from predications of a predicate by connectives (`built:val`)

export type Condition =
  | { readonly kind: 'is'; readonly fvar: string; readonly cls: readonly FormulaClass[] }
  | { readonly kind: 'each'; readonly cvar: string; readonly cls: readonly FormulaClass[] }
  | { readonly kind: 'nonempty' | 'empty'; readonly cvar: string }
  | { readonly kind: 'disjoint'; readonly a: string; readonly b: string }
  | { readonly kind: 'noComplementary'; readonly cvar: string }
  | { readonly kind: 'contains' | 'lacks'; readonly cvar: string; readonly pat: FormulaPat }
  | { readonly kind: 'notEmptySequent'; readonly svar: string } // π ≠ ∅ₙ₋₁
  | { readonly kind: 'axiomInstances'; readonly cvar: string; readonly calculus: string } // witnesses in Subst.w
  // `valid(A ⇒ B)`: the instantiated two-sided sequent is classically valid (all valuations of
  // its atoms, at most 14; V27). Part of the trusted base: it fails loudly, never passes by default.
  | { readonly kind: 'semValid'; readonly seq: TwoPat }
  // `fresh(y)`: `y` is bound to a variable term that is not free in the instantiated conclusion of
  // the rule owning the condition (R7.2). `scope` is the id of that rule, fixed when the rule is
  // compiled (R9.5); a condition without it cannot be evaluated (ConditionError).
  | { readonly kind: 'fresh'; readonly tvar: string; readonly scope?: string }
  | { readonly kind: 'not'; readonly c: Condition }
  | { readonly kind: 'any'; readonly cs: readonly Condition[] };

export type SourceRef = { readonly ref: string; readonly where: string };

export type RuleSchema = {
  readonly id: string;
  readonly label: { readonly unicode: string; readonly latex: string };
  readonly premises: readonly PremisePat[];
  readonly conclusion: SequentPat;
  readonly conditions: readonly Condition[];
  readonly role: 'axiom' | 'operational' | 'structural';
  readonly structural?: {
    readonly kind: 'identity' | 'cut' | 'weakening' | 'contraction' | 'exchange' | 'other';
    readonly slot?:
      | 'left'
      | 'right'
      | 'items'
      | 'zero'
      | 'half'
      | 'one'
      | 'premises'
      | 'conclusions'
      | 'components';
  };
  readonly connective?: string;
  readonly invertible?: boolean;
  /** `false`: the proof search skips the rule (verifier and Constructor still apply it). */
  readonly search?: boolean;
  readonly source?: SourceRef;
};

export type Calculus = {
  readonly id: string;
  readonly signature: Signature;
  readonly format: SequentFormat;
  readonly rules: ReadonlyMap<string, RuleSchema>;
  readonly subcalculi: ReadonlyMap<string, Calculus>; // used by axiomInstances
};

export type Subst = {
  readonly f: ReadonlyMap<string, Formula | Inf | Sequent | Term | Struct | StructCtx>; // fvar, svar, term variable; ctx (own key)
  readonly c: ReadonlyMap<string, readonly (Formula | LItem | Inf | Sequent | Struct)[]>; // cvar, lcvar, rest
  readonly l: ReadonlyMap<string, Label>;
  /** Bound-variable metavariables (`x` of `∀x A`) and the variable each one stands for. */
  readonly v?: ReadonlyMap<string, string>;
  readonly w?: ReadonlyMap<string, readonly { readonly rule: string; readonly subst: Subst }[]>;
};

export const emptySubst: Subst = { f: new Map(), c: new Map(), l: new Map() };
