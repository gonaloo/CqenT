// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Typed form of the YAML definition documents (validated by logics/schema.json in the loader)
// and of the compiled logics produced from them.

import type { Calculus, SourceRef } from '../rules/types';
import type { StructOpSpec } from '../syntax/signature';
import type { KripkeSpec } from '../semantics/kripke';
import type { EachPremiseSrc } from '../rules/parsePattern';
import type { FoldSemantics } from '../semantics/fold-reading';
import type { SequentSemantics } from '../semantics/sequent-sem';
import type { EncodeSpec } from './encodings';
import type { TranslationSpec, TranslationTarget } from '../transform/translate';
import type { SemLogic } from '../semantics/standard';
import type { Matrix } from '../semantics/matrix';
import type { PrefKind } from '../semantics/preferential';
import type { TernarySyntax } from '../semantics/ternary';

export class DefinitionError extends Error {
  constructor(message: string) {
    super(message);
    this.name = 'DefinitionError';
  }
}

export type SourceRefDoc = { readonly ref: string; readonly where: string };

export type ConnectiveSpec = {
  readonly id: string;
  readonly arity: number;
  readonly fixity: 'prefix' | 'postfix' | 'infixl' | 'infixr' | 'infixn';
  readonly prec: number;
  readonly unicode: string;
  readonly aliases?: readonly string[];
  readonly latex: string;
  /** LaTeX of alternative glyphs selectable through `language.display`. */
  readonly latex_variants?: Readonly<Record<string, string>>;
  /** Quantifier (∀, ∃): prefix, arity 1; chosen with `language.quantifiers`. */
  readonly binder?: boolean;
};

/** `language.terms` of a first-order logic (R7.2); every field has a default. */
export type TermsDoc = {
  /** Base names; the object form with `indexed: true` also admits `x1`, `x′`. */
  readonly variables?: readonly string[] | { readonly names: readonly string[]; readonly indexed?: boolean };
  readonly constants?: readonly string[];
  /** Function symbols with their arity (>= 1). */
  readonly functions?: Readonly<Record<string, number>>;
  /** First-order predicate symbols with their arity (>= 1). */
  readonly predicates?: Readonly<Record<string, number>>;
};

/** A predicate over terms (V5-V9): `tr` (T t), `val` (Val(t, u)). */
export type PredicateSpec = {
  readonly id: string;
  readonly arity: number;
  readonly unicode: string;
  readonly aliases?: readonly string[];
  readonly latex?: string;
};

export type VocabularyDoc = {
  readonly cqent: 1;
  readonly kind: 'vocabulary';
  readonly id?: string;
  readonly connectives: readonly ConnectiveSpec[];
  readonly predicates?: readonly PredicateSpec[];
  /** Structural operators of display calculi and bunches (V25); a logic picks them with `language.struct_ops`. */
  readonly structural_operators?: readonly StructOpSpec[];
};

/**
 * A table of names (V5): `names` maps each name to the text of its denotation. A name used in
 * formula position inside a denotation abbreviates that denotation (V6). `params` are formula
 * variables (`B` of the Curry sentence) given when the table is applied.
 */
export type NamesDoc = {
  readonly cqent: 1;
  readonly kind: 'names';
  readonly id: string;
  readonly name: { readonly es: string; readonly en: string };
  readonly names: Readonly<Record<string, string>>;
  readonly params?: readonly string[];
  /**
   * Pairs `[n, m]` of names with `den(m)` the negation of `den(n)` (R5(2)): the supervaluation
   * variants (b) and (c) of Kri75 p. 711 restrict the total extensions with them.
   */
  readonly neg_of?: readonly (readonly [string, string])[];
  /** Free labels; the interface hides the tables tagged `sentence-system` from the names panel. */
  readonly tags?: readonly string[];
  readonly sources?: readonly SourceRefDoc[];
};

/** `bridges` entry of a logic: an object of this logic holds iff its image by `translation` holds in `target`. */
export type BridgeDoc = {
  readonly translation: string;
  readonly target: string;
  readonly source?: SourceRefDoc;
};

/**
 * A translation as data (V29). `type: maps`: mutually recursive formula maps (`clauses`, one per
 * map and connective; `image` is a term such as `with(whynot(pos#0), whynot(pos#1))`, where `m#i`
 * sends argument i through map m and `#i` leaves it) and the way they act on `Γ ⇒ Δ` (`sequent`).
 * `type: descent`: the sequent-to-formula fold, `steps` times or `full`. `type: correlate`:
 * DARMD Def. 18, an inference as a metainference.
 */
export type TranslationDoc = {
  readonly cqent: 1;
  readonly kind: 'translation';
  readonly id: string;
  readonly name: { readonly es: string; readonly en: string };
  readonly type: 'maps' | 'descent' | 'correlate';
  /** Logic of the source / target language (required by `maps`). */
  readonly from?: string;
  readonly to?: string;
  readonly maps?: readonly string[];
  readonly clauses?: readonly { readonly map: string; readonly connective: string; readonly image: string }[];
  readonly constants?: readonly { readonly map: string; readonly constant: string; readonly image: string }[];
  readonly sequent?: {
    readonly left: { readonly map: string; readonly wrap?: string };
    readonly right: { readonly map: string; readonly wrap?: string };
    readonly negation?: string;
  };
  readonly fold?: { readonly empty: 'negate' | 'constants' | 'single' };
  readonly steps?: number | 'full';
  readonly sources?: readonly SourceRefDoc[];
};

/** A compiled translation: the interpreted spec and, for `maps`, the target it writes into. */
export type CompiledTranslation = {
  readonly id: string;
  readonly name: { readonly es: string; readonly en: string };
  readonly from?: string;
  readonly to?: string;
  readonly spec: TranslationSpec;
  readonly target?: TranslationTarget;
  readonly sources: readonly SourceRef[];
  readonly doc: TranslationDoc;
};

/** The methods of a `truth-scheme` document (sheet docs/fichas/sistemas-de-oraciones.md, section 5). */
export type TruthMethod =
  | 'acceptable'
  | 'kripke-least'
  | 'kripke-all'
  | 'kripke-maximal'
  | 'kripke-intrinsic'
  | 'supervaluation'
  | 'revision-n'
  | 'revision-sharp'
  | 'revision-star';

/**
 * A way of analysing a finite system of sentences (a `names` table): `matrix` is the Kleene scheme
 * of the jump (`sk`, `wk`) or `classical` for the methods that are classical by construction
 * (`acceptable`, `supervaluation`, `revision-*`); `variant` (a, b, c) and `n` complete the
 * `supervaluation` and `revision-n` methods.
 */
export type TruthSchemeDoc = {
  readonly cqent: 1;
  readonly kind: 'truth-scheme';
  readonly id: string;
  readonly name: { readonly es: string; readonly en: string };
  readonly matrix: 'sk' | 'wk' | 'classical';
  readonly method: TruthMethod;
  readonly variant?: 'a' | 'b' | 'c';
  readonly n?: number;
  readonly sources?: readonly SourceRefDoc[];
};

/**
 * Infectious extension of another matrix (V30; TB25 Defs. 3.5.6-3.5.7): the domain of `base` plus the new value
 * `element`, last in the domain; every operation gives `element` when it is among its arguments and what `base`
 * gives otherwise. Constants are those of `base` (a constant is never infectious, Def. 3.5.7).
 */
export type InfectDoc = { readonly base: string; readonly element: string };

/** A matrix given as the infectious extension of another one: domain and tables are computed from `base`. */
export type InfectedMatrixDoc = {
  readonly cqent: 1;
  readonly kind: 'matrix';
  readonly id: string;
  readonly name?: string;
  readonly infect: InfectDoc;
  readonly atom_values?: AtomValuesDoc;
  readonly source?: SourceRefDoc;
};

export type MatrixDoc = {
  readonly cqent: 1;
  readonly kind: 'matrix';
  readonly id: string;
  readonly domain: readonly string[];
  readonly constants?: Readonly<Record<string, number>>;
  /** Nested tables indexed by domain position (first argument outermost). */
  readonly ops: Readonly<Record<string, unknown>>;
  readonly nondeterministic?: boolean;
  /** Values (names of `domain`) the atoms may take; see `AtomValuesDoc`. */
  readonly atom_values?: AtomValuesDoc;
  readonly source?: SourceRefDoc;
};

/** Restriction of the values of atoms: a list for every atom, or per class of atom (by lexeme). */
export type AtomValuesDoc =
  | readonly string[]
  | {
      readonly default?: readonly string[];
      /** First class whose `prefix` / `suffix` the atom name has wins. */
      readonly classes?: readonly {
        readonly prefix?: string;
        readonly suffix?: string;
        readonly values: readonly string[];
      }[];
    };

export type RuleDoc = {
  readonly id: string;
  readonly label: { readonly unicode: string; readonly latex: string };
  readonly premises?: readonly (
    | string
    | EachPremiseSrc
  )[];
  readonly conclusion: string;
  readonly when?: readonly string[];
  readonly role: 'axiom' | 'operational' | 'structural';
  readonly structural?: {
    readonly kind: 'identity' | 'cut' | 'weakening' | 'contraction' | 'exchange' | 'other';
    readonly slot?:
      'left' | 'right' | 'items' | 'zero' | 'half' | 'one' | 'premises' | 'conclusions' | 'components';
  };
  readonly switch?: string;
  readonly connective?: string;
  readonly invertible?: boolean;
  /** `false`: the proof search never uses this rule (the verifier and the Constructor still do). */
  readonly search?: boolean;
  readonly source?: SourceRefDoc;
};

/**
 * A display rule given as several mutually derivable sequents (V25): one structural rule is
 * compiled for every ordered pair `(i, j)`, `i != j`, with id `<id>:<i>><j>` (1-based), premise the
 * sequent `i` and conclusion the sequent `j`. Never used by the proof search.
 */
export type EquivalentRuleDoc = {
  readonly id: string;
  readonly label: { readonly unicode: string; readonly latex: string };
  readonly equivalent: readonly string[];
  readonly source?: SourceRefDoc;
};

/** What the `rules` of a ruleset or of a logic may hold. */
export type RuleDocSrc = RuleDoc | EquivalentRuleDoc;

/**
 * `ruleset.lift` (V24): the rules of a two-sided ruleset lifted to hypersequents. `additive`: a rule
 * `P₁…Pₙ / C` becomes `Ξ ‖ P₁ … Ξ ‖ Pₙ / Ξ ‖ C`; `multiplicative`: `Ξ₁ ‖ P₁ … Ξₙ ‖ Pₙ / Ξ₁ ‖ … ‖ Ξₙ ‖ C`.
 * `axioms`: `bare` leaves the rules without premises as they are; `context` gives them a context `Ξ ‖ C`.
 */
export type LiftDoc = {
  readonly ruleset: string;
  readonly context: 'additive' | 'multiplicative';
  readonly axioms: 'bare' | 'context';
};

export type RulesetDoc = {
  readonly cqent: 1;
  readonly kind: 'ruleset';
  readonly id: string;
  readonly format: FormatName;
  readonly context_compat: readonly ('sequence' | 'multiset' | 'set')[];
  readonly lift?: LiftDoc;
  readonly rules: readonly RuleDocSrc[];
};

export type FormatName =
  | 'two-sided'
  | 'one-sided'
  | 'three-sided'
  | 'labelled'
  | 'antisequent'
  | 'meta'
  | 'hyper'
  | 'struct';

export type SwitchValue =
  'on' | 'off' | 'implicit' | 'split' | 'shared' | { readonly bound: number };

/** `semantics.reading` of a `struct-reading`: the formula of an operator as an antecedent and as a succedent. */
export type StructReadingDoc = { readonly ant: string; readonly cons: string };

export type SemanticsDoc = {
  readonly kind: string;
  readonly matrix?: string;
  readonly standard?: {
    readonly prem: { readonly values: readonly string[] };
    readonly conc: { readonly values: readonly string[] };
  };
  readonly default_notion?: 'local' | 'global' | 'global2';
  /** Space of valuations (V16): `atoms` (default), `legal` (Nmatrices) or `uniform`. */
  readonly valuations?: { readonly base: 'atoms' | 'legal' | 'uniform'; readonly fixpoint?: string };
  // fold-reading (Pao02 p. 57): sound refuter only
  readonly left_fold?: string;
  readonly right_fold?: string;
  readonly imp?: string;
  readonly empty_left?: string;
  readonly empty_right?: string;
  readonly designated?: readonly string[];
  readonly sound_only?: boolean;
  /** With `kind: fold`: the reading decides validity (needs `semantic_source`). */
  readonly exact?: boolean;
  /** Citation of the definition of the semantics (V19); needed when `exact` for `fold`. */
  readonly semantic_source?: SourceRefDoc;
  // fold (V20): patterns applied to each item of a side (metavariable `A`), one operator for
  // both folds, the unit of the fold and if/then conditions on the values of the folded sides
  readonly items?: { readonly left?: string; readonly right?: string };
  readonly fold?: string;
  readonly empty?: string;
  readonly conditions?: readonly {
    readonly if: readonly string[];
    readonly then: readonly string[];
  }[];
  // p_matrix: premise and conclusion designated values; q_matrix: rejected and accepted values
  readonly premises?: readonly string[];
  readonly conclusions?: readonly string[];
  readonly rejected?: readonly string[];
  readonly accepted?: readonly string[];
  /**
   * fold: value of an empty side. `true`: the unit of the fold operation (⋀∅ the maximum, ⋁∅ the
   * minimum; a compilation error if it has none). It is also the default when no `empty*` is given.
   */
  readonly unit?: boolean;
  /**
   * three-sided: `disjunctive` (default, TB25 / R12 Def. 4.1) or `negated-conjunctive` (R12 Def. 4.3).
   * struct-reading: for each structural operator, the formula that stands for it as an antecedent
   * (`ant`) and as a succedent (`cons`); `a($i)` and `c($i)` are the readings of its argument i.
   */
  readonly reading?: 'disjunctive' | 'negated-conjunctive' | Readonly<Record<string, StructReadingDoc>>;
  /** hyper: the semantics every component is read with (only `fold`). */
  readonly component?: SemanticsDoc;
  /** kripke: ids of the necessity and possibility connectives, the frame conditions and the bounds. */
  readonly modal?: { readonly box: string; readonly dia?: string };
  readonly frame?: readonly string[];
  readonly max_worlds?: number;
  readonly max_atoms?: number;
  // three-sided (3SK): values that satisfy each slot; labelled (G3SK): designated values of s and t
  readonly slots?: {
    readonly zero: readonly string[];
    readonly half: readonly string[];
    readonly one: readonly string[];
  };
  readonly labels?: { readonly s: readonly string[]; readonly t: readonly string[] };
  // fo (R7.2): matrix operation that reads each quantifier, and bounds of the finite-domain refuter
  readonly quantifiers?: Readonly<Record<string, string>>;
  readonly max_domain?: number;
  readonly max_models?: number;
  // preferential (KLM): the system the logic axiomatises, the classes to search and the bounds
  readonly system?: KlmSystem;
  readonly model_kinds?: readonly string[];
  readonly max_states?: number;
  // ternary (bunches): ids of the structural operators and of the connectives with a frame reading
  readonly structural?: { readonly seq: string; readonly comma?: string; readonly unit: string };
  readonly connectives?: Readonly<Record<string, string>>;
  readonly max_points?: number;
  readonly max_nodes?: number;
  readonly max_valuations?: number;
  readonly [extra: string]: unknown;
};

/** KLM systems with a preferential refuter (M is read by `klm-monotone`). */
export type KlmSystem = 'c' | 'cl' | 'p' | 'cm';

/** `semantics.kind: fo`: data of the finite-domain refuter (R7.2). Refutes only. */
export type FOLogicSpec = {
  readonly matrix: Matrix;
  readonly premDesignated: ReadonlySet<number>;
  readonly concDesignated: ReadonlySet<number>;
  /** Quantifier id -> binary operation of the matrix whose fold reads it. */
  readonly quantifiers: ReadonlyMap<string, string>;
  readonly maxDomain: number;
  readonly maxModels: number;
  readonly semanticSource: SourceRefDoc;
};

/** `semantics.kind: preferential`: data of the KLM refuter. Refutes only. */
export type PrefLogicSpec = {
  readonly matrix: Matrix;
  readonly modelKinds: readonly PrefKind[];
  readonly maxStates: number;
  readonly maxAtoms: number;
  readonly semanticSource: SourceRefDoc;
};

/** `semantics.kind: klm-monotone`: exact decision of M (KLM90 Cor. 4). */
export type KlmMonotoneSpec = { readonly matrix: Matrix; readonly semanticSource: SourceRefDoc };

/** `semantics.kind: ternary`: how the ternary-frame refuter reads the logic. Refutes only. */
export type TernaryLogicSpec = {
  readonly syntax: TernarySyntax;
  readonly maxPoints: number;
  readonly maxNodes: number;
  readonly maxValuations: number;
  readonly semanticSource: SourceRefDoc;
};

export type SearchDoc = {
  /** `none`: no proof search; the answer is «unknown» except through `equivalent_to`. */
  readonly strategy?: 'backward' | 'none';
  readonly complete?: boolean;
  readonly complete_source?: string;
  /** Citation explaining why the search is NOT known to be complete (shown with «unknown»). */
  readonly incomplete_source?: string;
  readonly contraction_budget?: number;
  readonly depth?: number;
  readonly not_invertible?: readonly string[];
  readonly loop_modulo_contraction?: boolean;
  /** First order: which terms L∀ and R∃ instantiate (R7.2). */
  readonly instances?: { readonly term_depth?: number; readonly per_formula?: number };
};

/** How an input object is translated into the sequents of a presentation (see encodings.ts). */
export type EncodeDoc = {
  readonly from: 'two-sided' | 'meta';
  readonly to: 'three-sided' | 'labelled' | 'struct';
  /** two-sided to struct: operators that join the formulas of each side and that stands for the empty side. */
  readonly left_join?: string;
  readonly right_join?: string;
  readonly unit?: string;
  /** two-sided to three-sided: which sides of `L ⇒ R` go into each slot. */
  readonly zero?: readonly ('L' | 'R')[];
  readonly half?: readonly ('L' | 'R')[];
  readonly one?: readonly ('L' | 'R')[];
  /** two-sided to labelled: the label of the antecedent and of the succedent. */
  readonly left?: 's' | 't';
  readonly right?: 's' | 't';
  /** meta to labelled: the family whose standards give the label tree. */
  readonly label_from?: string;
};

export type LogicDoc = {
  readonly cqent: 1;
  readonly kind: 'logic';
  readonly id: string;
  readonly name?: { readonly es: string; readonly en: string };
  readonly sources?: readonly SourceRefDoc[];
  readonly extends?: string;
  readonly language?: {
    readonly connectives?: readonly string[];
    readonly constants?: readonly string[];
    /** Ids of the predicates of the vocabulary (`tr`, `val`). */
    readonly predicates?: readonly string[];
    /** Ids of the structural operators of the vocabulary (display, bunches; only with `format: struct`). */
    readonly struct_ops?: readonly string[];
    readonly display?: Readonly<Record<string, string>>;
    readonly abbreviations?: Readonly<
      Record<string, string | { readonly params: readonly string[]; readonly body: string }>
    >;
    readonly duals?: Readonly<Record<string, string>>;
    readonly atom_negation?: string;
    /** Ids of binder connectives of the vocabulary (`forall`, `exists`); makes the logic first order. */
    readonly quantifiers?: readonly string[];
    readonly terms?: TermsDoc;
  };
  readonly sequent?: {
    readonly format: FormatName;
    /** Optional only with `format: struct` (there is no context kind; it is read as `multiset`). */
    readonly context?: 'sequence' | 'multiset' | 'set';
    /** hyper: the format of each component (two-sided) and the least number of components. */
    readonly component?: {
      readonly context: 'sequence' | 'multiset' | 'set';
      readonly min_left?: number;
      readonly max_left?: number;
      readonly min_right?: number;
      readonly max_right?: number;
    };
    readonly min_components?: number;
    /** struct: contexts `Y⟦…⟧` are allowed in the patterns (needed by display calculi with deep inference). */
    readonly holes?: boolean;
    /** struct: the succedent is one formula (bunches). */
    readonly right_formula?: boolean;
    readonly min_left?: number;
    readonly max_left?: number;
    readonly max_right?: number;
    readonly min_right?: number;
    readonly arrow?: '⇒' | '⊢' | '|∼';
    readonly level?: number;
    readonly max_conclusions?: number;
  };
  readonly include?: readonly string[];
  readonly switches?: Readonly<Record<string, SwitchValue>>;
  readonly rules?: readonly RuleDocSrc[];
  readonly admissible?: readonly { readonly rule: string; readonly source?: SourceRefDoc }[];
  readonly equivalent_to?: readonly { readonly logic: string; readonly source?: SourceRefDoc }[];
  /** Decide this logic through a cited translation into `target` (V29). */
  readonly bridges?: readonly BridgeDoc[];
  readonly semantics?: SemanticsDoc;
  readonly search?: SearchDoc;
  readonly encode?: EncodeDoc;
  readonly latex?: { readonly macros?: Readonly<Record<string, string>> };
  readonly tags?: readonly string[];
  /** Rules generated from the rules of the logic (P2.3): the inverses of the premises. */
  readonly derive?: DeriveDoc;
  /** A rule is derivable iff valid in a semantics (V31). */
  readonly rule_derivability?: RuleDerivabilityDoc;
  /** What part of the source the implementation covers. */
  readonly scope?: ScopeDoc;
};

/**
 * `inverses: all`: for every operational rule and every premise, the rule that goes from the conclusion to that
 * premise, when that is sound by syntax: shared contexts, and a rule that forgets nothing of its conclusion (so
 * ∧L₁, ∨R₁ and a ⊃L with split contexts have none). A list of rule ids: those rules; one whose inverse would
 * be unsound is a DefinitionError.
 */
export type DeriveDoc = {
  readonly inverses: 'all' | readonly string[];
  /** Source of the generated rules (by default, that of the rule they invert). */
  readonly source?: SourceRefDoc;
};

export type RuleDerivabilityDoc = {
  readonly semlogic: string;
  readonly notion: 'local' | 'global' | 'global2' | 'absGlobal';
  readonly source: SourceRefDoc;
};

export type ScopeDoc = {
  readonly es: string;
  readonly en: string;
  readonly fragment: boolean;
  readonly omitted?: readonly string[];
  readonly missing_sources?: readonly string[];
};

// ---- metainferential documents (T4) ----

/** Standard of a logic written as data: a pair of formula standards, or a pair of standards. */
export type StdSpecDoc =
  | { readonly std: string; readonly scheme: string }
  | { readonly prem: StdSpecDoc; readonly conc: StdSpecDoc };

export type SemanticBaseDoc = {
  readonly cqent: 1;
  readonly kind: 'semantic-base';
  readonly id: string;
  /** scheme name -> matrix id (strong / weak Kleene). */
  readonly schemes: Readonly<Record<string, string>>;
  /** formula standard name -> designated values (S, T). */
  readonly formula_standards: Readonly<Record<string, readonly string[]>>;
  /** inference standard name -> [premise formula standard, conclusion formula standard]. */
  readonly inference_standards: Readonly<Record<string, readonly [string, string]>>;
  readonly aliases?: Readonly<Record<string, string>>;
  readonly language: NonNullable<LogicDoc['language']>;
  readonly sources?: readonly SourceRefDoc[];
};

export type FamilyDoc = {
  readonly cqent: 1;
  readonly kind: 'family';
  readonly id: string;
  readonly generator: 'product' | 'star-hierarchy';
  readonly base: string;
  /** product: parameter name -> values; every combination is generated. */
  readonly params?: Readonly<Record<string, readonly string[]>>;
  /** product: the standard, with `{param}` placeholders. */
  readonly standard?: StdSpecDoc;
  /** star-hierarchy: level-0 standard and optional replacement of level 1. */
  readonly level0?: StdSpecDoc;
  readonly level1?: StdSpecDoc;
  readonly max_level?: number;
  readonly omega?: boolean;
  /** star-hierarchy: template for the name, with `{n}`. */
  readonly name?: string;
  readonly variants?: { readonly constants: readonly (readonly string[])[] };
  /** `transparent`: add the truth predicate with a fixpoint space (one matrix only, V17). */
  readonly truth?: 'transparent';
  readonly default_notion?: 'local' | 'global' | 'global2';
  readonly tags?: readonly string[];
  readonly sources?: readonly SourceRefDoc[];
};

export type SchemaEntryDoc = {
  readonly id: string;
  readonly name: { readonly es: string; readonly en: string };
  /** Level of the metainference the pattern denotes. */
  readonly level: number;
  readonly pattern: string;
  /** Entries of one group are aggregated (e.g. left and right weakening). */
  readonly group?: string;
  readonly source?: SourceRefDoc;
};

export type SchemasDoc = {
  readonly cqent: 1;
  readonly kind: 'schemas';
  readonly id: string;
  readonly schemas: readonly SchemaEntryDoc[];
};

/** Documents of the metainferential kinds (interpreted by core/meta). */
export type OtherDoc =
  | SemanticBaseDoc
  | FamilyDoc
  | SchemasDoc
  | NamesDoc
  | TruthSchemeDoc
  | TranslationDoc;

export type Doc = VocabularyDoc | MatrixDoc | InfectedMatrixDoc | RulesetDoc | LogicDoc | OtherDoc;

export type SearchConfig = {
  /** Present only as `none` (`search.strategy: none`): the proof search is not run. */
  readonly strategy?: 'none';
  readonly complete: boolean;
  readonly completeSource?: string;
  readonly incompleteSource?: string;
  readonly contractionBudget: number;
  readonly depth: number;
  readonly loopModuloContraction: boolean;
  readonly instances?: { readonly termDepth?: number; readonly perFormula?: number };
};

export type ResolvedSwitches = ReadonlyMap<string, SwitchValue>;

export type CompiledLogic = {
  readonly id: string;
  readonly name: { readonly es: string; readonly en: string };
  readonly sources: readonly SourceRef[];
  readonly calculus: Calculus;
  readonly sem?: SemLogic;
  /** Sound-only refuter (fold reading); never decides validity. */
  readonly fold?: FoldSemantics;
  /** Semantics of three-sided, labelled, hyper and struct sequents. */
  readonly seqSem?: SequentSemantics;
  /** Kripke countermodel finder (sound refuter only, V35). */
  readonly kripke?: KripkeSpec;
  /** Finite-domain countermodels of first order (refuter only). */
  readonly fo?: FOLogicSpec;
  /** Preferential countermodels of KLM (refuter only). */
  readonly preferential?: PrefLogicSpec;
  readonly klmMonotone?: KlmMonotoneSpec;
  /** Ternary-frame countermodels of bunches (refuter only, Res99 Thm. 11.20). */
  readonly ternary?: TernaryLogicSpec;
  /** Translation of two-sided inferences or metainferences into this calculus. */
  readonly encode?: EncodeSpec;
  readonly search: SearchConfig;
  readonly equivalentTo: readonly { readonly logic: string; readonly source?: SourceRef }[];
  readonly bridges: readonly {
    readonly translation: string;
    readonly target: string;
    readonly source?: SourceRef;
  }[];
  readonly admissible: readonly { readonly rule: string; readonly source?: SourceRef }[];
  readonly tags: readonly string[];
  readonly ruleDerivability?: RuleDerivabilityDoc;
  readonly scope?: ScopeDoc;
  readonly latexMacros: Readonly<Record<string, string>>;
  readonly switches: ResolvedSwitches;
  readonly doc: LogicDoc; // after resolving `extends`
};
