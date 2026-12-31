// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The engine of the table «¿en qué lógicas vale?»: one inference or metainference, one row per
// logic and per way of answering (a semantic verdict, or a calculus: proof, refutation or
// «unknown»). Rules of the table:
//   - a fold-reading semantics (sound-only) never produces a «valid» row: it can only refute;
//   - an empty space of valuations (truth predicate with a paradox the matrix cannot solve) gives a
//     «vacuous» row (`counterexample.kind === 'vacuous'`), which never counts as valid [R3 point 8];
//   - when a connective or constant of the object is not in the signature of a logic, the row is
//     «out of language» (never «invalid»);
//   - hybrid logics (strong and weak Kleene mixed in one standard) answer over ALL the instances
//     of the object; their rows carry the note `D16` [PD23 Hechos 6.4-6.5 hold only on instances
//     made of letters, docs/fichas/metainferencial-semantica.md, doubt D16];
//   - the calculi S⁺_{X/Y} (and S⁻) decide GLOBAL validity of a metainference; they are listed
//     when the notion asked for is `global`.

import { encodeObject } from '../definitions/encodings';
import type { Registry } from '../definitions/registry';
import type { CompiledLogic } from '../definitions/types';
import type { Proof } from '../kernel';
import { LevelError, objectLevel } from '../meta/levels';
import { base, pair, sxyCalculi } from '../meta/sxy';
import type { BaseId, SxySpec } from '../meta/sxy';
import { check } from '../meta/validity';
import { ClassicalError, classicalRefutation } from '../semantics/classical-valid';
import type { ClassicalValuation } from '../semantics/classical-valid';
import { FOError, refuteFO, sequentSymbols } from '../semantics/fo';
import type { Assignment, FOModel, FOSymbols } from '../semantics/fo';
import { refuteByFold } from '../semantics/fold-reading';
import { PrefError, refuteKLM } from '../semantics/preferential';
import type { PrefKind, PrefModel } from '../semantics/preferential';
import { stdLeaves, VACUOUS } from '../semantics/standard';
import type { Notion, SemLogic, Verdict } from '../semantics/standard';
import { TernaryError } from '../semantics/ternary';
import { SemanticsError } from '../semantics/validity0';
import { recontext } from '../sequents/construct';
import { formatViolation } from '../sequents/format';
import type { Struct } from '../sequents/struct';
import type { Inf, Sequent, StructSequent, TwoSequent } from '../sequents/types';
import type { Formula, Term } from '../syntax/formula';
import type { Signature } from '../syntax/signature';
import { searchLogic } from './backward';
import { refuteByTernaryFrames } from './frame-search';
import type { TernaryCounter } from './frame-search';
import type { SearchOptions, SearchResult } from './result';
import { proveSxy } from './tactics/sxy';

/** The object uses a connective or constant that the logic does not have. */
export type OutOfLanguage = { readonly status: 'out-of-language'; readonly missing: readonly string[] };

/** A countermodel of one of the refuters of first order and KLM (R13.4). Uncertified aids. */
export type CounterModel =
  /** A finite structure and the values of the free variables; `domain` names the truth values. */
  | {
      readonly kind: 'fo';
      readonly model: FOModel;
      readonly assignment: Assignment;
      readonly domain: readonly string[];
      /** Arities of the symbols of the query. */
      readonly symbols: FOSymbols;
    }
  /** A preferential or cumulative model (KLM90) of the class `modelKind`. */
  | { readonly kind: 'preferential'; readonly modelKind: PrefKind; readonly model: PrefModel }
  /** System M (KLM90 Cor. 4): a world where the antecedent holds and the consequent fails. */
  | { readonly kind: 'klm-monotone'; readonly valuation: ClassicalValuation };

export type ModelOutcome =
  | { readonly status: 'countermodel'; readonly counter: CounterModel }
  /**
   * A refuter that found nothing: this proves nothing. `bound` (first order) is the largest domain
   * fully searched; `exhausted`: the cap on structures stopped the search before `maxDomain`.
   */
  | {
      readonly status: 'no-countermodel';
      readonly bound?: { readonly upTo: number; readonly exhausted: boolean };
    };

export type Outcome = Verdict | SearchResult | OutOfLanguage | ModelOutcome;

export type Row = {
  readonly logicId: string;
  /** `semantic`: matrices and standards. `calculus`: proof search in a sequent calculus. */
  readonly kind: 'semantic' | 'calculus';
  readonly outcome: Outcome;
  /** The sequent actually asked of the calculus, when the object had to be translated. */
  readonly encodedAs?: Sequent;
  /** The notion of validity of a semantic row, or `global` for the S± calculi. */
  readonly notion?: Notion['kind'];
  /** `D16`: hybrid logic; the verdict is over all instances, not only over letters. */
  readonly note?: 'D16';
  /**
   * A ternary-frame countermodel (P5.4d, Res99 Thm. 11.20): the sequent is NOT derivable, by soundness.
   * Never accompanies a «valid» outcome. Filled for the logics with `semantics.kind: ternary`.
   */
  readonly ternary?: TernaryCounter;
};

export type WhereValidOptions = {
  /** Notion of validity of the semantic rows (default: the one of each logic). */
  readonly notion?: Notion;
  /** Only the logics having one of these tags (calculi and semantic logics alike). */
  readonly tags?: readonly string[];
  /** Highest level of the generated hierarchies (default: the one of the definitions). */
  readonly maxLevel?: number;
  readonly search?: SearchOptions;
};

// ------------------------------------------------------------------ symbols of an object

function formulaSymbols(f: Formula, out: Set<string>): void {
  if (f.kind === 'const') out.add(f.id);
  else if (f.kind === 'app') {
    out.add(f.op);
    f.args.forEach((a) => formulaSymbols(a, out));
  } else if (f.kind === 'quant') {
    out.add(f.q);
    formulaSymbols(f.body, out);
  }
}

function infSymbols(i: Inf, out: Set<string>): void {
  if (i.kind === 'inf') [...i.left, ...i.right].forEach((x) => infSymbols(x, out));
  else formulaSymbols(i, out);
}

/** Connective and constant ids occurring in an object. */
export function objectSymbols(s: Sequent, out = new Set<string>()): Set<string> {
  switch (s.fmt) {
    case 'two':
    case 'anti':
      [...s.left, ...s.right].forEach((f) => formulaSymbols(f, out));
      break;
    case 'one':
      s.items.forEach((f) => formulaSymbols(f, out));
      break;
    case 'three':
      [...s.zero, ...s.half, ...s.one].forEach((f) => formulaSymbols(f, out));
      break;
    case 'labelled':
      [...s.left, ...s.right].forEach((it) => infSymbols(it.body, out));
      break;
    case 'meta':
      [...s.premises, ...s.conclusions].forEach((x) => objectSymbols(x, out));
      break;
  }
  return out;
}

/**
 * The symbols of `obj` that the signature lacks (empty: the object is in the language). An
 * abbreviation (`⊃` as `¬A ∨ B`) is expanded when parsing, so a primitive node of it is outside
 * the language too: no rule and no matrix clause speaks about it.
 */
export function missingSymbols(obj: Sequent, sig: Signature): string[] {
  return [...objectSymbols(obj)]
    .filter((id) => !sig.connectives.has(id) || sig.abbreviations.has(id))
    .sort();
}

const out = (missing: readonly string[]): OutOfLanguage => ({ status: 'out-of-language', missing });

// ------------------------------------------------------------------ rows

function isHybrid(l: SemLogic, level: number): boolean {
  const std = l.std.kind === 'omega' ? l.std.at(level) : l.std;
  return new Set(stdLeaves(std).map((x) => x.matrix.id)).size > 1;
}

function semanticRow(l: SemLogic, obj: Sequent, notion: Notion | undefined): Row[] {
  const missing = missingSymbols(obj, l.signature);
  if (missing.length > 0) return [{ logicId: l.id, kind: 'semantic', outcome: out(missing) }];
  const n = notion ?? l.defaultNotion;
  try {
    const verdict = check(l, obj, n);
    // a sound-only semantics (V19) never says «valid»: it only refutes
    if (l.soundOnly === true && verdict.valid) return [];
    const hybrid = isHybrid(l, objectLevel(obj));
    return [
      {
        logicId: l.id,
        kind: 'semantic',
        outcome: verdict,
        notion: n.kind,
        ...(hybrid ? { note: 'D16' as const } : {}),
      },
    ];
  } catch (e) {
    if (e instanceof SemanticsError || e instanceof LevelError) return [];
    throw e;
  }
}

/** Does the translation of `encode` apply to this object? */
function encodable(l: CompiledLogic, obj: Sequent): boolean {
  const e = l.encode;
  if (e === undefined) return false;
  if (e.from === 'two-sided') return obj.fmt === 'two';
  return obj.fmt === 'two' || (obj.fmt === 'meta' && !obj.anti);
}

/** Is every symbol of the struct sequent one of the logic? The frames must not read the others. */
function inStructLanguage(s: StructSequent, sig: Signature): boolean {
  const symbols = new Set<string>();
  let ops = true;
  const walk = (x: Struct): void => {
    if (x.kind === 'leaf') formulaSymbols(x.f, symbols);
    else {
      if (!sig.structOps.has(x.op)) ops = false;
      x.args.forEach(walk);
    }
  };
  walk(s.left);
  walk(s.right);
  return ops && [...symbols].every((id) => sig.connectives.has(id) && !sig.abbreviations.has(id));
}

/**
 * The ternary-frame countermodel of a bunch sequent, if the logic declares that semantics and the
 * small search finds one. Soundness only (Res99 Thm. 11.20): a counter-model or nothing.
 */
function ternaryCounter(l: CompiledLogic, goal: Sequent): TernaryCounter | undefined {
  const t = l.ternary;
  if (t === undefined || goal.fmt !== 'struct') return undefined;
  if (!inStructLanguage(goal, l.calculus.signature)) return undefined;
  try {
    const r = refuteByTernaryFrames([...l.calculus.rules.values()], t.syntax, goal, {
      maxPoints: t.maxPoints,
      maxNodes: t.maxNodes,
      maxValuations: t.maxValuations,
    });
    return r.status === 'refuted' ? r.counter : undefined;
  } catch (e) {
    // a formula the frames have no reading for
    if (e instanceof TernaryError) return undefined;
    throw e;
  }
}

function calculusRows(reg: Registry, l: CompiledLogic, obj: Sequent, o: WhereValidOptions): Row[] {
  const calc = l.calculus;
  let goal: Sequent;
  let encodedAs: Sequent | undefined;
  if (encodable(l, obj) && l.encode !== undefined) {
    const missing = missingSymbols(obj, calc.signature);
    if (missing.length > 0) return [{ logicId: l.id, kind: 'calculus', outcome: out(missing) }];
    try {
      goal = encodeObject(reg, l.encode, obj, calc.format.ctx);
    } catch {
      return [];
    }
    encodedAs = goal;
  } else if (obj.fmt === calc.format.fmt) {
    const missing = missingSymbols(obj, calc.signature);
    if (missing.length > 0) return [{ logicId: l.id, kind: 'calculus', outcome: out(missing) }];
    goal = recontext(obj, calc.format.ctx);
    if (formatViolation(goal, calc.format) !== null) return [];
  } else return [];
  const opts: SearchOptions = {
    ...(l.search.instances !== undefined ? { instances: l.search.instances } : {}),
    ...(o.search ?? { maxNodes: 10_000 }),
  };
  const result = searchLogic(reg, l.id, goal, opts);
  const ternary = result.status === 'proved' ? undefined : ternaryCounter(l, goal);
  return [
    {
      logicId: l.id,
      kind: 'calculus',
      outcome: result,
      ...(encodedAs !== undefined ? { encodedAs } : {}),
      ...(ternary !== undefined ? { ternary } : {}),
    },
  ];
}

// ------------------------------------------------------------------ first order and KLM (R13.4)

function termMissing(t: Term, sig: Signature, out: Set<string>): void {
  if (t.kind !== 'fn') return;
  if (sig.functions.get(t.op) !== t.args.length) out.add(t.op);
  t.args.forEach((a) => termMissing(a, sig, out));
}

/** Predicates and function symbols of `f` that the first-order signature lacks (or has otherwise). */
function foMissing(f: Formula, sig: Signature, out: Set<string>): void {
  if (f.kind === 'app') f.args.forEach((a) => foMissing(a, sig, out));
  else if (f.kind === 'quant') foMissing(f.body, sig, out);
  else if (f.kind === 'pred') {
    if (sig.predicates.get(f.op)?.arity !== f.args.length) out.add(f.op);
    f.args.forEach((t) => termMissing(t, sig, out));
  }
}

/** Does the logic have one of the refuters of first order or KLM for this object? */
export function hasModelRefuter(l: CompiledLogic, obj: Sequent): boolean {
  if (obj.fmt !== 'two') return false;
  if (l.fo !== undefined) return true;
  // a KLM assertion has exactly one antecedent and one consequent
  return (
    (l.preferential !== undefined || l.klmMonotone !== undefined) &&
    obj.left.length === 1 &&
    obj.right.length === 1
  );
}

/** The answer of the refuter of `l`, or null when it cannot read the object. */
function refuteModels(l: CompiledLogic, obj: TwoSequent): Verdict | ModelOutcome | null {
  const sig = l.calculus.signature;
  try {
    const fo = l.fo;
    if (fo !== undefined) {
      const r = refuteFO(obj, { maxSize: fo.maxDomain, maxModels: fo.maxModels, reading: fo });
      switch (r.kind) {
        case 'counter':
          return {
            status: 'countermodel',
            counter: {
              kind: 'fo',
              model: r.model,
              assignment: r.assignment,
              domain: fo.matrix.domain,
              symbols: sequentSymbols(obj),
            },
          };
        case 'none':
          return { status: 'no-countermodel', bound: { upTo: r.upTo, exhausted: false } };
        case 'limit':
          return { status: 'no-countermodel', bound: { upTo: r.size - 1, exhausted: true } };
      }
    }
    const [ante] = obj.left;
    const [cons] = obj.right;
    if (ante === undefined || cons === undefined) return null;
    const m = l.klmMonotone;
    if (m !== undefined) {
      // exact in both directions, with an empty knowledge base [KLM90 Cor. 4]
      const v = classicalRefutation([ante], [cons], sig);
      return v === null
        ? { valid: true, method: { theorem: m.semanticSource } }
        : { status: 'countermodel', counter: { kind: 'klm-monotone', valuation: v } };
    }
    const p = l.preferential;
    if (p === undefined) return null;
    // with an empty base, a classically valid implication holds in every model: nothing to search
    if (classicalRefutation([ante], [cons], sig) === null) return { status: 'no-countermodel' };
    for (const kind of p.modelKinds) {
      const r = refuteKLM(
        { kind, maxStates: p.maxStates, maxAtoms: p.maxAtoms },
        [],
        { ante, cons },
        sig,
      );
      if (r !== null) {
        return {
          status: 'countermodel',
          counter: { kind: 'preferential', modelKind: kind, model: r.model },
        };
      }
    }
    return { status: 'no-countermodel' };
  } catch (e) {
    // too many atoms: nothing was searched; a symbol without a reading: no row
    if (e instanceof PrefError || e instanceof ClassicalError) {
      return e.reason === 'too-many-atoms' ? { status: 'no-countermodel' } : null;
    }
    if (e instanceof FOError) return null;
    throw e;
  }
}

function modelRows(l: CompiledLogic, obj: Sequent): Row[] {
  if (obj.fmt !== 'two' || !hasModelRefuter(l, obj)) return [];
  const sig = l.calculus.signature;
  const missing = missingSymbols(obj, sig);
  if (missing.length === 0 && l.fo !== undefined) {
    const lacks = new Set<string>();
    [...obj.left, ...obj.right].forEach((f) => foMissing(f, sig, lacks));
    missing.push(...[...lacks].sort());
  }
  if (missing.length > 0) return [{ logicId: l.id, kind: 'semantic', outcome: out(missing) }];
  const outcome = refuteModels(l, obj);
  return outcome === null ? [] : [{ logicId: l.id, kind: 'semantic', outcome }];
}

/** Semantic rows of a logic given by a registry document (matrices and standards). */
function compiledSemanticRows(l: CompiledLogic, obj: Sequent, o: WhereValidOptions): Row[] {
  if (l.sem !== undefined) {
    // the calculi S⁺_X are presentations of the logics of the families: not listed twice
    if (l.tags.includes('calculus')) return [];
    return semanticRow(l.sem, obj, o.notion);
  }
  if (l.fold !== undefined && obj.fmt === 'two') {
    const missing = missingSymbols(obj, l.calculus.signature);
    if (missing.length > 0) return [{ logicId: l.id, kind: 'semantic', outcome: out(missing) }];
    const f = refuteByFold(l.fold, obj);
    if (f.refuted) {
      return [
        {
          logicId: l.id,
          kind: 'semantic',
          outcome: { valid: false, counterexample: { kind: 'valuation', v: f.v } },
        },
      ];
    }
    // an empty space of valuations: vacuous, not valid
    if (f.vacuous === true) return [{ logicId: l.id, kind: 'semantic', outcome: VACUOUS }];
    // a sound-only reading never says «valid»: it only refutes; an exact one (V20) decides
    return l.fold.soundOnly || l.fold.semanticSource === undefined
      ? []
      : [
          {
            logicId: l.id,
            kind: 'semantic',
            outcome: { valid: true, method: { theorem: l.fold.semanticSource } },
          },
        ];
  }
  return modelRows(l, obj);
}

const BASES: readonly BaseId[] = ['st', 'ts', 'lp', 'k3'];

/** Rows of the generated calculi S⁺_{X/Y} for a level-1 metainference (global validity). */
function sxyRows(reg: Registry, obj: Sequent): Row[] {
  if (obj.fmt !== 'meta' || obj.anti || obj.level !== 1 || obj.conclusions.length !== 1) return [];
  const goal = recontext(obj, 'multiset');
  const rows: Row[] = [];
  for (const x of BASES) {
    for (const y of BASES) {
      const spec: SxySpec = pair(base(x), base(y));
      const cal = sxyCalculi(reg, spec);
      const missing = missingSymbols(obj, cal.plus.signature);
      if (missing.length > 0) {
        rows.push({ logicId: cal.plus.id, kind: 'calculus', outcome: out(missing), notion: 'global' });
        continue;
      }
      const r = proveSxy(reg, spec, goal);
      const outcome: SearchResult =
        r.status === 'proved'
          ? { status: 'proved', proof: r.proof as Proof }
          : { status: 'refuted', basis: 'exhaustive-cut-free' };
      rows.push({ logicId: cal.plus.id, kind: 'calculus', outcome, notion: 'global' });
    }
  }
  return rows;
}

const hasTag = (tags: readonly string[], want: readonly string[] | undefined): boolean =>
  want === undefined || want.length === 0 || tags.some((t) => want.includes(t));

/**
 * One row per logic and per way of answering (see the header). The object is an inference
 * (`Γ ⇒ Δ`) or a metainference (`Π ⇒ₙ Σ`, local or global notion as asked).
 */
export function whereValid(
  reg: Registry,
  obj: Sequent,
  opts: WhereValidOptions = {},
): readonly Row[] {
  const rows: Row[] = [];
  const level = obj.fmt === 'two' || obj.fmt === 'meta' ? objectLevel(obj) : undefined;
  for (const id of reg.logicIds()) {
    const l = reg.logic(id);
    if (!hasTag(l.tags, opts.tags)) continue;
    rows.push(...compiledSemanticRows(l, obj, opts));
    rows.push(...calculusRows(reg, l, obj, opts));
  }
  if (level !== undefined) {
    const fams = reg.familyLogics(opts.maxLevel !== undefined ? { maxLevel: opts.maxLevel } : {});
    for (const f of fams) {
      if (!hasTag(f.tags, opts.tags)) continue;
      if (f.level !== undefined && f.level !== level) continue;
      rows.push(...semanticRow(f, obj, opts.notion));
    }
    if (opts.notion?.kind === 'global') rows.push(...sxyRows(reg, obj));
  }
  return rows;
}

