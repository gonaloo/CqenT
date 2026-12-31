// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Helpers of the tests of the truth predicate (P2.2): a logic queried with a table of names
// (`logics/names/`), its search, its semantic verdict and the exhaustive decision of a cut-free
// derivability by saturation.

import { calculusWithNames, signatureWithNames } from '../../core/definitions/names';
import type { CompiledLogic } from '../../core/definitions/types';
import { encodeObject } from '../../core/definitions/encodings';
import { infer } from '../../core/kernel';
import type { Proof } from '../../core/kernel';
import { check } from '../../core/meta/validity';
import { ruleCandidates } from '../../core/rules/match';
import type { Calculus } from '../../core/rules/types';
import { search } from '../../core/search/backward';
import type { SearchOptions, SearchResult } from '../../core/search/result';
import { refuteByFold } from '../../core/semantics/fold-reading';
import type { FoldVerdict } from '../../core/semantics/fold-reading';
import { checkSequentSem } from '../../core/semantics/sequent-sem';
import { leaf, pairStd, VACUOUS } from '../../core/semantics/standard';
import type { SemLogic, Verdict } from '../../core/semantics/standard';
import { equalSequent, sequentKey } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import { parseFormula } from '../../core/syntax/parse';
import type { Sequent } from '../../core/sequents/types';
import type { Formula } from '../../core/syntax/formula';
import { formulaKey } from '../../core/syntax/formulas';
import { reg } from './registry';

export { reg };

/** A logic of the registry queried with a table of names (or none). */
export type Query = {
  readonly logic: CompiledLogic;
  readonly calc: Calculus;
  /** The sequent of the text, in the format of the calculus. */
  readonly seq: (text: string) => Sequent;
  /** The two-sided sequent of the text (an inference to ask of the semantics). */
  readonly inf: (text: string) => Sequent;
  readonly prove: (text: string, opts?: SearchOptions) => SearchResult;
  readonly derivable: (text: string) => boolean;
  /** Validity of a two-sided inference by the semantics of the logic (three-sided: through the encoding). */
  readonly valid: (text: string) => Verdict;
  /** Validity of a sequent in the format of the calculus (three-sided sequents included). */
  readonly validSeq: (text: string) => Verdict;
  /** Exact `true` only when the semantics says valid (a vacuous space is never valid). */
  readonly isValid: (text: string) => boolean;
  readonly isVacuous: (text: string) => boolean;
};

/**
 * `logicId` with the table `namesId` (parameters `args`). Without a table the signature is the one
 * of the logic. The semantics sees the same names (a copy over the signature with the table).
 */
export function query(
  logicId: string | CompiledLogic,
  namesId?: string,
  args: Readonly<Record<string, Formula>> = {},
): Query {
  const logic = typeof logicId === 'string' ? reg.logic(logicId) : logicId;
  const doc = namesId === undefined ? undefined : reg.namesDoc(namesId);
  const calc = doc === undefined ? logic.calculus : calculusWithNames(logic.calculus, doc, args);
  const sig = calc.signature;
  const parseWith = (text: string, ctx: typeof calc.format.ctx, arrow = calc.format.arrow): Sequent =>
    parseSequent(text, sig, ctx, arrow);
  const seq = (text: string): Sequent => parseWith(text, calc.format.ctx);
  const inf = (text: string): Sequent => parseSequent(text, sig, 'multiset');
  const prove = (text: string, opts: SearchOptions = {}): SearchResult =>
    search(calc, seq(text), {
      maxDepth: logic.search.depth,
      contractionBudget: logic.search.contractionBudget,
      complete: logic.search.complete,
      loopModuloContraction: logic.search.loopModuloContraction,
      ...opts,
    });
  const verdictOf = (goal: Sequent): Verdict => {
    if (logic.sem !== undefined) return check({ ...logic.sem, signature: sig }, goal);
    if (logic.seqSem !== undefined && (goal.fmt === 'three' || goal.fmt === 'labelled')) {
      return checkSequentSem(logic.seqSem, goal, sig);
    }
    if (logic.fold !== undefined) {
      const f: FoldVerdict = refuteByFold({ ...logic.fold, signature: sig }, goal);
      if (f.refuted) return { valid: false, counterexample: { kind: 'valuation', v: f.v } };
      return f.vacuous === true ? VACUOUS : { valid: true, method: 'exhaustive' };
    }
    throw new Error(`Logic '${logic.id}' has no semantics`);
  };
  const valid = (text: string): Verdict => {
    const g = inf(text);
    if (logic.seqSem !== undefined && logic.encode !== undefined) {
      return verdictOf(encodeObject(reg, logic.encode, g, calc.format.ctx));
    }
    return verdictOf(g);
  };
  const validSeq = (text: string): Verdict => verdictOf(seq(text));
  return {
    logic,
    calc,
    seq,
    inf,
    prove,
    derivable: (t) => prove(t).status === 'proved',
    valid,
    validSeq,
    isValid: (t) => valid(t).valid,
    isVacuous: (t) => {
      const v = valid(t);
      return !v.valid && v.counterexample.kind === 'vacuous';
    },
  };
}

/** The signature of a table of names over a logic (for parsing formulas apart from the query). */
export const sigWith = (logicId: string, namesId: string, args: Readonly<Record<string, Formula>> = {}) =>
  signatureWithNames(reg.logic(logicId).calculus.signature, reg.namesDoc(namesId), args);

// ------------------------------------------------------------------ hand-written derivations

/** Apply `ruleId` to `premises` with the conclusion `goal` (the first candidate that the kernel accepts). */
export function stepIn(
  q: Query,
  ruleId: string,
  goal: string,
  premises: readonly Proof[],
  extra: Record<string, Formula> = {},
): Proof {
  const rule = q.calc.rules.get(ruleId);
  if (rule === undefined) throw new Error(`no rule '${ruleId}' in ${q.calc.id}`);
  const g = q.seq(goal);
  const extraMap = new Map(Object.entries(extra));
  for (const c of ruleCandidates(q.calc, rule, g)) {
    const subst = { ...c.subst, f: new Map([...c.subst.f, ...extraMap]) };
    try {
      const p = infer(q.calc, ruleId, subst, premises);
      if (equalSequent(p.conclusion, g)) return p;
    } catch {
      // next candidate
    }
  }
  throw new Error(`'${ruleId}' does not give '${goal}' from the given premises`);
}

// ------------------------------------------------------------------ exhaustive saturation

/**
 * Derivable sequents (two-sided, `max` formulas at most) of a calculus by saturation: every rule
 * instance, through the matcher of the calculus, whose premises are already derived. `universe`
 * lists the sequents to decide (a closed set of sequents, see `universeOf`). Rules in `skip` are
 * not applied (`Cut` for a cut-free decision).
 */
export function saturate(
  calc: Calculus,
  universe: readonly Sequent[],
  skip: (ruleId: string) => boolean = () => false,
): ReadonlySet<string> {
  const rules = [...calc.rules.values()].filter((r) => !skip(r.id));
  const derived = new Set<string>();
  for (let changed = true; changed; ) {
    changed = false;
    for (const s of universe) {
      const k = sequentKey(s);
      if (derived.has(k)) continue;
      const ok = rules.some((r) =>
        [...ruleCandidates(calc, r, s)].some(
          (c) => c.unbound.length === 0 && c.premises.every((p) => derived.has(sequentKey(p))),
        ),
      );
      if (ok) {
        derived.add(k);
        changed = true;
      }
    }
  }
  return derived;
}

/** Subformulas of `f` and, for `T n`, the denotation of `n` (the closure the rules of T need). */
export function closureOf(f: Formula, calc: Calculus, out = new Map<string, Formula>()): Map<string, Formula> {
  if (out.has(formulaKey(f))) return out;
  out.set(formulaKey(f), f);
  if (f.kind === 'app') for (const a of f.args) closureOf(a, calc, out);
  if (f.kind === 'quant') closureOf(f.body, calc, out);
  if (f.kind === 'pred') {
    for (const t of f.args) {
      if (t.kind === 'quote') closureOf(t.body, calc, out);
      else if (t.kind === 'name') {
        const d = calc.signature.names.get(t.id);
        if (d !== undefined) closureOf(d, calc, out);
      }
    }
  }
  return out;
}

// ------------------------------------------------------------------ the four notions of R12

export type Notion2 = 'ss' | 'st' | 'tt' | 'ts';

/** Designated values (sk: 0, ½, 1) of the premises and of the conclusions of each notion [R12 Def. 2.3]. */
const DESIGNATED: Readonly<Record<Notion2, readonly [readonly number[], readonly number[]]>> = {
  ss: [[2], [2]],
  st: [[2], [1, 2]],
  tt: [[1, 2], [1, 2]],
  ts: [[1, 2], [2]],
};

/**
 * Semantics of one of the four notions over `matrixId` (default strong Kleene) with the fixpoint
 * space of `tr` (or none), over the signature of `sigLogicId` extended with a table of names.
 */
export function notionSem(
  mn: Notion2,
  opts: {
    readonly matrixId?: string;
    readonly fixpoint?: boolean;
    readonly names?: string;
    readonly args?: Readonly<Record<string, Formula>>;
    readonly sigLogic?: string;
  } = {},
): SemLogic {
  const matrix = reg.matrix(opts.matrixId ?? 'sk');
  const base = reg.logic(opts.sigLogic ?? 'st-t');
  const sig0 = base.calculus.signature;
  const sig =
    opts.names === undefined ? sig0 : signatureWithNames(sig0, reg.namesDoc(opts.names), opts.args ?? {});
  const [p, c] = DESIGNATED[mn];
  return {
    id: `${mn}${opts.fixpoint === false ? '' : '+'}`,
    name: { es: mn, en: mn },
    signature: sig,
    std: pairStd(leaf(matrix, p, mn[0] ?? ''), leaf(matrix, c, mn[1] ?? '')),
    defaultNotion: { kind: 'local' },
    sources: [],
    tags: [],
    ...(opts.fixpoint === false ? {} : { space: { base: 'atoms' as const, fixpoint: 'tr' } }),
  };
}

/** Parse an inference with the signature of a semantics. */
export const infOf = (sem: SemLogic, text: string): Sequent => parseSequent(text, sem.signature, 'multiset');

/** Is the inference valid in the notion `mn` (a vacuous space counts as not valid)? */
export function holds(sem: SemLogic, text: string): boolean {
  return check(sem, infOf(sem, text)).valid;
}

/** A formula of the signature of the query. */
export const fm = (q: Query, text: string): Formula => parseFormula(text, q.calc.signature);
