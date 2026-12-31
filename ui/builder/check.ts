// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Checking a draft. Nothing in a draft is trusted:
//   - each sequent is read with the parser of the logic (`parseGoal`);
//   - each step is searched with the matcher of the rules (`optionsFor`) and then handed to the
//     kernel (`infer`), which is the one that accepts or rejects it;
//   - the whole tree is replayed from its leaves (`assume` for a leaf without rule, `infer` for
//     the others). Only a `Proof` returned by the kernel can show a verified badge.
// «Unknown» (a limit was reached) is a state of its own and is never reported as a rejection.

import type { Registry } from '../../core/definitions/registry';
import type { CompiledLogic } from '../../core/definitions/types';
import { KernelError, assume, infer } from '../../core/kernel';
import type { Proof } from '../../core/kernel';
import type { Calculus, RuleSchema, Subst } from '../../core/rules/types';
import { equalSequent, sequentKey } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import type { Struct } from '../../core/sequents/struct';
import type { Inf, Sequent } from '../../core/sequents/types';
import { fnTerm, varTerm } from '../../core/syntax/formula';
import type { Formula, Term } from '../../core/syntax/formula';
import { formulaKey, subformulas, termKey } from '../../core/syntax/formulas';
import { freshVariable } from '../../core/syntax/quant';
import { GoalFormatError, GoalSortError, parseGoal } from '../prover/goal';
import { parseOptionsFor } from '../lib/parse-options';
import { completeOption, optionsForRule } from '../prover/options';
import type { RuleOption } from '../prover/options';
import type { DraftNode } from './draft';
import { hasHoles, tokensToText } from './tokens';
import type { Token } from './tokens';

// ------------------------------------------------------------------ reading a sequent

export type ReadFailure =
  | { readonly kind: 'format'; readonly expected: string; readonly got: string }
  | { readonly kind: 'syntax'; readonly message: string }
  | { readonly kind: 'sort'; readonly glyph: string; readonly side: 'ant' | 'cons' };

export type Read =
  | { readonly kind: 'empty' }
  | { readonly kind: 'ok'; readonly sequent: Sequent }
  /** An axiom block with holes still open: it is not read, so neither the parser nor the kernel see it. */
  | { readonly kind: 'holes' }
  | { readonly kind: 'error'; readonly failure: ReadFailure };

/** Read the tokens as a sequent of the format of the calculus (no translation between formats). */
export function readSequent(reg: Registry, logic: CompiledLogic, tokens: readonly Token[]): Read {
  if (tokens.length === 0) return { kind: 'empty' };
  if (hasHoles(tokens)) return { kind: 'holes' };
  const text = tokensToText(tokens);
  const { signature, format } = logic.calculus;
  try {
    const { goal, translated } = parseGoal(reg, logic, text);
    if (translated) {
      const got = parseSequent(text, signature, format.ctx, format.arrow, parseOptionsFor(format)).fmt;
      return { kind: 'error', failure: { kind: 'format', expected: format.fmt, got } };
    }
    return { kind: 'ok', sequent: goal };
  } catch (e) {
    if (e instanceof GoalFormatError) {
      return { kind: 'error', failure: { kind: 'format', expected: e.expected, got: e.got } };
    }
    if (e instanceof GoalSortError) {
      return { kind: 'error', failure: { kind: 'sort', glyph: e.glyph, side: e.side } };
    }
    return {
      kind: 'error',
      failure: { kind: 'syntax', message: e instanceof Error ? e.message : String(e) },
    };
  }
}

// ------------------------------------------------------------------ one step

export type Rejection =
  | { readonly code: 'unknown-rule'; readonly rule: string }
  | { readonly code: 'no-match' }
  | { readonly code: 'premises'; readonly expected: readonly string[] }
  | { readonly code: 'kernel'; readonly reason: string };

export type StepResult =
  | { readonly kind: 'ok'; readonly subst: Subst; readonly order: readonly number[] }
  /** What is written fits the rule so far, but premises are still missing. */
  | { readonly kind: 'waiting' }
  | { readonly kind: 'rejected'; readonly why: Rejection }
  | { readonly kind: 'unknown'; readonly why: 'limit' | 'manual' | 'unsupported' };

const OPTION_LIMIT = 5000;
const MAX_COMBINATIONS = 3000;

function infFormulas(i: Inf, out: Formula[]): void {
  if (i.kind === 'inf') {
    i.left.forEach((x) => infFormulas(x, out));
    i.right.forEach((x) => infFormulas(x, out));
  } else out.push(i);
}

function leavesOf(s: Struct, out: Formula[]): void {
  if (s.kind === 'leaf') out.push(s.f);
  else s.args.forEach((a) => leavesOf(a, out));
}

/** Every formula written in a sequent, whatever its format. */
export function formulasOf(s: Sequent, out: Formula[] = []): Formula[] {
  switch (s.fmt) {
    case 'two':
    case 'anti':
      out.push(...s.left, ...s.right);
      break;
    case 'one':
      out.push(...s.items);
      break;
    case 'three':
      out.push(...s.zero, ...s.half, ...s.one);
      break;
    case 'labelled':
      for (const it of [...s.left, ...s.right]) infFormulas(it.body, out);
      break;
    case 'meta':
      for (const q of [...s.premises, ...s.conclusions]) formulasOf(q, out);
      break;
    case 'hyper':
      for (const q of s.components) formulasOf(q, out);
      break;
    case 'struct':
      leavesOf(s.left, out);
      leavesOf(s.right, out);
      break;
  }
  return out;
}

/** The subformulas written in the premises: where a formula the rule leaves free can come from. */
function pool(children: readonly Sequent[]): Formula[] {
  const seen = new Map<string, Formula>();
  for (const c of children) {
    for (const f of formulasOf(c)) {
      for (const g of subformulas(f)) if (!seen.has(formulaKey(g))) seen.set(formulaKey(g), g);
    }
  }
  return [...seen.values()];
}

/** The names of the term metavariables of a rule: those inside the `t` of its `A[t/x]`. */
/** The metavariables of `rule` that stand for a term (`t` and `y` of `A[t/x]`). */
export function termNames(rule: RuleSchema): ReadonlySet<string> {
  const out = new Set<string>();
  const walk = (x: unknown, inSubst: boolean): void => {
    if (typeof x !== 'object' || x === null) return;
    if (Array.isArray(x)) {
      x.forEach((y) => walk(y, inSubst));
      return;
    }
    const o = x as { kind?: unknown; name?: unknown };
    if (inSubst && o.kind === 'tvar' && typeof o.name === 'string') out.add(o.name);
    for (const [k, v] of Object.entries(o)) walk(v, inSubst || (o.kind === 'subst' && k === 'term'));
  };
  walk(rule.premises, false);
  return out;
}

/**
 * The terms a free term of a rule may stand for: those written in the step (that is where `A[t/x]`
 * comes from), and, when `x` does not occur in `A`, a constant or a new variable.
 */
function termPool(calc: Calculus, sequents: readonly Sequent[]): Term[] {
  const seen = new Map<string, Term>();
  const used = new Set<string>();
  const term = (t: Term): void => {
    seen.set(termKey(t), t);
    if (t.kind === 'var') used.add(t.name);
    if (t.kind === 'fn') t.args.forEach(term);
  };
  const formula = (f: Formula): void => {
    if (f.kind === 'app') f.args.forEach(formula);
    else if (f.kind === 'quant') {
      used.add(f.v);
      formula(f.body);
    } else if (f.kind === 'pred') f.args.forEach(term);
  };
  sequents.forEach((s) => formulasOf(s).forEach(formula));
  // the bound variables are not free terms of the step
  const constant = [...calc.signature.functions].find(([, n]) => n === 0)?.[0];
  if (constant !== undefined) term(fnTerm(constant));
  const base = [...calc.signature.variables.names][0];
  if (base !== undefined) term(varTerm(freshVariable(base, used)));
  return [...seen.values()];
}

/** Assignments of `names` to values of `from(name)`; `capped` when there were more than allowed. */
function assignments<T>(
  names: readonly string[],
  from: (name: string) => readonly T[],
): { readonly list: Map<string, T>[]; readonly capped: boolean } {
  const list: Map<string, T>[] = [];
  let capped = false;
  const go = (i: number, cur: Map<string, T>): void => {
    if (capped) return;
    const name = names[i];
    if (name === undefined) {
      if (list.length >= MAX_COMBINATIONS) capped = true;
      else list.push(new Map(cur));
      return;
    }
    for (const f of from(name)) {
      cur.set(name, f);
      go(i + 1, cur);
      if (capped) return;
    }
    cur.delete(name);
  };
  go(0, new Map());
  return { list, capped };
}

/** For each premise the rule asks for, which child it is (any order). Null if they differ. */
function matchPremises(expected: readonly Sequent[], children: readonly Sequent[]): number[] | null {
  if (expected.length !== children.length) return null;
  const used = new Set<number>();
  const order: number[] = [];
  for (const want of expected) {
    const j = children.findIndex((c, k) => !used.has(k) && equalSequent(want, c));
    if (j < 0) return null;
    used.add(j);
    order.push(j);
  }
  return order;
}

/** Is every child one of the expected premises (each used once)? */
function matchesSome(expected: readonly Sequent[], children: readonly Sequent[]): boolean {
  const used = new Set<number>();
  return children.every((c) => {
    const j = expected.findIndex((e, k) => !used.has(k) && equalSequent(e, c));
    if (j < 0) return false;
    used.add(j);
    return true;
  });
}

const stepCache = new WeakMap<Calculus, Map<string, StepResult>>();

/**
 * Can `ruleId` conclude `conclusion` from `children`? The substitution is searched, and the
 * kernel decides: `ok` is returned only after `infer` accepted the step.
 */
export function checkStep(
  calc: Calculus,
  ruleId: string,
  conclusion: Sequent,
  children: readonly Sequent[],
): StepResult {
  const key = `${ruleId}|${sequentKey(conclusion)}|${children.map(sequentKey).join('|')}`;
  let cache = stepCache.get(calc);
  if (cache === undefined) {
    cache = new Map();
    stepCache.set(calc, cache);
  }
  const hit = cache.get(key);
  if (hit !== undefined) return hit;
  const r = computeStep(calc, ruleId, conclusion, children);
  if (cache.size > 2000) cache.clear();
  cache.set(key, r);
  return r;
}

function computeStep(
  calc: Calculus,
  ruleId: string,
  conclusion: Sequent,
  children: readonly Sequent[],
): StepResult {
  const rule = calc.rules.get(ruleId);
  if (rule === undefined) return { kind: 'rejected', why: { code: 'unknown-rule', rule: ruleId } };
  const found = optionsForRule(calc, rule.id, conclusion, OPTION_LIMIT);
  if (found.unsupported !== null) return { kind: 'unknown', why: 'unsupported' };
  if (found.options.length === 0) {
    return found.truncated
      ? { kind: 'unknown', why: 'limit' }
      : { kind: 'rejected', why: { code: 'no-match' } };
  }
  let limited = found.truncated;
  let manual = false;
  let missing = false;
  let kernelReason: string | null = null;
  let expected: readonly string[] | null = null;
  let candidates: Formula[] | null = null;
  let terms: Term[] | null = null;
  const isTermName = termNames(rule);
  for (const opt of found.options) {
    if (opt.manual) {
      manual = true;
      continue;
    }
    if (opt.needs.length === 0 && children.length < opt.cand.premises.length) {
      if (matchesSome(opt.cand.premises, children)) missing = true;
    } else if (
      opt.needs.length > 0 &&
      children.length < rule.premises.length &&
      rule.premises.every((p) => p.fmt !== 'each')
    ) {
      missing = true;
    }
    let tries: readonly ReadonlyMap<string, Formula | Term>[];
    if (opt.needs.length === 0) tries = [new Map()];
    else {
      candidates ??= pool(children);
      terms ??= termPool(calc, [conclusion, ...children]);
      const formulas = candidates;
      const ts = terms;
      const a = assignments<Formula | Term>(opt.needs, (n) => (isTermName.has(n) ? ts : formulas));
      if (a.capped) limited = true;
      tries = a.list;
    }
    for (const bindings of tries) {
      const r = tryOption(calc, conclusion, children, opt, bindings);
      if (r.kind === 'ok') return r;
      if (r.kind === 'kernel') kernelReason = r.reason;
      else expected ??= opt.needs.length === 0 ? opt.premises : [];
    }
  }
  if (missing) return { kind: 'waiting' };
  if (limited) return { kind: 'unknown', why: 'limit' };
  if (manual) return { kind: 'unknown', why: 'manual' };
  if (kernelReason !== null) return { kind: 'rejected', why: { code: 'kernel', reason: kernelReason } };
  return { kind: 'rejected', why: { code: 'premises', expected: expected ?? [] } };
}

type Tried =
  | { readonly kind: 'ok'; readonly subst: Subst; readonly order: readonly number[] }
  | { readonly kind: 'mismatch' }
  | { readonly kind: 'kernel'; readonly reason: string };

function tryOption(
  calc: Calculus,
  conclusion: Sequent,
  children: readonly Sequent[],
  opt: RuleOption,
  bindings: ReadonlyMap<string, Formula | Term>,
): Tried {
  let done: ReturnType<typeof completeOption>;
  try {
    done = completeOption(calc, conclusion, opt, bindings);
  } catch {
    return { kind: 'mismatch' };
  }
  const order = matchPremises(done.premises, children);
  if (order === null) return { kind: 'mismatch' };
  try {
    // the step goes to the kernel with its premises taken as hypotheses
    infer(
      calc,
      opt.ruleId,
      done.subst,
      order.map((j) => assume(calc, children[j] as Sequent)),
    );
    return { kind: 'ok', subst: done.subst, order };
  } catch (e) {
    if (e instanceof KernelError) return { kind: 'kernel', reason: e.reason };
    throw e;
  }
}

// ------------------------------------------------------------------ the whole draft

export type NodeState =
  | {
      readonly kind: 'incomplete';
      readonly why: 'empty' | 'holes' | 'parse' | 'no-rule' | 'children' | 'premises';
    }
  | { readonly kind: 'hypothesis' }
  | { readonly kind: 'accepted' }
  | { readonly kind: 'rejected'; readonly why: Rejection }
  | { readonly kind: 'unknown'; readonly why: 'limit' | 'manual' | 'unsupported' };

export type NodeAnalysis = { readonly read: Read; readonly state: NodeState };

export type Analysis = {
  readonly nodes: ReadonlyMap<number, NodeAnalysis>;
  /** Proof of the subtree of a node, present only when every step of it passed the kernel. */
  readonly proofs: ReadonlyMap<number, Proof>;
};

/** Check a forest. Pure: the kernel is the judge of every step. */
export function analyze(
  reg: Registry,
  logic: CompiledLogic,
  roots: readonly DraftNode[],
): Analysis {
  const calc = logic.calculus;
  const nodes = new Map<number, NodeAnalysis>();
  const proofs = new Map<number, Proof>();

  const visit = (n: DraftNode): void => {
    n.children.forEach(visit);
    const read = readSequent(reg, logic, n.tokens);
    const set = (state: NodeState): void => {
      nodes.set(n.id, { read, state });
    };
    if (read.kind !== 'ok') {
      set({
        kind: 'incomplete',
        why: read.kind === 'empty' ? 'empty' : read.kind === 'holes' ? 'holes' : 'parse',
      });
      return;
    }
    const goal = read.sequent;
    if (n.rule === null) {
      if (n.children.length > 0) {
        set({ kind: 'incomplete', why: 'no-rule' });
        return;
      }
      try {
        proofs.set(n.id, assume(calc, goal));
        set({ kind: 'hypothesis' });
      } catch (e) {
        if (!(e instanceof KernelError)) throw e;
        set({ kind: 'rejected', why: { code: 'kernel', reason: e.reason } });
      }
      return;
    }
    const kids: Sequent[] = [];
    for (const c of n.children) {
      const r = nodes.get(c.id)?.read;
      if (r === undefined || r.kind !== 'ok') {
        set({ kind: 'incomplete', why: 'children' });
        return;
      }
      kids.push(r.sequent);
    }
    const step = checkStep(calc, n.rule, goal, kids);
    if (step.kind === 'rejected') {
      set({ kind: 'rejected', why: step.why });
      return;
    }
    if (step.kind === 'waiting') {
      set({ kind: 'incomplete', why: 'premises' });
      return;
    }
    if (step.kind === 'unknown') {
      set({ kind: 'unknown', why: step.why });
      return;
    }
    set({ kind: 'accepted' });
    const childProofs: Proof[] = [];
    for (const c of n.children) {
      const p = proofs.get(c.id);
      if (p === undefined) return; // a subtree is not finished: no proof of this one yet
      childProofs.push(p);
    }
    try {
      proofs.set(
        n.id,
        infer(
          calc,
          n.rule,
          step.subst,
          step.order.map((j) => childProofs[j] as Proof),
        ),
      );
    } catch (e) {
      if (!(e instanceof KernelError)) throw e;
      set({ kind: 'rejected', why: { code: 'kernel', reason: e.reason } });
    }
  };
  roots.forEach(visit);
  return { nodes, proofs };
}

// ------------------------------------------------------------------ the verdict of a tree

export type Verdict =
  /** Every step passed the kernel and there is no hypothesis: the only case of the verified badge. */
  | { readonly kind: 'verified'; readonly proof: Proof }
  /** Every step passed the kernel, from `n` open leaves taken as hypotheses. */
  | { readonly kind: 'hypotheses'; readonly proof: Proof; readonly n: number }
  | { readonly kind: 'none' };

export function verdictOf(root: DraftNode, analysis: Analysis): Verdict {
  const proof = analysis.proofs.get(root.id);
  // a lone leaf is only a hypothesis, not a derivation
  if (proof === undefined || root.rule === null) return { kind: 'none' };
  const n = proof.hypotheses.length;
  return n === 0 ? { kind: 'verified', proof } : { kind: 'hypotheses', proof, n };
}
