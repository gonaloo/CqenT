// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Backward proof search. Order of attack on a goal:
//   1. axioms (also an axiom plus weakenings, see closure.ts);
//   2. the first applicable invertible rule (no backtracking over its choice);
//   3. the other rules, with backtracking, optionally preceded by contractions of the
//      principal formula (and, for rules that split contexts, of context formulas).
// Every successful derivation is rebuilt step by step with the kernel's `infer`.

import type { Registry } from '../definitions/registry';
import { assume, infer } from '../kernel';
import type { Proof } from '../kernel';
import { checkCondition } from '../rules/conditions';
import { instantiatePremises } from '../rules/instantiate';
import { ruleCandidates, slotFormulas, withFormula } from '../rules/match';
import type { Candidate } from '../rules/match';
import type { Calculus, RuleSchema } from '../rules/types';
import { refuteByFold } from '../semantics/fold-reading';
import { checkSequentSem, isSoundOnlySem } from '../semantics/sequent-sem';
import { checkSequent0 } from '../semantics/validity0';
import { equalSequent, sequentKey } from '../sequents/equal';
import { anti, one, three, two } from '../sequents/construct';
import { formatViolation } from '../sequents/format';
import type { Sequent } from '../sequents/types';
import { sequentFreeVars } from '../sequents/vars';
import { fnTerm, isFormula, varTerm } from '../syntax/formula';
import { formulaKey } from '../syntax/formulas';
import type { Formula, Term } from '../syntax/formula';
import { freshVariable } from '../syntax/quant';
import { findStep, prepare, tryClosure } from './closure';
import type { Prep } from './closure';
import type { SearchOptions, SearchResult, UnknownDetail } from './result';

/** The search and the semantics of one logic disagree: a definition error, never a result. */
export class SearchInconsistencyError extends Error {
  constructor(message: string) {
    super(message);
    this.name = 'SearchInconsistencyError';
  }
}

/** The goal does not have the sequent format that the calculus proves (e.g. a two-sided goal for 3SK). */
export class SequentFormatError extends Error {
  readonly expected: Sequent['fmt'];
  readonly got: Sequent['fmt'];
  constructor(calculusId: string, expected: Sequent['fmt'], got: Sequent['fmt']) {
    super(`Calculus '${calculusId}' proves '${expected}' sequents, not '${got}' ones`);
    this.name = 'SequentFormatError';
    this.expected = expected;
    this.got = got;
  }
}

/** `hard`: cut by the node or depth limit (a failure that depends on the search resources). */
type Fail = { readonly cut: boolean; readonly loopRef: number; readonly hard?: boolean };
type R = { readonly proof: Proof } | { readonly fail: Fail };

type Target = { readonly slot: string; readonly formula: Formula };

function hasSplitContexts(rule: RuleSchema): boolean {
  const c = rule.conclusion;
  const sides: readonly (readonly { kind: string; name?: string }[])[] =
    c.fmt === 'two' || c.fmt === 'anti'
      ? [c.left, c.right]
      : c.fmt === 'one'
        ? [c.items]
        : c.fmt === 'three'
          ? [c.zero, c.half, c.one]
          : [];
  return sides.some((items) => items.filter((i) => i.kind === 'cvar').length >= 2);
}

function slotNames(s: Sequent): readonly string[] {
  switch (s.fmt) {
    case 'two':
    case 'anti':
      return ['left', 'right'];
    case 'one':
      return ['items'];
    case 'three':
      return ['zero', 'half', 'one'];
    default:
      return [];
  }
}

function combos<T>(xs: readonly T[], k: number, from = 0): T[][] {
  if (k === 0) return [[]];
  const out: T[][] = [];
  for (let i = from; i < xs.length; i++) {
    const x = xs[i] as T;
    for (const rest of combos(xs, k - 1, i)) out.push([x, ...rest]);
  }
  return out;
}

/** Key of a sequent with repeated formulas collapsed (loop check modulo contraction). */
function collapsedKey(s: Sequent): string {
  switch (s.fmt) {
    case 'two':
      return sequentKey(two('set', s.left, s.right));
    case 'anti':
      return sequentKey(anti('set', s.left, s.right));
    case 'one':
      return sequentKey(one('set', s.items));
    case 'three':
      return sequentKey(three('set', s.zero, s.half, s.one));
    default:
      return sequentKey(s);
  }
}

const keyOfTarget = (t: Target): string => `${t.slot}:${formulaKey(t.formula)}`;

// ---------------------------------------------------------------- first order: term instances

/** A candidate completed with terms; `created` are the own variables it introduces (eigenvariables). */
type Filled = Candidate & { readonly created?: readonly string[] };

type TermMeta = {
  /** Term metavariables of the premises (`t` of `A[t/x]`, `y` of `A[y/x]`). */
  readonly terms: ReadonlySet<string>;
  /** Those under a `fresh(y)` condition: the search creates a new variable for them. */
  readonly fresh: ReadonlySet<string>;
};

const termMetaCache = new WeakMap<RuleSchema, TermMeta>();

/**
 * Term metavariables of a rule: the `tvar` inside the terms of its substitutions `A[t/x]`, found by a
 * generic walk of the premises (the `tvar` of `den(t)`, truth predicates, are not instances).
 */
function termMeta(rule: RuleSchema): TermMeta {
  const hit = termMetaCache.get(rule);
  if (hit !== undefined) return hit;
  const terms = new Set<string>();
  const walk = (x: unknown, inSubst: boolean): void => {
    if (Array.isArray(x)) x.forEach((y) => walk(y, inSubst));
    else if (typeof x === 'object' && x !== null && !(x instanceof Map) && !(x instanceof Set)) {
      const o = x as { kind?: unknown; name?: unknown };
      if (inSubst && o.kind === 'tvar' && typeof o.name === 'string') terms.add(o.name);
      for (const [k, v] of Object.entries(o)) walk(v, inSubst || (o.kind === 'subst' && k === 'term'));
    }
  };
  walk(rule.premises, false);
  const fresh = new Set<string>();
  for (const c of rule.conditions) if (c.kind === 'fresh') fresh.add(c.tvar);
  const meta = { terms, fresh };
  termMetaCache.set(rule, meta);
  return meta;
}

const termKey = (t: Term): string => JSON.stringify(t);

export function search(calc: Calculus, goal: Sequent, opts: SearchOptions = {}): SearchResult {
  if (goal.fmt !== calc.format.fmt) {
    // e.g. the empty sequent `⇒` is parsed as an inference, not as a labelled sequent
    throw new SequentFormatError(calc.id, calc.format.fmt, goal.fmt);
  }
  const prep: Prep = prepare(calc);
  const maxNodes = opts.maxNodes ?? 50_000;
  const maxDepth = opts.maxDepth ?? 60;
  const hasContraction = prep.contraction.size > 0;
  // first order: rules with term metavariables (L∀, R∃, R∀, L∃ ...). The search is then never exhaustive.
  const hasQuant = [...calc.rules.values()].some((r) => termMeta(r).terms.size > 0);
  const termDepth = opts.instances?.termDepth ?? 0;
  const perFormula = opts.instances?.perFormula ?? 2;
  const ownVars: string[] = []; // eigenvariables created along the current branch
  const instCount = new Map<string, number>(); // instances of one principal formula along the branch
  const hyp = opts.hyp;
  const hypKeys =
    hyp === undefined
      ? new Map<string, Sequent>()
      : new Map(hyp.hypotheses.map((h) => [sequentKey(h), h]));
  // with hypotheses: generated inverses (search: false, operational) and Cut are part of the search
  const rulesOthers: readonly RuleSchema[] =
    hyp === undefined
      ? prep.others
      : [
          ...prep.others,
          ...[...calc.rules.values()].filter((r) => r.structural?.kind === 'cut'),
          ...[...calc.rules.values()].filter((r) => r.search === false && r.role === 'operational'),
        ];
  // the formulas the generated inverses may produce: those of the problem (otherwise they build ¬¬¬… forever)
  const universe = new Set((hyp?.cutFormulas ?? []).map(formulaKey));
  const generated = (r: RuleSchema): boolean => r.search === false && r.role === 'operational';
  const inUniverse = (s: Sequent): boolean =>
    slotNames(s).every((slot) => slotFormulas(s, slot).every((f) => universe.has(formulaKey(f))));
  let cutsOnPath = 0;
  let nodes = 0;
  const memo = new Map<string, number>(); // sequent -> largest budget with a definite failure
  const hmemo = new Map<string, { budget: number; room: number }>(); // idem, derivation from hypotheses
  const ancestors = new Map<string, number>();
  let hitNodes = false;
  let hitDepth = false;

  const definite: R = { fail: { cut: false, loopRef: Infinity } };
  const goalCtx = goal.fmt === 'meta' || goal.fmt === 'struct' ? calc.format.ctx : goal.ctx;

  /** Rule `rule` on `cand` (a candidate for `target`), then the contraction chain down to `goalOf`. */
  function attempt(
    rule: RuleSchema,
    cand: Filled,
    chain: readonly { rule: RuleSchema; cand: Candidate }[],
    budget: number,
    depth: number,
    instKey?: string,
  ): R {
    const isCut = hyp !== undefined && rule.structural?.kind === 'cut';
    if (isCut) {
      if (cutsOnPath >= (hyp?.maxCuts ?? 0)) return { fail: { cut: true, loopRef: Infinity } };
      cutsOnPath++;
    }
    const created = cand.created ?? [];
    ownVars.push(...created);
    if (instKey !== undefined) instCount.set(instKey, (instCount.get(instKey) ?? 0) + 1);
    try {
      const proofs: Proof[] = [];
      let acc: Fail | null = null;
      for (const p of cand.premises) {
        const r = solve(p, budget, depth + 1);
        if ('fail' in r) {
          acc = r.fail;
          break;
        }
        proofs.push(r.proof);
      }
      if (acc !== null) return { fail: acc };
      let proof = infer(calc, rule.id, cand.subst, proofs);
      for (const step of chain) proof = infer(calc, step.rule.id, step.cand.subst, [proof]);
      return { proof };
    } finally {
      if (isCut) cutsOnPath--;
      ownVars.length -= created.length;
      if (instKey !== undefined) instCount.set(instKey, (instCount.get(instKey) ?? 1) - 1);
    }
  }

  /** The terms L∀ and R∃ may use at `g`: its free variables, the own variables, constants, functions. */
  function termPool(g: Sequent, created: readonly string[]): Term[] {
    const seen = new Set<string>();
    const out: Term[] = [];
    const add = (t: Term): void => {
      const k = termKey(t);
      if (!seen.has(k)) {
        seen.add(k);
        out.push(t);
      }
    };
    for (const v of sequentFreeVars(g)) add(varTerm(v));
    for (const v of [...ownVars, ...created]) add(varTerm(v));
    for (const [op, n] of calc.signature.functions) if (n === 0) add(fnTerm(op));
    if (out.length === 0) {
      // an empty language: any variable does (the domain is not empty)
      add(varTerm(freshVariable('x', new Set())));
    }
    if (termDepth >= 1) {
      const base = [...out];
      for (const [op, n] of calc.signature.functions) {
        if (n === 0 || base.length ** n > 64) continue;
        let tuples: Term[][] = [[]];
        for (let i = 0; i < n; i++) tuples = tuples.flatMap((t) => base.map((b) => [...t, b]));
        for (const args of tuples) add(fnTerm(op, ...args));
      }
    }
    return out;
  }

  /**
   * A candidate with unbound formula variables (the cut formula; the subformula that a generated inverse
   * forgets) is only usable with formulas chosen from the universe. `forced` fixes them (contraction chains).
   */
  function fill(
    rule: RuleSchema,
    cand: Candidate,
    g: Sequent,
    forced?: ReadonlyMap<string, Formula>,
  ): Filled[] {
    if (cand.unbound.length === 0) return [cand];
    const meta = termMeta(rule);
    const formulaNames = cand.unbound.filter((n) => !meta.terms.has(n));
    if (
      formulaNames.length > 0 &&
      (hyp === undefined || (rule.structural?.kind !== 'cut' && !generated(rule)))
    ) {
      return [];
    }
    // formula metavariables from the universe (hypotheses), term metavariables from the term pool
    let substs: { subst: Candidate['subst']; created: string[] }[] = [
      { subst: cand.subst, created: [] },
    ];
    for (const name of formulaNames) {
      const choices =
        forced?.get(name) !== undefined ? [forced.get(name) as Formula] : (hyp?.cutFormulas ?? []);
      substs = substs.flatMap((s) =>
        choices.map((f) => ({ ...s, subst: { ...s.subst, f: new Map([...s.subst.f, [name, f]]) } })),
      );
    }
    const avoid = new Set<string>([...sequentFreeVars(g), ...ownVars]);
    const pool = cand.unbound.some((n) => meta.terms.has(n) && !meta.fresh.has(n))
      ? termPool(g, [])
      : [];
    for (const name of cand.unbound) {
      if (!meta.terms.has(name)) continue;
      if (meta.fresh.has(name)) {
        // a new variable of our own: not free in the goal, so `fresh` holds
        const base = cand.subst.v?.values().next().value ?? 'y';
        substs = substs.map((s) => {
          const v = freshVariable(base, new Set([...avoid, ...s.created]));
          return {
            subst: { ...s.subst, f: new Map([...s.subst.f, [name, varTerm(v)]]) },
            created: [...s.created, v],
          };
        });
      } else {
        substs = substs.flatMap((s) =>
          pool.map((t) => ({
            ...s,
            subst: { ...s.subst, f: new Map([...s.subst.f, [name, t]]) },
          })),
        );
      }
    }
    const out: Filled[] = [];
    for (const { subst, created } of substs) {
      try {
        if (
          rule.conditions.some((c) => c.kind === 'fresh' && !checkCondition(c, subst, calc))
        ) {
          continue;
        }
        const premises = instantiatePremises(rule.premises, subst, calc.signature, goalCtx);
        if (premises.some((q) => formatViolation(q, calc.format) !== null)) continue;
        out.push({ ...cand, subst, premises, unbound: [], created });
      } catch {
        // the formula or term does not fit the premises, or a condition fails: skip it
      }
    }
    return out;
  }

  /** A proof of `g` that needs no search: a hypothesis (with weakenings) or an axiom (with weakenings). */
  function closedAtOnce(g: Sequent): Proof | null {
    const h = tryHypotheses(g);
    if (h !== null) return h;
    for (const ax of prep.axioms) {
      for (const cand of ruleCandidates(calc, ax, g)) {
        if (cand.unbound.length === 0) return infer(calc, ax.id, cand.subst, []);
      }
    }
    return tryClosure(calc, prep, g);
  }

  /** The first rule (not Cut) whose premises are all closed at once. */
  function quickRule(g: Sequent, budget: number, depth: number): R | null {
    for (const rule of [...prep.invertible, ...rulesOthers]) {
      if (rule.structural?.kind === 'cut') continue;
      for (const cand of ruleCandidates(calc, rule, g)) {
        if (cand.unbound.length > 0 || cand.premises.length === 0) continue;
        if (generated(rule) && !cand.premises.every(inUniverse)) continue;
        if (!cand.premises.every((p) => closedAtOnce(p) !== null)) continue;
        const r = attempt(rule, cand, [], budget, depth);
        if ('proof' in r) return r;
      }
    }
    return null;
  }

  /** Close `g` with a hypothesis plus weakenings on the formulas the hypothesis does not mention. */
  function tryHypotheses(g: Sequent): Proof | null {
    const exact = hypKeys.get(sequentKey(g));
    if (exact !== undefined) return assume(calc, exact);
    if (prep.weakening.size === 0 || g.fmt === 'meta' || g.fmt === 'struct' || g.ctx === 'sequence') return null;
    const slots = slotNames(g);
    for (const h of hypKeys.values()) {
      if (h.fmt !== g.fmt) continue;
      const extra: { slot: string; formula: Formula }[] = [];
      let ok = true;
      for (const slot of slots) {
        const rest = [...slotFormulas(g, slot)];
        for (const f of slotFormulas(h, slot)) {
          const i = rest.findIndex((x) => formulaKey(x) === formulaKey(f));
          if (i < 0) {
            ok = false;
            break;
          }
          rest.splice(i, 1);
        }
        if (!ok) break;
        for (const f of rest) extra.push({ slot, formula: f });
      }
      if (!ok) continue;
      let proof = assume(calc, h);
      for (const { slot, formula } of extra) {
        const w = prep.weakening.get(slot);
        if (w === undefined) {
          ok = false;
          break;
        }
        const target = withFormula(proof.conclusion, slot, formula);
        const step = findStep(calc, w, target, proof.conclusion);
        if (step === null) {
          ok = false;
          break;
        }
        proof = infer(calc, w.id, step.subst, [proof]);
      }
      if (ok && equalSequent(proof.conclusion, g)) return proof;
    }
    return null;
  }

  function contractionChain(
    base: Sequent,
    copies: readonly Target[],
  ): { goals: Sequent[]; chain: { rule: RuleSchema; cand: Candidate }[] } | null {
    const goals = [base];
    for (const t of copies)
      goals.push(withFormula(goals[goals.length - 1] as Sequent, t.slot, t.formula));
    const chain: { rule: RuleSchema; cand: Candidate }[] = [];
    for (let i = copies.length; i >= 1; i--) {
      const t = copies[i - 1] as Target;
      let found: { rule: RuleSchema; cand: Candidate } | null = null;
      for (const cr of prep.contraction.get(t.slot) ?? []) {
        const c = findStep(calc, cr, goals[i - 1] as Sequent, goals[i] as Sequent);
        if (c !== null) {
          found = { rule: cr, cand: c };
          break;
        }
      }
      if (found === null) return null;
      chain.push(found);
    }
    return { goals, chain };
  }

  function solve(g: Sequent, budget: number, depth: number): R {
    const key = opts.loopModuloContraction === true ? collapsedKey(g) : sequentKey(g);
    const loop = ancestors.get(key);
    if (loop !== undefined) return { fail: { cut: false, loopRef: loop } };
    const m = memo.get(key);
    if (m !== undefined && m >= budget) return definite;
    // with hypotheses a failure is relative to the contraction budget, the depth left and the Cuts left
    const hkey = hyp === undefined ? '' : `${key}|${hyp.maxCuts - cutsOnPath}`;
    const hm = hyp === undefined ? undefined : hmemo.get(hkey);
    if (hm !== undefined && hm.budget >= budget && hm.room >= maxDepth - depth) {
      return { fail: { cut: true, loopRef: Infinity } };
    }
    if (++nodes > maxNodes) {
      hitNodes = true;
      return { fail: { cut: true, loopRef: Infinity, hard: true } };
    }
    if (depth > maxDepth) {
      hitDepth = true;
      return { fail: { cut: true, loopRef: Infinity, hard: true } };
    }

    // 0. hypotheses
    if (hyp !== undefined) {
      const h = tryHypotheses(g);
      if (h !== null) return { proof: h };
    }
    // 1. axioms
    for (const ax of prep.axioms) {
      for (const cand of ruleCandidates(calc, ax, g)) {
        if (cand.unbound.length === 0) return { proof: infer(calc, ax.id, cand.subst, []) };
      }
    }
    const closed = tryClosure(calc, prep, g);
    if (closed !== null) return { proof: closed };

    // with hypotheses: a rule whose premises are all closed at once beats any exploration
    if (hyp !== undefined) {
      const quick = quickRule(g, budget, depth);
      if (quick !== null) return quick;
    }

    ancestors.set(key, depth);
    let cut = false;
    let hard = false;
    let loopRef = Infinity;
    const note = (f: Fail): void => {
      cut = cut || f.cut;
      hard = hard || f.hard === true;
      loopRef = Math.min(loopRef, f.loopRef);
    };
    try {
      // 2. invertible rules: commit to the first applicable one
      for (const rule of prep.invertible) {
        for (const cand0 of ruleCandidates(calc, rule, g)) {
          let cand: Filled = cand0;
          if (cand0.unbound.length > 0) {
            // only eigenvariables (R∀, L∃): the rule stays invertible with a variable of our own
            const meta = termMeta(rule);
            if (!cand0.unbound.every((n) => meta.fresh.has(n))) continue;
            const [filled] = fill(rule, cand0, g);
            if (filled === undefined) continue;
            cand = filled;
          }
          const r = attempt(rule, cand, [], budget, depth);
          if ('proof' in r) return r;
          note(r.fail);
          return finish();
        }
      }
      // 3. the other rules, trying contractions in increasing number
      let anyCandidate = false;
      for (let k = 0; k <= (hasContraction ? budget : 0); k++) {
        for (const rule of rulesOthers) {
          for (const cand0 of ruleCandidates(calc, rule, g)) {
            const meta = termMeta(rule);
            const choice = cand0.unbound.some((n) => meta.terms.has(n) && !meta.fresh.has(n));
            // a finite pool of terms: the failure of this node is no proof of non-derivability
            if (choice) cut = true;
            for (const cand of fill(rule, cand0, g)) {
              if (generated(rule) && !cand.premises.every(inUniverse)) continue;
              anyCandidate = true;
              let instKey: string | undefined;
              if (choice) {
                instKey = `${rule.id}|${cand.main.map(keyOfTarget).join(',')}`;
                if ((instCount.get(instKey) ?? 0) >= perFormula) {
                  note({ cut: true, loopRef: Infinity });
                  continue;
                }
              }
              const chosen = new Map<string, Formula>();
              for (const name of cand0.unbound) {
                const value = cand.subst.f.get(name);
                if (value !== undefined && isFormula(value)) chosen.set(name, value);
              }
              if (k === 0) {
                const r = attempt(rule, cand, [], budget, depth, instKey);
                if ('proof' in r) return r;
                note(r.fail);
                continue;
              }
              const targets = new Map<string, Target>();
              for (const mn of cand.main) {
                if (prep.contraction.has(mn.slot)) targets.set(keyOfTarget(mn), mn);
              }
              if (hasSplitContexts(rule)) {
                for (const slot of prep.contraction.keys()) {
                  const xs =
                    g.fmt === 'two' || g.fmt === 'anti'
                      ? slot === 'left'
                        ? g.left
                        : g.right
                      : g.fmt === 'one'
                        ? g.items
                        : [];
                  for (const f of xs)
                    targets.set(keyOfTarget({ slot, formula: f }), { slot, formula: f });
                }
              }
              for (const copies of combos([...targets.values()], k)) {
                const ch = contractionChain(g, copies);
                if (ch === null) continue;
                const top = ch.goals[ch.goals.length - 1] as Sequent;
                for (const cand20 of ruleCandidates(calc, rule, top)) {
                  for (const cand2 of fill(rule, cand20, top, chosen)) {
                    const keep = cand.main.every((a) =>
                      cand2.main.some(
                        (b) => a.slot === b.slot && formulaKey(a.formula) === formulaKey(b.formula),
                      ),
                    );
                    if (!keep) continue;
                    const r = attempt(rule, cand2, ch.chain, budget - k, depth, instKey);
                    if ('proof' in r) return r;
                    note(r.fail);
                  }
                }
              }
            }
          }
        }
      }
      // with contraction available the exploration is never exhaustive
      if (hasContraction && anyCandidate) cut = true;
      return finish();
    } finally {
      ancestors.delete(key);
    }

    function finish(): R {
      if (!cut && loopRef >= depth) memo.set(key, Math.max(memo.get(key) ?? -1, budget));
      if (hyp !== undefined && !hard && loopRef >= depth) {
        const old = hmemo.get(hkey);
        const room = maxDepth - depth;
        if (old === undefined || old.budget < budget || old.room < room) {
          hmemo.set(hkey, {
            budget: Math.max(old?.budget ?? -1, budget),
            room: Math.max(old?.room ?? -1, room),
          });
        }
      }
      return { fail: { cut, loopRef, ...(hard ? { hard } : {}) } };
    }
  }

  const r = solve(goal, opts.contractionBudget ?? 2, 0);
  if ('proof' in r) return { status: 'proved', proof: r.proof };
  if (opts.complete === true && !r.fail.cut && !hasQuant) {
    return { status: 'refuted', basis: 'exhaustive-cut-free' };
  }
  const detail: UnknownDetail = !r.fail.cut || (hasQuant && !hitNodes && !hitDepth)
    ? 'no-completeness-theorem'
    : hasContraction
      ? 'contraction-active'
      : hitNodes
        ? 'node-limit'
        : hitDepth
          ? 'depth-limit'
          : 'contraction-active';
  return { status: 'unknown', reason: r.fail.cut ? 'budget' : 'incomplete-search', detail };
}

/**
 * Search in a registered logic. Equivalent logics (`equivalent_to`) that declare a complete
 * search are asked first: their "refuted" answer refutes this logic (basis 'equivalence').
 * A semantic counter-valuation is attached when the logic has a level-0 semantics.
 */
export function searchLogic(
  reg: Registry,
  logicId: string,
  goal: Sequent,
  opts: SearchOptions = {},
  visited: readonly string[] = [],
): SearchResult {
  const logic = reg.logic(logicId);
  const withModel = (r: SearchResult): SearchResult => {
    if (r.status !== 'refuted' || r.countermodel !== undefined) return r;
    if (goal.fmt === 'three' || goal.fmt === 'labelled' || goal.fmt === 'hyper' || goal.fmt === 'struct') {
      if (logic.seqSem === undefined) return r;
      // with the signature of the logic: a table of names declared in it reaches the fixpoint space
      const v = checkSequentSem(logic.seqSem, goal, logic.calculus.signature);
      // a sound-only reading (hyper, struct) proves nothing: «valid» says only that it cannot refute
      if (v.valid && isSoundOnlySem(logic.seqSem)) return r;
      if (v.valid) {
        throw new SearchInconsistencyError(
          `Logic '${logicId}': the search refuted a sequent that its semantics validates ` +
            '(check the search.complete declaration or the semantics of the definition)',
        );
      }
      return { ...r, countermodel: v.counterexample };
    }
    if (goal.fmt !== 'two') return r;
    if (logic.sem === undefined) {
      // sound-only fold reading: it can attach a counter-valuation, never contradicts the search
      if (logic.fold === undefined) return r;
      const f = refuteByFold(logic.fold, goal);
      if (!f.refuted && f.vacuous !== true && !logic.fold.soundOnly) {
        throw new SearchInconsistencyError(
          `Logic '${logicId}': the search refuted a sequent that its semantics validates ` +
            '(check the search.complete declaration or the semantics of the definition)',
        );
      }
      return f.refuted ? { ...r, countermodel: { kind: 'valuation', v: f.v } } : r;
    }
    const v = checkSequent0(logic.sem, goal);
    if (v.valid && logic.sem.soundOnly === true) return r; // a sound-only semantics proves nothing
    if (v.valid) {
      throw new SearchInconsistencyError(
        `Logic '${logicId}': the search refuted a sequent that its semantics validates ` +
          '(check the search.complete declaration or the semantics of the definition)',
      );
    }
    return { ...r, countermodel: v.counterexample };
  };
  for (const eq of logic.equivalentTo) {
    if (visited.includes(eq.logic) || eq.logic === logicId) continue;
    if (!reg.logic(eq.logic).search.complete) continue;
    const other = searchLogic(reg, eq.logic, goal, opts, [...visited, logicId]);
    if (other.status === 'refuted') {
      return withModel({ status: 'refuted', basis: 'equivalence', via: eq.logic });
    }
  }
  if (logic.search.strategy === 'none') {
    // `search.strategy: none`: no proof search, so nothing is proved or refuted here
    return { status: 'unknown', reason: 'incomplete-search', detail: 'no-search' };
  }
  return withModel(
    search(logic.calculus, goal, {
      maxDepth: logic.search.depth,
      contractionBudget: logic.search.contractionBudget,
      complete: logic.search.complete,
      loopModuloContraction: logic.search.loopModuloContraction,
      ...(logic.search.instances !== undefined ? { instances: logic.search.instances } : {}),
      ...opts,
    }),
  );
}
