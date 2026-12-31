// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The rules that can be applied to a goal, for the interactive prover: backward matching of the
// rules of the calculus (core/rules/match). Formats that the matcher cannot handle give
// `unsupported`: the interface then says «sin aplicación interactiva» instead of failing.

import { instantiatePremises } from '../../core/rules/instantiate';
import { MatchError, ruleCandidates } from '../../core/rules/match';
import type { Candidate } from '../../core/rules/match';
import { emptyVars, premiseVars } from '../../core/rules/patterns';
import type { Calculus, RuleSchema, Subst } from '../../core/rules/types';
import { printSequent } from '../../core/sequents/print';
import type { Sequent } from '../../core/sequents/types';
import type { Formula, Term } from '../../core/syntax/formula';
import { formulaKey } from '../../core/syntax/formulas';

export type Target = { readonly slot: string; readonly formula: Formula };

export type RuleOption = {
  /** Stable key (rule + resulting premises). */
  readonly key: string;
  readonly ruleId: string;
  readonly label: string;
  readonly role: RuleSchema['role'];
  readonly cand: Candidate;
  /** Formula variables the user must supply (e.g. the cut formula). */
  readonly needs: readonly string[];
  /** Premises as text (empty while `needs` is non-empty). */
  readonly premises: readonly string[];
  /** True when the rule leaves variables that are not formulas unbound: not applicable by hand. */
  readonly manual: boolean;
};

export type OptionsResult = {
  readonly options: readonly RuleOption[];
  /** The matcher cannot treat this goal (sin aplicación interactiva). */
  readonly unsupported: string | null;
  /** More candidates exist than were listed. */
  readonly truncated: boolean;
};

export type OptionLimits = { readonly perRule: number; readonly total: number };
const DEFAULT_LIMITS: OptionLimits = { perRule: 300, total: 400 };

function unboundFormulaVars(
  rule: RuleSchema,
  cand: Candidate,
): { needs: string[]; manual: boolean } {
  const vars = emptyVars();
  for (const p of rule.premises) premiseVars(p, vars);
  const needs: string[] = [];
  let manual = false;
  for (const name of cand.unbound) {
    if (vars.fvars.has(name) && !vars.svars.has(name)) needs.push(name);
    else manual = true;
  }
  return { needs, manual };
}

export function optionsFor(
  calc: Calculus,
  goal: Sequent,
  target: Target | null,
  limits: OptionLimits = DEFAULT_LIMITS,
): OptionsResult {
  const out: RuleOption[] = [];
  const seen = new Set<string>();
  let truncated = false;
  const want = target === null ? null : `${target.slot}:${formulaKey(target.formula)}`;
  try {
    for (const rule of calc.rules.values()) {
      let n = 0;
      for (const cand of ruleCandidates(calc, rule, goal)) {
        if (++n > limits.perRule) {
          truncated = true;
          break;
        }
        if (
          want !== null &&
          !cand.main.some((m) => `${m.slot}:${formulaKey(m.formula)}` === want)
        ) {
          continue;
        }
        const { needs, manual } = unboundFormulaVars(rule, cand);
        const premises = cand.premises.map((p) =>
          printSequent(p, calc.signature, 'unicode', calc.format.arrow),
        );
        const key = `${rule.id}|${premises.join('||')}|${needs.join(',')}`;
        if (seen.has(key)) continue;
        seen.add(key);
        if (out.length >= limits.total) {
          truncated = true;
          break;
        }
        out.push({
          key,
          ruleId: rule.id,
          label: rule.label.unicode,
          role: rule.role,
          cand,
          needs,
          premises,
          manual,
        });
      }
    }
  } catch (e) {
    if (e instanceof MatchError) return { options: [], unsupported: e.message, truncated: false };
    throw e;
  }
  // axioms first, then operational, then structural
  const rank = { axiom: 0, operational: 1, structural: 2 } as const;
  out.sort((a, b) => rank[a.role] - rank[b.role]);
  return { options: out, unsupported: null, truncated };
}

/**
 * Every way of applying ONE rule to a goal. Unlike `optionsFor` (which lists the rules for a
 * person to choose from, and shows a single entry for the applications that leave a formula
 * free), applications that differ in their context split are all kept, so a step written by hand
 * can be matched against any of them.
 */
export function optionsForRule(
  calc: Calculus,
  ruleId: string,
  goal: Sequent,
  limit: number = DEFAULT_LIMITS.total,
): OptionsResult {
  const rule = calc.rules.get(ruleId);
  if (rule === undefined) return { options: [], unsupported: null, truncated: false };
  const out: RuleOption[] = [];
  const seen = new Set<string>();
  let truncated = false;
  try {
    let n = 0;
    for (const cand of ruleCandidates(calc, rule, goal)) {
      if (++n > limit) {
        truncated = true;
        break;
      }
      const { needs, manual } = unboundFormulaVars(rule, cand);
      const premises = cand.premises.map((p) =>
        printSequent(p, calc.signature, 'unicode', calc.format.arrow),
      );
      const closed = needs.length === 0 && !manual;
      const key = closed ? `${rule.id}|${premises.join('||')}` : `${rule.id}|#${n}`;
      if (closed) {
        if (seen.has(key)) continue;
        seen.add(key);
      }
      out.push({
        key,
        ruleId: rule.id,
        label: rule.label.unicode,
        role: rule.role,
        cand,
        needs,
        premises,
        manual,
      });
    }
  } catch (e) {
    if (e instanceof MatchError) return { options: [], unsupported: e.message, truncated: false };
    throw e;
  }
  return { options: out, unsupported: null, truncated };
}

/** The substitution and premises of an option once the missing formulas are supplied. */
export function completeOption(
  calc: Calculus,
  goal: Sequent,
  opt: RuleOption,
  // a rule may also leave a term free (A[t/x]): it is bound like a formula
  bindings: ReadonlyMap<string, Formula | Term>,
): { readonly subst: Subst; readonly premises: readonly Sequent[] } {
  const rule = calc.rules.get(opt.ruleId);
  if (rule === undefined) throw new MatchError(`Unknown rule '${opt.ruleId}'`);
  const f = new Map(opt.cand.subst.f);
  for (const [k, v] of bindings) f.set(k, v);
  const subst: Subst = { ...opt.cand.subst, f };
  const ctx = goal.fmt === 'meta' || goal.fmt === 'struct' ? calc.format.ctx : goal.ctx;
  return { subst, premises: instantiatePremises(rule.premises, subst, calc.signature, ctx) };
}
