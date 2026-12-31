// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Helpers of the tests of metasequents and Val (P2.3): variants of the calculi of Fre16 and TB25 (with
// the identity or the Cut that the source derivations use), derivation from hypotheses in a query, and
// the finite check that a three-valued assignment is a model of the rules (non-derivability from
// hypotheses, TS reading of Fre16 §5).

import type { CompiledLogic, LogicDoc } from '../../core/definitions/types';
import type { SemLogic } from '../../core/semantics/standard';
import { instantiatePremises } from '../../core/rules/instantiate';
import { ruleCandidates } from '../../core/rules/match';
import type { Calculus, Subst } from '../../core/rules/types';
import { deriveFromHypotheses } from '../../core/search/hyp';
import type { HypSearchOptions } from '../../core/search/hyp';
import type { SearchResult } from '../../core/search/result';
import { sequentKey } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import type { Sequent } from '../../core/sequents/types';
import type { Formula } from '../../core/syntax/formula';
import { formulaKey } from '../../core/syntax/formulas';
import { query, reg } from './truth';
import type { Query } from './truth';

export { reg };

/**
 * The Kleene logic `x` (st, lp, ...) of the registry over a signature with the three constants ⊤, ½ (λ) and ⊥
 * (CERvR20 works in ST⁺ = ST with the constant λ; the pool of its Theorem 1 needs the three of them).
 */
export function kleenePlus(x: string): SemLogic {
  const sig = reg.compileDoc({
    cqent: 1,
    kind: 'logic',
    id: 'kleene-three-constants',
    language: {
      connectives: ['neg', 'and', 'or', 'imp'],
      constants: ['top', 'bot', 'half'],
      abbreviations: { imp: '¬A ∨ B' },
    },
    sequent: { format: 'two-sided', context: 'set' },
  }).calculus.signature;
  return { ...reg.semLogic(`kleene-basic:${x}`), signature: sig };
}

/** A logic of the registry with some fields of its document replaced (compiled, not registered). */
export function variant(id: string, newId: string, patch: Partial<LogicDoc>): CompiledLogic {
  const doc = reg.logicDoc(id);
  const switches = { ...doc.switches, ...(patch.switches ?? {}) };
  return reg.compileDoc({ ...doc, ...patch, id: newId, switches } as LogicDoc);
}

/** LKR with the identity that Fre16 removes (the source derivations of the paradoxes use it). */
export const lkrId = (): CompiledLogic =>
  variant('lkr', 'lkr-id', { switches: { identity: 'on' } });
/** LKR with VL, VR and the identity. */
export const lkrValId = (): CompiledLogic =>
  variant('lkr-val', 'lkr-val-id', { switches: { identity: 'on' } });
/** STTV with the Cut that TB25 removes. */
export const sttvCut = (): CompiledLogic =>
  variant('sttv', 'sttv-cut', { switches: { cut: 'split' } });

/** The query of a logic over a table of names, with the hypotheses as a text list. */
export type HypQuery = Query & {
  /** Derivability of `goal` from the sequents `hyps` (texts in the format of the calculus). */
  readonly fromHyps: (
    hyps: readonly string[],
    goal: string,
    opts?: HypSearchOptions,
  ) => SearchResult;
};

export function hypQuery(
  logic: string | CompiledLogic,
  names?: string,
  args: Readonly<Record<string, Formula>> = {},
): HypQuery {
  const q = query(logic, names, args);
  return {
    ...q,
    fromHyps: (hyps, goal, opts) =>
      deriveFromHypotheses(q.calc, hyps.map(q.seq), q.seq(goal), opts),
  };
}

// ------------------------------------------------------------------ TS models of the rules

/** Value of a formula: 0, ½ or 1. */
export type Three = 0 | 1 | 2;

/**
 * Is the assignment `values` (formula key to value 0, ½, 1) a model of the rules of `calc` for the TS
 * reading of Fre16 §5 (`Γ ≻ Δ` holds iff some formula of Γ has value 0 or some formula of Δ has value 1)?
 * Over the sequents with at most `max` formulas of `universe` on each side and every rule instance whose
 * conclusion is one of them: if the premises hold, so does the conclusion. Cut is not enumerated: it is
 * TS-sound for every assignment (if the cut formula is 1 the second premise holds through its other formulas,
 * otherwise the first one does). Returns the first violation, or null.
 *
 * It is a finite check, not a proof of soundness: the formulas outside the universe are not valued (a
 * derivation may pass through them). It is the method [D] of the facts that use it.
 */
export function tsModelViolation(
  calc: Calculus,
  universe: readonly Formula[],
  values: ReadonlyMap<string, Three>,
  max = 2,
): { readonly rule: string; readonly conclusion: Sequent } | null {
  const val = (f: Formula): Three => {
    const v = values.get(formulaKey(f));
    if (v === undefined) throw new Error('no value for a formula of the premises');
    return v;
  };
  const holds = (s: Sequent): boolean => {
    if (s.fmt !== 'two') throw new Error('TS reading: two-sided sequents only');
    return s.left.some((f) => val(f) === 0) || s.right.some((f) => val(f) === 2);
  };
  const sides = multisets(universe, max);
  for (const left of sides) {
    for (const right of sides) {
      const goal: Sequent = { fmt: 'two', ctx: 'multiset', left, right };
      for (const rule of calc.rules.values()) {
        if (rule.structural?.kind === 'cut') continue;
        for (const c of ruleCandidates(calc, rule, goal)) {
          if (c.unbound.length > 0) continue;
          if (c.premises.every(holds) && !holds(goal)) return { rule: rule.id, conclusion: goal };
        }
      }
    }
  }
  return null;
}

/** The truth of a sequent under an assignment, in the TS reading. */
export function tsHolds(values: ReadonlyMap<string, Three>, s: Sequent): boolean {
  if (s.fmt !== 'two') throw new Error('TS reading: two-sided sequents only');
  const val = (f: Formula): Three => values.get(formulaKey(f)) ?? 1;
  return s.left.some((f) => val(f) === 0) || s.right.some((f) => val(f) === 2);
}

function multisets(fs: readonly Formula[], max: number): Formula[][] {
  const out: Formula[][] = [[]];
  const go = (start: number, cur: Formula[]): void => {
    if (cur.length === max) return;
    for (let i = start; i < fs.length; i++) {
      const next = [...cur, fs[i] as Formula];
      out.push(next);
      go(i, next);
    }
  };
  go(0, []);
  return out;
}

export { parseSequent, sequentKey };

/**
 * The premises of a rule instance on `goal`, with the formula variables that the conclusion leaves free
 * (the subformula an inverse forgets, a cut formula) taken from `universe` in every way.
 */
export function premisesWith(
  calc: Calculus,
  ruleId: string,
  goal: Sequent,
  universe: readonly Formula[],
): Sequent[][] {
  const rule = calc.rules.get(ruleId);
  if (rule === undefined) throw new Error(`no rule '${ruleId}'`);
  const ctx = goal.fmt === 'meta' || goal.fmt === 'struct' ? calc.format.ctx : goal.ctx;
  const out: Sequent[][] = [];
  for (const c of ruleCandidates(calc, rule, goal)) {
    let substs: Subst[] = [c.subst];
    for (const name of c.unbound) {
      substs = substs.flatMap((s) =>
        universe.map((f) => ({ ...s, f: new Map([...s.f, [name, f]]) })),
      );
    }
    for (const subst of substs) {
      try {
        out.push(instantiatePremises(rule.premises, subst, calc.signature, ctx));
      } catch {
        // the formula does not fit the premises
      }
    }
  }
  return out;
}
