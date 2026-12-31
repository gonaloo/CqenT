// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Status of a token or of a rule scheme in a calculus: derivable, admissible (and not derivable), neither, or
// unknown (plan R6.1, P4.4). Order of decision:
//   1. `rule_derivability` of the calculus (V31): derivability is validity in the cited semantics, and the
//      provable sequents of the calculus are the sequents valid there (TB25 Thms. 3.3.29, 3.3.31);
//   2. the truth tables of classical LK (`admissible.ts`, TB25 Thm. 2.3.33), only for the calculus `lk`;
//   3. otherwise `unknown`. Nothing is guessed from a failed search.

import type { CompiledLogic } from '../definitions/types';
import { LevelError } from '../meta/levels';
import { check } from '../meta/validity';
import type { Sequent } from '../sequents/types';
import { meta } from '../sequents/construct';
import type { Notion, SemLogic } from '../semantics/standard';
import { SemanticsError } from '../semantics/validity0';
import type { Formula } from '../syntax/formula';
import { AdmissibilityError, admissibleLK, derivableLK, substitutions } from './admissible';
import type { RuleScheme, Token } from './admissible';

export type RuleStatus = 'derivable' | 'admissible' | 'neither' | 'unknown';

/** What the verdict rests on. */
export type StatusBasis =
  | { readonly kind: 'theorem'; readonly semlogic: string; readonly citation: string }
  | { readonly kind: 'lk-tables'; readonly citation: string }
  | { readonly kind: 'none' };

export type StatusVerdict = { readonly status: RuleStatus; readonly basis: StatusBasis };

/** Access to semantic logics by id (the registry's `semLogic` fits). */
export type SemLookup = (id: string, opts: { readonly maxLevel: number }) => SemLogic;

/** The part of a compiled logic this module reads. */
export type StatusLogic = Pick<CompiledLogic, 'id' | 'ruleDerivability'>;

const LK_TABLES = 'TB25 Thm. 2.3.33, Fact 3.3.1: classical LK, truth tables';

function notionOf(n: 'local' | 'global' | 'global2' | 'absGlobal'): Notion {
  return n === 'absGlobal' ? { kind: 'absGlobal', family: 'powerset' } : { kind: n };
}

const NONE: StatusVerdict = { status: 'unknown', basis: { kind: 'none' } };

function fromFlags(admissible: boolean, derivable: boolean, basis: StatusBasis): StatusVerdict {
  // Fact 2.3.10: derivable implies admissible
  if (derivable) return { status: 'derivable', basis };
  return { status: admissible ? 'admissible' : 'neither', basis };
}

/** Status of one token in `logic`. */
export function tokenStatus(logic: StatusLogic, token: Token, sem: SemLookup): StatusVerdict {
  const rd = logic.ruleDerivability;
  if (rd !== undefined) {
    const basis: StatusBasis = {
      kind: 'theorem',
      semlogic: rd.semlogic,
      citation: `${rd.source.ref}, ${rd.source.where}`,
    };
    try {
      const lg = sem(rd.semlogic, { maxLevel: 1 });
      const provable = (s: Sequent): boolean => check(lg, s, { kind: 'local' }).valid;
      const admissible = provable(token.conclusion) || token.premises.some((p) => !provable(p));
      const obj =
        token.premises.length === 0 ? token.conclusion : meta(1, false, token.premises, [token.conclusion]);
      return fromFlags(admissible, check(lg, obj, notionOf(rd.notion)).valid, basis);
    } catch (e) {
      // a symbol outside the semantics, or a level it does not reach: undecided, not refuted
      if (e instanceof SemanticsError || e instanceof LevelError) return NONE;
      throw e;
    }
  }
  if (logic.id === 'lk') {
    try {
      return fromFlags(admissibleLK(token), derivableLK(token), { kind: 'lk-tables', citation: LK_TABLES });
    } catch (e) {
      if (e instanceof AdmissibilityError) return NONE;
      throw e;
    }
  }
  return NONE;
}

/**
 * Status of a rule scheme over a pool of formulas: it is `derivable` (resp. `admissible`) when every instance
 * over the pool is. An instance that is not admissible settles `neither`; an undecided instance gives
 * `unknown` unless one is already `neither`. The verdict is about the pool, not about all formulas.
 */
export function ruleSchemeStatus(
  logic: StatusLogic,
  rule: RuleScheme,
  pool: readonly Formula[],
  sem: SemLookup,
): StatusVerdict {
  let basis: StatusBasis = { kind: 'none' };
  let allDerivable = true;
  let unknown = false;
  for (const sub of substitutions(rule.vars, pool)) {
    const v = tokenStatus(logic, rule.instance(sub), sem);
    basis = v.basis;
    if (v.status === 'neither') return v;
    if (v.status === 'unknown') unknown = true;
    if (v.status !== 'derivable') allDerivable = false;
  }
  if (unknown) return { status: 'unknown', basis };
  return { status: allDerivable ? 'derivable' : 'admissible', basis };
}
