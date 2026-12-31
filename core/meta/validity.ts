// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Validity of (meta)inferences in a semantic logic under the four notions of [PD23 ch. 2]:
// local (Defs. 2.2.3, 2.2.6), global (2.2.7), global₂ (2.2.8) and absolutely global (2.2.9),
// plus antivalidity [PD23 p. 57]. Everything is exhaustive over the valuations of the atoms
// that occur in the object.

import type { SourceRef } from '../rules/types';
import type { Sequent } from '../sequents/types';
import type { Matrix } from '../semantics/matrix';
import type { Formula } from '../syntax/formula';
import type { Signature } from '../syntax/signature';
import { SemanticsError } from '../semantics/validity0';
import { spaceValuations } from '../semantics/space';
import type { ValSpace } from '../semantics/space';
import { atomChoicesOf, commonDomain, singleMatrix, stdLeaves } from '../semantics/standard';
import { VACUOUS } from '../semantics/standard';
import type { Counterexample, Notion, SemLogic, Std, Valuation, Verdict } from '../semantics/standard';
import { atLevel, objectLevel } from './levels';
import { objectAtoms, objectFormulas, satisfies } from './satisfy';

/** Above this many atoms the 3^k enumeration gets slow: the UI should warn. */
export const ATOM_WARNING_THRESHOLD = 10;
/** Above this many atoms `check` refuses to enumerate. */
export const ATOM_HARD_LIMIT = 14;
/** Absolutely global validity over the powerset is brute-forced up to this many atoms (D20). */
export const ABS_GLOBAL_BRUTE_FORCE_ATOMS = 2;
/** Outside the `atoms` space, the powerset of the valuations is enumerated up to this many of them. */
export const ABS_GLOBAL_MAX_VALUATIONS = 16;

const FACT_2_2_15: SourceRef = { ref: 'PD23', where: 'Hecho 2.2.15, p. 21' };

export type CheckOptions = {
  readonly maxAtoms?: number;
  readonly bruteForceAtoms?: number;
};

/** A warning for the interface: the enumeration may be slow. */
export function atomWarning(obj: Sequent): string | null {
  const k = objectAtoms(obj).length;
  return k > ATOM_WARNING_THRESHOLD ? `${k} atoms: 3^${k} valuations` : null;
}

type Ctx = {
  readonly obj: Sequent;
  readonly std: Std;
  readonly names: readonly string[];
  readonly size: number;
  readonly choices: ((name: string) => readonly number[]) | undefined;
  /** Space of valuations of the logic (V16) and what it enumerates over. */
  readonly space: ValSpace | undefined;
  readonly matrix: Matrix;
  readonly formulas: readonly Formula[];
  /** Signature of the logic (its table of names, for fixpoint spaces). */
  readonly signature: Signature;
};

function prepare(logic: SemLogic, obj: Sequent, opts: CheckOptions): Ctx {
  const level = objectLevel(obj);
  const std = atLevel(logic.std, level);
  const size = commonDomain(std).length;
  const names = objectAtoms(obj);
  const limit = opts.maxAtoms ?? ATOM_HARD_LIMIT;
  if (names.length > limit) {
    throw new SemanticsError(`Too many atoms (${names.length} > ${limit})`);
  }
  const space = logic.space;
  // a space other than `atoms` is defined for one matrix only (V17)
  const matrix =
    space !== undefined && (space.base !== 'atoms' || space.fixpoint !== undefined)
      ? singleMatrix(std)
      : (stdLeaves(std)[0]?.matrix as Matrix);
  return {
    obj,
    std,
    names,
    size,
    choices: atomChoicesOf(std),
    space,
    matrix,
    formulas: objectFormulas(obj),
    signature: logic.signature,
  };
}

function valuationsOf(c: Ctx): Generator<Valuation> {
  return spaceValuations(c.space, c.matrix, c.formulas, c.choices, c.signature);
}

function allValuations(c: Ctx): Valuation[] {
  return [...valuationsOf(c)];
}

/** Local validity: every valuation satisfies the object. */
function checkLocal(c: Ctx): Verdict {
  for (const v of valuationsOf(c)) {
    if (!satisfies(v, c.obj, c.std)) {
      return { valid: false, counterexample: { kind: 'valuation', v } };
    }
  }
  return { valid: true, method: 'exhaustive' };
}

/**
 * Global validity relative to a set `V` of valuations [PD23 Def. 2.2.7]: if every premise is
 * satisfied by every v in V (premise standard), then every v in V satisfies some conclusion.
 * Returns the valuation of V with no satisfied conclusion, or null when valid.
 */
function globalFailure(obj: Sequent, std: Std, vs: readonly Valuation[]): Valuation | null {
  if (obj.fmt !== 'meta' || std.kind !== 'pair') {
    // level 0: premises are formulas, so global = local
    return vs.find((v) => !satisfies(v, obj, std)) ?? null;
  }
  const premisesValid = obj.premises.every((p) => vs.every((v) => satisfies(v, p, std.prem)));
  if (!premisesValid) return null;
  return vs.find((v) => !obj.conclusions.some((s) => satisfies(v, s, std.conc))) ?? null;
}

function checkGlobal(c: Ctx): Verdict {
  const v = globalFailure(c.obj, c.std, allValuations(c));
  return v === null
    ? { valid: true, method: 'exhaustive' }
    : { valid: false, counterexample: { kind: 'global', v } };
}

/** Global₂ validity [PD23 Def. 2.2.8]: some premise is global₂-invalid or some conclusion global₂-valid. */
function valid2(obj: Sequent, std: Std, vs: readonly Valuation[]): boolean {
  if (obj.fmt !== 'meta' || std.kind !== 'pair') return vs.every((v) => satisfies(v, obj, std));
  return (
    obj.premises.some((p) => !valid2(p, std.prem, vs)) ||
    obj.conclusions.some((s) => valid2(s, std.conc, vs))
  );
}

function checkGlobal2(c: Ctx): Verdict {
  if (valid2(c.obj, c.std, allValuations(c))) return { valid: true, method: 'exhaustive' };
  return {
    valid: false,
    counterexample: {
      kind: 'global2',
      invalidPremises: [],
      note: 'every premise is global2-valid and no conclusion is global2-valid',
    },
  };
}

/** All non-empty subsets of a list. */
function* subsets<T>(xs: readonly T[]): Generator<T[]> {
  const n = xs.length;
  for (let mask = 1; mask < 2 ** n; mask++) {
    yield xs.filter((_, i) => (mask & (1 << i)) !== 0);
  }
}

function checkAbsGlobal(
  c: Ctx,
  family: 'powerset' | readonly (readonly Valuation[])[],
  brute: number,
): Verdict {
  if (family === 'powerset') {
    // legal and uniform spaces have many more valuations than 3^k: past 2^MAX the powerset is not enumerated
    const nonAtoms = c.space !== undefined && c.space.base !== 'atoms';
    const all = c.names.length > brute ? undefined : allValuations(c);
    if (all === undefined || (nonAtoms && all.length > ABS_GLOBAL_MAX_VALUATIONS)) {
      // [PD23 Hecho 2.2.15]: absolutely global over the powerset = local
      const local = checkLocal(c);
      return local.valid
        ? { valid: true, method: { theorem: FACT_2_2_15 } }
        : local.counterexample.kind === 'valuation'
          ? {
              valid: false,
              counterexample: {
                kind: 'absGlobal',
                set: [local.counterexample.v],
                v: local.counterexample.v,
              },
            }
          : local;
    }
    for (const set of subsets(all)) {
      const v = globalFailure(c.obj, c.std, set);
      if (v !== null) {
        return { valid: false, counterexample: { kind: 'absGlobal', set, v } };
      }
    }
    return { valid: true, method: 'exhaustive' };
  }
  for (const set of family) {
    const v = globalFailure(c.obj, c.std, set);
    if (v !== null) return { valid: false, counterexample: { kind: 'absGlobal', set: [...set], v } };
  }
  return { valid: true, method: 'exhaustive' };
}

/** Validity of `obj` (an inference or a metainference) in `logic`, under `notion`. */
export function check(
  logic: SemLogic,
  obj: Sequent,
  notion: Notion = logic.defaultNotion,
  opts: CheckOptions = {},
): Verdict {
  const c = prepare(logic, obj, opts);
  // an empty space (a fixpoint space without solutions) validates nothing: «vacuous», never «valid»
  if (valuationsOf(c).next().done === true) return VACUOUS;
  switch (notion.kind) {
    case 'local':
      return checkLocal(c);
    case 'global':
      return checkGlobal(c);
    case 'global2':
      return checkGlobal2(c);
    case 'absGlobal':
      return checkAbsGlobal(c, notion.family, opts.bruteForceAtoms ?? ABS_GLOBAL_BRUTE_FORCE_ATOMS);
  }
}

/** Antivalid: no valuation satisfies the object [PD23 p. 57]. A valuation satisfying it is returned otherwise. */
export function antivalid(
  logic: SemLogic,
  obj: Sequent,
  opts: CheckOptions = {},
): { readonly antivalid: true } | { readonly antivalid: false; readonly satisfiedBy: Valuation } {
  const c = prepare(logic, obj, opts);
  for (const v of valuationsOf(c)) {
    if (satisfies(v, c.obj, c.std)) return { antivalid: false, satisfiedBy: v };
  }
  return { antivalid: true };
}

export type { Counterexample };
