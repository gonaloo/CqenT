// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// LCF-style kernel: the only place where `Proof` objects are created. The kernel never
// searches or unifies; callers compute a substitution and the kernel only checks it.

import { checkCondition, ConditionError } from '../rules/conditions';
import { instantiate, instantiatePremises, InstantiationError } from '../rules/instantiate';
import type { Calculus, Subst } from '../rules/types';
import { equalSequent, sequentKey } from '../sequents/equal';
import { formatViolation } from '../sequents/format';
import type { Sequent } from '../sequents/types';

const MINT = Symbol('cqent.kernel'); // not exported

export class KernelError extends Error {
  constructor(readonly reason: string) {
    super(reason);
    this.name = 'KernelError';
  }
}

function deepFreeze<T>(x: T): T {
  if (typeof x === 'object' && x !== null && !Object.isFrozen(x)) {
    Object.freeze(x);
    for (const v of Object.values(x)) deepFreeze(v);
  }
  return x;
}

export class Proof {
  readonly #sealed = true;

  constructor(
    token: symbol,
    readonly calculus: Calculus,
    readonly conclusion: Sequent,
    readonly rule: string | null, // null = hypothesis
    readonly subst: Subst | null,
    readonly premises: readonly Proof[],
    readonly hypotheses: readonly Sequent[],
  ) {
    if (token !== MINT) throw new KernelError('Proof objects are created only by core/kernel');
    Object.freeze(this);
  }

  static isProof(x: unknown): x is Proof {
    return typeof x === 'object' && x !== null && #sealed in x;
  }
}

const fail = (reason: string): never => {
  throw new KernelError(reason);
};

function mergeHypotheses(premises: readonly Proof[]): Sequent[] {
  const seen = new Map<string, Sequent>();
  for (const p of premises) {
    for (const h of p.hypotheses) if (!seen.has(sequentKey(h))) seen.set(sequentKey(h), h);
  }
  return [...seen.values()];
}

/** Apply `ruleId` of `calc` with substitution `subst` to proofs of the premises. */
export function infer(
  calc: Calculus,
  ruleId: string,
  subst: Subst,
  premises: readonly Proof[],
): Proof {
  // 1. premises are genuine proofs in this very calculus
  for (const p of premises) {
    if (!Proof.isProof(p)) return fail('A premise is not a Proof');
    if (p.calculus !== calc) return fail('A premise belongs to a different calculus');
  }
  // 2. the rule exists
  const rule = calc.rules.get(ruleId);
  if (rule === undefined) return fail(`Unknown rule '${ruleId}'`);
  // 3-5. instantiate premises (expanding `each`) and conclusion; compare with the proofs
  let expected: Sequent[];
  let conclusion: Sequent;
  try {
    expected = instantiatePremises(rule.premises, subst, calc.signature, calc.format.ctx);
    conclusion = instantiate(rule.conclusion, subst, calc.signature, calc.format.ctx);
  } catch (e) {
    if (e instanceof InstantiationError) return fail(`Rule '${ruleId}': ${e.message}`);
    throw e;
  }
  if (expected.length !== premises.length) {
    return fail(`Rule '${ruleId}' expects ${expected.length} premise(s), got ${premises.length}`);
  }
  for (let i = 0; i < expected.length; i++) {
    const want = expected[i];
    const have = premises[i];
    if (want === undefined || have === undefined || !equalSequent(want, have.conclusion)) {
      return fail(`Premise ${i + 1} of rule '${ruleId}' does not match the substitution`);
    }
  }
  // 6. side conditions
  for (const c of rule.conditions) {
    let ok: boolean;
    try {
      ok = checkCondition(c, subst, calc);
    } catch (e) {
      if (e instanceof ConditionError || e instanceof InstantiationError) {
        return fail(`Rule '${ruleId}': ${e.message}`);
      }
      throw e;
    }
    if (!ok) return fail(`A side condition of rule '${ruleId}' does not hold`);
  }
  // 7. the conclusion respects the format of the calculus
  const bad = formatViolation(conclusion, calc.format);
  if (bad !== null) return fail(`Conclusion of rule '${ruleId}' violates the format: ${bad}`);
  // 8. hypotheses accumulate
  return new Proof(
    MINT,
    calc,
    deepFreeze(conclusion),
    ruleId,
    subst,
    Object.freeze([...premises]),
    Object.freeze(mergeHypotheses(premises)),
  );
}

/** A hypothesis leaf (used for derived rules). */
export function assume(calc: Calculus, s: Sequent): Proof {
  const bad = formatViolation(s, calc.format);
  if (bad !== null) return fail(`Hypothesis violates the format: ${bad}`);
  const frozen = deepFreeze(s);
  return new Proof(MINT, calc, frozen, null, null, Object.freeze([]), Object.freeze([frozen]));
}
