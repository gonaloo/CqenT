// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Helpers of the hypersequent tests (HYP-*): parsing a hypersequent with the signature of a logic of
// the library and building kernel derivations backward, one rule at a time.

import { infer } from '../../core/kernel';
import type { Proof } from '../../core/kernel';
import type { CompiledLogic } from '../../core/definitions/types';
import { ruleCandidates } from '../../core/rules/match';
import { equalSequent } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import type { Sequent } from '../../core/sequents/types';
import { reg } from './registry';

export { reg };

/** Parse a hypersequent (`S₁ ‖ … ‖ Sₙ`) with the signature of logic `id`. */
export function hyperSeq(id: string, text: string): Sequent {
  const l = reg.logic(id);
  return parseSequent(text, l.calculus.signature, l.calculus.format.ctx, undefined, {});
}

/**
 * One backward step of rule `ruleId`: the candidate instance for `goal` whose premises are exactly
 * `premises`, applied to the given sub-proofs. The kernel checks the step. Throws when there is none.
 */
export function hyperStepper(id: string, l: CompiledLogic = reg.logic(id)) {
  const calc = l.calculus;
  return (ruleId: string, goal: string, premises: readonly string[], subs: readonly Proof[]): Proof => {
    const rule = calc.rules.get(ruleId);
    if (rule === undefined) throw new Error(`no rule ${ruleId} in ${id}`);
    const g = hyperSeq(id, goal);
    const cand = [...ruleCandidates(calc, rule, g)].find(
      (k) =>
        k.premises.length === premises.length &&
        k.premises.every((q, i) => equalSequent(q, hyperSeq(id, premises[i] as string))),
    );
    if (cand === undefined) throw new Error(`no candidate of ${ruleId} for ${goal} from [${premises.join(' ; ')}]`);
    return infer(calc, ruleId, cand.subst, subs);
  };
}
