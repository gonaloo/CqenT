// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Helpers of the tests of first-order G0c, G0i and LPQ (P6.1d-B).

import { expect } from 'vitest';
import { infer, Proof } from '../../core/kernel';
import { ruleCandidates } from '../../core/rules/match';
import type { Calculus } from '../../core/rules/types';
import { equalSequent } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import { holdsInModel, refuteFO } from '../../core/semantics/fo';
import type { FOModel, FOReading, FOSequent } from '../../core/semantics/fo';
import type { Term } from '../../core/syntax/formula';
import { reg } from './registry';

export const goalOf = (logic: string, text: string) => {
  const c = reg.logic(logic).calculus;
  return parseSequent(text, c.signature, c.format.ctx);
};

export const twoOf = (logic: string, text: string): FOSequent => {
  const s = goalOf(logic, text);
  if (s.fmt !== 'two') throw new Error('two-sided sequent expected');
  return s;
};

/** The finite reading declared by a logic. */
export function readingOf(logic: string): FOReading {
  const fo = reg.logic(logic).fo;
  if (fo === undefined) throw new Error(`'${logic}' has no first-order reading`);
  return fo;
}

/** One kernel step towards `goal`; `terms` gives the term metavariables (`t`, `y`). */
export function step(
  calc: Calculus,
  ruleId: string,
  goal: string,
  premises: readonly Proof[],
  terms: Record<string, Term> = {},
): Proof {
  const rule = calc.rules.get(ruleId);
  if (rule === undefined) throw new Error(`no rule '${ruleId}' in ${calc.id}`);
  const g = parseSequent(goal, calc.signature, calc.format.ctx);
  for (const c of ruleCandidates(calc, rule, g)) {
    const subst = { ...c.subst, f: new Map([...c.subst.f, ...Object.entries(terms)]) };
    try {
      const p = infer(calc, ruleId, subst, premises);
      if (equalSequent(p.conclusion, g)) return p;
    } catch {
      // try the next candidate
    }
  }
  throw new Error(`'${ruleId}' does not give '${goal}' from the given premises`);
}

export function expectProofOf(p: Proof, logic: string, text: string): void {
  expect(Proof.isProof(p)).toBe(true);
  expect(p.hypotheses).toEqual([]);
  expect(equalSequent(p.conclusion, goalOf(logic, text))).toBe(true);
}

/** The model of the ficha falsifies the sequent, and the enumerator finds a model that does too. */
export function refutes(s: FOSequent, m: FOModel, r: FOReading): void {
  expect(holdsInModel(m, s, r)).toBe(false);
  const res = refuteFO(s, { maxSize: 1, reading: r });
  expect(res.kind).toBe('counter');
  if (res.kind === 'counter') expect(holdsInModel(res.model, s, r)).toBe(false);
}

/** «No countermodel up to |D| = 3»: it says nothing about validity beyond that bound. */
export function noCountermodelUpTo3(s: FOSequent, r: FOReading): void {
  expect(refuteFO(s, { maxSize: 3, reading: r })).toMatchObject({ kind: 'none', upTo: 3 });
}

/** A model with domain {0,…,size-1} from predicate tables (values of the matrix domain). */
export const model = (size: number, preds: Record<string, number[]>): FOModel => ({
  size,
  funs: new Map(),
  preds: new Map(Object.entries(preds)),
});
