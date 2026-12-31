// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Helpers to write the derivations of the sources step by step, with the rules of the generated
// calculi S⁺_{X/Y} and S⁻_{X/Y} and the kernel's `infer`.

import { expect } from 'vitest';
import { infer } from '../../core/kernel';
import type { Proof } from '../../core/kernel';
import { parseSpec, sxyCalculi } from '../../core/meta/sxy';
import type { SxyCalculi } from '../../core/meta/sxy';
import { ruleCandidates } from '../../core/rules/match';
import type { Calculus, Subst } from '../../core/rules/types';
import { equalSequent } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import type { Sequent } from '../../core/sequents/types';
import { reg } from './registry';

export const calcs = (spec: string): SxyCalculi => sxyCalculi(reg, parseSpec(spec));

export const parseIn = (calc: Calculus, text: string): Sequent =>
  parseSequent(text, calc.signature, calc.format.ctx);

/** Apply `ruleId` backwards to `goal` choosing the candidate whose premises are `premises`. */
export function step(calc: Calculus, ruleId: string, goal: string, premises: readonly Proof[]): Proof {
  const rule = calc.rules.get(ruleId);
  if (rule === undefined) throw new Error(`no rule '${ruleId}' in ${calc.id}`);
  const g = parseIn(calc, goal);
  for (const c of ruleCandidates(calc, rule, g)) {
    if (
      c.unbound.length === 0 &&
      c.premises.length === premises.length &&
      c.premises.every((p, i) => equalSequent(p, (premises[i] as Proof).conclusion))
    ) {
      return infer(calc, ruleId, c.subst, premises);
    }
  }
  throw new Error(`'${ruleId}' does not give '${goal}' from the given premises`);
}

/** An axiom instance of `sub` equal to `seq`, as a witness for `axiomInstances`. */
export function witnessFor(sub: Calculus, seq: Sequent): { rule: string; subst: Subst } {
  for (const rule of sub.rules.values()) {
    if (rule.role !== 'axiom' || rule.premises.length !== 0) continue;
    for (const c of ruleCandidates(sub, rule, seq)) {
      if (c.unbound.length === 0) return { rule: rule.id, subst: c.subst };
    }
  }
  throw new Error('not an instance of an axiom');
}

/**
 * The axiom of S⁻_{X/Y} (level n): the instances of axioms of S⁺_X in `instances` against the
 * level n-1 axiom `axiomId` of S⁻_Y applied to the antisequent `anti` (text of level n-1).
 */
export function minusAxiom(
  cal: SxyCalculi,
  xPlus: Calculus,
  yMinus: Calculus,
  axiomId: string,
  instances: readonly string[],
  anti: string,
  xi = 'Ξ',
): Proof {
  const insts = instances.map((t) => parseIn(xPlus, t));
  const ax = yMinus.rules.get(axiomId);
  if (ax === undefined) throw new Error(`no axiom '${axiomId}'`);
  const a = parseIn(yMinus, anti);
  const cand = [...ruleCandidates(yMinus, ax, a)].find((c) => c.unbound.length === 0);
  if (cand === undefined) throw new Error(`'${anti}' is not an instance of '${axiomId}'`);
  const s: Subst = {
    f: cand.subst.f,
    c: new Map(cand.subst.c).set(xi, insts),
    l: cand.subst.l,
    w: new Map([[xi, insts.map((i) => witnessFor(xPlus, i))]]),
  };
  return infer(cal.minus, `axpm_${axiomId}`, s, []);
}

export function expectConclusion(p: Proof, calc: Calculus, text: string): void {
  expect(equalSequent(p.conclusion, parseIn(calc, text))).toBe(true);
}

/** Weakening Inside [PD23 Def. 8.2.10]: add the axiom instance `instance` of S⁺_X to the premises. */
export function weakenInside(cal: SxyCalculi, p: Proof, xPlus: Calculus, instance: string): Proof {
  const m = p.conclusion;
  if (m.fmt !== 'meta') throw new Error('expected a metasequent');
  const delta = m.conclusions[0];
  if (delta === undefined) throw new Error('no conclusion');
  const inst = parseIn(xPlus, instance);
  return infer(
    cal.minus,
    'win',
    {
      f: new Map([['δ', delta]]),
      c: new Map<string, readonly Sequent[]>([
        ['Γ', m.premises],
        ['Ξ', [inst]],
      ]),
      l: new Map(),
      w: new Map([['Ξ', [witnessFor(xPlus, inst)]]]),
    },
    [p],
  );
}
