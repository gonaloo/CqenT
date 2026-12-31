// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Helpers of the modal tests (P5.1b): sequents, kernel steps of a chosen rule instance and a
// Kripke evaluator written apart from core/semantics/kripke.ts (to re-check its countermodels).

import { infer } from '../../core/kernel';
import type { Proof } from '../../core/kernel';
import { ruleCandidates } from '../../core/rules/match';
import type { KripkeModel } from '../../core/semantics/kripke';
import { equalSequent } from '../../core/sequents/equal';
import type { Sequent } from '../../core/sequents/types';
import type { Formula } from '../../core/syntax/formula';
import { reg, seqOf } from './registry';

export { reg, seqOf };

/** The kernel step of rule `rule` of logic `id` on goal `goal` whose premises are exactly `premises`. */
export function step(
  id: string,
  rule: string,
  goal: string,
  premises: readonly string[],
  subs: readonly Proof[],
): Proof {
  const calc = reg.logic(id).calculus;
  const r = calc.rules.get(rule);
  if (r === undefined) throw new Error(`no rule ${rule} in ${id}`);
  const g = seqOf(id, goal);
  const cand = [...ruleCandidates(calc, r, g)].find(
    (k) =>
      k.premises.length === premises.length &&
      k.premises.every((q, i) => equalSequent(q, seqOf(id, premises[i] as string))),
  );
  if (cand === undefined) throw new Error(`no instance of ${rule} for ${goal} from ${premises.join(' ; ')}`);
  return infer(calc, rule, cand.subst, [...subs]);
}

/** Truth of `f` at world `w` of a model, with box and dia primitive and neg, and, or, imp classical. */
export function holds(m: KripkeModel, f: Formula, w: number): boolean {
  if (f.kind === 'atom') return m.val.get(f.name)?.[w] === true;
  if (f.kind !== 'app') throw new Error('unsupported formula');
  const [a, b] = f.args;
  const sub = (x: Formula | undefined): Formula => {
    if (x === undefined) throw new Error('arity');
    return x;
  };
  const succ = (): number[] => (m.rel[w] ?? []).flatMap((r, v) => (r ? [v] : []));
  switch (f.op) {
    case 'neg':
      return !holds(m, sub(a), w);
    case 'and':
      return holds(m, sub(a), w) && holds(m, sub(b), w);
    case 'or':
      return holds(m, sub(a), w) || holds(m, sub(b), w);
    case 'imp':
      return !holds(m, sub(a), w) || holds(m, sub(b), w);
    case 'box':
      return succ().every((v) => holds(m, sub(a), v));
    case 'dia':
      return succ().some((v) => holds(m, sub(a), v));
    default:
      throw new Error(`unsupported connective ${f.op}`);
  }
}

/** The frame properties of a model's relation. */
export function frameProps(m: KripkeModel): { reflexive: boolean; transitive: boolean; symmetric: boolean } {
  const n = m.worlds;
  const r = (a: number, b: number): boolean => m.rel[a]?.[b] === true;
  const idx = [...Array(n).keys()];
  return {
    reflexive: idx.every((a) => r(a, a)),
    transitive: idx.every((a) => idx.every((b) => idx.every((c) => !(r(a, b) && r(b, c)) || r(a, c)))),
    symmetric: idx.every((a) => idx.every((b) => !r(a, b) || r(b, a))),
  };
}

/** A hand-written model: relation as pairs, and the worlds where each atom is true. */
export function model(worlds: number, pairs: readonly (readonly [number, number])[], val: Record<string, readonly number[]>): KripkeModel {
  const rel = [...Array(worlds).keys()].map((a) => [...Array(worlds).keys()].map((b) => pairs.some(([x, y]) => x === a && y === b)));
  return {
    worlds,
    rel,
    val: new Map(Object.entries(val).map(([k, ws]) => [k, [...Array(worlds).keys()].map((w) => ws.includes(w))] as const)),
  };
}

/** Does the sequent fail at world `w` of the model: every premise true, every conclusion false? */
export function failsAt(m: KripkeModel, s: Sequent, w: number): boolean {
  if (s.fmt !== 'two') throw new Error('two-sided only');
  return s.left.every((f) => holds(m, f, w)) && s.right.every((f) => !holds(m, f, w));
}
