// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import fc from 'fast-check';
import { atLevel, objectLevel } from '../../core/meta/levels';
import { satisfies } from '../../core/meta/satisfy';
import { check } from '../../core/meta/validity';
import { meta, two } from '../../core/sequents/construct';
import { parseSequent } from '../../core/sequents/parse';
import type { Sequent } from '../../core/sequents/types';
import type { Notion, SemLogic, Valuation } from '../../core/semantics/standard';
import { app, atom, cst } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { reg } from './registry';

export { reg };

// ------------------------------------------------------------------ logics

/** `kleene-mixed:x/y` (e.g. mixed('ts', 'st'), mixed('tsw', 'st'), mixed('ts', 'st', '+⊤⊥')). */
export const mixed = (x: string, y: string, variant = ''): SemLogic =>
  reg.semLogic(`kleene-mixed:${x}/${y}${variant}`);
export const basic = (x: string, variant = ''): SemLogic =>
  reg.semLogic(`kleene-basic:${x}${variant}`);
/** A member of a star hierarchy: hier('st', 2), hier('stws', 'omega'). */
export const hier = (name: string, n: number | 'omega'): SemLogic =>
  reg.semLogic(`${name}-hierarchy:${n}`);
export const CL: SemLogic = reg.semLogic('cl');

// ------------------------------------------------------------------ objects and valuations

/** Parse a (meta)inference with the signature of `logic` (contexts are sets). */
export const obj = (logic: SemLogic, text: string): Sequent =>
  parseSequent(text, logic.signature, 'set');

export const isValid = (logic: SemLogic, text: string, notion?: Notion): boolean =>
  check(logic, obj(logic, text), notion).valid;

const IX: Readonly<Record<string, number>> = { '0': 0, '½': 1, '1': 2 };
/** Valuation over the Kleene domain 0 < ½ < 1 (`val({ p: '½' })`). */
export const val = (o: Record<string, '0' | '½' | '1'>): Valuation =>
  new Map(Object.entries(o).map(([k, v]) => [k, IX[v] ?? 0]));

/** Does `v` satisfy the object according to `logic` (raised or lowered to the object's level)? */
export function satisfiedBy(logic: SemLogic, text: string, v: Valuation): boolean {
  const o = obj(logic, text);
  return satisfies(v, o, atLevel(logic.std, objectLevel(o)));
}

// ------------------------------------------------------------------ generators

export const FC = { seed: 20260216, numRuns: 100 };

const atomArb = fc.constantFrom('p', 'q', 'r').map(atom);

/** Formulas over p q r with ¬ ∧ ∨ (and ⊤ ⊥ when `consts`), depth <= `depth`. */
export function formulaArb(depth: number, consts = false): fc.Arbitrary<Formula> {
  const leaves: fc.Arbitrary<Formula> = consts
    ? fc.oneof(atomArb, atomArb, fc.constantFrom('top', 'bot').map(cst))
    : atomArb;
  if (depth === 0) return leaves;
  const sub = formulaArb(depth - 1, consts);
  return fc.oneof(
    leaves,
    sub.map((a) => app('neg', a)),
    fc.tuple(sub, sub).map(([a, b]) => app('and', a, b)),
    fc.tuple(sub, sub).map(([a, b]) => app('or', a, b)),
  );
}

/** An inference with at most two formulas per side. `nonEmpty`: not `⇒`. */
export function inferenceArb(nonEmpty = false, consts = false): fc.Arbitrary<Sequent> {
  const f = formulaArb(2, consts);
  const a = fc
    .tuple(fc.array(f, { maxLength: 2 }), fc.array(f, { maxLength: 2 }))
    .map(([l, r]) => two('set', l, r));
  return nonEmpty ? a.filter((s) => s.fmt === 'two' && s.left.length + s.right.length > 0) : a;
}

/**
 * A metainference of level `level` (<= 2 premises and <= 2 conclusions at each level).
 * `nonEmpty`: no `⇒` and no `[] ⇒ₖ []` anywhere. Those degenerate objects are never satisfied,
 * which breaks the "vacuity" facts of [PD23 3.2.8, 4.2.2, 4.2.3, 5.2.2] that the book states
 * for non-degenerate objects only.
 */
export function objectArb(level: number, nonEmpty = false, consts = false): fc.Arbitrary<Sequent> {
  if (level === 0) return inferenceArb(nonEmpty, consts);
  const sub = objectArb(level - 1, nonEmpty, consts);
  const a = fc
    .tuple(fc.array(sub, { maxLength: 2 }), fc.array(sub, { maxLength: 2 }))
    .map(([p, c]) => meta(level, false, p, c));
  return nonEmpty ? a.filter((s) => s.fmt === 'meta' && s.premises.length + s.conclusions.length > 0) : a;
}
