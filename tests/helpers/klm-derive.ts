// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

/**
 * P6.2c: hand derivations of KLM 1990 (arXiv cs/0202021) as chains of kernel steps in a compiled
 * calculus. Every step goes through `infer`, so a derivation that is wrong throws; the leaves built by
 * `assume` are the knowledge base K. Nothing here creates a `Proof` by itself.
 */
import { expect } from 'vitest';
import { assume, infer, Proof } from '../../core/kernel';
import type { Calculus } from '../../core/rules/types';
import { equalSequent } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import type { Sequent } from '../../core/sequents/types';
import { app } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { F } from './klm-eval';
import { reg } from './registry';

export const calcOf = (id: string): Calculus => reg.logic(id).calculus;

export const sq = (text: string, calc: Calculus = calcOf('klm-c')): Sequent =>
  parseSequent(text, calc.signature, 'multiset', '|∼');

const and = (a: Formula, b: Formula): Formula => app('and', a, b);
const or = (a: Formula, b: Formula): Formula => app('or', a, b);
const not = (a: Formula): Formula => app('neg', a);
const imp = (a: Formula, b: Formula): Formula => app('imp', a, b);
export { and, imp, not, or };

/** The two formulas of the conditional assertion proved by `p`. */
export function sides(p: Proof): [Formula, Formula] {
  const s = p.conclusion;
  if (s.fmt !== 'two' || s.left[0] === undefined || s.right[0] === undefined) {
    throw new Error('not a conditional assertion');
  }
  return [s.left[0] as Formula, s.right[0] as Formula];
}

/** The derivations of one calculus. */
export function kit(calc: Calculus) {
  const step = (rule: string, f: Record<string, Formula>, premises: Proof[]): Proof =>
    infer(calc, rule, { f: new Map(Object.entries(f)), c: new Map(), l: new Map() }, premises);
  const ref = (a: Formula): Proof => step('ref', { A: a }, []);
  /** From `x |~ c`, the assertion `b |~ c` with b classically equivalent to x. */
  const lle = (b: Formula, p: Proof): Proof => {
    const [a, c] = sides(p);
    return step('lle', { A: a, B: b, C: c }, [p]);
  };
  /** From `c |~ a`, the assertion `c |~ b` with a ⊨ b. */
  const rw = (p: Proof, b: Formula): Proof => {
    const [c, a] = sides(p);
    return step('rw', { A: a, B: b, C: c }, [p]);
  };
  /** `a |~ b` when a ⊨ b. */
  const entails = (a: Formula, b: Formula): Proof => rw(ref(a), b);
  const cut = (long: Proof, short: Proof): Proof => {
    const [a, b] = sides(short);
    const [, c] = sides(long);
    return step('cut', { A: a, B: b, C: c }, [long, short]);
  };
  const cm = (p: Proof, q: Proof): Proof => {
    const [a, b] = sides(p);
    const [, c] = sides(q);
    return step('cm', { A: a, B: b, C: c }, [p, q]);
  };
  /** (7) And, derived from CM and Cut twice [Lemma 2, p. 14]. */
  const conj = (p: Proof, q: Proof): Proof => {
    const [a, b] = sides(p);
    const [, c] = sides(q);
    const ab = and(a, b);
    const inner = entails(and(ab, c), and(b, c));
    const step1 = cut(inner, cm(p, q)); // a∧b |~ b∧c
    return cut(step1, p);
  };
  /** (8) MPC: from `a |~ b → c` and `a |~ b`, `a |~ c`. */
  const mpc = (p: Proof, q: Proof): Proof => {
    const [, bc] = sides(p);
    if (bc.kind !== 'app') throw new Error('not a conditional');
    return rw(conj(p, q), bc.args[1] as Formula);
  };
  /** (6) Equivalence: from `a |~ b`, `b |~ a`, `a |~ c`, `b |~ c`. */
  const equivalence = (ab: Proof, ba: Proof, ac: Proof): Proof => {
    const [a, b] = sides(ab);
    return cut(lle(and(b, a), cm(ab, ac)), ba);
  };
  /** (9): from `a∨b |~ a` and `a |~ c`, `a∨b |~ c`. */
  const nine = (aba: Proof, ac: Proof): Proof => {
    const [ab, a] = sides(aba);
    return cut(lle(and(ab, a), ac), aba);
  };
  /** Or (16), primitive in P. */
  const orRule = (p: Proof, q: Proof): Proof => {
    const [a, c] = sides(p);
    const [b] = sides(q);
    return step('or', { A: a, B: b, C: c }, [p, q]);
  };
  /** (17) S [Lemma 19, p. 25]: from `a∧b |~ c`, `a |~ b → c`. */
  const s = (p: Proof): Proof => {
    const [ab, c] = sides(p);
    if (ab.kind !== 'app') throw new Error('not a conjunction');
    const [a, b] = ab.args as [Formula, Formula];
    const bc = imp(b, c);
    const left = rw(p, bc);
    const right = entails(and(a, not(b)), bc);
    return lle(a, orRule(left, right));
  };
  return { step, ref, lle, rw, entails, cut, cm, conj, mpc, equivalence, nine, or: orRule, s };
}

/** `p` is a kernel proof of `goal` whose hypotheses are among `base`. */
export function expectDerives(p: Proof, base: readonly Sequent[], goal: Sequent): void {
  expect(Proof.isProof(p)).toBe(true);
  expect(equalSequent(p.conclusion, goal), 'conclusion').toBe(true);
  for (const h of p.hypotheses) {
    expect(base.some((b) => equalSequent(b, h)), 'hypothesis of K').toBe(true);
  }
}

/** A knowledge base K given as assertions: the sequents and their `assume` leaves. */
export function base(calc: Calculus, ...texts: string[]): { seqs: Sequent[]; leaves: Proof[] } {
  const seqs = texts.map((t) => sq(t, calc));
  return { seqs, leaves: seqs.map((x) => assume(calc, x)) };
}

export { F };
