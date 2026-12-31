// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Helpers of the tests of the Gentzen variants and the substructural calculi of v1.1 (P1.3a):
// parsing with the arrow of the format, searches with an exhaustiveness override, hand-written
// derivations with `infer`, classical validity over `cl2` and composition of derivations with Cut.

import { expect } from 'vitest';
import { infer, Proof } from '../../core/kernel';
import { ruleCandidates } from '../../core/rules/match';
import type { Calculus } from '../../core/rules/types';
import { search, searchLogic } from '../../core/search/backward';
import type { SearchOptions, SearchResult } from '../../core/search/result';
import { equalSequent } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import type { Sequent } from '../../core/sequents/types';
import { evalFormula } from '../../core/semantics/evaluate';
import { app, atom } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { formulaKey } from '../../core/syntax/formulas';
import { parseFormula } from '../../core/syntax/parse';
import { printFormula } from '../../core/syntax/print';
import type { Pooled } from './pool';
import { reg } from './registry';

export { reg };

/** Parse a sequent with the signature, context kind and arrow of logic `id`. */
export function seq(id: string, text: string): Sequent {
  const c = reg.logic(id).calculus;
  return parseSequent(text, c.signature, c.format.ctx, c.format.arrow);
}

export const fml = (id: string, text: string): Formula =>
  parseFormula(text, calcOf(id).signature);

/** Calculus of a registered logic or of a logic compiled by `reg.compileDoc` (id registered with fmlCache). */
const extraCalcs = new Map<string, Calculus>();
export function calcOf(id: string): Calculus {
  return extraCalcs.get(id) ?? reg.logic(id).calculus;
}
export function rememberCalc(id: string, c: Calculus): void {
  extraCalcs.set(id, c);
}

/** Run the search of the registered logic (a refutation by equivalence is possible). */
export function runIn(id: string, text: string, opts?: SearchOptions): SearchResult {
  return searchLogic(reg, id, seq(id, text), opts);
}

/** Search only in the calculus of `id` (no equivalent logics), with the options of the logic. */
export function runOwn(id: string, goal: Sequent, opts?: SearchOptions): SearchResult {
  const l = reg.logic(id);
  return search(l.calculus, goal, {
    maxDepth: l.search.depth,
    contractionBudget: l.search.contractionBudget,
    complete: l.search.complete,
    loopModuloContraction: l.search.loopModuloContraction,
    ...opts,
  });
}

export const isProved = (r: SearchResult): boolean => r.status === 'proved';

/** The goal has a kernel-verified proof (found by the backward search of the logic). */
export function expectDerivable(id: string, text: string, opts?: SearchOptions): Proof {
  const r = runIn(id, text, opts);
  expect(r.status, `${id}: ${text}`).toBe('proved');
  if (r.status !== 'proved') throw new Error('unreachable');
  expect(Proof.isProof(r.proof)).toBe(true);
  expect(equalSequent(r.proof.conclusion, seq(id, text))).toBe(true);
  expect(r.proof.hypotheses).toEqual([]);
  return r.proof;
}

/** The search is exhaustive (`complete` forced) and finds no cut-free proof. */
export function expectUnderivable(id: string, text: string, how: 'logic' | 'exhaustive' = 'logic'): void {
  const r = runIn(id, text, how === 'exhaustive' ? { complete: true, loopModuloContraction: true } : undefined);
  expect(r.status, `${id}: ${text}`).toBe('refuted');
}

/** Same without asking the equivalent logics: only this calculus. */
export function expectUnderivableOwn(id: string, text: string): void {
  const r = runOwn(id, seq(id, text), { complete: true });
  expect(r.status, `${id}: ${text}`).toBe('refuted');
}

/** `true` iff the search finds a proof (without equivalent logics). */
export const derivable = (id: string, text: string, opts?: SearchOptions): boolean =>
  runOwn(id, seq(id, text), opts).status === 'proved';

// ------------------------------------------------------------------ derivations by hand

/** Apply `ruleId` to `premises` with the conclusion `goal`; `extra` binds variables the conclusion lacks. */
export function step(
  calc: Calculus,
  ruleId: string,
  goal: string,
  premises: readonly Proof[],
  extra: Record<string, Formula> = {},
): Proof {
  const rule = calc.rules.get(ruleId);
  if (rule === undefined) throw new Error(`no rule '${ruleId}' in ${calc.id}`);
  const g = parseSequent(goal, calc.signature, calc.format.ctx, calc.format.arrow);
  const extraMap = new Map(Object.entries(extra));
  for (const c of ruleCandidates(calc, rule, g)) {
    const subst = { ...c.subst, f: new Map([...c.subst.f, ...extraMap]) };
    try {
      const p = infer(calc, ruleId, subst, premises);
      if (equalSequent(p.conclusion, g)) return p;
    } catch {
      // try the next candidate
    }
  }
  throw new Error(`'${ruleId}' does not give '${goal}' from the given premises`);
}

/**
 * Proof by the Gem-at tactic of NvP01 Cor. 5.4.7: split on the atoms `atoms` with Gem-at (at the root,
 * every application permutes down), then prove each leaf with the cut-free rules of G3ip. `null` if
 * some leaf has no proof.
 */
export function gemProof(id: 'g3ip-gem' | 'g3ip-wem', goal: Sequent, atoms: readonly string[]): Proof | null {
  const calc = reg.logic(id).calculus;
  const rule = id === 'g3ip-gem' ? 'gem_at' : 'wem_at';
  const neg = (a: Formula): Formula => app('imp', a, { kind: 'const', id: 'bot' });
  const rec = (g: Sequent, rest: readonly string[]): Proof | null => {
    if (g.fmt !== 'two') throw new Error('two-sided expected');
    if (rest.length === 0) {
      // the loop check modulo contraction is fast but may miss proofs with repeated formulas: when the
      // leaf is classically valid (hence derivable, NvP01 Cor. 5.4.7) the exact search is the fallback
      const fast = search(calc, g, { maxDepth: 200, loopModuloContraction: true });
      if (fast.status === 'proved') return fast.proof;
      if (!classicallyValid(g)) return null;
      const exact = search(calc, g, { maxDepth: 200 });
      return exact.status === 'proved' ? exact.proof : null;
    }
    const [a, ...tail] = rest as [string, ...string[]];
    const P = atom(a);
    const first: Formula = id === 'g3ip-gem' ? P : neg(P);
    const second: Formula = id === 'g3ip-gem' ? neg(P) : neg(neg(P));
    const g1: Sequent = { ...g, left: [first, ...g.left] };
    const g2: Sequent = { ...g, left: [second, ...g.left] };
    const p1 = rec(g1, tail);
    const p2 = rec(g2, tail);
    if (p1 === null || p2 === null) return null;
    const subst = { f: new Map<string, Formula>([['P', P], ['C', g.right[0] as Formula]]), c: new Map<string, readonly Formula[]>([['Γ', g.left]]), l: new Map() };
    return infer(calc, rule, subst, [p1, p2]);
  };
  return rec(goal, atoms);
}

// ------------------------------------------------------------------ classical validity

/** Atoms of a sequent, sorted. */
export function atomsOfSeq(s: Sequent): string[] {
  const out = new Set<string>();
  const walk = (f: Formula): void => {
    if (f.kind === 'atom') out.add(f.name);
    else if (f.kind === 'app') f.args.forEach(walk);
  };
  if (s.fmt === 'two') [...s.left, ...s.right].forEach(walk);
  return [...out].sort();
}

/** Classical validity of `Γ ⇒ Δ` over the matrix `cl2` (every valuation: all of Γ true then some of Δ true). */
export function classicallyValid(s: Sequent): boolean {
  if (s.fmt !== 'two') throw new Error('two-sided sequent expected');
  const m = reg.matrix('cl2');
  const atoms = atomsOfSeq(s);
  for (let bits = 0; bits < 1 << atoms.length; bits++) {
    const v = new Map(atoms.map((a, i) => [a, (bits >> i) & 1] as [string, number]));
    const t = m.domain.indexOf('1');
    if (s.left.every((f) => evalFormula(m, f, v) === t) && !s.right.some((f) => evalFormula(m, f, v) === t)) {
      return false;
    }
  }
  return true;
}

// ------------------------------------------------------------------ pools

export const poolText = (s: Pooled, arrow = '⇒'): string => `${s.left.join(', ')} ${arrow} ${s.right.join(', ')}`;

export const keyOf = (f: Formula): string => formulaKey(f);

/** A logic equal to `id` plus a Cut rule (for compositions); the Cut is never used by the search. */
export function withCut(id: string, kind: 'split' | 'shared') {
  return reg.compileDoc({ cqent: 1, kind: 'logic', id: `${id}+cut-test`, extends: id, switches: { cut: kind } });
}

/** Text of a formula with the signature of logic `id` (default: lk). */
export function textOfFormula(f: Formula, id = 'lk'): string {
  return printFormula(f, reg.logic(id).calculus.signature);
}
