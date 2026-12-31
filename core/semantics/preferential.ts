// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import type { Formula } from '../syntax/formula';
import type { Signature } from '../syntax/signature';
import { atomsOf, classicalEval, classicalValid } from './classical-valid';

/**
 * Pure preferential models for the KLM conditional assertions `A |~ B` (Kraus, Lehmann and
 * Magidor 1990, arXiv cs/0202021: Defs. 2-9, 13, 16, 20 and 22, Cor. 4). The universe is the set
 * of all valuations of the atoms of the model (V27 / R7.1: no restricted universe).
 *
 * World w of a model with atoms [a0, a1, ...] makes atom ai true iff bit i of w is set.
 *
 * The enumerator only REFUTES: finding no model within the bounds proves nothing and `null` never
 * means "valid" (ficha klm.md 7.1: the source gives no size bound). It is an uncertified aid,
 * not part of the trusted kernel.
 */

/** A conditional assertion `ante |~ cons`. */
export type Assertion = { readonly ante: Formula; readonly cons: Formula };

/** Classes of models (ficha klm.md 5.2). */
export type PrefKind =
  | 'cumulative' // Def. 5: sets of worlds as labels, any relation, smooth
  | 'cumulative-ordered' // Def. 13: as above, the relation is a strict partial order
  | 'preferential' // Def. 16: one world per state, strict partial order, smooth
  | 'simple-cumulative' // Def. 20: sets of worlds as labels, empty relation
  | 'preferential-simple'; // Def. 22: one world per state, empty relation

export type PrefModel = {
  /** Atom names in order; world bit i is atoms[i]. */
  readonly atoms: readonly string[];
  /** Number of worlds, 2^atoms.length. */
  readonly worlds: number;
  /** States; `worlds` is the label l(s), non-empty. */
  readonly states: readonly { readonly worlds: readonly number[] }[];
  /** Pairs [s, t] meaning s ≺ t (s is more preferred than t). */
  readonly prec: readonly (readonly [number, number])[];
};

/** Most atoms the evaluators accept (2^4 = 16 worlds, 2^16 world sets for smoothness). */
export const MAX_PREF_ATOMS = 4;
/** Most states the enumerator accepts (an order on 5 states has 2^20 candidate relations). */
export const MAX_PREF_STATES = 5;

/**
 * Raised when something cannot be run: more atoms than allowed (a different outcome than a search
 * that finds no model, which returns null), a class the enumerator does not cover, or an
 * unreadable formula.
 */
export class PrefError extends Error {
  constructor(
    message: string,
    readonly reason: 'too-many-atoms' | 'unsupported',
  ) {
    super(message);
    this.name = 'PrefError';
  }
}

// ------------------------------------------------------------------ world sets

function checkAtomCount(k: number, limit: number): void {
  if (k > limit) {
    throw new PrefError(`${k} atoms, more than the limit ${limit}`, 'too-many-atoms');
  }
}

/** Bit mask of the worlds (over `atomNames`) where `f` is true. */
export function formulaWorlds(atomNames: readonly string[], f: Formula, sig?: Signature): number {
  checkAtomCount(atomNames.length, MAX_PREF_ATOMS);
  const known = new Set(atomNames);
  const missing = atomsOf([f]).find((a) => !known.has(a));
  if (missing !== undefined) {
    throw new PrefError(`Atom '${missing}' is not an atom of the model`, 'unsupported');
  }
  let mask = 0;
  for (let w = 0; w < 2 ** atomNames.length; w++) {
    const v = new Map(atomNames.map((a, i) => [a, ((w >> i) & 1) === 1] as const));
    if (classicalEval(f, v, sig)) mask |= 1 << w;
  }
  return mask;
}

const labelMask = (ws: readonly number[]): number => ws.reduce((m, w) => m | (1 << w), 0);

/** Predecessor bit sets: pred[t] has bit s iff s ≺ t. */
function predecessors(m: PrefModel): number[] {
  const pred = m.states.map(() => 0);
  for (const [s, t] of m.prec) pred[t] = (pred[t] ?? 0) | (1 << s);
  return pred;
}

/**
 * Union of the labels of the minimal states of `X̂` (the states whose whole label lies in the
 * world set `X`). `A |~ B` holds iff this union lies inside `[[B]]` (Def. 8).
 */
function minimalUnion(labels: readonly number[], pred: readonly number[], x: number): number {
  let inX = 0;
  labels.forEach((l, s) => {
    if ((l & ~x) === 0) inX |= 1 << s;
  });
  let union = 0;
  labels.forEach((l, s) => {
    if (((inX >> s) & 1) === 1 && ((pred[s] ?? 0) & inX) === 0) union |= l;
  });
  return union;
}

/** Def. 8: `A |~_W B` iff every minimal state of Â satisfies B (every world of its label does). */
export function satisfiesAssertion(m: PrefModel, a: Formula, b: Formula, sig?: Signature): boolean {
  const labels = m.states.map((s) => labelMask(s.worlds));
  const u = minimalUnion(labels, predecessors(m), formulaWorlds(m.atoms, a, sig));
  return (u & ~formulaWorlds(m.atoms, b, sig)) === 0;
}

// ------------------------------------------------------------------ model conditions

/**
 * Defs. 4 and 7: for every set of worlds X (every `[[A]]` is one, so these are all the Â), the
 * set of states with label inside X is smooth: each of its states is minimal or has a minimal
 * state of the set below it.
 */
export function isSmooth(m: PrefModel): boolean {
  checkAtomCount(m.atoms.length, MAX_PREF_ATOMS);
  const labels = m.states.map((s) => labelMask(s.worlds));
  const pred = predecessors(m);
  for (let x = 0; x < 2 ** m.worlds; x++) {
    let inX = 0;
    labels.forEach((l, s) => {
      if ((l & ~x) === 0) inX |= 1 << s;
    });
    let minimal = 0;
    for (let s = 0; s < labels.length; s++) {
      if (((inX >> s) & 1) === 1 && ((pred[s] ?? 0) & inX) === 0) minimal |= 1 << s;
    }
    for (let t = 0; t < labels.length; t++) {
      if (((inX >> t) & 1) === 0 || ((minimal >> t) & 1) === 1) continue;
      if (((pred[t] ?? 0) & minimal) === 0) return false;
    }
  }
  return true;
}

function isStrictOrder(m: PrefModel): boolean {
  const n = m.states.length;
  const rel = m.states.map(() => m.states.map(() => false));
  for (const [s, t] of m.prec) {
    const row = rel[s];
    if (row !== undefined) row[t] = true;
  }
  const r = (s: number, t: number): boolean => rel[s]?.[t] === true;
  for (let s = 0; s < n; s++) {
    if (r(s, s)) return false;
    for (let t = 0; t < n; t++) {
      if (!r(s, t)) continue;
      for (let u = 0; u < n; u++) if (r(t, u) && !r(s, u)) return false;
    }
  }
  return true;
}

/** Does `m` satisfy every condition of the class `kind`? `reason` says the first one that fails. */
export function checkModel(kind: PrefKind, m: PrefModel): { ok: boolean; reason?: string } {
  const no = (reason: string): { ok: boolean; reason: string } => ({ ok: false, reason });
  checkAtomCount(m.atoms.length, MAX_PREF_ATOMS);
  if (m.worlds !== 2 ** m.atoms.length) return no('worlds is not 2^atoms');
  if (m.states.length === 0) return no('no states');
  if (m.states.length > 30) return no('too many states');
  for (const [i, s] of m.states.entries()) {
    if (s.worlds.length === 0) return no(`state ${i} has an empty label`);
    if (s.worlds.some((w) => !Number.isInteger(w) || w < 0 || w >= m.worlds)) {
      return no(`state ${i} has a world out of range`);
    }
  }
  for (const [s, t] of m.prec) {
    const ok = (x: number): boolean => Number.isInteger(x) && x >= 0 && x < m.states.length;
    if (!ok(s) || !ok(t)) return no(`pair [${s}, ${t}] names a state that does not exist`);
  }
  const oneWorld = kind === 'preferential' || kind === 'preferential-simple';
  if (oneWorld && m.states.some((s) => s.worlds.length !== 1)) {
    return no('a state has more than one world');
  }
  const empty = kind === 'simple-cumulative' || kind === 'preferential-simple';
  if (empty && m.prec.length > 0) return no('the relation is not empty');
  const ordered = kind === 'cumulative-ordered' || kind === 'preferential';
  if (ordered && !isStrictOrder(m)) return no('the relation is not a strict partial order');
  if (!isSmooth(m)) return no('the model is not smooth');
  return { ok: true };
}

// ------------------------------------------------------------------ properties of the relation

/**
 * Negation Rationality (23), Disjunctive Rationality (24) and Rational Monotonicity (25) of the
 * relation `|~_W` of a model (ficha 4.8; used as properties of a given relation, not as rules).
 * Everything depends on the world sets, so it is decided over all sets of worlds
 * (at most 3 atoms).
 */
export function relationProperties(m: PrefModel): { nr: boolean; dr: boolean; rm: boolean } {
  checkAtomCount(m.atoms.length, 3);
  const labels = m.states.map((s) => labelMask(s.worlds));
  const pred = predecessors(m);
  const all = 2 ** m.worlds;
  const full = all - 1;
  // closure[x] = union of the labels of the minimal states of x̂; `x |~ y` iff closure[x] ⊆ y
  const closure = Array.from({ length: all }, (_, x) => minimalUnion(labels, pred, x));
  const c = (x: number): number => closure[x] ?? 0;
  const sub = (x: number, y: number): boolean => (x & ~y) === 0;
  let nr = true;
  let dr = true;
  let rm = true;
  for (let x = 0; x < all; x++) {
    for (let y = 0; y < all; y++) {
      // NR: A∧C |≁ B and A∧¬C |≁ B give A |≁ B; with B = c(A) it asks one side to lie inside c(A)
      if (!sub(c(x & y), c(x)) && !sub(c(x & ~y & full), c(x))) nr = false;
      // DR: A |≁ C and B |≁ C give A∨B |≁ C
      if (!sub(c(x), c(x | y)) && !sub(c(y), c(x | y))) dr = false;
      // RM: A |~ C and A |≁ ¬B give A∧B |~ C; the hardest C is c(A)
      if ((c(x) & y) !== 0 && !sub(c(x & y), c(x))) rm = false;
    }
  }
  return { nr, dr, rm };
}

// ------------------------------------------------------------------ Cor. 4 (monotone case)

/**
 * Cor. 4, p. 39: the base `k` implies `a |~ b` monotonically iff `Δ ⊨ a → b` classically, with
 * `Δ = {C → D | C |~ D ∈ k}` (all valuations as universe). Exact, by truth tables (at most 14
 * atoms; more raises `ClassicalError`).
 */
export function monotoneConsequence(
  k: readonly Assertion[],
  a: Formula,
  b: Formula,
  sig?: Signature,
): boolean {
  const delta: Formula[] = k.map((x) => ({ kind: 'app', op: 'imp', args: [x.ante, x.cons] }));
  return classicalValid([...delta, a], [b], sig);
}

// ------------------------------------------------------------------ the refuter

export type RefuteSpec = {
  /** Only 'preferential', 'preferential-simple' and 'simple-cumulative' are enumerated. */
  readonly kind: PrefKind;
  /** At most `MAX_PREF_STATES`. */
  readonly maxStates: number;
  /** At most `MAX_PREF_ATOMS`; more atoms in the problem raise `PrefError('too-many-atoms')`. */
  readonly maxAtoms: number;
};

/** Every strict partial order on n states, as predecessor bit sets, in increasing mask order. */
function strictOrders(n: number): { prec: [number, number][]; pred: number[] }[] {
  const pairs: [number, number][] = [];
  for (let s = 0; s < n; s++) for (let t = 0; t < n; t++) if (s !== t) pairs.push([s, t]);
  const out: { prec: [number, number][]; pred: number[] }[] = [];
  for (let mask = 0; mask < 2 ** pairs.length; mask++) {
    const prec = pairs.filter((_, i) => ((mask >> i) & 1) === 1);
    const succ = Array.from({ length: n }, () => 0);
    for (const [s, t] of prec) succ[s] = (succ[s] ?? 0) | (1 << t);
    // transitive: every successor of a successor is a successor
    let ok = true;
    for (let s = 0; s < n && ok; s++) {
      for (let t = 0; t < n && ok; t++) {
        const stepped = (((succ[s] ?? 0) >> t) & 1) === 1;
        if (stepped && ((succ[t] ?? 0) & ~(succ[s] ?? 0)) !== 0) ok = false;
      }
    }
    if (!ok) continue;
    const pred = Array.from({ length: n }, () => 0);
    for (const [s, t] of prec) pred[t] = (pred[t] ?? 0) | (1 << s);
    out.push({ prec, pred });
  }
  return out;
}

/** Non-decreasing sequences of length n over `space`, in lexicographic order. */
function* multisets(space: readonly number[], n: number, from = 0): Generator<number[]> {
  if (n === 0) {
    yield [];
    return;
  }
  for (let i = from; i < space.length; i++) {
    for (const rest of multisets(space, n - 1, i)) yield [space[i] as number, ...rest];
  }
}

const bitsOf = (mask: number): number[] => {
  const out: number[] = [];
  for (let w = 0; mask >> w !== 0; w++) if (((mask >> w) & 1) === 1) out.push(w);
  return out;
};

/**
 * Looks for a model of class `spec.kind` with at most `spec.maxStates` states that satisfies every
 * assertion of `base` and does not satisfy `goal`. Searched from fewer to more states, then by
 * label sequence and relation, so the result is deterministic. Only models that meet every
 * condition of the class (smoothness included, by `checkModel`) are returned.
 *
 * Sound for refutation only: it proves `goal` does not follow from `base` in every system whose
 * models include this class (Teor. 3 and Lemma 24 for 'preferential'; Teor. 6 for
 * 'preferential-simple'; Teor. 5 for 'simple-cumulative'). Returns null when none is found, which
 * says nothing about derivability. Throws `PrefError` for too many atoms or states, or for a class
 * that is not enumerated ('cumulative', 'cumulative-ordered').
 *
 * With an empty relation (the two simple classes) every state is minimal in Â iff it is in Â, so
 * the model satisfies an assertion iff each state does; a single state suffices to refute and the
 * search stops at one state.
 */
export function refuteKLM(
  spec: RefuteSpec,
  base: readonly Assertion[],
  goal: Assertion,
  sig?: Signature,
): { model: PrefModel } | null {
  if (spec.kind === 'cumulative' || spec.kind === 'cumulative-ordered') {
    throw new PrefError(`The class '${spec.kind}' is not enumerated`, 'unsupported');
  }
  if (spec.maxAtoms > MAX_PREF_ATOMS || spec.maxStates > MAX_PREF_STATES || spec.maxStates < 1) {
    throw new PrefError('A bound of the search is out of range', 'unsupported');
  }
  const names = atomsOf([...base.flatMap((x) => [x.ante, x.cons]), goal.ante, goal.cons]);
  checkAtomCount(names.length, spec.maxAtoms);
  const worlds = 2 ** names.length;
  const mask = (f: Formula): number => formulaWorlds(names, f, sig);
  const base2 = base.map((x) => ({ a: mask(x.ante), b: mask(x.cons) }));
  const goalA = mask(goal.ante);
  const goalB = mask(goal.cons);

  const simple = spec.kind !== 'preferential';
  const space: number[] = [];
  if (spec.kind === 'simple-cumulative') for (let l = 1; l < 2 ** worlds; l++) space.push(l);
  else for (let w = 0; w < worlds; w++) space.push(1 << w);

  const holds = (labels: readonly number[], pred: readonly number[]): boolean => {
    for (const x of base2) {
      if ((minimalUnion(labels, pred, x.a) & ~x.b) !== 0) return false;
    }
    return (minimalUnion(labels, pred, goalA) & ~goalB) !== 0;
  };

  const maxStates = simple ? 1 : spec.maxStates;
  for (let n = 1; n <= maxStates; n++) {
    const orders = simple ? [{ prec: [] as [number, number][], pred: [0] }] : strictOrders(n);
    for (const labels of multisets(space, n)) {
      for (const o of orders) {
        if (!holds(labels, o.pred)) continue;
        const model: PrefModel = {
          atoms: names,
          worlds,
          states: labels.map((l) => ({ worlds: bitsOf(l) })),
          prec: o.prec,
        };
        if (checkModel(spec.kind, model).ok) return { model };
      }
    }
  }
  return null;
}
