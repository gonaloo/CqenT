// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Finite systems of sentences (sheet docs/fichas/sistemas-de-oraciones.md): a map name -> formula
// over the truth atoms `T m`, negation, conjunction, disjunction and the constants top/bottom.
// Pure functions; independent of the syntax types of core/syntax.
//
// Operators: acceptable (bivalued) assignments (RRM13 Defs. 2-4), the jump of strong / weak Kleene
// and of supervaluation (Kri75), all fixed points with least, maximal and intrinsic ones, finite
// revision S_n and S# (GB93 5A.1-5A.2, 5D.4), S* as the approximation Rec_Gamma (NOT proved
// complete: sheet section 5.4, Dudas 2) and the labels of the plan (decision R5).

/** A value: 0 false, 0.5 undefined, 1 true. */
export type Val = 0 | 0.5 | 1;
/** A valuation aligned with `SentenceSystem.names`. */
export type Valuation = readonly Val[];

export type SFormula =
  | { readonly kind: 'T'; readonly name: string }
  | { readonly kind: 'const'; readonly value: 0 | 1 }
  | { readonly kind: 'not'; readonly arg: SFormula }
  | { readonly kind: 'and'; readonly left: SFormula; readonly right: SFormula }
  | { readonly kind: 'or'; readonly left: SFormula; readonly right: SFormula };

export interface SentenceSystem {
  readonly names: readonly string[];
  readonly den: Readonly<Record<string, SFormula>>;
  /** Pairs `[n, m]` meaning that `den(m)` is the negation of `den(n)` (supervaluation (b), (c)). */
  readonly negOf?: readonly (readonly [string, string])[];
}

// ---------------------------------------------------------------- constructors

export const sT = (name: string): SFormula => ({ kind: 'T', name });
export const sTop: SFormula = { kind: 'const', value: 1 };
export const sBot: SFormula = { kind: 'const', value: 0 };
export const sNot = (arg: SFormula): SFormula => ({ kind: 'not', arg });
export const sAnd = (left: SFormula, right: SFormula): SFormula => ({ kind: 'and', left, right });
export const sOr = (left: SFormula, right: SFormula): SFormula => ({ kind: 'or', left, right });
/** `A -> B` as `not A or B`. */
export const sImp = (a: SFormula, b: SFormula): SFormula => sOr(sNot(a), b);

export function mkSystem(
  entries: readonly (readonly [string, SFormula])[],
  negOf?: readonly (readonly [string, string])[],
): SentenceSystem {
  const names = entries.map(([n]) => n);
  const den: Record<string, SFormula> = {};
  for (const [n, f] of entries) den[n] = f;
  const sys: SentenceSystem = negOf === undefined ? { names, den } : { names, den, negOf };
  validateSystem(sys);
  return sys;
}

function atomsOf(f: SFormula, out: string[] = []): string[] {
  switch (f.kind) {
    case 'T':
      out.push(f.name);
      return out;
    case 'const':
      return out;
    case 'not':
      return atomsOf(f.arg, out);
    case 'and':
    case 'or':
      atomsOf(f.left, out);
      return atomsOf(f.right, out);
  }
}

export function validateSystem(sys: SentenceSystem): void {
  const known = new Set(sys.names);
  if (known.size !== sys.names.length) throw new Error('duplicate names in sentence system');
  for (const n of sys.names) {
    const f = sys.den[n];
    if (f === undefined) throw new Error(`name "${n}" has no denotation`);
    for (const a of atomsOf(f))
      if (!known.has(a)) throw new Error(`"${n}" refers to unknown name "${a}"`);
  }
  for (const [n, m] of sys.negOf ?? [])
    if (!known.has(n) || !known.has(m)) throw new Error(`negOf pair (${n}, ${m}) has unknown name`);
}

// ------------------------------------------------------------------ evaluation

export type KleeneScheme = 'sk' | 'wk';
/** 'sk','wk': Kleene jumps; 'sv','sv-b','sv-c': supervaluation (a), (b), (c) of Kri75 p. 711. */
export type JumpScheme = KleeneScheme | 'sv' | 'sv-b' | 'sv-c';

const MAX_FIXED_NAMES = 10;
const MAX_REVISION_NAMES = 12;

function evalK(f: SFormula, scheme: KleeneScheme, get: (name: string) => Val): Val {
  switch (f.kind) {
    case 'T':
      return get(f.name);
    case 'const':
      return f.value;
    case 'not': {
      const x = evalK(f.arg, scheme, get);
      return (1 - x) as Val;
    }
    case 'and':
    case 'or': {
      const x = evalK(f.left, scheme, get);
      const y = evalK(f.right, scheme, get);
      if (scheme === 'wk' && (x === 0.5 || y === 0.5)) return 0.5;
      return (f.kind === 'and' ? Math.min(x, y) : Math.max(x, y)) as Val;
    }
  }
}

function indexOf(sys: SentenceSystem): Map<string, number> {
  return new Map(sys.names.map((n, i) => [n, i]));
}

function denAt(sys: SentenceSystem, n: string): SFormula {
  const f = sys.den[n];
  if (f === undefined) throw new Error(`name "${n}" has no denotation`);
  return f;
}

/** Classical value of a formula under a bivalued valuation (RRM13 Def. 2). */
export function evalClassic(sys: SentenceSystem, f: SFormula, v: Valuation): Val {
  const idx = indexOf(sys);
  return evalK(f, 'sk', (m) => v[idx.get(m) ?? -1] ?? 0.5);
}

function valKey(v: Valuation): string {
  return v.join(',');
}

function allValuations(k: number, values: readonly Val[]): Val[][] {
  let acc: Val[][] = [[]];
  for (let i = 0; i < k; i++) acc = acc.flatMap((p) => values.map((x) => [...p, x]));
  return acc;
}

/** The three jumps are monotone: one step from `v`. */
export function jump(sys: SentenceSystem, v: Valuation, scheme: JumpScheme): Valuation {
  const idx = indexOf(sys);
  if (scheme === 'sk' || scheme === 'wk') {
    const get = (m: string): Val => v[idx.get(m) ?? -1] ?? 0.5;
    return sys.names.map((n) => evalK(denAt(sys, n), scheme, get));
  }
  // Supervaluation: classical evaluation over every admissible total extension of v.
  const open = v.flatMap((x, i) => (x === 0.5 ? [i] : []));
  const pairs = (sys.negOf ?? []).map(
    ([n, m]) => [idx.get(n) ?? -1, idx.get(m) ?? -1] as const,
  );
  const result: Val[] = sys.names.map(() => 0.5);
  const seen1 = sys.names.map(() => false);
  const seen0 = sys.names.map(() => false);
  let any = false;
  for (let bits = 0; bits < 1 << open.length; bits++) {
    const w: Val[] = [...v];
    open.forEach((pos, j) => {
      w[pos] = (bits >> j) & 1 ? 1 : 0;
    });
    if (scheme !== 'sv') {
      const bad = pairs.some(([a, b]) => {
        const x = w[a];
        const y = w[b];
        if (x === 1 && y === 1) return true; // (b): not both true
        return scheme === 'sv-c' && x === 0 && y === 0; // (c): not both false either
      });
      if (bad) continue;
    }
    any = true;
    const get = (m: string): Val => w[idx.get(m) ?? -1] ?? 0.5;
    sys.names.forEach((n, i) => {
      if (evalK(denAt(sys, n), 'sk', get) === 1) seen1[i] = true;
      else seen0[i] = true;
    });
  }
  if (!any) return result; // no admissible extension: nothing is decided (documented choice)
  return result.map((_, i) => (seen1[i] && !seen0[i] ? 1 : seen0[i] && !seen1[i] ? 0 : 0.5));
}

// ------------------------------------------------------- acceptable assignments

/** RRM13 Defs. 2-4: bivalued v with v(n) = [[den(n)]]_v for every name. */
export function acceptableAssignments(sys: SentenceSystem): Valuation[] {
  checkSize(sys, MAX_REVISION_NAMES + 4);
  return allValuations(sys.names.length, [0, 1]).filter((v) => sameVal(jump(sys, v, 'sk'), v));
}

export type AcceptableKind = 'paradoxical' | 'determined' | 'hypodoxical';

/** RRM13 Defs. 3-4: no acceptable assignment / exactly one / at least two. */
export function acceptableKind(sys: SentenceSystem): AcceptableKind {
  const n = acceptableAssignments(sys).length;
  return n === 0 ? 'paradoxical' : n === 1 ? 'determined' : 'hypodoxical';
}

function sameVal(a: Valuation, b: Valuation): boolean {
  return a.length === b.length && a.every((x, i) => x === b[i]);
}

function checkSize(sys: SentenceSystem, max: number): void {
  if (sys.names.length > max)
    throw new Error(`system with ${sys.names.length} names exceeds the limit of ${max}`);
}

// ---------------------------------------------------------------- fixed points

/** `v <= w` in the information order: w agrees with v wherever v is defined. */
export function leq(v: Valuation, w: Valuation): boolean {
  return v.every((x, i) => x === 0.5 || x === w[i]);
}

/** Compatible: no name is 0 in one and 1 in the other. */
export function compatible(v: Valuation, w: Valuation): boolean {
  return v.every((x, i) => {
    const y = w[i];
    return !((x === 0 && y === 1) || (x === 1 && y === 0));
  });
}

/** Every fixed point of the jump (3^k enumeration). */
export function fixedPoints(sys: SentenceSystem, scheme: JumpScheme): Valuation[] {
  checkSize(sys, MAX_FIXED_NAMES);
  return allValuations(sys.names.length, [0.5, 0, 1]).filter((v) =>
    sameVal(jump(sys, v, scheme), v),
  );
}

export interface LeastFixedPoint {
  readonly valuation: Valuation;
  /** First iteration i with lfp_i(n) != 1/2 (Kri75 p. 706); null if never defined. */
  readonly levels: readonly (number | null)[];
}

/** Iterate the jump from all-1/2 until it stabilises (never reaches a limit stage: finite). */
export function leastFixedPoint(sys: SentenceSystem, scheme: JumpScheme): LeastFixedPoint {
  const k = sys.names.length;
  let v: Valuation = sys.names.map(() => 0.5);
  const levels: (number | null)[] = sys.names.map(() => null);
  for (let i = 1; i <= 10 * k + 10; i++) {
    const w = jump(sys, v, scheme);
    w.forEach((x, j) => {
      if (x !== 0.5 && levels[j] === null) levels[j] = i;
    });
    if (sameVal(w, v)) return { valuation: v, levels };
    v = w;
  }
  throw new Error('jump is not monotone: no stabilisation');
}

/** Fixed points with no proper extension among the fixed points (Kri75 p. 708). */
export function maximalFixedPoints(fps: readonly Valuation[]): Valuation[] {
  return fps.filter((v) => !fps.some((w) => !sameVal(v, w) && leq(v, w)));
}

/** Fixed points compatible with every other fixed point (Kri75 p. 709; GB93 2C.11). */
export function intrinsicFixedPoints(fps: readonly Valuation[]): Valuation[] {
  return fps.filter((v) => fps.every((w) => compatible(v, w)));
}

/**
 * The greatest intrinsic fixed point: the infimum, inside the fixed points, of the maximal ones
 * (GB93 2C.12(ii)), i.e. the greatest fixed point below every maximal fixed point.
 */
export function greatestIntrinsic(fps: readonly Valuation[]): Valuation {
  const maxs = maximalFixedPoints(fps);
  const below = fps.filter((v) => maxs.every((m) => leq(v, m)));
  const top = below.find((v) => below.every((w) => leq(w, v)));
  if (top === undefined) throw new Error('no greatest intrinsic fixed point');
  return top;
}

// ------------------------------------------------------------ reference graph

/** n -> m when `m` occurs syntactically in den(n) (RRM13 Defs. 7-8). */
export function referenceGraph(sys: SentenceSystem): ReadonlyMap<string, readonly string[]> {
  return new Map(
    sys.names.map((n) => [n, [...new Set(atomsOf(denAt(sys, n)))]] as const),
  );
}

/** Names reachable from `n` in one or more steps. */
export function reachableFrom(sys: SentenceSystem, n: string): Set<string> {
  const g = referenceGraph(sys);
  const out = new Set<string>();
  const stack = [...(g.get(n) ?? [])];
  while (stack.length > 0) {
    const m = stack.pop();
    if (m === undefined || out.has(m)) continue;
    out.add(m);
    stack.push(...(g.get(m) ?? []));
  }
  return out;
}

/** True when a directed cycle is reachable from `n` (or passes through `n`). */
export function hasReachableCycle(sys: SentenceSystem, n: string): boolean {
  const r = reachableFrom(sys, n);
  r.add(n);
  return [...r].some((m) => reachableFrom(sys, m).has(m));
}

export function isAcyclic(sys: SentenceSystem): boolean {
  return sys.names.every((n) => !reachableFrom(sys, n).has(n));
}

/** Subsystem generated by `n` and the names reachable from it (decision R5.4, [D]). */
export function reachableSubsystem(sys: SentenceSystem, n: string): SentenceSystem {
  const keep = reachableFrom(sys, n);
  keep.add(n);
  const names = sys.names.filter((m) => keep.has(m));
  const den: Record<string, SFormula> = {};
  for (const m of names) den[m] = denAt(sys, m);
  const negOf = (sys.negOf ?? []).filter(([a, b]) => keep.has(a) && keep.has(b));
  return { names, den, negOf };
}

function dualFormula(f: SFormula): SFormula {
  switch (f.kind) {
    case 'T':
      return sNot(f);
    case 'const':
      return f;
    case 'not':
      return sNot(dualFormula(f.arg));
    case 'and':
      return sAnd(dualFormula(f.left), dualFormula(f.right));
    case 'or':
      return sOr(dualFormula(f.left), dualFormula(f.right));
  }
}

/** RRM13 Defs. 5-6: d*(n) = not den(n)[m := not m]. */
export function dualSystem(sys: SentenceSystem): SentenceSystem {
  const den: Record<string, SFormula> = {};
  for (const n of sys.names) den[n] = sNot(dualFormula(denAt(sys, n)));
  return sys.negOf === undefined
    ? { names: sys.names, den }
    : { names: sys.names, den, negOf: sys.negOf };
}

// ----------------------------------------------------------------- revision

/** One revision step delta(h)(n) = [[den(n)]]_h, classical (GB93 pp. 146-147). */
export function revisionStep(sys: SentenceSystem, h: Valuation): Valuation {
  return jump(sys, h, 'sk');
}

interface RevisionGraph {
  readonly k: number;
  readonly next: Int32Array;
  readonly cycles: readonly (readonly number[])[];
  readonly cycleOf: Int32Array;
  readonly onCycle: Uint8Array;
}

function maskToVal(sys: SentenceSystem, mask: number): Valuation {
  return sys.names.map((_, i) => ((mask >> i) & 1 ? 1 : 0));
}

function revisionGraph(sys: SentenceSystem): RevisionGraph {
  checkSize(sys, MAX_REVISION_NAMES);
  const k = sys.names.length;
  const size = 1 << k;
  const next = new Int32Array(size);
  for (let s = 0; s < size; s++) {
    const w = revisionStep(sys, maskToVal(sys, s));
    next[s] = w.reduce<number>((m, x, i) => (x === 1 ? m | (1 << i) : m), 0);
  }
  const state = new Uint8Array(size); // 0 new, 1 in progress, 2 done
  const cycleOf = new Int32Array(size).fill(-1);
  const onCycle = new Uint8Array(size);
  const cycles: number[][] = [];
  for (let s = 0; s < size; s++) {
    if (state[s] !== 0) continue;
    const path: number[] = [];
    let cur = s;
    while (state[cur] === 0) {
      state[cur] = 1;
      path.push(cur);
      cur = next[cur] ?? 0;
    }
    if (state[cur] === 1) {
      const start = path.indexOf(cur);
      const cyc = path.slice(start);
      const id = cycles.length;
      cycles.push(cyc);
      for (const c of cyc) {
        onCycle[c] = 1;
        cycleOf[c] = id;
      }
    }
    for (const p of path) state[p] = 2;
  }
  // basin: propagate the cycle id to every state
  for (let s = 0; s < size; s++) {
    let cur = s;
    while (cycleOf[cur] === -1) cur = next[cur] ?? 0;
    cycleOf[s] = cycleOf[cur] ?? -1;
  }
  return { k, next, cycles, cycleOf, onCycle };
}

/** Per cycle and name: the constant value along the cycle, or null when it oscillates. */
function cycleConstants(g: RevisionGraph): (Val | null)[][] {
  return g.cycles.map((cyc) =>
    Array.from({ length: g.k }, (_, i) => {
      const first = ((cyc[0] ?? 0) >> i) & 1;
      return cyc.every((s) => ((s >> i) & 1) === first) ? (first as Val) : null;
    }),
  );
}

interface RecGamma {
  readonly rec: Uint8Array;
  /** sccOfCycle[c]: SCC id of cycle c in the limit graph. */
  readonly sccOfCycle: readonly number[];
}

/** Rec_Gamma of the sheet (5.4): states on a closed path of the graph G (step and omega-limit). */
function recGamma(g: RevisionGraph): RecGamma {
  const size = 1 << g.k;
  const consts = cycleConstants(g);
  const nodes = size + g.cycles.length;
  const adj: number[][] = Array.from({ length: nodes }, () => []);
  for (let s = 0; s < size; s++) adj[s] = [g.next[s] ?? 0, size + (g.cycleOf[s] ?? 0)];
  g.cycles.forEach((_, c) => {
    let cm = 0;
    let cv = 0;
    (consts[c] ?? []).forEach((x, i) => {
      if (x !== null) {
        cm |= 1 << i;
        if (x === 1) cv |= 1 << i;
      }
    });
    const edges = adj[size + c];
    if (edges === undefined) return;
    for (let l = 0; l < size; l++) if ((l & cm) === cv) edges.push(l);
  });
  // iterative Tarjan
  const index = new Int32Array(nodes).fill(-1);
  const low = new Int32Array(nodes);
  const onStack = new Uint8Array(nodes);
  const comp = new Int32Array(nodes).fill(-1);
  const compSize: number[] = [];
  const stack: number[] = [];
  let counter = 0;
  for (let root = 0; root < nodes; root++) {
    if (index[root] !== -1) continue;
    const work: [number, number][] = [[root, 0]];
    index[root] = low[root] = counter++;
    stack.push(root);
    onStack[root] = 1;
    while (work.length > 0) {
      const top = work[work.length - 1];
      if (top === undefined) break;
      const [v, i] = top;
      const edges = adj[v] ?? [];
      if (i < edges.length) {
        top[1]++;
        const w = edges[i] ?? 0;
        if (index[w] === -1) {
          index[w] = low[w] = counter++;
          stack.push(w);
          onStack[w] = 1;
          work.push([w, 0]);
        } else if (onStack[w]) {
          low[v] = Math.min(low[v] ?? 0, index[w] ?? 0);
        }
      } else {
        work.pop();
        const parent = work[work.length - 1];
        if (parent !== undefined)
          low[parent[0]] = Math.min(low[parent[0]] ?? 0, low[v] ?? 0);
        if (low[v] === index[v]) {
          const id = compSize.length;
          let n = 0;
          for (;;) {
            const w = stack.pop();
            if (w === undefined) break;
            onStack[w] = 0;
            comp[w] = id;
            n++;
            if (w === v) break;
          }
          compSize.push(n);
        }
      }
    }
  }
  const rec = new Uint8Array(size);
  for (let s = 0; s < size; s++) {
    const c = comp[s] ?? -1;
    if ((compSize[c] ?? 0) > 1 || g.next[s] === s) rec[s] = 1;
  }
  const sccOfCycle = g.cycles.map((cyc) => comp[cyc[0] ?? 0] ?? -1);
  return { rec, sccOfCycle };
}

export interface RevisionAnalysis {
  /** Cycles of delta (periodic hypotheses grouped by cycle). */
  readonly cycles: readonly (readonly Valuation[])[];
  /** Per: union of the cycles. */
  readonly periodic: readonly Valuation[];
  /** Rec_Gamma: approximation of the recurrent hypotheses (safe to refute, completeness unproved). */
  readonly recurrentApprox: readonly Valuation[];
  /** True when Rec_Gamma = Per (the approximation adds nothing). */
  readonly approxEqualsPeriodic: boolean;
}

export function revisionAnalysis(sys: SentenceSystem): RevisionAnalysis {
  const g = revisionGraph(sys);
  const { rec } = recGamma(g);
  const size = 1 << g.k;
  const periodic: Valuation[] = [];
  const recurrent: Valuation[] = [];
  let equal = true;
  for (let s = 0; s < size; s++) {
    if (g.onCycle[s]) periodic.push(maskToVal(sys, s));
    if (rec[s]) recurrent.push(maskToVal(sys, s));
    if (!!rec[s] !== !!g.onCycle[s]) equal = false;
  }
  return {
    cycles: g.cycles.map((c) => c.map((s) => maskToVal(sys, s))),
    periodic,
    recurrentApprox: recurrent,
    approxEqualsPeriodic: equal,
  };
}

/** R_n = {h : delta^n(h) = h} (GB93 5A.1); R_0 is every hypothesis. */
export function reflexiveHypotheses(sys: SentenceSystem, n: number): Valuation[] {
  const g = revisionGraph(sys);
  const out: Valuation[] = [];
  for (let s = 0; s < 1 << g.k; s++) {
    let cur = s;
    for (let i = 0; i < n; i++) cur = g.next[cur] ?? 0;
    if (cur === s) out.push(maskToVal(sys, s));
  }
  return out;
}

export type RevisionTheory = { readonly kind: 'Sn'; readonly n: number } | 'S#' | 'S*';

export interface RevisionValidity {
  readonly valid: boolean;
  /** Exact for S_n and S#; for S* only a refutation (valid = false) is exact. */
  readonly exact: boolean;
}

/**
 * Validity of a sentence (given as a predicate on classical hypotheses) in a revision theory.
 * S_n, n >= 1: true in every n-reflexive hypothesis (vacuous when none); S_0 and S#: true in
 * every periodic hypothesis (GB93 5A.2, 5D.4); S*: true in every Rec_Gamma hypothesis.
 */
export function validInRevision(
  sys: SentenceSystem,
  theory: RevisionTheory,
  holds: (h: Valuation) => boolean,
): RevisionValidity {
  if (theory === 'S*') {
    const valid = revisionAnalysis(sys).recurrentApprox.every(holds);
    return { valid, exact: !valid };
  }
  if (theory === 'S#') return { valid: revisionAnalysis(sys).periodic.every(holds), exact: true };
  if (theory.n === 0) return { valid: revisionAnalysis(sys).periodic.every(holds), exact: true };
  return { valid: reflexiveHypotheses(sys, theory.n).every(holds), exact: true };
}

export type RevisionLabel =
  | { readonly kind: 'categorical'; readonly value: 0 | 1; readonly exact: boolean }
  | { readonly kind: 'paradoxical'; readonly exact: true }
  | { readonly kind: 'truth-teller'; readonly exact: boolean }
  | { readonly kind: 'mixed'; readonly exact: true }
  | { readonly kind: 'undetermined'; readonly exact: false };

/**
 * GB93 5D.15 (Table 5.1) classification of every name, computed over the cycles of delta.
 * 'S#': categorical iff constant in Per. 'S*': categorical iff constant in Rec_Gamma.
 * Paradoxical iff the name oscillates in every cycle (exact). Truth-teller vs mixed: mixed when a
 * cycle oscillates while another does not, or when an SCC of the limit graph joins cycles with
 * different constant values; truth-teller only when Rec_Gamma = Per, otherwise 'undetermined'.
 */
export function revisionClassification(
  sys: SentenceSystem,
  theory: 'S#' | 'S*',
): ReadonlyMap<string, RevisionLabel> {
  const g = revisionGraph(sys);
  const { rec, sccOfCycle } = recGamma(g);
  const consts = cycleConstants(g);
  const size = 1 << g.k;
  let approxEqual = true;
  for (let s = 0; s < size; s++) if (!!rec[s] !== !!g.onCycle[s]) approxEqual = false;
  const out = new Map<string, RevisionLabel>();
  sys.names.forEach((name, i) => {
    const per = consts.map((c) => c[i] ?? null);
    if (per.every((x) => x === null)) {
      out.set(name, { kind: 'paradoxical', exact: true });
      return;
    }
    // categorical test
    const domain = theory === 'S#' ? g.onCycle : rec;
    let v0 = false;
    let v1 = false;
    for (let s = 0; s < size; s++) {
      if (!domain[s]) continue;
      if ((s >> i) & 1) v1 = true;
      else v0 = true;
    }
    if (v0 !== v1) {
      out.set(name, {
        kind: 'categorical',
        value: v1 ? 1 : 0,
        exact: theory === 'S#' || approxEqual,
      });
      return;
    }
    if (per.some((x) => x === null)) {
      out.set(name, { kind: 'mixed', exact: true });
      return;
    }
    // all cycles constant, both values present: does a sequence mix cycles?
    const valuesBySccs = new Map<number, Set<Val | null>>();
    per.forEach((x, c) => {
      const scc = sccOfCycle[c] ?? -1;
      const set = valuesBySccs.get(scc) ?? new Set<Val | null>();
      set.add(x);
      valuesBySccs.set(scc, set);
    });
    if ([...valuesBySccs.values()].some((s) => s.size > 1)) {
      out.set(name, { kind: 'mixed', exact: true });
      return;
    }
    out.set(
      name,
      approxEqual ? { kind: 'truth-teller', exact: true } : { kind: 'undetermined', exact: false },
    );
  });
  return out;
}

// -------------------------------------------------------------------- labels

export interface NameLabels {
  /** Kri75 p. 706: has a value in the least strong-Kleene fixed point. */
  readonly grounded: boolean;
  /** First iteration with a value in the least fixed point (null if ungrounded). */
  readonly level: number | null;
  /** Kri75 p. 708: has a value in no strong-Kleene fixed point. */
  readonly paradoxical: boolean;
  /** GB93 n. 38 under strong Kleene: never 1/2 in a maximal fixed point; 1 in some, 0 in others. */
  readonly truthTeller: boolean;
  /** Values taken over the acceptable assignments (RRM13); the system-level kind is separate. */
  readonly acceptableValues: readonly (0 | 1)[];
}

export interface SystemLabels {
  /** RRM13 Defs. 3-4, system-wide. */
  readonly acceptable: AcceptableKind;
  readonly acceptableCount: number;
  readonly names: ReadonlyMap<string, NameLabels>;
}

/** The labels of decision R5.3; the revision classification is a separate column. */
export function classifyNames(sys: SentenceSystem): SystemLabels {
  const fps = fixedPoints(sys, 'sk');
  const maxs = maximalFixedPoints(fps);
  const lfp = leastFixedPoint(sys, 'sk');
  const acc = acceptableAssignments(sys);
  const names = new Map<string, NameLabels>();
  sys.names.forEach((n, i) => {
    const vals = new Set(acc.map((v) => v[i]));
    const acceptableValues = ([0, 1] as const).filter((x) => vals.has(x));
    names.set(n, {
      grounded: lfp.valuation[i] !== 0.5,
      level: lfp.levels[i] ?? null,
      paradoxical: fps.every((v) => v[i] === 0.5),
      truthTeller:
        maxs.every((m) => m[i] !== 0.5) &&
        maxs.some((m) => m[i] === 1) &&
        maxs.some((m) => m[i] === 0),
      acceptableValues,
    });
  });
  return {
    acceptable: acc.length === 0 ? 'paradoxical' : acc.length === 1 ? 'determined' : 'hypodoxical',
    acceptableCount: acc.length,
    names,
  };
}

/** Compact string of a valuation: '0', 'h' (1/2), '1' per name. */
export function showValuation(v: Valuation): string {
  return v.map((x) => (x === 0.5 ? 'h' : String(x))).join('');
}

export function parseValuation(s: string): Valuation {
  return [...s].map((c) => {
    if (c === 'h') return 0.5;
    if (c === '0') return 0;
    if (c === '1') return 1;
    throw new Error(`bad valuation character "${c}"`);
  });
}

export const valuationsKey = (vs: readonly Valuation[]): string[] => vs.map(valKey).sort();
