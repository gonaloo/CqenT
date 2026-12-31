// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Refuter of bunch sequents by ternary frames (P5.4d; docs/fichas/marcos-ternarios.md, Res99
// Thm. 11.20). SOUNDNESS ONLY: it answers «refuted» (the sequent is not derivable, with the frame
// as evidence) or «unknown», NEVER «valid»: the completeness of Thm. 11.37 covers only the logics
// with the extensional comma and the frames of the chapter validate distribution (p. 244).
//
// Two phases:
//   1. a catalogue of frames given by the caller (the concrete one lives in tests/): each frame
//      fit for the structural rules of the logic is tried for a refutation;
//   2. backtracking over frames of up to `maxPoints` points (default 4): naturally labelled posets,
//      every truth set T (the empty one included), and plump R completed triple by triple with
//      pruning by the conditions of the rules; a node budget bounds the work.
// An exhausted space or budget is «unknown». No `Proof` is built.

import type { RuleSchema } from '../rules/types';
import {
  conditionFails,
  frameSpec,
  isFit,
  makeFrame,
  refuteOnFrame,
  relIndex,
  structuralConditions,
  TernaryError,
  upsets,
} from '../semantics/ternary';
import type {
  StructCondition,
  TernaryFrame,
  TernarySpec,
  TernarySyntax,
  Valuation,
} from '../semantics/ternary';
import type { StructSequent } from '../sequents/types';
import type { Formula } from '../syntax/formula';

export type CatalogueFrame = { readonly id: string; readonly spec: TernarySpec };

/** A ternary countermodel as plain data (what the interface shows). */
export type TernaryCounter = {
  /** Id of the catalogue frame, or `search` for a frame found by backtracking. */
  readonly frameId: string;
  readonly frame: TernarySpec;
  /** Atom -> the points where it holds. */
  readonly valuation: Readonly<Record<string, readonly string[]>>;
  /** The point that forces the antecedent and not the succedent. */
  readonly point: string;
};

export type FrameSearchResult =
  | {
      readonly status: 'refuted';
      /** Not derivable by soundness (Res99 Thm. 11.20). */
      readonly basis: 'soundness-thm-11.20';
      readonly phase: 'catalogue' | 'search';
      readonly counter: TernaryCounter;
    }
  | {
      readonly status: 'unknown';
      /** `budget`: node or valuation limit reached; `exhausted`: no fit frame refutes within the bounds. */
      readonly reason: 'budget' | 'exhausted' | 'unsupported';
      readonly detail?: string;
    };

export type FrameSearchOptions = {
  readonly catalogue?: readonly CatalogueFrame[];
  /** Largest number of points of phase 2 (default 4; 0 skips the phase). */
  readonly maxPoints?: number;
  /** Nodes of the backtracking of phase 2 (default 3000). */
  readonly maxNodes?: number;
  /** Valuations tried on one frame (default 20000). */
  readonly maxValuations?: number;
};

const on = (a: readonly boolean[], i: number): boolean => a[i] === true;

function counterOf(
  fr: TernaryFrame,
  frameId: string,
  val: Valuation,
  point: number,
): TernaryCounter {
  const valuation: Record<string, string[]> = {};
  for (const [a, v] of val) valuation[a] = fr.names.filter((_, i) => on(v, i));
  return { frameId, frame: frameSpec(fr), valuation, point: fr.names[point] ?? String(point) };
}

const NAMES = ['a', 'b', 'c', 'd', 'e', 'f'] as const;

/** Naturally labelled posets on n points (i ⊑ j implies i ≤ j), flat one first. */
function naturalPosets(n: number): boolean[][][] {
  const pairs: [number, number][] = [];
  for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) pairs.push([i, j]);
  const out: boolean[][][] = [];
  for (let m = 0; m < 1 << pairs.length; m++) {
    const leq = Array.from({ length: n }, (_, i) => Array.from({ length: n }, (__, j) => i === j));
    pairs.forEach(([i, j], k) => {
      if (((m >> k) & 1) === 1) (leq[i] as boolean[])[j] = true;
    });
    let ok = true;
    for (let i = 0; i < n && ok; i++)
      for (let j = i + 1; j < n && ok; j++)
        for (let k = j + 1; k < n && ok; k++)
          if (on(leq[i] ?? [], j) && on(leq[j] ?? [], k) && !on(leq[i] ?? [], k)) ok = false;
    if (ok) out.push(leq);
  }
  return out;
}

/** Phase 2: backtracking over small frames. */
function searchSmall(
  conds: readonly StructCondition[],
  syn: TernarySyntax,
  goal: StructSequent,
  right: Formula,
  opts: { maxPoints: number; maxNodes: number; maxValuations: number },
): FrameSearchResult {
  let nodes = 0;
  let truncated = false;
  let budgetHit = false;

  for (let n = 1; n <= opts.maxPoints; n++) {
    const names = NAMES.slice(0, n);
    const N = n * n * n;
    for (const leq of naturalPosets(n)) {
      // closure of a triple (what plumpness forces in) and its inverse
      const down: number[][] = Array.from({ length: N }, () => []);
      const up: number[][] = Array.from({ length: N }, () => []);
      for (let x = 0; x < n; x++)
        for (let y = 0; y < n; y++)
          for (let z = 0; z < n; z++) {
            const u = relIndex(n, x, y, z);
            for (let x2 = 0; x2 < n; x2++) {
              if (!on(leq[x2] ?? [], x)) continue;
              for (let y2 = 0; y2 < n; y2++) {
                if (!on(leq[y2] ?? [], y)) continue;
                for (let z2 = 0; z2 < n; z2++) {
                  if (!on(leq[z] ?? [], z2)) continue;
                  const t = relIndex(n, x2, y2, z2);
                  (down[u] as number[]).push(t);
                  (up[t] as number[]).push(u);
                }
              }
            }
          }
      const skeleton: TernaryFrame = { names, n, leq, rel: [], t: [] };
      for (const t of upsets(skeleton)) {
        const pruned = (state: Uint8Array): boolean =>
          conds.some((c) =>
            conditionFails(
              n,
              leq,
              t,
              c,
              (x, y, z) => state[relIndex(n, x, y, z)] === 1,
              (x, y, z) => state[relIndex(n, x, y, z)] !== 2,
            ),
          );
        const dfs = (state: Uint8Array, from: number): TernaryCounter | null => {
          if (budgetHit) return null;
          if (++nodes > opts.maxNodes) {
            budgetHit = true;
            return null;
          }
          if (pruned(state)) return null;
          let i = from;
          while (i < N && state[i] !== 0) i++;
          if (i === N) {
            const rel = Array.from(state, (s) => s === 1);
            const fr: TernaryFrame = { names, n, leq, rel, t };
            const r = refuteOnFrame(fr, syn, goal.left, right, opts.maxValuations);
            if (r.kind === 'truncated') truncated = true;
            return r.kind === 'found' ? counterOf(fr, 'search', r.valuation, r.point) : null;
          }
          // «out» first: minimal relations are tried before richer ones
          const outS = state.slice();
          let okOut = true;
          for (const u of up[i] ?? []) {
            if (outS[u] === 1) okOut = false;
            outS[u] = 2;
          }
          if (okOut) {
            const r = dfs(outS, i + 1);
            if (r !== null) return r;
          }
          const inS = state.slice();
          let okIn = true;
          for (const c of down[i] ?? []) {
            if (inS[c] === 2) okIn = false;
            inS[c] = 1;
          }
          return okIn ? dfs(inS, i + 1) : null;
        };
        const found = dfs(new Uint8Array(N), 0);
        if (found !== null)
          return { status: 'refuted', basis: 'soundness-thm-11.20', phase: 'search', counter: found };
        if (budgetHit) return { status: 'unknown', reason: 'budget' };
      }
    }
  }
  return { status: 'unknown', reason: truncated ? 'budget' : 'exhausted' };
}

/**
 * Tries to refute the bunch sequent `goal` in the logic whose structural rules are `rules`.
 * Only «refuted» (not derivable, by soundness) or «unknown» are possible answers.
 */
export function refuteByTernaryFrames(
  rules: readonly RuleSchema[],
  syn: TernarySyntax,
  goal: StructSequent,
  opts: FrameSearchOptions = {},
): FrameSearchResult {
  if (goal.right.kind !== 'leaf')
    throw new TernaryError('The succedent of a bunch sequent is a single formula');
  const right = goal.right.f;
  let conds: StructCondition[];
  try {
    conds = structuralConditions(rules, syn);
  } catch (e) {
    if (e instanceof TernaryError) return { status: 'unknown', reason: 'unsupported', detail: e.message };
    throw e;
  }
  let truncated = false;
  // phase 1: the catalogue
  for (const cf of opts.catalogue ?? []) {
    const fr = makeFrame(cf.spec);
    if (!isFit(fr, conds)) continue;
    const r = refuteOnFrame(fr, syn, goal.left, right, opts.maxValuations);
    if (r.kind === 'found')
      return {
        status: 'refuted',
        basis: 'soundness-thm-11.20',
        phase: 'catalogue',
        counter: counterOf(fr, cf.id, r.valuation, r.point),
      };
    if (r.kind === 'truncated') truncated = true;
  }
  // phase 2: small frames
  const maxPoints = opts.maxPoints ?? 4;
  if (maxPoints <= 0) return { status: 'unknown', reason: truncated ? 'budget' : 'exhausted' };
  const r = searchSmall(conds, syn, goal, right, {
    maxPoints,
    maxNodes: opts.maxNodes ?? 3000,
    maxValuations: opts.maxValuations ?? 20_000,
  });
  return r.status === 'unknown' && truncated ? { status: 'unknown', reason: 'budget' } : r;
}
