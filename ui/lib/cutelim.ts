// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// What the panel «Eliminar Cut» shows: the snapshots of core/transform/cutelim.ts, or the reason why they
// cannot be given. Nothing here builds a proof: every snapshot is a kernel proof made by the core.

import type { Proof } from '../../core/kernel';
import type { Calculus } from '../../core/rules/types';
import { eliminateCuts, isCutFree } from '../../core/transform/cutelim';
import type { ElimStep } from '../../core/transform/cutelim';

export type CutElimView =
  | { readonly kind: 'none' }
  | {
      readonly kind: 'steps';
      readonly done: boolean;
      readonly steps: readonly ElimStep[];
      /** Cases the core could not close (empty when `done`). */
      readonly omitted: readonly string[];
    }
  | { readonly kind: 'unsupported'; readonly message: string };

/** True when the proof uses a Cut rule. */
export const hasCut = (p: Proof): boolean => !isCutFree(p);

/**
 * The elimination of Cut of `proof`, step by step. `none` when it has no Cut; `unsupported` when the core
 * does not handle the calculus or the proof (anything other than two-sided classical LK over multisets).
 */
export function cutElimView(calc: Calculus, proof: Proof): CutElimView {
  if (!hasCut(proof)) return { kind: 'none' };
  try {
    const r = eliminateCuts(calc, proof);
    const last = r.steps[r.steps.length - 1];
    const finished = r.status === 'done' && last !== undefined && isCutFree(last.proof);
    if (r.steps.length <= 1 && !finished) {
      return {
        kind: 'unsupported',
        message: r.omitted[0] ?? 'The elimination did not start',
      };
    }
    return { kind: 'steps', done: finished, steps: r.steps, omitted: r.omitted };
  } catch (e) {
    return { kind: 'unsupported', message: e instanceof Error ? e.message : String(e) };
  }
}

/** Names of the reductions that have a translation; the rest are shown as the core names them. */
export const REDUCTION_KEYS: Readonly<Record<string, string>> = {
  axiom: 'cutelim.red.axiom',
  'identity-left': 'cutelim.red.identityLeft',
  'identity-right': 'cutelim.red.identityRight',
  'push-left': 'cutelim.red.pushLeft',
  'push-right': 'cutelim.red.pushRight',
};
