// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Standards of any level and the operations on them (numbering of [PD23 ch. 2], decision D9):
// an inference is a level-0 object; `Π ⇒ₙ Σ` has elements of level n-1; `pair(leaf, leaf)` is
// the standard of a level-0 logic and a logic of level n is a tree of depth n+1.

import type { Sequent } from '../sequents/types';
import { pairStd, stdLevel } from '../semantics/standard';
import type { Std, StdSpec } from '../semantics/standard';

export class LevelError extends Error {}

/**
 * Level of an object: an inference (or an anti-inference, V21) is 0, `Π ⇒ₙ Σ` is n. Only two-sided, anti and
 * meta objects.
 */
export function objectLevel(obj: Sequent): number {
  if (obj.fmt === 'two' || obj.fmt === 'anti') return 0;
  if (obj.fmt === 'meta') return obj.level;
  throw new LevelError(`A '${obj.fmt}' sequent is not a semantic object`);
}

/** `(L₁/L₂)* = L₂/L₁` [PD23 Def. 4.1.4]. Leaves keep their own scheme (D19). */
export function star(s: Std): Std {
  if (s.kind !== 'pair') throw new LevelError('The star of a bare leaf is undefined');
  return pairStd(s.conc, s.prem);
}

/** Raise a logic one level: its standard is used for premises and conclusions [PD23 p. 17]. */
export function elevate(s: Std): Std {
  return pairStd(s, s);
}

/** Lower a logic one level: the conclusion standard evaluates the objects below [PD23 p. 17]. */
export function lower(s: Std): Std {
  if (s.kind !== 'pair' || s.conc.kind !== 'pair') {
    throw new LevelError('Cannot lower a level-0 standard');
  }
  return s.conc;
}

/** The standard that evaluates an object of level `n` according to `spec`. */
export function atLevel(spec: StdSpec, n: number): Std {
  if (!Number.isInteger(n) || n < 0) throw new LevelError(`Invalid level ${n}`);
  if (spec.kind === 'omega') return spec.at(n);
  let s: Std = spec;
  let cur = stdLevel(s);
  while (cur < n) {
    s = elevate(s);
    cur++;
  }
  while (cur > n) {
    s = lower(s);
    cur--;
  }
  return s;
}

/** Level of the logic a `StdSpec` denotes (for `omega`, undefined: it has every level). */
export function specLevel(spec: StdSpec): number | undefined {
  return spec.kind === 'omega' ? undefined : stdLevel(spec);
}

/**
 * The star hierarchy: `L₀ = level0`, `L₁ = level1` (default `L₀* / L₀`), and
 * `Lₙ = Lₙ₋₁* / Lₙ₋₁` for n ≥ 2 [PD23 Defs. 4.1.5, 4.2.1, 5.2.4, 6.6, 6.7]. Memoised.
 */
export function hierarchy(level0: Std, level1?: Std): (n: number) => Std {
  const memo: Std[] = [level0];
  return (n: number): Std => {
    if (!Number.isInteger(n) || n < 0) throw new LevelError(`Invalid level ${n}`);
    for (let k = memo.length; k <= n; k++) {
      const prev = memo[k - 1];
      if (prev === undefined) throw new LevelError('Broken hierarchy');
      memo.push(k === 1 && level1 !== undefined ? level1 : pairStd(star(prev), prev));
    }
    const s = memo[n];
    if (s === undefined) throw new LevelError('Broken hierarchy');
    return s;
  };
}

/**
 * `X_ω` [PD23 Defs. 4.1.9, 4.2.4, 5.2.7, 6.11]: an object of level m is evaluated by `X_m`.
 * (An object of level 0 is evaluated by `X_0`.)
 */
export function omega(h: (n: number) => Std): StdSpec {
  return { kind: 'omega', at: h };
}
