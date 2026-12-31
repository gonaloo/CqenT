// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Exhaustive pools of small sequents (formulas given as text) for the calculi tests.

export type Pooled = { readonly left: readonly string[]; readonly right: readonly string[] };

/** Multisets of at most `max` formulas (as sorted index tuples, repetitions allowed). */
function multisets(fs: readonly string[], max: number): string[][] {
  const out: string[][] = [[]];
  const go = (start: number, cur: string[]): void => {
    if (cur.length === max) return;
    for (let i = start; i < fs.length; i++) {
      const next = [...cur, fs[i] as string];
      out.push(next);
      go(i, next);
    }
  };
  go(0, []);
  return out;
}

/** Every sequent `Γ ⇒ Δ` with at most `max` formulas of `fs` on each side. */
export function sequentPool(fs: readonly string[], max = 2): Pooled[] {
  const sides = multisets(fs, max);
  return sides.flatMap((left) => sides.map((right) => ({ left, right })));
}

export const textOf = (s: Pooled): string => `${s.left.join(', ')} ⇒ ${s.right.join(', ')}`;
export const antiTextOf = (s: Pooled): string => `${s.left.join(', ')} ⇏ ${s.right.join(', ')}`;
