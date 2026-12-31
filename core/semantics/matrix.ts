// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

export type ValueIx = number; // index into `domain`

/** Operation table, row-major: the first argument is the most significant index. */
export type OpTable =
  | { readonly kind: 'det'; readonly arity: number; readonly out: readonly ValueIx[] }
  | {
      readonly kind: 'nondet';
      readonly arity: number;
      readonly out: readonly (readonly ValueIx[])[];
    };

/**
 * Restriction of the values atoms may take (for matrices whose domain has values that only
 * compound formulas reach, or atoms of different classes). The first class whose prefix and
 * suffix the atom name has wins; then `default`; then the whole domain.
 */
export type AtomValues = {
  readonly default?: readonly ValueIx[];
  readonly classes: readonly {
    readonly prefix?: string;
    readonly suffix?: string;
    readonly values: readonly ValueIx[];
  }[];
};

export type Matrix = {
  readonly id: string;
  /** Value names, in ascending numeric order (0 < ½ < 1). */
  readonly domain: readonly string[];
  readonly constants: ReadonlyMap<string, ValueIx>;
  readonly ops: ReadonlyMap<string, OpTable>;
  readonly atomValues?: AtomValues;
};

/** Values the atom `name` may take under `m` (ascending); the whole domain when unrestricted. */
export function atomChoices(m: Matrix, name: string): readonly ValueIx[] {
  const av = m.atomValues;
  if (av !== undefined) {
    const hit = av.classes.find(
      (c) =>
        (c.prefix === undefined || name.startsWith(c.prefix)) &&
        (c.suffix === undefined || name.endsWith(c.suffix)),
    );
    if (hit !== undefined) return hit.values;
    if (av.default !== undefined) return av.default;
  }
  return Array.from({ length: m.domain.length }, (_, i) => i);
}

/** Does every operation of `m` have exactly one output per cell (an ordinary matrix)? */
export function isDeterministic(m: Matrix): boolean {
  return [...m.ops.values()].every((t) => t.kind === 'det');
}

/** Row-major position of an argument tuple. */
export function tableIndex(args: readonly ValueIx[], size: number): number {
  let ix = 0;
  for (const a of args) ix = ix * size + a;
  return ix;
}
