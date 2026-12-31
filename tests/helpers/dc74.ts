// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The three-valued matrix of da Costa's refutation of the schemas of Thm. 2 [dC74 p. 499]
// (values 1, 2, 3; designated 1 and 2), written for the tests of P1.5. P1.4 registers the same
// matrix as a definition; this copy only evaluates formulas of the signature of c1.

import type { Formula } from '../../core/syntax/formula';

const NEG = [0, 3, 1, 1]; // NEG[v], values 1..3
const AND = [
  [0, 0, 0, 0],
  [0, 1, 1, 3],
  [0, 1, 1, 3],
  [0, 3, 3, 3],
];
const OR = [
  [0, 0, 0, 0],
  [0, 1, 1, 1],
  [0, 1, 1, 1],
  [0, 1, 1, 3],
];
const IMP = [
  [0, 0, 0, 0],
  [0, 1, 1, 3],
  [0, 1, 1, 3],
  [0, 1, 1, 1],
];

export const designated = (v: number): boolean => v === 1 || v === 2;

/** Value of `f` in the matrix of dC74 Thm. 2 under `v` (atom name -> 1, 2 or 3). */
export function evalNeg(f: Formula, v: Readonly<Record<string, number>>): number {
  switch (f.kind) {
    case 'atom': {
      const x = v[f.name];
      if (x === undefined) throw new Error(`no value for ${f.name}`);
      return x;
    }
    case 'const':
      throw new Error('no constants in this matrix');
    case 'pred':
    case 'quant':
      throw new Error('no predicates in this matrix');
    case 'app': {
      const [a, b] = f.args.map((x) => evalNeg(x, v)) as [number, number | undefined];
      switch (f.op) {
        case 'neg':
          return NEG[a] as number;
        case 'and':
          return (AND[a] as number[])[b as number] as number;
        case 'or':
          return (OR[a] as number[])[b as number] as number;
        case 'imp':
          return (IMP[a] as number[])[b as number] as number;
        default:
          throw new Error(`unknown connective ${f.op}`);
      }
    }
  }
}
