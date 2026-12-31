// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Helpers of the tests on spaces of valuations (Nmatrices, Schütte tables).

import { expect } from 'vitest';
import type { LogicDoc } from '../../core/definitions/types';
import { objectFormulas, satisfies } from '../../core/meta/satisfy';
import { check } from '../../core/meta/validity';
import type { Counterexample, SemLogic, Valuation } from '../../core/semantics/standard';
import { atLevel, objectLevel } from '../../core/meta/levels';
import type { Matrix } from '../../core/semantics/matrix';
import { legalValuations, valuationKey } from '../../core/semantics/nmatrix';
import type { Sequent } from '../../core/sequents/types';
import { subformulas } from '../../core/syntax/formulas';
import { parseFormula } from '../../core/syntax/parse';
import { obj } from './meta';
import { reg } from './registry';

export { reg };

export type Base = 'atoms' | 'legal' | 'uniform';

/** A semantic logic over `matrix` (id of a registered matrix) with the given standards and space. */
export function semOf(o: {
  readonly matrix: string;
  readonly prem: readonly string[];
  readonly conc: readonly string[];
  readonly base?: Base;
  readonly id?: string;
}): SemLogic {
  const base = o.base ?? 'atoms';
  const doc: LogicDoc = {
    cqent: 1,
    kind: 'logic',
    id: o.id ?? `test-${o.matrix}-${base}`,
    language: { connectives: ['neg', 'and', 'or', 'imp'], constants: [], display: { imp: '⊃' } },
    sequent: { format: 'two-sided', context: 'set' },
    semantics: {
      kind: 'standard',
      matrix: o.matrix,
      standard: { prem: { values: [...o.prem] }, conc: { values: [...o.conc] } },
      valuations: { base },
    },
  };
  const sem = reg.compileDoc(doc).sem;
  if (sem === undefined) throw new Error('no semantics compiled');
  return sem;
}

/** The standard of an inference logic over `matrix` with the same designated values on both sides. */
export const sameSides = (matrix: string, designated: readonly string[], base: Base = 'legal'): SemLogic =>
  semOf({ matrix, prem: designated, conc: designated, base });

/** The matrix a semantic logic evaluates with (its first leaf). */
export function matrixOf(l: SemLogic): Matrix {
  const std = l.std.kind === 'omega' ? l.std.at(0) : l.std;
  const leaf = std.kind === 'pair' ? std.prem : std;
  if (leaf.kind !== 'leaf') throw new Error('not a level-0 standard');
  return leaf.matrix;
}

/** A valuation from `[formula text, value name]` pairs: atoms by name, compounds by their key. */
export function valuationOf(l: SemLogic, entries: readonly (readonly [string, string])[]): Valuation {
  const m = matrixOf(l);
  return new Map(
    entries.map(([text, name]) => {
      const ix = m.domain.indexOf(name);
      if (ix < 0) throw new Error(`value '${name}' is not in ${m.id}`);
      return [valuationKey(parseFormula(text, l.signature)), ix] as const;
    }),
  );
}

const sameMap = (a: Valuation, b: Valuation): boolean =>
  a.size === b.size && [...a].every(([k, x]) => b.get(k) === x);

/** Is `v` a legal valuation (a member of the space) of the subformulas of `o` under `l`? */
export function isLegalFor(l: SemLogic, o: Sequent, v: Valuation): boolean {
  const m = matrixOf(l);
  const uniform = l.space?.base === 'uniform';
  for (const w of legalValuations(m, objectFormulas(o), { uniform })) if (sameMap(w, v)) return true;
  return false;
}

/** Does `v` fail to satisfy the object (a witness against validity)? */
export function refutesObj(l: SemLogic, o: Sequent, v: Valuation): boolean {
  return !satisfies(v, o, atLevel(l.std, objectLevel(o)));
}

/** The counter-valuation `check` finds (local or global notion), or undefined when valid. */
export function counterOf(l: SemLogic, o: Sequent, notion = l.defaultNotion): Valuation | undefined {
  const r = check(l, o, notion);
  if (r.valid) return undefined;
  const ce: Counterexample = r.counterexample;
  if (ce.kind === 'valuation' || ce.kind === 'global') return ce.v;
  throw new Error(`unexpected counterexample '${ce.kind}'`);
}

/** The valuation that gives the value `name` to every subformula of the object. */
export function constantValuation(l: SemLogic, o: Sequent, name: string): Valuation {
  const ix = matrixOf(l).domain.indexOf(name);
  if (ix < 0) throw new Error(`value '${name}' is not in the matrix`);
  return new Map(
    objectFormulas(o)
      .flatMap(subformulas)
      .map((g) => [valuationKey(g), ix] as const),
  );
}

/** `Γ ⇒ Δ` is invalid and `entries` is a legal valuation that refutes it. */
export function expectRefutedBy(l: SemLogic, text: string, entries: readonly (readonly [string, string])[]): void {
  const o = obj(l, text);
  expect(check(l, o).valid, text).toBe(false);
  const w = valuationOf(l, entries);
  expect(isLegalFor(l, o, w), `${text}: witness is legal`).toBe(true);
  expect(refutesObj(l, o, w), `${text}: witness refutes`).toBe(true);
  // and the valuation the checker found is genuine too
  const found = counterOf(l, o);
  // (an `atoms` space gives atoms only: the legality of a valuation of a space is checked on the others)
  const legal = l.space === undefined || (found !== undefined && isLegalFor(l, o, found));
  expect(found !== undefined && legal && refutesObj(l, o, found), text).toBe(true);
}
