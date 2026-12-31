// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import type { Formula, Term } from '../syntax/formula';
import { atomChoices, tableIndex as cellIndex } from './matrix';
import type { Matrix, ValueIx } from './matrix';
import { freeVars } from '../syntax/quant';

/**
 * Finite-domain semantics for first order (R7.1, R7.2, R7.3, R13.1) and a bounded countermodel
 * enumerator. Pure; not part of the trusted kernel.
 *
 * The default reading is classical. A many-valued reading (`FOReading`) evaluates the connectives
 * with a deterministic matrix and folds its quantifier operations over the domain.
 *
 * The classical reading reads `neg`, `and`, `or`, `imp`, `aimp`, the constants `top` and `bot`, and the quantifiers
 * `forall` and `exists`; anything else raises `FOError`. Domains are non-empty (|D| >= 1, R7.1(3)).
 *
 * The enumerator can only REFUTE: its answer is a countermodel or "none up to |D| = k" (or
 * "limit"). It never says "valid": absence of a finite countermodel proves nothing.
 */

export class FOError extends Error {
  constructor(message: string) {
    super(message);
    this.name = 'FOError';
  }
}

/**
 * A finite structure with domain {0, …, size-1}. Tables are row-major: the value at arguments
 * (d1, …, dn) is at index d1·size^(n-1) + … + dn. A constant is a function of arity 0 (`[c]`).
 * A predicate (or a propositional atom, arity 0) holds 0 or 1 in the classical reading, and an
 * index of the domain of the matrix under an `FOReading`.
 */
export type FOModel = {
  readonly size: number;
  readonly funs: ReadonlyMap<string, readonly number[]>;
  readonly preds: ReadonlyMap<string, readonly number[]>;
};

/** Values of the free variables. */
export type Assignment = ReadonlyMap<string, number>;

const tableIndex = (size: number, args: readonly number[]): number =>
  args.reduce((acc, d) => acc * size + d, 0);

/** Denotation of a term. Names and quotations have none in first order. */
export function evalTerm(m: FOModel, t: Term, a: Assignment): number {
  switch (t.kind) {
    case 'var': {
      const d = a.get(t.name);
      if (d === undefined) throw new FOError(`Variable '${t.name}' has no value`);
      return d;
    }
    case 'fn': {
      const table = m.funs.get(t.op);
      if (table === undefined) throw new FOError(`Function '${t.op}' is not interpreted`);
      const v = table[tableIndex(m.size, t.args.map((s) => evalTerm(m, s, a)))];
      if (v === undefined) throw new FOError(`Function '${t.op}' has an incomplete table`);
      return v;
    }
    case 'name':
    case 'quote':
      throw new FOError(`Term of kind '${t.kind}' has no first-order reading`);
  }
}

/** Truth value of `f` in `m` under the assignment `a` (free variables of `f` must be assigned). */
export function evalFO(m: FOModel, f: Formula, a: Assignment): boolean {
  switch (f.kind) {
    case 'atom': {
      const v = m.preds.get(f.name)?.[0];
      if (v === undefined) throw new FOError(`Atom '${f.name}' is not interpreted`);
      return v === 1;
    }
    case 'const':
      if (f.id === 'top') return true;
      if (f.id === 'bot') return false;
      throw new FOError(`Unsupported constant '${f.id}'`);
    case 'pred': {
      const table = m.preds.get(f.op);
      if (table === undefined) throw new FOError(`Predicate '${f.op}' is not interpreted`);
      const v = table[tableIndex(m.size, f.args.map((t) => evalTerm(m, t, a)))];
      if (v === undefined) throw new FOError(`Predicate '${f.op}' has an incomplete table`);
      return v === 1;
    }
    case 'quant': {
      if (f.q !== 'forall' && f.q !== 'exists') throw new FOError(`Unsupported quantifier '${f.q}'`);
      const holds = (d: number): boolean => evalFO(m, f.body, new Map(a).set(f.v, d));
      for (let d = 0; d < m.size; d++) {
        const r = holds(d);
        if (f.q === 'forall' && !r) return false;
        if (f.q === 'exists' && r) return true;
      }
      return f.q === 'forall';
    }
    case 'app': {
      const [x, y] = f.args;
      if (f.op === 'neg' && x !== undefined) return !evalFO(m, x, a);
      if (x !== undefined && y !== undefined) {
        if (f.op === 'and') return evalFO(m, x, a) && evalFO(m, y, a);
        if (f.op === 'or') return evalFO(m, x, a) || evalFO(m, y, a);
        if (f.op === 'imp' || f.op === 'aimp') return !evalFO(m, x, a) || evalFO(m, y, a);
      }
      throw new FOError(`Unsupported connective '${f.op}'`);
    }
  }
}

/** A many-valued reading of first order: a matrix, a mixed standard and the quantifiers. */
export type FOReading = {
  readonly matrix: Matrix;
  readonly premDesignated: ReadonlySet<ValueIx>;
  readonly concDesignated: ReadonlySet<ValueIx>;
  /** Quantifier id -> binary operation of the matrix whose fold over the domain reads it. */
  readonly quantifiers: ReadonlyMap<string, string>;
};

function applyOp(matrix: Matrix, op: string, args: readonly ValueIx[]): ValueIx {
  const table = matrix.ops.get(op);
  if (table === undefined || table.arity !== args.length) {
    throw new FOError(`Matrix '${matrix.id}' has no operation '${op}' of arity ${args.length}`);
  }
  if (table.kind !== 'det') throw new FOError(`Operation '${op}' is non-deterministic`);
  const v = table.out[cellIndex(args, matrix.domain.length)];
  if (v === undefined) throw new FOError(`Operation '${op}' has an incomplete table`);
  return v;
}

/** Value (index of the matrix domain) of `f` in `m` under `reading` and the assignment `a`. */
export function evalFOIn(m: FOModel, reading: FOReading, f: Formula, a: Assignment): ValueIx {
  switch (f.kind) {
    case 'atom': {
      const v = m.preds.get(f.name)?.[0];
      if (v === undefined) throw new FOError(`Atom '${f.name}' is not interpreted`);
      return v;
    }
    case 'const': {
      const v = reading.matrix.constants.get(f.id);
      if (v === undefined) throw new FOError(`Unsupported constant '${f.id}'`);
      return v;
    }
    case 'pred': {
      const table = m.preds.get(f.op);
      if (table === undefined) throw new FOError(`Predicate '${f.op}' is not interpreted`);
      const v = table[tableIndex(m.size, f.args.map((t) => evalTerm(m, t, a)))];
      if (v === undefined) throw new FOError(`Predicate '${f.op}' has an incomplete table`);
      return v;
    }
    case 'quant': {
      const op = reading.quantifiers.get(f.q);
      if (op === undefined) throw new FOError(`Unsupported quantifier '${f.q}'`);
      const at = (d: number): ValueIx => evalFOIn(m, reading, f.body, new Map(a).set(f.v, d));
      // Domains are non-empty (R7.1(3)), so the fold starts at the first element.
      let v = at(0);
      for (let d = 1; d < m.size; d++) v = applyOp(reading.matrix, op, [v, at(d)]);
      return v;
    }
    case 'app':
      return applyOp(
        reading.matrix,
        f.op,
        f.args.map((g) => evalFOIn(m, reading, g, a)),
      );
  }
}

/** The two-sided sequent `left ⇒ right` (the sides are lists of formulas). */
export type FOSequent = { readonly left: readonly Formula[]; readonly right: readonly Formula[] };

/** Free variables of the sequent, sorted. */
export function sequentVars(s: FOSequent): readonly string[] {
  const out = new Set<string>();
  for (const f of [...s.left, ...s.right]) for (const v of freeVars(f)) out.add(v);
  return [...out].sort();
}

/**
 * Is `left ⇒ right` valid in `m` for ALL values of its free variables (universal reading)?
 * Returns the first falsifying assignment, or `null` when the sequent holds.
 */
export function falsifyingAssignment(
  m: FOModel,
  s: FOSequent,
  reading?: FOReading,
): Assignment | null {
  const vars = sequentVars(s);
  const a = new Map<string, number>();
  const holds = (f: Formula, side: 'premDesignated' | 'concDesignated'): boolean =>
    reading === undefined ? evalFO(m, f, a) : reading[side].has(evalFOIn(m, reading, f, a));
  const go = (i: number): Assignment | null => {
    if (i === vars.length) {
      const premises = s.left.every((f) => holds(f, 'premDesignated'));
      return premises && !s.right.some((f) => holds(f, 'concDesignated')) ? new Map(a) : null;
    }
    for (let d = 0; d < m.size; d++) {
      a.set(vars[i] as string, d);
      const r = go(i + 1);
      if (r !== null) return r;
    }
    a.delete(vars[i] as string);
    return null;
  };
  return go(0);
}

/** Does `m` satisfy the sequent (for every assignment)? */
export const holdsInModel = (m: FOModel, s: FOSequent, reading?: FOReading): boolean =>
  falsifyingAssignment(m, s, reading) === null;

/** Symbols of the sequent with their arities (propositional atoms have arity 0). */
export type FOSymbols = {
  readonly funs: ReadonlyMap<string, number>;
  readonly preds: ReadonlyMap<string, number>;
};

function termSymbols(t: Term, funs: Map<string, number>): void {
  if (t.kind === 'fn') {
    funs.set(t.op, t.args.length);
    t.args.forEach((s) => termSymbols(s, funs));
  } else if (t.kind === 'name' || t.kind === 'quote') {
    throw new FOError(`Term of kind '${t.kind}' has no first-order reading`);
  }
}

function formulaSymbols(f: Formula, s: { funs: Map<string, number>; preds: Map<string, number> }) {
  switch (f.kind) {
    case 'atom':
      s.preds.set(f.name, 0);
      return;
    case 'const':
      return;
    case 'pred':
      s.preds.set(f.op, f.args.length);
      f.args.forEach((t) => termSymbols(t, s.funs));
      return;
    case 'app':
      f.args.forEach((g) => formulaSymbols(g, s));
      return;
    case 'quant':
      formulaSymbols(f.body, s);
  }
}

/** Function and predicate symbols that occur in the sequent. */
export function sequentSymbols(s: FOSequent): FOSymbols {
  const acc = { funs: new Map<string, number>(), preds: new Map<string, number>() };
  for (const f of [...s.left, ...s.right]) formulaSymbols(f, acc);
  return acc;
}

/** Default work cap: structures examined over all sizes. */
export const DEFAULT_MAX_MODELS = 200_000;

export type RefuteOptions = {
  /** Largest domain size to try (≥ 1). */
  readonly maxSize: number;
  /** Cap on the total number of structures examined (default `DEFAULT_MAX_MODELS`). */
  readonly maxModels?: number;
  /** Many-valued reading; without it the search is classical. */
  readonly reading?: FOReading;
};

/**
 * Outcome of the bounded search. There is deliberately no "valid" outcome:
 * `none` means only "no countermodel with |D| ≤ upTo", which proves nothing about derivability.
 */
export type FOResult =
  | { readonly kind: 'counter'; readonly model: FOModel; readonly assignment: Assignment }
  | { readonly kind: 'none'; readonly upTo: number; readonly examined: number }
  | { readonly kind: 'limit'; readonly size: number; readonly examined: number };

type Slot = {
  readonly isFun: boolean;
  readonly name: string;
  readonly len: number;
  /** Values a cell of the table may take. */
  readonly values: readonly number[];
};

/**
 * Search for a finite structure with |D| = 1, …, `maxSize` in which `s` fails (some assignment
 * of its free variables makes every premise true and every conclusion false). Sizes are tried
 * in increasing order, so a counter-model returned is of the least size. If the next size would
 * exceed `maxModels` structures, the answer is `limit` (before examining it).
 */
export function refuteFO(s: FOSequent, opts: RefuteOptions): FOResult {
  if (!Number.isInteger(opts.maxSize) || opts.maxSize < 1) {
    throw new FOError('maxSize must be an integer ≥ 1');
  }
  const cap = opts.maxModels ?? DEFAULT_MAX_MODELS;
  const syms = sequentSymbols(s);
  const { reading } = opts;
  const predValues = (name: string): readonly number[] =>
    reading === undefined ? [0, 1] : atomChoices(reading.matrix, name);
  let examined = 0;
  for (let size = 1; size <= opts.maxSize; size++) {
    const slots: Slot[] = [
      ...[...syms.funs].sort().map(([name, n]) => ({
        isFun: true,
        name,
        len: size ** n,
        values: Array.from({ length: size }, (_, d) => d),
      })),
      ...[...syms.preds].sort().map(([name, n]) => ({
        isFun: false,
        name,
        len: size ** n,
        values: predValues(name),
      })),
    ];
    // Number of structures of this size: product of |values|^len (computed with a cap, no overflow).
    let count = 1;
    for (const sl of slots) {
      count *= sl.values.length ** sl.len;
      if (count > cap - examined) return { kind: 'limit', size, examined };
    }
    // Odometer over all tables (each cell holds a position in the slot's `values`).
    const tables = slots.map((sl) => new Array<number>(sl.len).fill(0));
    for (let k = 0; k < count; k++) {
      const funs = new Map<string, readonly number[]>();
      const preds = new Map<string, readonly number[]>();
      slots.forEach((sl, i) => {
        (sl.isFun ? funs : preds).set(
          sl.name,
          (tables[i] as number[]).map((j) => sl.values[j] as number),
        );
      });
      const model: FOModel = { size, funs, preds };
      examined++;
      const assignment = falsifyingAssignment(model, s, reading);
      if (assignment !== null) return { kind: 'counter', model, assignment };
      // advance
      for (let i = 0; i < slots.length; i++) {
        const t = tables[i] as number[];
        const base = (slots[i] as Slot).values.length;
        let j = 0;
        while (j < t.length && (t[j] as number) === base - 1) t[j++] = 0;
        if (j < t.length) {
          t[j] = (t[j] as number) + 1;
          break;
        }
      }
    }
  }
  return { kind: 'none', upTo: opts.maxSize, examined };
}
