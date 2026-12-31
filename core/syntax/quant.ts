// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Variables, substitution and alpha-equivalence of first-order formulas (R7.2).
// All functions are pure. A quotation is transparent: its variables count as free variables
// and are substituted (consistent with the alpha-canonical key of `formulaKey`).

import type { Formula, Term } from './formula';
import { variableBase } from './signature';

/** Free variables of a term. */
export function freeVarsTerm(t: Term): ReadonlySet<string> {
  const out = new Set<string>();
  termVars(t, new Set(), out);
  return out;
}

/** Free variables of a formula (the variables of `quant` binders are removed in their scope). */
export function freeVars(f: Formula): ReadonlySet<string> {
  const out = new Set<string>();
  formulaVars(f, new Set(), out);
  return out;
}

/** Free variables of a formula or a term. */
export function freeVarsOf(x: Formula | Term): ReadonlySet<string> {
  return isTermKind(x) ? freeVarsTerm(x) : freeVars(x);
}

const isTermKind = (x: Formula | Term): x is Term =>
  x.kind === 'name' || x.kind === 'quote' || x.kind === 'var' || x.kind === 'fn';

function termVars(t: Term, bound: ReadonlySet<string>, out: Set<string>): void {
  switch (t.kind) {
    case 'name':
      return;
    case 'var':
      if (!bound.has(t.name)) out.add(t.name);
      return;
    case 'fn':
      t.args.forEach((a) => termVars(a, bound, out));
      return;
    case 'quote':
      formulaVars(t.body, bound, out);
  }
}

function formulaVars(f: Formula, bound: ReadonlySet<string>, out: Set<string>): void {
  switch (f.kind) {
    case 'atom':
    case 'const':
      return;
    case 'app':
      f.args.forEach((a) => formulaVars(a, bound, out));
      return;
    case 'pred':
      f.args.forEach((t) => termVars(t, bound, out));
      return;
    case 'quant':
      formulaVars(f.body, new Set(bound).add(f.v), out);
  }
}

/** Has no free variables. */
export const isClosed = (f: Formula): boolean => freeVars(f).size === 0;

/**
 * The first of `x′, x1, x2, …` (x the base of `v`) not in `avoid`. The result is only a valid
 * variable of a signature when it declares `indexed` variables.
 */
export function freshVariable(v: string, avoid: ReadonlySet<string>): string {
  const base = variableBase(v);
  const first = `${base}′`;
  if (!avoid.has(first)) return first;
  for (let i = 1; ; i++) {
    const c = `${base}${i}`;
    if (!avoid.has(c)) return c;
  }
}

/** `u[t/x]`: replace the variable `x` by the term `t` (terms have no binders). */
export function substTerm(u: Term, x: string, t: Term): Term {
  switch (u.kind) {
    case 'name':
      return u;
    case 'var':
      return u.name === x ? t : u;
    case 'fn':
      return { kind: 'fn', op: u.op, args: u.args.map((a) => substTerm(a, x, t)) };
    case 'quote':
      return { kind: 'quote', body: substFormula(u.body, x, t) };
  }
}

/**
 * `f[t/x]`, capture-avoiding: when `t` has a free variable that a binder of `f` would capture,
 * that binder is renamed to the first `v′, v1, v2, …` free in `t` and in the body.
 */
export function substFormula(f: Formula, x: string, t: Term): Formula {
  switch (f.kind) {
    case 'atom':
    case 'const':
      return f;
    case 'app':
      return { kind: 'app', op: f.op, args: f.args.map((a) => substFormula(a, x, t)) };
    case 'pred':
      return { kind: 'pred', op: f.op, args: f.args.map((a) => substTerm(a, x, t)) };
    case 'quant': {
      if (f.v === x) return f;
      const bodyVars = freeVars(f.body);
      if (!bodyVars.has(x)) return f;
      const tVars = freeVarsTerm(t);
      if (!tVars.has(f.v)) return { ...f, body: substFormula(f.body, x, t) };
      const w = freshVariable(f.v, new Set([...tVars, ...bodyVars, x]));
      const renamed = substFormula(f.body, f.v, { kind: 'var', name: w });
      return { kind: 'quant', q: f.q, v: w, body: substFormula(renamed, x, t) };
    }
  }
}

type Levels = ReadonlyMap<string, number>;

function eqTerm(a: Term, b: Term, la: Levels, lb: Levels): boolean {
  switch (a.kind) {
    case 'name':
      return b.kind === 'name' && a.id === b.id;
    case 'quote':
      return b.kind === 'quote' && eqFormula(a.body, b.body, la, lb);
    case 'var': {
      if (b.kind !== 'var') return false;
      const x = la.get(a.name);
      const y = lb.get(b.name);
      return x === undefined && y === undefined ? a.name === b.name : x === y;
    }
    case 'fn':
      return (
        b.kind === 'fn' &&
        a.op === b.op &&
        a.args.length === b.args.length &&
        a.args.every((s, i) => eqTerm(s, b.args[i] as Term, la, lb))
      );
  }
}

function eqFormula(a: Formula, b: Formula, la: Levels, lb: Levels): boolean {
  switch (a.kind) {
    case 'atom':
      return b.kind === 'atom' && a.name === b.name;
    case 'const':
      return b.kind === 'const' && a.id === b.id;
    case 'app':
      return (
        b.kind === 'app' &&
        a.op === b.op &&
        a.args.length === b.args.length &&
        a.args.every((s, i) => eqFormula(s, b.args[i] as Formula, la, lb))
      );
    case 'pred':
      return (
        b.kind === 'pred' &&
        a.op === b.op &&
        a.args.length === b.args.length &&
        a.args.every((s, i) => eqTerm(s, b.args[i] as Term, la, lb))
      );
    case 'quant': {
      if (b.kind !== 'quant' || a.q !== b.q) return false;
      const level = la.size === 0 && lb.size === 0 ? 0 : Math.max(maxLevel(la), maxLevel(lb)) + 1;
      return eqFormula(
        a.body,
        b.body,
        new Map(la).set(a.v, level),
        new Map(lb).set(b.v, level),
      );
    }
  }
}

const maxLevel = (m: Levels): number => Math.max(-1, ...m.values());

/** Alpha-equivalence, by a direct structural comparison (independent of `formulaKey`). */
export function alphaEq(a: Formula, b: Formula): boolean {
  return eqFormula(a, b, new Map(), new Map());
}
