// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import type { Formula, FormulaPat, Term, TermPat } from './formula';
import type { Signature } from './signature';
import { substFormula } from './quant';
import { isVariable } from './signature';

export class FormulaError extends Error {}

const keyCache = new WeakMap<object, string>();

/**
 * Environment of the alpha-canonical key: the enclosing binders, numbered from the root
 * (`depth` is the number of enclosing binders; a bound variable is keyed by its binder's level).
 */
type KeyEnv = { readonly bound: ReadonlyMap<string, number>; readonly depth: number };
const ROOT: KeyEnv = { bound: new Map(), depth: 0 };

function termKeyIn(t: Term, env: KeyEnv): string {
  switch (t.kind) {
    case 'name':
      return `$${JSON.stringify(t.id)}`;
    case 'quote':
      return `⌜${keyIn(t.body, env)}⌝`;
    case 'var': {
      const lvl = env.bound.get(t.name);
      return lvl === undefined ? `?${JSON.stringify(t.name)}` : `%${lvl}`;
    }
    case 'fn':
      return `ƒ${JSON.stringify(t.op)}(${t.args.map((a) => termKeyIn(a, env)).join(',')})`;
  }
}

/** Canonical, injective string key of a term (free variables by name). */
export function termKey(t: Term): string {
  return termKeyIn(t, ROOT);
}

/**
 * Canonical, injective string key of a formula (used for ordering and equality). It is
 * alpha-canonical: bound variables are keyed by the level of their binder, so two formulas have
 * the same key iff they are alpha-equivalent (R7.2, R7.3).
 */
export function formulaKey(f: Formula): string {
  return keyIn(f, ROOT);
}

function keyIn(f: Formula, env: KeyEnv): string {
  const cacheable = env.depth === 0;
  if (cacheable) {
    const hit = keyCache.get(f);
    if (hit !== undefined) return hit;
  }
  let k: string;
  switch (f.kind) {
    case 'atom':
      k = JSON.stringify(f.name);
      break;
    case 'const':
      k = `#${f.id}`;
      break;
    case 'app':
      k = `${f.op}(${f.args.map((a) => keyIn(a, env)).join(',')})`;
      break;
    case 'pred':
      k = `@${f.op}(${f.args.map((t) => termKeyIn(t, env)).join(',')})`;
      break;
    case 'quant': {
      const bound = new Map(env.bound).set(f.v, env.depth);
      k = `${f.q}%${env.depth}[${keyIn(f.body, { bound, depth: env.depth + 1 })}]`;
      break;
    }
  }
  if (cacheable) keyCache.set(f, k);
  return k;
}

export function compareFormulas(a: Formula, b: Formula): number {
  const ka = formulaKey(a);
  const kb = formulaKey(b);
  return ka < kb ? -1 : ka > kb ? 1 : 0;
}

export function equalFormulas(a: Formula, b: Formula): boolean {
  return a === b || formulaKey(a) === formulaKey(b);
}

/** Sorted, duplicate-free atom names (also those inside quotations). */
export function atoms(f: Formula): string[] {
  const out = new Set<string>();
  const goT = (t: Term): void => {
    if (t.kind === 'quote') go(t.body);
    else if (t.kind === 'fn') t.args.forEach(goT);
  };
  const go = (g: Formula): void => {
    if (g.kind === 'atom') out.add(g.name);
    else if (g.kind === 'app') g.args.forEach(go);
    else if (g.kind === 'quant') go(g.body);
    else if (g.kind === 'pred') g.args.forEach(goT);
  };
  go(f);
  return [...out].sort();
}

/** All subformulas, including the formula itself and the bodies of quotations (no duplicates). */
export function subformulas(f: Formula): Formula[] {
  const seen = new Map<string, Formula>();
  const goT = (t: Term): void => {
    if (t.kind === 'quote') go(t.body);
    else if (t.kind === 'fn') t.args.forEach(goT);
  };
  const go = (g: Formula): void => {
    const k = formulaKey(g);
    if (seen.has(k)) return;
    seen.set(k, g);
    if (g.kind === 'app') g.args.forEach(go);
    else if (g.kind === 'quant') go(g.body);
    else if (g.kind === 'pred') g.args.forEach(goT);
  };
  go(f);
  return [...seen.values()];
}

export function depth(f: Formula): number {
  if (f.kind === 'quant') return 1 + depth(f.body);
  return f.kind === 'app' ? 1 + Math.max(0, ...f.args.map(depth)) : 0;
}

/** The denotation of a term: τ(n) for a name, the body for a quotation. */
export function denotation(t: Term, sig: Signature): Formula {
  if (t.kind === 'quote') return t.body;
  if (t.kind !== 'name') throw new FormulaError('Only names and quotations denote a formula');
  const d = sig.names.get(t.id);
  if (d === undefined) throw new FormulaError(`Unknown name '${t.id}'`);
  return d;
}

/** Throws unless `f` is well formed over `sig` (known symbols, right arities, declared names). */
export function checkFormula(f: Formula, sig: Signature): void {
  switch (f.kind) {
    case 'atom':
      return;
    case 'const': {
      const d = sig.connectives.get(f.id);
      if (d === undefined || d.arity !== 0) throw new FormulaError(`Unknown constant '${f.id}'`);
      return;
    }
    case 'app': {
      const d = sig.connectives.get(f.op);
      if (d === undefined) throw new FormulaError(`Unknown connective '${f.op}'`);
      if (d.arity !== f.args.length) {
        throw new FormulaError(`Connective '${f.op}' has arity ${d.arity}, got ${f.args.length}`);
      }
      f.args.forEach((a) => checkFormula(a, sig));
      return;
    }
    case 'pred': {
      const d = sig.predicates.get(f.op);
      if (d === undefined) throw new FormulaError(`Unknown predicate '${f.op}'`);
      if (d.arity !== f.args.length) {
        throw new FormulaError(`Predicate '${f.op}' has arity ${d.arity}, got ${f.args.length}`);
      }
      f.args.forEach((t) => checkTerm(t, sig));
      return;
    }
    case 'quant': {
      const d = sig.connectives.get(f.q);
      if (d === undefined || d.binder !== true) {
        throw new FormulaError(`Unknown quantifier '${f.q}'`);
      }
      if (!isVariable(sig, f.v)) throw new FormulaError(`Unknown variable '${f.v}'`);
      checkFormula(f.body, sig);
    }
  }
}

/** Throws unless the term is well formed over `sig` (declared names, variables, functions). */
export function checkTerm(t: Term, sig: Signature): void {
  switch (t.kind) {
    case 'name':
      if (!sig.names.has(t.id)) throw new FormulaError(`Unknown name '${t.id}'`);
      return;
    case 'quote':
      checkFormula(t.body, sig);
      return;
    case 'var':
      if (!isVariable(sig, t.name)) throw new FormulaError(`Unknown variable '${t.name}'`);
      return;
    case 'fn': {
      const n = sig.functions.get(t.op);
      if (n === undefined) throw new FormulaError(`Unknown function symbol '${t.op}'`);
      if (n !== t.args.length) {
        throw new FormulaError(`Function '${t.op}' has arity ${n}, got ${t.args.length}`);
      }
      t.args.forEach((a) => checkTerm(a, sig));
    }
  }
}

/** A^⊥ in negative normal form, using `sig.duals` and `sig.atomNegation`. */
export function dualize(f: Formula, sig: Signature): Formula {
  const neg = sig.atomNegation;
  switch (f.kind) {
    case 'atom':
      if (neg === undefined) throw new FormulaError('Signature has no atom negation');
      return { kind: 'app', op: neg, args: [f] };
    case 'const': {
      const d = sig.duals?.get(f.id);
      if (d === undefined) throw new FormulaError(`No dual for constant '${f.id}'`);
      return { kind: 'const', id: d };
    }
    case 'pred':
      throw new FormulaError(`No dual for predicate '${f.op}'`);
    case 'quant': {
      const d = sig.duals?.get(f.q);
      if (d === undefined) throw new FormulaError(`No dual for quantifier '${f.q}'`);
      return { kind: 'quant', q: d, v: f.v, body: dualize(f.body, sig) };
    }
    case 'app': {
      if (neg !== undefined && f.op === neg) {
        const inner = f.args[0];
        if (inner === undefined) throw new FormulaError('Malformed atom negation');
        return inner;
      }
      const d = sig.duals?.get(f.op);
      if (d === undefined) throw new FormulaError(`No dual for connective '${f.op}'`);
      return { kind: 'app', op: d, args: f.args.map((a) => dualize(a, sig)) };
    }
  }
}

/**
 * Replace metavariables of a pattern using `lookup` (formulas) and `lookupTerm` (terms);
 * `dual` and `den` nodes are evaluated.
 */
export function instFormulaPat(
  pat: FormulaPat,
  lookup: (name: string) => Formula,
  sig: Signature,
  lookupTerm: (name: string) => Term = (n) => {
    throw new FormulaError(`Unbound term variable '${n}'`);
  },
  lookupVar: (name: string) => string | undefined = () => undefined,
): Formula {
  const inst = (p: FormulaPat): Formula => instFormulaPat(p, lookup, sig, lookupTerm, lookupVar);
  const boundVar = (name: string): string => {
    const b = lookupVar(name);
    if (b === undefined) throw new FormulaError(`Unbound bound-variable metavariable '${name}'`);
    return b;
  };
  const instTerm = (t: TermPat): Term => {
    switch (t.kind) {
      case 'name':
        return t;
      case 'quote':
        return { kind: 'quote', body: inst(t.body) };
      case 'tvar':
        return lookupTerm(t.name);
      case 'var': {
        // a variable named like a bound-variable metavariable refers to its binding
        const b = lookupVar(t.name);
        return b === undefined ? t : { kind: 'var', name: b };
      }
      case 'fn':
        return { kind: 'fn', op: t.op, args: t.args.map(instTerm) };
    }
  };
  switch (pat.kind) {
    case 'atom':
      return { kind: 'atom', name: pat.name };
    case 'const':
      return { kind: 'const', id: pat.id };
    case 'fvar':
      return lookup(pat.name);
    case 'dual':
      return dualize(inst(pat.arg), sig);
    case 'app':
      return { kind: 'app', op: pat.op, args: pat.args.map(inst) };
    case 'pred':
      return { kind: 'pred', op: pat.op, args: pat.args.map(instTerm) };
    case 'den':
      return denotation(instTerm(pat.term), sig);
    case 'quant':
      return { kind: 'quant', q: pat.q, v: pat.v, body: inst(pat.body) };
    case 'qpat':
      return { kind: 'quant', q: pat.q, v: boundVar(pat.v), body: inst(pat.body) };
    case 'subst':
      return substFormula(inst(pat.body), boundVar(pat.v), instTerm(pat.term));
  }
}

/** Substitute metavariables of a pattern by other patterns (abbreviation expansion). */
export function substFormulaPat(pat: FormulaPat, env: ReadonlyMap<string, FormulaPat>): FormulaPat {
  const substTerm = (t: TermPat): TermPat => {
    if (t.kind === 'quote') return { kind: 'quote', body: substFormulaPat(t.body, env) };
    if (t.kind === 'fn') return { kind: 'fn', op: t.op, args: t.args.map(substTerm) };
    return t;
  };
  switch (pat.kind) {
    case 'atom':
    case 'const':
      return pat;
    case 'fvar':
      return env.get(pat.name) ?? pat;
    case 'dual':
      return { kind: 'dual', arg: substFormulaPat(pat.arg, env) };
    case 'app':
      return { kind: 'app', op: pat.op, args: pat.args.map((a) => substFormulaPat(a, env)) };
    case 'pred':
      return { kind: 'pred', op: pat.op, args: pat.args.map(substTerm) };
    case 'den':
      return { kind: 'den', term: substTerm(pat.term) };
    case 'quant':
      return { kind: 'quant', q: pat.q, v: pat.v, body: substFormulaPat(pat.body, env) };
    case 'qpat':
      return { kind: 'qpat', q: pat.q, v: pat.v, body: substFormulaPat(pat.body, env) };
    case 'subst':
      return {
        kind: 'subst',
        body: substFormulaPat(pat.body, env),
        v: pat.v,
        term: substTerm(pat.term),
      };
  }
}
