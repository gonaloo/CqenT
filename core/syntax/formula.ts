// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

/**
 * Terms of the predicates (T t, Val(t, u), P(x)): a declared name (its denotation lives in
 * `Signature.names`), a quotation ⌜A⌝ of a formula, or (first order) a variable or a function
 * application. Constants are `fn` with no arguments.
 */
export type Term =
  | { readonly kind: 'name'; readonly id: string }
  | { readonly kind: 'quote'; readonly body: Formula }
  | { readonly kind: 'var'; readonly name: string }
  | { readonly kind: 'fn'; readonly op: string; readonly args: readonly Term[] };

/** Concrete formulas (no metavariables). Immutable by convention. */
export type Formula =
  | { readonly kind: 'atom'; readonly name: string }
  | { readonly kind: 'const'; readonly id: string } // top bot one zero half
  | { readonly kind: 'app'; readonly op: string; readonly args: readonly Formula[] }
  | { readonly kind: 'pred'; readonly op: string; readonly args: readonly Term[] } // T t, Val(t,u), P(x)
  // ∀x A, ∃x A: `q` is the id of a connective with `binder: true`; `v` is the bound variable.
  | { readonly kind: 'quant'; readonly q: string; readonly v: string; readonly body: Formula };

/** Term patterns: `tvar` is a term metavariable (n, m), bound to a Term. */
export type TermPat =
  | { readonly kind: 'name'; readonly id: string }
  | { readonly kind: 'quote'; readonly body: FormulaPat }
  | { readonly kind: 'tvar'; readonly name: string }
  | { readonly kind: 'var'; readonly name: string }
  | { readonly kind: 'fn'; readonly op: string; readonly args: readonly TermPat[] };

/** Formula patterns, used by rule schemas. */
export type FormulaPat =
  | { readonly kind: 'atom'; readonly name: string }
  | { readonly kind: 'const'; readonly id: string }
  | { readonly kind: 'app'; readonly op: string; readonly args: readonly FormulaPat[] }
  | { readonly kind: 'fvar'; readonly name: string } // A, B, P, A′, A1
  | { readonly kind: 'dual'; readonly arg: FormulaPat } // A^⊥ (CLL), via Signature.duals
  | { readonly kind: 'pred'; readonly op: string; readonly args: readonly TermPat[] }
  | { readonly kind: 'den'; readonly term: TermPat } // den(n): computed on instantiation
  // ∀x A with a concrete variable (so every Formula is a FormulaPat)
  | { readonly kind: 'quant'; readonly q: string; readonly v: string; readonly body: FormulaPat }
  // ∀x A with `v` a metavariable of a bound variable (bound in `Subst.v`); a `var` term named `v`
  // inside the body refers to it
  | { readonly kind: 'qpat'; readonly q: string; readonly v: string; readonly body: FormulaPat }
  // A[t/x]: only instantiated (`match` never solves it); `v` is a bound-variable metavariable
  | {
      readonly kind: 'subst';
      readonly body: FormulaPat;
      readonly v: string;
      readonly term: TermPat;
    };

export const atom = (name: string): Formula => ({ kind: 'atom', name });
export const cst = (id: string): Formula => ({ kind: 'const', id });
export const app = (op: string, ...args: readonly Formula[]): Formula => ({
  kind: 'app',
  op,
  args,
});

export const nameTerm = (id: string): Term => ({ kind: 'name', id });
export const quoteTerm = (body: Formula): Term => ({ kind: 'quote', body });
export const pred = (op: string, ...args: readonly Term[]): Formula => ({ kind: 'pred', op, args });
export const varTerm = (name: string): Term => ({ kind: 'var', name });
export const fnTerm = (op: string, ...args: readonly Term[]): Term => ({ kind: 'fn', op, args });
export const quant = (q: string, v: string, body: Formula): Formula => ({
  kind: 'quant',
  q,
  v,
  body,
});

export const fvar = (name: string): FormulaPat => ({ kind: 'fvar', name });
export const dualPat = (arg: FormulaPat): FormulaPat => ({ kind: 'dual', arg });
export const appPat = (op: string, ...args: readonly FormulaPat[]): FormulaPat => ({
  kind: 'app',
  op,
  args,
});

/** Structural guard: is `x` a concrete Formula (as opposed to an Inf, Sequent, ...)? */
export function isFormula(x: unknown): x is Formula {
  if (typeof x !== 'object' || x === null || !('kind' in x)) return false;
  const k = (x as { kind: unknown }).kind;
  return k === 'atom' || k === 'const' || k === 'app' || k === 'pred' || k === 'quant';
}

/** Structural guard: is `x` a concrete Term? */
export function isTerm(x: unknown): x is Term {
  if (typeof x !== 'object' || x === null || !('kind' in x)) return false;
  const k = (x as { kind: unknown }).kind;
  return k === 'name' || k === 'quote' || k === 'var' || k === 'fn';
}
