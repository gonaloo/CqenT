// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { ctxBindingKey } from '../sequents/struct';
import type { FormulaPat, TermPat } from '../syntax/formula';
import type { InfPat, Item, LabelPat, LItemPat, PremisePat, SequentPat, StructPat } from './types';

export type PatternVars = {
  readonly fvars: Set<string>; // formula metavariables (and svars)
  readonly cvars: Set<string>;
  readonly lvars: Set<string>;
  readonly svars: Set<string>;
  /** Names of the context variables `Y⟦…⟧` (their binding lives in `fvars` under `ctxBindingKey`). */
  readonly ctxs: Set<string>;
  /** Bound-variable metavariables (`x` of `∀x A` and `A[t/x]`), bound in `Subst.v`. */
  readonly vvars: Set<string>;
};

export function emptyVars(): PatternVars {
  return {
    fvars: new Set(),
    cvars: new Set(),
    lvars: new Set(),
    svars: new Set(),
    ctxs: new Set(),
    vvars: new Set(),
  };
}

/** Term variables are recorded with the formula variables (the two namespaces are disjoint). */
function termVars(t: TermPat, out: PatternVars): void {
  if (t.kind === 'tvar') out.fvars.add(t.name);
  else if (t.kind === 'quote') formulaVars(t.body, out);
  else if (t.kind === 'fn') t.args.forEach((a) => termVars(a, out));
}

function formulaVars(p: FormulaPat, out: PatternVars): void {
  switch (p.kind) {
    case 'fvar':
      out.fvars.add(p.name);
      return;
    case 'dual':
      formulaVars(p.arg, out);
      return;
    case 'pred':
      p.args.forEach((t) => termVars(t, out));
      return;
    case 'den':
      termVars(p.term, out);
      return;
    case 'app':
      p.args.forEach((a) => formulaVars(a, out));
      return;
    case 'quant':
      formulaVars(p.body, out);
      return;
    case 'qpat':
      out.vvars.add(p.v);
      formulaVars(p.body, out);
      return;
    case 'subst':
      out.vvars.add(p.v);
      formulaVars(p.body, out);
      termVars(p.term, out);
      return;
    default:
      return;
  }
}

function labelVars(l: LabelPat, out: PatternVars): void {
  switch (l.kind) {
    case 'lvar':
      out.lvars.add(l.name);
      return;
    case 'bar':
      labelVars(l.arg, out);
      return;
    case 'pair':
      labelVars(l.prem, out);
      labelVars(l.conc, out);
      return;
    default:
      return;
  }
}

function infVars(p: InfPat, out: PatternVars): void {
  if (p.kind === 'inf') {
    for (const it of [...p.left, ...p.right]) itemVars(it, infVars, out);
  } else formulaVars(p, out);
}

function lItemVars(p: LItemPat, out: PatternVars): void {
  labelVars(p.label, out);
  infVars(p.body, out);
}

function itemVars<P>(it: Item<P>, inner: (p: P, out: PatternVars) => void, out: PatternVars): void {
  switch (it.kind) {
    case 'one':
      inner(it.pat, out);
      return;
    case 'copies':
      inner(it.pat, out);
      return;
    case 'cvar':
      out.cvars.add(it.name);
      return;
    case 'lcvar':
      out.cvars.add(it.name);
      labelVars(it.label, out);
      return;
    case 'mapped':
      out.cvars.add(it.name);
      return;
  }
}

function structVars(p: StructPat, out: PatternVars): void {
  switch (p.kind) {
    case 'sleaf':
      formulaVars(p.pat, out);
      return;
    case 'svar':
      out.fvars.add(p.name);
      return;
    case 'ctx':
      out.fvars.add(ctxBindingKey(p.name));
      out.ctxs.add(p.name);
      structVars(p.fill, out);
      return;
    case 'snode':
      p.args.forEach((a) => structVars(a, out));
      if (p.rest !== undefined) out.cvars.add(p.rest);
      return;
  }
}

/** Metavariables occurring in a sequent pattern. */
export function sequentVars(p: SequentPat, out: PatternVars = emptyVars()): PatternVars {
  const fl = (xs: readonly Item<FormulaPat>[]): void =>
    xs.forEach((i) => itemVars(i, formulaVars, out));
  switch (p.fmt) {
    case 'two':
    case 'anti':
      fl(p.left);
      fl(p.right);
      break;
    case 'one':
      fl(p.items);
      break;
    case 'three':
      fl(p.zero);
      fl(p.half);
      fl(p.one);
      break;
    case 'labelled':
      [...p.left, ...p.right].forEach((i) => itemVars(i, lItemVars, out));
      break;
    case 'meta':
      [...p.premises, ...p.conclusions].forEach((i) =>
        itemVars(i, (q, o) => void sequentVars(q, o), out),
      );
      break;
    case 'struct':
      structVars(p.left, out);
      structVars(p.right, out);
      break;
    case 'hyper':
      p.components.forEach((i) => itemVars(i, (q, o) => void sequentVars(q, o), out));
      break;
    case 'svar':
      out.svars.add(p.name);
      out.fvars.add(p.name);
      break;
  }
  return out;
}

function structNames(p: StructPat, ctxs: Set<string>, svars: Set<string>): void {
  switch (p.kind) {
    case 'sleaf':
      return;
    case 'svar':
      svars.add(p.name);
      return;
    case 'ctx':
      ctxs.add(p.name);
      structNames(p.fill, ctxs, svars);
      return;
    case 'snode':
      p.args.forEach((a) => structNames(a, ctxs, svars));
      return;
  }
}

/**
 * Names used both as a context variable `Y⟦…⟧` and as a structure variable `Y` in the same rule
 * (premises and conclusion together). A rule with such a name is ill-formed: the definition
 * compiler (P5.0b) must turn a non-empty result into a `DefinitionError`.
 */
export function ctxNameClashes(conclusion: SequentPat, premises: readonly PremisePat[]): string[] {
  const ctxs = new Set<string>();
  const svars = new Set<string>();
  const visit = (p: SequentPat): void => {
    if (p.fmt === 'struct') {
      structNames(p.left, ctxs, svars);
      structNames(p.right, ctxs, svars);
    }
  };
  visit(conclusion);
  for (const q of premises) visit(q.fmt === 'each' ? q.pat : q);
  return [...ctxs].filter((n) => svars.has(n)).sort();
}

export function premiseVars(p: PremisePat, out: PatternVars = emptyVars()): PatternVars {
  if (p.fmt === 'each') {
    out.cvars.add(p.over);
    if (p.rest !== undefined) out.cvars.add(p.rest.from);
    if (p.split === undefined && p.rest === undefined) return sequentVars(p.pat, out);
    // the variables the premise introduces for each element are local to it
    const local = sequentVars(p.pat, emptyVars());
    for (const v of p.split?.into ?? []) local.fvars.delete(v);
    if (p.rest !== undefined) local.cvars.delete(p.rest.name);
    for (const k of ['fvars', 'cvars', 'lvars', 'svars', 'ctxs', 'vvars'] as const)
      for (const v of local[k]) out[k].add(v);
    return out;
  }
  return sequentVars(p, out);
}
