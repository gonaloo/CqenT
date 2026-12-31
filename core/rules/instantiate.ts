// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { ctxBindingKey, holeCount, isStruct, isStructCtx, leaf, node, plug, validateCtx } from '../sequents/struct';
import type { Struct, StructCtx } from '../sequents/struct';
import { anti, hyper, structSeq, inf, labelled, litem, meta, one, three, two } from '../sequents/construct';
import { barLabel, pairLabel, S, T } from '../sequents/labels';
import type { ContextKind, Inf, Label, LItem, Sequent } from '../sequents/types';
import { app, isFormula, isTerm } from '../syntax/formula';
import type { Formula, FormulaPat, Term } from '../syntax/formula';
import { checkFormula, checkTerm, instFormulaPat } from '../syntax/formulas';
import { isVariable } from '../syntax/signature';
import type { Signature } from '../syntax/signature';
import type { InfPat, Item, StructPat, LabelPat, LItemPat, PremisePat, SequentPat, Subst } from './types';

/** Raised when a substitution cannot instantiate a pattern. */
export class InstantiationError extends Error {}

type Val = Formula | LItem | Inf | Sequent | Struct;

const isSequentVal = (x: unknown): x is Sequent =>
  typeof x === 'object' && x !== null && 'fmt' in x;
const isInfVal = (x: unknown): x is Inf =>
  isFormula(x) || (typeof x === 'object' && x !== null && (x as { kind?: unknown }).kind === 'inf');
const isLItemVal = (x: unknown): x is LItem =>
  typeof x === 'object' && x !== null && 'label' in x && 'body' in x;

function fail(msg: string): never {
  throw new InstantiationError(msg);
}

// ---------------------------------------------------------------- formulas, infs, labels

function instFormula(pat: FormulaPat, s: Subst, sig: Signature): Formula {
  try {
    return instFormulaPat(
      pat,
      (name) => {
        const v = s.f.get(name);
        if (v === undefined) return fail(`Unbound formula variable '${name}'`);
        if (!isFormula(v)) return fail(`Variable '${name}' is not bound to a formula`);
        checkFormula(v, sig);
        return v;
      },
      sig,
      (name): Term => {
        const v = s.f.get(name);
        if (v === undefined) return fail(`Unbound term variable '${name}'`);
        if (!isTerm(v)) return fail(`Variable '${name}' is not bound to a term`);
        checkTerm(v, sig); // declared names, variables and function symbols
        return v;
      },
      (name) => {
        const b = s.v?.get(name);
        if (b !== undefined && !isVariable(sig, b)) return fail(`Unknown variable '${b}'`);
        return b;
      },
    );
  } catch (e) {
    if (e instanceof InstantiationError) throw e;
    throw new InstantiationError(e instanceof Error ? e.message : String(e));
  }
}

export function instLabel(l: LabelPat, s: Subst): Label {
  switch (l.kind) {
    case 's':
      return S;
    case 't':
      return T;
    case 'lvar': {
      const v = s.l.get(l.name);
      return v ?? fail(`Unbound label variable '${l.name}'`);
    }
    case 'bar':
      return barLabel(instLabel(l.arg, s));
    case 'pair':
      return pairLabel(instLabel(l.prem, s), instLabel(l.conc, s));
  }
}

function instInf(p: InfPat, s: Subst, sig: Signature): Inf {
  if (p.kind === 'inf') {
    return inf(
      expand(p.left, (x) => instInf(x, s, sig), isInfVal, s),
      expand(p.right, (x) => instInf(x, s, sig), isInfVal, s),
    );
  }
  if (p.kind === 'fvar') {
    const v = s.f.get(p.name);
    if (v === undefined) return fail(`Unbound variable '${p.name}'`);
    if (!isInfVal(v)) return fail(`Variable '${p.name}' is not bound to an inference object`);
    return v;
  }
  return instFormula(p, s, sig);
}

// ---------------------------------------------------------------- items

function expand<P, E extends Val>(
  items: readonly Item<P>[],
  inst: (p: P) => E,
  accept: (v: unknown) => v is E,
  s: Subst,
  wrap?: (op: string, arg: Formula) => E,
): E[] {
  const out: E[] = [];
  for (const it of items) {
    switch (it.kind) {
      case 'one':
        out.push(inst(it.pat));
        break;
      case 'copies': {
        const v = inst(it.pat);
        for (let i = 0; i < it.n; i++) out.push(v);
        break;
      }
      case 'cvar': {
        const vs = s.c.get(it.name);
        if (vs === undefined) return fail(`Unbound context variable '${it.name}'`);
        for (const v of vs) {
          if (!accept(v))
            return fail(`Context variable '${it.name}' holds an element of the wrong kind`);
          out.push(v);
        }
        break;
      }
      case 'lcvar':
        return fail(`Labelled context variable '${it.name}' not allowed here`);
      case 'mapped': {
        // Any binding is accepted: maximality is only imposed by `match`, never here.
        if (wrap === undefined) return fail(`Mapped context '${it.op}${it.name}' not allowed here`);
        const vs = s.c.get(it.name);
        if (vs === undefined) return fail(`Unbound context variable '${it.name}'`);
        for (const v of vs) {
          if (!isFormula(v))
            return fail(`Context variable '${it.name}' must hold formulas to be mapped`);
          out.push(wrap(it.op, v));
        }
        break;
      }
    }
  }
  return out;
}

function expandLItems(items: readonly Item<LItemPat>[], s: Subst, sig: Signature): LItem[] {
  const out: LItem[] = [];
  for (const it of items) {
    switch (it.kind) {
      case 'one':
        out.push(litem(instLabel(it.pat.label, s), instInf(it.pat.body, s, sig)));
        break;
      case 'copies': {
        const v = litem(instLabel(it.pat.label, s), instInf(it.pat.body, s, sig));
        for (let i = 0; i < it.n; i++) out.push(v);
        break;
      }
      case 'cvar': {
        const vs = s.c.get(it.name);
        if (vs === undefined) return fail(`Unbound context variable '${it.name}'`);
        for (const v of vs) {
          if (!isLItemVal(v)) return fail(`Context variable '${it.name}' must hold labelled items`);
          out.push(v);
        }
        break;
      }
      case 'mapped':
        return fail(`Mapped context '${it.op}${it.name}' not allowed in labelled sequents`);
      case 'lcvar': {
        const vs = s.c.get(it.name);
        if (vs === undefined) return fail(`Unbound context variable '${it.name}'`);
        const label = instLabel(it.label, s);
        for (const v of vs) {
          if (!isInfVal(v))
            return fail(`Context variable '${it.name}' must hold inference objects`);
          out.push(litem(label, v));
        }
        break;
      }
    }
  }
  return out;
}

// ---------------------------------------------------------------- structures

const ctxLeaves = (c: StructCtx): Formula[] =>
  c.kind === 'hole' ? [] : c.kind === 'leaf' ? [c.f] : c.args.flatMap(ctxLeaves);

/**
 * A structure pattern. Any binding is accepted (maximality is a matter of `match`): the node is
 * rebuilt through `node`, which canonicalises the `ac` operators.
 */
function instStruct(p: StructPat, s: Subst, sig: Signature): Struct {
  switch (p.kind) {
    case 'sleaf':
      return leaf(instFormula(p.pat, s, sig));
    case 'svar': {
      const v = s.f.get(p.name);
      if (v === undefined) return fail(`Unbound structure variable '${p.name}'`);
      if (!isStruct(v) || (isStructCtx(v) && holeCount(v) > 0))
        return fail(`Variable '${p.name}' is not bound to a structure`);
      return v;
    }
    case 'ctx': {
      // Part of the trust base: the kernel only instantiates, so the binding must be a context
      // with exactly one hole over declared operators, whatever produced it.
      const c = s.f.get(ctxBindingKey(p.name));
      if (c === undefined) return fail(`Unbound context variable '${p.name}⟦…⟧'`);
      if (!isStructCtx(c)) return fail(`Variable '${p.name}' is not bound to a context`);
      try {
        validateCtx(sig.structOps, c);
        for (const f of ctxLeaves(c)) checkFormula(f, sig);
        return plug(sig.structOps, c, instStruct(p.fill, s, sig));
      } catch (e) {
        return fail(e instanceof Error ? e.message : String(e));
      }
    }
    case 'snode': {
      const args = p.args.map((a) => instStruct(a, s, sig));
      if (p.rest !== undefined) {
        const rest = s.c.get(p.rest);
        if (rest === undefined) return fail(`Unbound context variable '${p.rest}'`);
        for (const r of rest) {
          if (!isStruct(r)) return fail(`Context variable '${p.rest}' must hold structures`);
          args.push(r);
        }
      }
      try {
        return node(sig.structOps, p.op, args);
      } catch (e) {
        return fail(e instanceof Error ? e.message : String(e));
      }
    }
  }
}

/** The two sides of a struct sequent: antecedent and consequent (Pao02 Def. 4.13). */
type Side = 'ant' | 'cons';
const other = (w: Side): Side => (w === 'ant' ? 'cons' : 'ant');

/**
 * Check the sorts of a structure placed on side `want` (opt-in: only operators that declare `sort`
 * are constrained; the others pass the side through). Formulas and `both` operators are of either
 * side; `ant`/`cons` operators only of their side, and `arg_sorts` fix the side of each argument
 * (`both`: the side of the node); `flip` (the star) swaps the side of its argument (Pao02 Def. 4.13).
 */
function findViolation(sig: Signature, s: Struct, want: Side): SortViolation | null {
  if (s.kind === 'leaf') return null;
  const spec = sig.structOps.get(s.op);
  if (spec === undefined) return null;
  if ((spec.sort === 'ant' || spec.sort === 'cons') && spec.sort !== want)
    return { op: s.op, sort: spec.sort, side: want };
  for (const [i, a] of s.args.entries()) {
    const as = spec.arg_sorts?.[i];
    const w: Side = as === 'ant' || as === 'cons' ? as : spec.sort === 'flip' ? other(want) : want;
    const v = findViolation(sig, a, w);
    if (v !== null) return v;
  }
  return null;
}

function checkSorts(sig: Signature, s: Struct, want: Side): void {
  const v = findViolation(sig, s, want);
  if (v !== null)
    fail(
      `Structural operator '${v.op}' is of sort ${v.sort} and cannot stand in the ${v.side === 'ant' ? 'antecedent' : 'consequent'}`,
    );
}

/** A structural operator that stands on a side its sort forbids. */
export type SortViolation = { readonly op: string; readonly sort: Side; readonly side: Side };

/**
 * The first sort violation of a concrete sequent (one typed by the user, which no rule has
 * instantiated yet), or null. Only struct sequents have sorts; the matcher is not concerned.
 */
export function sortViolation(sig: Signature, s: Sequent): SortViolation | null {
  if (s.fmt !== 'struct') return null;
  return findViolation(sig, s.left, 'ant') ?? findViolation(sig, s.right, 'cons');
}

// ---------------------------------------------------------------- sequents

export function instantiate(pat: SequentPat, s: Subst, sig: Signature, ctx: ContextKind): Sequent {
  const fs = (items: readonly Item<FormulaPat>[]): Formula[] =>
    expand(
      items,
      (p) => instFormula(p, s, sig),
      isFormula,
      s,
      (op, arg) => app(op, arg),
    );
  switch (pat.fmt) {
    case 'two':
      return two(ctx, fs(pat.left), fs(pat.right));
    case 'anti':
      return anti(ctx, fs(pat.left), fs(pat.right));
    case 'one':
      return one(ctx, fs(pat.items));
    case 'three':
      return three(ctx, fs(pat.zero), fs(pat.half), fs(pat.one));
    case 'labelled':
      return labelled(ctx, expandLItems(pat.left, s, sig), expandLItems(pat.right, s, sig));
    case 'meta': {
      const sub = (items: readonly Item<SequentPat>[]): Sequent[] =>
        expand(items, (p) => instantiate(p, s, sig, ctx), isSequentVal, s);
      return meta(pat.level, pat.anti, sub(pat.premises), sub(pat.conclusions));
    }
    case 'struct':
      try {
      {
        const l = instStruct(pat.left, s, sig);
        const r = instStruct(pat.right, s, sig);
        checkSorts(sig, l, 'ant');
        checkSorts(sig, r, 'cons');
        return structSeq(sig.structOps, l, r);
      }
      } catch (e) {
        if (e instanceof InstantiationError) throw e;
        return fail(e instanceof Error ? e.message : String(e));
      }
    case 'hyper': {
      const cctx = pat.componentCtx ?? ctx;
      const comps = expand(pat.components, (p) => instantiate(p, s, sig, cctx), isSequentVal, s);
      return hyper(ctx, comps);
    }
    case 'svar': {
      const v = s.f.get(pat.name);
      if (v === undefined) return fail(`Unbound sequent variable '${pat.name}'`);
      if (!isSequentVal(v)) return fail(`Variable '${pat.name}' is not bound to a sequent`);
      return v;
    }
  }
}

/**
 * Instantiate the premises of a rule. A variadic premise `each` yields one premise per
 * element of the context variable `over`; the element is bound to `bind` (in `f`; for a
 * labelled item the label is bound in `l` under the same name).
 */
export function instantiatePremises(
  pats: readonly PremisePat[],
  s: Subst,
  sig: Signature,
  ctx: ContextKind,
): Sequent[] {
  const out: Sequent[] = [];
  for (const p of pats) {
    if (p.fmt !== 'each') {
      out.push(instantiate(p, s, sig, ctx));
      continue;
    }
    const elems = s.c.get(p.over);
    if (elems === undefined) return fail(`Unbound context variable '${p.over}'`);
    for (const [i, e] of elems.entries()) {
      const f = new Map(s.f);
      const l = new Map(s.l);
      const c = new Map(s.c);
      if (isLItemVal(e)) {
        f.set(p.bind, e.body);
        l.set(p.bind, e.label);
      } else f.set(p.bind, e);
      if (p.split !== undefined) {
        if (!isFormula(e) || e.kind !== 'app' || e.op !== p.split.op || e.args.length !== p.split.into.length)
          return fail(`Element of '${p.over}' is not a '${p.split.op}' formula`);
        for (const [j, name] of p.split.into.entries()) f.set(name, e.args[j] as Formula);
      }
      if (p.rest !== undefined) {
        const from = s.c.get(p.rest.from);
        if (from === undefined) return fail(`Unbound context variable '${p.rest.from}'`);
        const only = p.rest.only;
        c.set(p.rest.name, [
          ...elems.filter((_, j) => j !== i),
          ...from.filter((x) => isFormula(x) && x.kind === 'app' && x.op === only),
        ]);
      }
      out.push(instantiate(p.pat, { ...s, f, l, c }, sig, ctx));
    }
  }
  return out;
}
