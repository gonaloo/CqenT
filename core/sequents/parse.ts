// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { labelPatToLabel, parseSequentPat } from '../rules/parsePattern';
import type { InfPat, Item, SequentPat, StructPat } from '../rules/types';
import { isFormula } from '../syntax/formula';
import type { Formula } from '../syntax/formula';
import { ParseError } from '../syntax/parse';
import type { Signature } from '../syntax/signature';
import { leaf, node } from './struct';
import type { Struct, StructOps } from './struct';
import { anti, hyper, structSeq, inf, labelled, litem, meta, one, three, two } from './construct';
import type { ContextKind, Inf, LItem, Sequent, SequentArrow } from './types';

function plain<P, E>(items: readonly Item<P>[], conv: (p: P) => E): E[] {
  return items.map((it) => {
    if (it.kind !== 'one') throw new ParseError('Variables are not allowed in a concrete sequent');
    return conv(it.pat);
  });
}

function toFormula(p: unknown): Formula {
  if (!isFormula(p)) throw new ParseError('Metavariables are not allowed in a concrete sequent');
  return p;
}

function toInf(p: InfPat): Inf {
  if (p.kind === 'inf') return inf(plain(p.left, toInf), plain(p.right, toInf));
  return toFormula(p);
}

function toStruct(p: StructPat, ops: StructOps): Struct {
  switch (p.kind) {
    case 'sleaf':
      return leaf(toFormula(p.pat));
    case 'svar':
      throw new ParseError('Structure variables are not allowed in a concrete sequent');
    case 'ctx':
      throw new ParseError('Contexts ⟦…⟧ are not allowed in a concrete sequent');
    case 'snode':
      if (p.rest !== undefined) throw new ParseError("'…' is not allowed in a concrete sequent");
      return node(
        ops,
        p.op,
        p.args.map((a) => toStruct(a, ops)),
      );
  }
}

/** Convert a variable-free pattern to a concrete sequent (canonical for `ctx`). */
export function patToSequent(
  p: SequentPat,
  ctx: ContextKind,
  componentCtx?: ContextKind,
  ops: StructOps = new Map(),
): Sequent {
  switch (p.fmt) {
    case 'two':
      return two(ctx, plain(p.left, toFormula), plain(p.right, toFormula));
    case 'anti':
      return anti(ctx, plain(p.left, toFormula), plain(p.right, toFormula));
    case 'one':
      return one(ctx, plain(p.items, toFormula));
    case 'three':
      return three(
        ctx,
        plain(p.zero, toFormula),
        plain(p.half, toFormula),
        plain(p.one, toFormula),
      );
    case 'labelled': {
      const it = (x: { label: Parameters<typeof labelPatToLabel>[0]; body: InfPat }): LItem =>
        litem(labelPatToLabel(x.label), toInf(x.body));
      return labelled(ctx, plain(p.left, it), plain(p.right, it));
    }
    case 'meta':
      return meta(
        p.level,
        p.anti,
        plain(p.premises, (q) => patToSequent(q, ctx)),
        plain(p.conclusions, (q) => patToSequent(q, ctx)),
      );
    case 'hyper':
      return hyper(
        ctx,
        plain(p.components, (q) => patToSequent(q, p.componentCtx ?? componentCtx ?? ctx, undefined, ops)),
      );
    case 'struct':
      return structSeq(ops, toStruct(p.left, ops), toStruct(p.right, ops));
    case 'svar':
      throw new ParseError('Sequent variables are not allowed in a concrete sequent');
  }
}

/** Parse a concrete sequent typed by the user. The format is detected from the syntax. */
export function parseSequent(
  text: string,
  sig: Signature,
  ctx: ContextKind,
  arrow?: SequentArrow,
  hyperOpts?: { readonly componentCtx?: ContextKind; readonly struct?: boolean },
): Sequent {
  // an options object reads the text as a hypersequent, or as a struct sequent with `struct: true`
  const pat = parseSequentPat(text, sig, {
    vars: false,
    ...(arrow !== undefined ? { arrow } : {}),
    ...(hyperOpts?.struct === true ? { struct: true } : hyperOpts !== undefined ? { hyper: true } : {}),
  });
  return patToSequent(pat, ctx, hyperOpts?.componentCtx, sig.structOps);
}
