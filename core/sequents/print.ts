// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import type { Formula } from '../syntax/formula';
import type { Signature } from '../syntax/signature';
import { printFormula } from '../syntax/print';
import type { Style } from '../syntax/print';
import type { Struct } from './struct';
import type { StructOpSpec } from '../syntax/signature';
import type { Inf, Label, LItem, Sequent, SequentArrow } from './types';

const SUB = '₀₁₂₃₄₅₆₇₈₉';

export function printLabel(l: Label): string {
  const wrap = (x: Label): string => (x.kind === 'pair' ? `(${printLabel(x)})` : x.kind);
  return l.kind === 'pair' ? `${wrap(l.prem)}${wrap(l.conc)}` : l.kind;
}

function arrow(anti: boolean, style: Style, level?: number): string {
  const sub = (n: number): string =>
    style === 'unicode'
      ? [...String(n)].map((d) => SUB.charAt(Number(d))).join('')
      : style === 'latex'
        ? `_{${n}}`
        : String(n);
  const base =
    style === 'unicode'
      ? anti
        ? '⇏'
        : '⇒'
      : style === 'ascii'
        ? anti
          ? '=/>'
          : '=>'
        : anti
          ? '\\nRightarrow'
          : '\\Rightarrow';
  return level === undefined ? base : base + sub(level);
}

/** An inference object; `label` (LaTeX only) is written as the index of its main arrow. */
export function printInf(i: Inf, sig: Signature, style: Style, label?: Label): string {
  if (i.kind !== 'inf') return printFormula(i, sig, style);
  const side = (xs: readonly Inf[]): string => xs.map((x) => printInf(x, sig, style)).join(', ');
  const ar =
    label === undefined ? arrow(false, style) : `${arrow(false, style)}^{${printLabel(label)}}`;
  return `(${[side(i.left), ar, side(i.right)].filter((x) => x !== '').join(' ')})`;
}

function printLItem(it: LItem, sig: Signature, style: Style): string {
  // in LaTeX an inference carries its label as the index of its arrow: (Γ ⇒^{st} Δ)
  if (style === 'latex' && it.label.kind === 'pair' && it.body.kind === 'inf') {
    return printInf(it.body, sig, style, it.label);
  }
  const colon = style === 'latex' ? '{:}' : ':';
  return `${printLabel(it.label)}${colon}${printInf(it.body, sig, style)}`;
}

/** The text of a format arrow in a style (`'⊢'` is `|-` in ASCII and `\\vdash` in LaTeX). */
export function arrowText(a: SequentArrow, style: Style): string {
  if (a === '⇒') return arrow(false, style);
  if (a === '⊢') return style === 'unicode' ? '⊢' : style === 'ascii' ? '|-' : '\\vdash';
  return style === 'unicode' ? '|∼' : style === 'ascii' ? '|~' : '\\mathrel{|\\!\\sim}';
}

/** Text of a structural operator in a style (ASCII: its first ASCII alias, else the glyph). */
function opText(d: StructOpSpec, style: Style): string {
  if (style === 'unicode') return d.unicode;
  if (style === 'latex') return d.latex;
  return [d.unicode, ...(d.aliases ?? [])].find((t) => /^[\x20-\x7e]+$/.test(t)) ?? d.unicode;
}

/** A structure; compound formulas and nested infix nodes are parenthesised (the parser reads it back). */
export function printStruct(s: Struct, sig: Signature, style: Style): string {
  const wrap = (c: Struct, parent: StructOpSpec): string => {
    if (c.kind === 'leaf') {
      const t = printFormula(c.f, sig, style);
      return c.f.kind === 'app' || c.f.kind === 'quant' ? `(${t})` : t;
    }
    const d = sig.structOps.get(c.op);
    const t = printStruct(c, sig, style);
    if (d === undefined || d.arity === 0) return t;
    // an infix child always needs parentheses; a unary child only under a unary of the other fixity
    return d.arity === 2 || (parent.arity === 1 && d.fixity !== parent.fixity) ? `(${t})` : t;
  };
  if (s.kind === 'leaf') return printFormula(s.f, sig, style);
  const d = sig.structOps.get(s.op);
  if (d === undefined) throw new Error(`Unknown structural operator '${s.op}'`);
  const g = opText(d, style);
  const args = s.args.map((a) => wrap(a, d));
  if (d.arity === 0) return g;
  if (d.fixity === 'prefix') return `${g}${args.join('')}`;
  if (d.fixity === 'postfix') return `${args.join('')}${g}`;
  return args.join(` ${g} `);
}

/** `custom` is the arrow of the format of a two-sided calculus (default `⇒`). */
export function printSequent(
  s: Sequent,
  sig: Signature,
  style: Style = 'unicode',
  custom?: SequentArrow,
): string {
  const fs = (xs: readonly Formula[]): string =>
    xs.map((x) => printFormula(x, sig, style)).join(', ');
  const two = (l: string, a: string, r: string): string =>
    [l, a, r].filter((x) => x !== '').join(' ');
  switch (s.fmt) {
    case 'two':
      return two(fs(s.left), arrowText(custom ?? '⇒', style), fs(s.right));
    case 'anti':
      return two(fs(s.left), arrow(true, style), fs(s.right));
    case 'one': {
      const turnstile = style === 'unicode' ? '⊢' : style === 'ascii' ? '|-' : '\\vdash';
      return two('', turnstile, fs(s.items));
    }
    case 'three': {
      const bar = style === 'latex' ? '\\mid' : '|';
      return [fs(s.zero), fs(s.half), fs(s.one)].join(` ${bar} `).trim();
    }
    case 'labelled': {
      const side = (xs: readonly LItem[]): string =>
        xs.map((x) => printLItem(x, sig, style)).join(', ');
      return two(side(s.left), arrow(false, style), side(s.right));
    }
    case 'struct':
      return two(
        printStruct(s.left, sig, style),
        arrowText(custom ?? '⇒', style),
        printStruct(s.right, sig, style),
      );
    case 'hyper': {
      const sep = style === 'unicode' ? ' ‖ ' : style === 'ascii' ? ' || ' : ' \\parallel ';
      return s.components.map((c) => printSequent(c, sig, style, custom)).join(sep);
    }
    case 'meta': {
      const [open, close, sep] =
        style === 'latex' ? ['[\\,', '\\,]', ' \\,;\\, '] : ['[', ']', ' ; '];
      const side = (xs: readonly Sequent[]): string =>
        `${open}${xs.map((x) => printSequent(x, sig, style)).join(sep)}${close}`;
      return `${side(s.premises)} ${arrow(s.anti, style, s.level)} ${side(s.conclusions)}`;
    }
  }
}
