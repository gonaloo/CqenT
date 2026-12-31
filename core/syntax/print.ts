// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import type { Formula, Term } from './formula';
import type { ConnectiveDecl, PredicateDecl, Signature } from './signature';

export type Style = 'ascii' | 'unicode' | 'latex';

const isAscii = (s: string): boolean => /^[\x20-\x7e]+$/.test(s);
const isWord = (s: string): boolean => /^[A-Za-z]/.test(s);

function glyph(d: ConnectiveDecl, style: Style): string {
  switch (style) {
    case 'unicode':
      return d.unicode;
    case 'latex':
      return d.latex;
    case 'ascii':
      return [d.unicode, ...d.aliases].find(isAscii) ?? d.unicode;
  }
}

function predGlyph(d: PredicateDecl, style: Style): string {
  switch (style) {
    case 'unicode':
      return d.unicode;
    case 'latex':
      return d.latex;
    case 'ascii':
      return [d.unicode, ...d.aliases].find(isAscii) ?? d.unicode;
  }
}

const GREEK_LATEX: Readonly<Record<string, string>> = {
  α: '\\alpha', β: '\\beta', γ: '\\gamma', δ: '\\delta', ε: '\\varepsilon', ζ: '\\zeta',
  η: '\\eta', θ: '\\theta', ι: '\\iota', κ: '\\kappa', λ: '\\lambda', μ: '\\mu',
  ν: '\\nu', ξ: '\\xi', π: '\\pi', ρ: '\\rho', σ: '\\sigma', τ: '\\tau',
  φ: '\\varphi', χ: '\\chi', ψ: '\\psi', ω: '\\omega',
};

function nameText(id: string, style: Style): string {
  if (style !== 'latex') return id;
  const g = GREEK_LATEX[id];
  return g !== undefined ? g : latexIdent(id);
}

/** An identifier in LaTeX math: `_` escaped, the prime `′` written `'` (pdflatex has no glyph for it). */
function latexIdent(id: string): string {
  return id.replace(/_/g, '\\_').replace(/′/g, "'");
}

/** A variable: ASCII writes primes as `'`; LaTeX writes indices as subscripts (`x_{1}`). */
function varText(name: string, style: Style): string {
  if (style === 'unicode') return name;
  const m = /^(.*?)(\d+|[′']+)?$/.exec(name);
  const base = m?.[1] ?? name;
  const suffix = m?.[2] ?? '';
  if (style === 'ascii') return `${base}${suffix.replace(/′/g, "'")}`;
  const b = nameText(base, 'latex');
  if (suffix === '') return b;
  return /^\d/.test(suffix) ? `${b}_{${suffix}}` : `${b}${suffix.replace(/′/g, "'")}`;
}

function decl(sig: Signature, id: string): ConnectiveDecl {
  const d = sig.connectives.get(id);
  if (d === undefined) throw new Error(`Unknown connective '${id}'`);
  return d;
}

/** Does `child` need parentheses as the `side` operand of the infix connective `parent`? */
function infixNeedsParens(
  child: Formula,
  parent: ConnectiveDecl,
  side: 'left' | 'right',
  sig: Signature,
): boolean {
  if (child.kind !== 'app') return false;
  const c = decl(sig, child.op);
  if (c.arity !== 2) return false; // atoms, constants, prefix and postfix bind tighter
  if (c.prec !== parent.prec) return c.prec < parent.prec;
  if (c.fixity !== parent.fixity || parent.fixity === 'infixn') return true;
  return parent.fixity === 'infixl' ? side === 'right' : side === 'left';
}

function atomText(name: string, style: Style): string {
  return style === 'latex' ? latexIdent(name) : name;
}

export function printFormula(f: Formula, sig: Signature, style: Style = 'unicode'): string {
  const go = (g: Formula): string => {
    switch (g.kind) {
      case 'atom':
        return atomText(g.name, style);
      case 'const':
        return glyph(decl(sig, g.id), style);
      case 'pred': {
        const d = sig.predicates.get(g.op);
        if (d === undefined) throw new Error(`Unknown predicate '${g.op}'`);
        const term = (t: Term): string => {
          switch (t.kind) {
            case 'name':
              return nameText(t.id, style);
            case 'var':
              return varText(t.name, style);
            case 'fn': {
              const op = nameText(t.op, style);
              return t.args.length === 0 ? op : `${op}(${t.args.map(term).join(', ')})`;
            }
            case 'quote': {
              const body = go(t.body);
              if (style === 'latex') return `\\ulcorner ${body} \\urcorner`;
              return style === 'ascii' ? `[[${body}]]` : `⌜${body}⌝`;
            }
          }
        };
        const g0 = predGlyph(d, style);
        const t0 = g.args[0];
        if (g.args.length === 1 && d.arity === 1 && t0 !== undefined && (t0.kind === 'name' || t0.kind === 'quote')) {
          const sep = t0.kind === 'name' || style === 'latex' ? ' ' : '';
          return `${g0}${sep}${term(t0)}`;
        }
        return `${g0}(${g.args.map(term).join(', ')})`;
      }
      case 'quant': {
        const d = decl(sig, g.q);
        const g0 = glyph(d, style);
        const body = g.body.kind === 'app' && decl(sig, g.body.op).arity === 2 ? `(${go(g.body)})` : go(g.body);
        const v = varText(g.v, style);
        return style === 'latex' ? `${g0} ${v}\\, ${body}` : `${g0}${isWord(g0) ? ' ' : ''}${v} ${body}`;
      }
      case 'app': {
        const d = decl(sig, g.op);
        const args = g.args;
        if (d.arity === 2 && args.length === 2) {
          const [l, r] = args as [Formula, Formula];
          const ls = infixNeedsParens(l, d, 'left', sig) ? `(${go(l)})` : go(l);
          const rs = infixNeedsParens(r, d, 'right', sig) ? `(${go(r)})` : go(r);
          return `${ls} ${glyph(d, style)} ${rs}`;
        }
        const a = args[0];
        if (d.arity !== 1 || a === undefined) throw new Error(`Cannot print '${g.op}'`);
        const operandIsCompound = a.kind === 'app' && decl(sig, a.op).arity === 2;
        if (d.fixity === 'postfix') {
          const prefixInside =
            a.kind === 'quant' || (a.kind === 'app' && decl(sig, a.op).fixity === 'prefix');
          const s = operandIsCompound || prefixInside ? `(${go(a)})` : go(a);
          return `${s}${glyph(d, style)}`;
        }
        const g0 = glyph(d, style);
        const body = operandIsCompound ? `(${go(a)})` : go(a);
        const sep = isWord(g0) || (style === 'latex' && /[a-zA-Z]$/.test(g0)) ? ' ' : '';
        return `${g0}${sep}${body}`;
      }
    }
  };
  return go(f);
}
