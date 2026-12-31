// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import type { FormulaPat } from '../syntax/formula';
import { parseFormulaPat, ParseError, resolvePat } from '../syntax/parse';
import type { Signature, StructOpSpec } from '../syntax/signature';
import { barLabel, pairLabel, S, T } from '../sequents/labels';
import { ctxNameClashes } from './patterns';
import type { Label, SequentArrow } from '../sequents/types';
import type {
  Condition,
  FormulaClass,
  InfPat,
  Item,
  LabelPat,
  LItemPat,
  PremisePat,
  SequentPat,
  StructPat,
  TwoPat,
} from './types';

export type PatOpts = {
  /** Accept metavariables (pattern mode). When false, only concrete objects (user input). */
  readonly vars: boolean;
  /** Values for symbolic counts in `A{n+1}`. */
  readonly params?: Readonly<Record<string, number>>;
  /** Arrow of the two-sided format (`⊢` Hilbert, `|∼` KLM): read as the sides separator. */
  readonly arrow?: SequentArrow;
  /** Read the whole text as a hypersequent even when it has a single component (V24). */
  readonly hyper?: boolean;
  /** Read the text as a struct sequent `X ⇒ Y` over the structural operators of the signature (V25). */
  readonly struct?: boolean;
  /** `sequent.holes: true`: contexts `Y⟦…⟧` (ASCII `Y[[…]]`) are allowed in struct patterns (P5.4a). */
  readonly holes?: boolean;
};

const CVAR = /^(?:Γ|Δ|Π|Σ|Θ|Λ|Ω|Ξ|Gamma|Delta|Pi|Sigma|Theta|Lambda|Omega|Xi)[0-9'′]*$/;
const MAPPED =
  /^(\S+?)\s*((?:Γ|Δ|Π|Σ|Θ|Λ|Ω|Ξ|Gamma|Delta|Pi|Sigma|Theta|Lambda|Omega|Xi)[0-9'′]*)$/;
/** Context variables of a hypersequent (by position, not by glyph: Ξ and Ω are also formula contexts). */
const HCVAR = /^(?:Γ|Δ|Π|Σ|Θ|Λ|Ω|Ξ|Ψ|Gamma|Delta|Pi|Sigma|Theta|Lambda|Omega|Xi|Om|Ps)[0-9'′]*$/;
const SVAR = /^[πδσχ][0-9'′]*$/;
const OPEN = '([{⟦';
const CLOSE = ')]}⟧';

// ---------------------------------------------------------------- scanning helpers

/** Split at depth 0 (over (), [] and {}) on the single character `sep`. */
function splitTop(text: string, sep: string): string[] {
  const parts: string[] = [];
  let depth = 0;
  let start = 0;
  for (let i = 0; i < text.length; i++) {
    const c = text.charAt(i);
    if (OPEN.includes(c)) depth++;
    else if (CLOSE.includes(c)) depth--;
    else if (c === sep && depth === 0) {
      parts.push(text.slice(start, i));
      start = i + 1;
    }
  }
  parts.push(text.slice(start));
  return parts;
}

type Arrow = {
  readonly idx: number;
  /** Length of the arrow including any attached level suffix. */
  readonly len: number;
  /** Length of the bare arrow symbol. */
  readonly baseLen: number;
  readonly anti: boolean;
  readonly level?: number;
  /** ASCII digits glued to the arrow (`=>1`) are ambiguous: level or the constant 1. */
  readonly ambiguous: boolean;
};

const SUBDIGITS = '₀₁₂₃₄₅₆₇₈₉';

/** Arrows at depth 0, with an optional attached level suffix (`⇒₁`, `=>_1`, `=>_{12}`, `=>1`). */
function findArrows(text: string): Arrow[] {
  const out: Arrow[] = [];
  let depth = 0;
  for (let i = 0; i < text.length; i++) {
    const c = text.charAt(i);
    if (OPEN.includes(c)) depth++;
    else if (CLOSE.includes(c)) depth--;
    else if (depth === 0) {
      let len = 0;
      let anti = false;
      if (c === '⇒') len = 1;
      else if (c === '⇏') {
        len = 1;
        anti = true;
      } else if (text.startsWith('=/>', i)) {
        len = 3;
        anti = true;
      } else if (text.startsWith('=>', i)) len = 2;
      if (len > 0) {
        let j = i + len;
        let digits = '';
        let ambiguous = false;
        const under = /^_(?:(\d+)|\{(\d+)\})/.exec(text.slice(j));
        if (under !== null) {
          digits = under[1] ?? under[2] ?? '';
          j += under[0].length;
        } else {
          while (j < text.length) {
            const ch = text.charAt(j);
            const sub = SUBDIGITS.indexOf(ch);
            if (sub >= 0) digits += String(sub);
            else if (ch >= '0' && ch <= '9') {
              digits += ch;
              ambiguous = true;
            } else break;
            j++;
          }
        }
        out.push({
          idx: i,
          len: j - i,
          baseLen: len,
          anti,
          ambiguous,
          ...(digits !== '' ? { level: Number(digits) } : {}),
        });
        i = j - 1;
      }
    }
  }
  return out;
}

const ARROW_TOKENS: Readonly<Record<SequentArrow, readonly string[]>> = {
  '⇒': [],
  '⊢': ['⊢', '|-'],
  '|∼': ['|∼', '|~'],
};

/** First depth-0 occurrence of the custom arrow: its index and length. */
function findCustomArrow(text: string, a: SequentArrow): { idx: number; len: number } | null {
  let depth = 0;
  for (let i = 0; i < text.length; i++) {
    const c = text.charAt(i);
    if (OPEN.includes(c)) depth++;
    else if (CLOSE.includes(c)) depth--;
    else if (depth === 0) {
      for (const tok of ARROW_TOKENS[a])
        if (text.startsWith(tok, i)) return { idx: i, len: tok.length };
    }
  }
  return null;
}

/** Index of the first depth-0 colon, or -1. */
function topColon(text: string): number {
  let depth = 0;
  for (let i = 0; i < text.length; i++) {
    const c = text.charAt(i);
    if (OPEN.includes(c)) depth++;
    else if (CLOSE.includes(c)) depth--;
    else if (c === ':' && depth === 0) return i;
  }
  return -1;
}

/** True when `text` is `( ... )` with the first paren closing at the end. */
function isWrapped(text: string, open: string, close: string): boolean {
  if (!text.startsWith(open) || !text.endsWith(close)) return false;
  let depth = 0;
  for (let i = 0; i < text.length; i++) {
    const c = text.charAt(i);
    if (OPEN.includes(c)) depth++;
    else if (CLOSE.includes(c)) {
      depth--;
      if (depth === 0 && i < text.length - 1) return false;
    }
  }
  return depth === 0;
}

function evalCount(expr: string, params: Readonly<Record<string, number>>): number {
  const e = expr.trim();
  if (/^\d+$/.test(e)) return Number(e);
  const m = /^([A-Za-z]\w*)\s*(?:([+-])\s*(\d+))?$/.exec(e);
  const base = m?.[1] !== undefined ? params[m[1]] : undefined;
  if (m === null || base === undefined) throw new ParseError(`Cannot evaluate count '{${expr}}'`);
  const k = m[3] !== undefined ? Number(m[3]) : 0;
  return m[2] === '-' ? base - k : base + k;
}

// ---------------------------------------------------------------- labels

export function parseLabelPat(text: string): LabelPat {
  const t = text.replace(/\s+/g, '');
  let i = 0;
  const fail = (m: string): never => {
    throw new ParseError(`${m} in label '${text}'`);
  };
  const prim = (): LabelPat => {
    const c = t.charAt(i);
    if (c === '(') {
      i++;
      const l = lab();
      if (t.charAt(i) !== ')') fail("Expected ')'");
      i++;
      return l;
    }
    if (c === '~') {
      i++;
      return { kind: 'bar', arg: prim() };
    }
    if (c === 's') {
      i++;
      return { kind: 's' };
    }
    if (c === 't') {
      i++;
      return { kind: 't' };
    }
    if (/[uvwxyz]/.test(c)) {
      let name = c;
      i++;
      while (/\d/.test(t.charAt(i))) name += t.charAt(i++);
      const v: LabelPat = { kind: 'lvar', name };
      if (t.charAt(i) === '̄') {
        i++;
        return { kind: 'bar', arg: v };
      }
      return v;
    }
    return fail(c === '' ? 'Unexpected end' : `Unexpected '${c}'`);
  };
  const lab = (): LabelPat => {
    const a = prim();
    if (i < t.length && t.charAt(i) !== ')') return { kind: 'pair', prem: a, conc: prim() };
    return a;
  };
  const l = lab();
  if (i < t.length) fail(`Unexpected '${t.charAt(i)}'`);
  return l;
}

/** Evaluate a variable-free label pattern. */
export function labelPatToLabel(l: LabelPat): Label {
  switch (l.kind) {
    case 's':
      return S;
    case 't':
      return T;
    case 'lvar':
      throw new ParseError(`Label variable '${l.name}' not allowed here`);
    case 'bar':
      return barLabel(labelPatToLabel(l.arg));
    case 'pair':
      return pairLabel(labelPatToLabel(l.prem), labelPatToLabel(l.conc));
  }
}

// ---------------------------------------------------------------- items

type Ctx = { readonly sig: Signature; readonly opts: PatOpts };

function needVars(ctx: Ctx, what: string): void {
  if (!ctx.opts.vars) throw new ParseError(`${what} not allowed in concrete input`);
}

function parseItems<P>(text: string, ctx: Ctx, one: (t: string) => P): Item<P>[] {
  const t = text.trim();
  if (t === '') return [];
  return splitTop(t, ',').map((raw) => parseItem(raw.trim(), ctx, one));
}

/** The id of the prefix unary connective written `text` (glyph or alias), if any. */
function prefixUnaryId(text: string, sig: Signature): string | undefined {
  for (const d of sig.connectives.values()) {
    if (d.arity === 1 && d.fixity === 'prefix' && (d.unicode === text || d.aliases.includes(text)))
      return d.id;
  }
  return undefined;
}

function parseItem<P>(part: string, ctx: Ctx, one: (t: string) => P): Item<P> {
  if (part === '') throw new ParseError('Empty item');
  if (CVAR.test(part)) {
    needVars(ctx, `Context variable '${part}'`);
    return { kind: 'cvar', name: part };
  }
  const mp = MAPPED.exec(part);
  if (mp !== null && mp[1] !== undefined && mp[2] !== undefined) {
    // `□Δ`: a prefix unary connective applied to a context variable (V23)
    const op = prefixUnaryId(mp[1], ctx.sig);
    if (op !== undefined) {
      needVars(ctx, `Mapped context '${part}'`);
      return { kind: 'mapped', op, name: mp[2] };
    }
  }
  const m = /^(.*?)\{([^{}]*)\}$/s.exec(part);
  if (m !== null && m[1] !== undefined && m[2] !== undefined && m[1].trim() !== '') {
    needVars(ctx, 'Copies');
    return { kind: 'copies', pat: one(m[1].trim()), n: evalCount(m[2], ctx.opts.params ?? {}) };
  }
  return { kind: 'one', pat: one(part) };
}

function formulaOne(ctx: Ctx): (t: string) => FormulaPat {
  return (t) => {
    const p = parseFormulaPat(t, ctx.sig, { vars: ctx.opts.vars });
    return ctx.opts.vars ? p : resolvePat(p, ctx.sig);
  };
}

const ANNOTATION = /^\s*\^\s*(?:\{([^}]*)\}|([a-z]+))/;
const ANNOTATED_INF = /^\s*\(.*(?:⇒|=>)\s*\^/s;

/** Structural equality of two label patterns. */
const sameLabelPat = (a: LabelPat, b: LabelPat): boolean => JSON.stringify(a) === JSON.stringify(b);

type InfParse = { readonly pat: InfPat; readonly ann?: LabelPat };

/**
 * An inference object. `(Γ ⇒^{ll'} Δ)` carries the label of its main arrow. The annotation is only
 * meaningful on the outermost inference of a labelled item (`allowAnn`), where it acts as the
 * label of the item; inner inferences take their label from the label tree of the outer one.
 */
function parseInfAnn(text: string, ctx: Ctx, allowAnn: boolean): InfParse {
  const t = text.trim();
  if (isWrapped(t, '(', ')')) {
    const inner = t.slice(1, -1);
    const arrows = findArrows(inner);
    if (arrows.length > 1) throw new ParseError(`More than one arrow in '${text}'`);
    const a = arrows[0];
    if (a !== undefined) {
      let end = a.idx + a.baseLen;
      const ann = ANNOTATION.exec(inner.slice(end));
      let label: LabelPat | undefined;
      if (ann !== null) {
        if (!allowAnn) {
          throw new ParseError(
            `The arrow annotation in '${text}' is only allowed on the main inference of a labelled item`,
          );
        }
        label = parseLabelPat(ann[1] ?? ann[2] ?? '');
        end += ann[0].length;
      }
      const sub = (s: string): Item<InfPat>[] =>
        parseItems(s, ctx, (x) => parseInfAnn(x, ctx, false).pat);
      const pat: InfPat = {
        kind: 'inf',
        left: sub(inner.slice(0, a.idx)),
        right: sub(inner.slice(end)),
      };
      return label === undefined ? { pat } : { pat, ann: label };
    }
  }
  return { pat: formulaOne(ctx)(t) };
}

function parseLItem(part: string, ctx: Ctx): Item<LItemPat> {
  const c = topColon(part);
  if (c < 0) {
    // no label prefix: the annotation of `(Γ ⇒^{ll'} Δ)` is the label of the item
    const r = parseInfAnn(part, ctx, true);
    if (r.ann === undefined) throw new ParseError(`Expected 'label:body' in '${part}'`);
    if (!ctx.opts.vars) labelPatToLabel(r.ann); // reject variables eagerly
    return { kind: 'one', pat: { label: r.ann, body: r.pat } };
  }
  const labelText = part.slice(0, c).trim();
  const bodyText = part.slice(c + 1).trim();
  const label = parseLabelPat(labelText);
  if (!ctx.opts.vars) labelPatToLabel(label); // reject variables eagerly
  if (CVAR.test(bodyText)) {
    needVars(ctx, `Context variable '${bodyText}'`);
    return { kind: 'lcvar', label, name: bodyText };
  }
  const body = parseInfAnn(bodyText, ctx, true);
  if (body.ann !== undefined && !sameLabelPat(body.ann, label)) {
    throw new ParseError(
      `The arrow annotation of '${part}' contradicts the label prefix '${labelText}'`,
    );
  }
  return { kind: 'one', pat: { label, body: body.pat } };
}

// ---------------------------------------------------------------- sequents

function parseLabelledSide(text: string, ctx: Ctx): Item<LItemPat>[] {
  const t = text.trim();
  if (t === '') return [];
  return splitTop(t, ',').map((raw) => {
    const part = raw.trim();
    if (CVAR.test(part)) {
      needVars(ctx, `Context variable '${part}'`);
      return { kind: 'cvar', name: part } as const;
    }
    return parseLItem(part, ctx);
  });
}

function parseMetaSide(text: string, ctx: Ctx): Item<SequentPat>[] {
  const t = text.trim();
  if (t === '') return [];
  if (!isWrapped(t, '[', ']')) throw new ParseError(`Expected '[ ... ]' in '${text}'`);
  const inner = t.slice(1, -1).trim();
  if (inner === '') return [];
  return splitTop(inner, ';').map((raw) =>
    parseItem(raw.trim(), ctx, (x) => parseSequentCtx(x, ctx)),
  );
}

/**
 * Split a hypersequent at the depth-0 separators `‖` and `||`. A single `|` is the separator
 * of three-sided sequents and a part of the arrows `|-` and `|∼`: it never splits here.
 */
function splitHyper(text: string): string[] {
  const parts: string[] = [];
  let depth = 0;
  let start = 0;
  for (let i = 0; i < text.length; i++) {
    const c = text.charAt(i);
    if (OPEN.includes(c)) depth++;
    else if (CLOSE.includes(c)) depth--;
    else if (depth === 0 && c === '‖') {
      parts.push(text.slice(start, i));
      start = i + 1;
    } else if (depth === 0 && c === '|' && text.charAt(i + 1) === '|') {
      parts.push(text.slice(start, i));
      i++;
      start = i + 1;
    }
  }
  parts.push(text.slice(start));
  return parts;
}

function parseHyper(parts: readonly string[], ctx: Ctx): SequentPat {
  const components = parts.map((raw): Item<TwoPat> => {
    const part = raw.trim();
    if (part === '') throw new ParseError('Empty component in a hypersequent');
    if (HCVAR.test(part)) {
      needVars(ctx, `Context variable '${part}'`);
      return { kind: 'cvar', name: part };
    }
    const c = parseSequentCtx(part, ctx);
    if (c.fmt !== 'two') throw new ParseError(`A component must be a two-sided sequent: '${part}'`);
    return { kind: 'one', pat: { fmt: 'two', left: c.left, right: c.right } };
  });
  return { fmt: 'hyper', components };
}

// ---------------------------------------------------------------- structures (V25)

const SVAR_S = /^[XYZWUV][0-9'′]*$/;
/** `Y⟦` or its ASCII alias `Y[[`: the head of a context pattern. */
const CTX_HEAD = /^([XYZWUV][0-9'′]*)\s*(⟦|\[\[)/;
type Glyph = { readonly text: string; readonly spec: StructOpSpec };
type Parsed = StructPat | { readonly kind: 'restname'; readonly name: string };

const structGlyphs = (sig: Signature): Glyph[] =>
  [...sig.structOps.values()]
    .flatMap((spec) => [spec.unicode, ...(spec.aliases ?? [])].map((text) => ({ text, spec })))
    .sort((a, b) => b.text.length - a.text.length);

const isWordChar = (c: string): boolean => /[A-Za-z0-9_'′]/.test(c);

/** Occurrences at depth 0 of the glyphs of the operators of arity >= 1 (word glyphs: whole tokens only). */
function scanOps(text: string, glyphs: readonly Glyph[]): { idx: number; len: number; spec: StructOpSpec }[] {
  const out: { idx: number; len: number; spec: StructOpSpec }[] = [];
  let depth = 0;
  for (let i = 0; i < text.length; i++) {
    const c = text.charAt(i);
    if (OPEN.includes(c)) depth++;
    else if (CLOSE.includes(c)) depth--;
    else if (depth === 0) {
      for (const g of glyphs) {
        if (g.spec.arity === 0 || !text.startsWith(g.text, i)) continue;
        if (/^[A-Za-z]/.test(g.text) && (isWordChar(text.charAt(i - 1)) || isWordChar(text.charAt(i + g.text.length)))) continue;
        out.push({ idx: i, len: g.text.length, spec: g.spec });
        i += g.text.length - 1;
        break;
      }
    }
  }
  return out;
}

/** A node; nested nodes of the same `ac` operator are merged (the pattern is canonical like a structure). */
function mkSNode(spec: StructOpSpec, args: readonly Parsed[]): StructPat {
  const flat: StructPat[] = [];
  let rest: string | undefined;
  const setRest = (r: string): void => {
    if (rest !== undefined) throw new ParseError(`More than one '…' rest in an '${spec.unicode}' node`);
    rest = r;
  };
  for (const a of args) {
    if (a.kind === 'restname') {
      if (spec.ac === undefined) throw new ParseError(`'…' is only allowed under an ac operator`);
      setRest(a.name);
    } else if (spec.ac !== undefined && a.kind === 'snode' && a.op === spec.id) {
      flat.push(...a.args);
      if (a.rest !== undefined) setRest(a.rest);
    } else flat.push(a);
  }
  return { kind: 'snode', op: spec.id, args: flat, ...(rest !== undefined ? { rest } : {}) };
}

function parseStruct(text: string, ctx: Ctx, glyphs: readonly Glyph[]): Parsed {
  const t = text.trim();
  if (t === '') throw new ParseError('Empty structure');
  const sub = (s: string): StructPat => {
    const r = parseStruct(s, ctx, glyphs);
    if (r.kind === 'restname') throw new ParseError(`'…' must be an operand of an ac operator: '${text}'`);
    return r;
  };
  const nullary = glyphs.find((g) => g.spec.arity === 0 && g.text === t);
  if (nullary !== undefined) return { kind: 'snode', op: nullary.spec.id, args: [] };
  const ell = /^(?:…|\.\.\.)\s*(\S+)$/.exec(t);
  if (ell?.[1] !== undefined) {
    if (!/^[\p{L}][\p{L}0-9'′]*$/u.test(ell[1])) throw new ParseError(`Invalid rest name in '${text}'`);
    needVars(ctx, 'Rest');
    return { kind: 'restname', name: ell[1] };
  }
  const occ = scanOps(t, glyphs);
  const infix = occ.filter((o) => o.spec.fixity.startsWith('infix'));
  if (infix.length > 0) {
    const prec = Math.min(...infix.map((o) => o.spec.prec));
    const level = infix.filter((o) => o.spec.prec === prec);
    const fixities = new Set(level.map((o) => o.spec.fixity));
    if (fixities.size > 1) throw new ParseError(`Cannot mix operators of precedence ${prec} in '${text}'`);
    const at = level[0] as (typeof level)[number];
    if (at.spec.fixity === 'infixn' && level.length > 1 && !(at.spec.ac !== undefined && level.every((o) => o.spec.id === at.spec.id)))
      throw new ParseError(`'${at.spec.unicode}' is not associative: use parentheses in '${text}'`);
    const cut = at.spec.fixity === 'infixr' ? at : (level[level.length - 1] as typeof at);
    const left = parseStruct(t.slice(0, cut.idx), ctx, glyphs);
    const right = parseStruct(t.slice(cut.idx + cut.len), ctx, glyphs);
    return mkSNode(cut.spec, [left, right]);
  }
  const first = occ[0];
  if (first !== undefined && first.idx === 0 && first.spec.fixity === 'prefix') {
    return mkSNode(first.spec, [sub(t.slice(first.len))]);
  }
  const last = occ[occ.length - 1];
  if (last !== undefined && last.idx + last.len === t.length && last.spec.fixity === 'postfix') {
    return mkSNode(last.spec, [sub(t.slice(0, last.idx))]);
  }
  if (occ.length > 0) throw new ParseError(`Misplaced structural operator in '${text}'`);
  if (isWrapped(t, '(', ')')) return parseStruct(t.slice(1, -1), ctx, glyphs);
  const cm = CTX_HEAD.exec(t);
  if (cm?.[1] !== undefined && cm[2] !== undefined) {
    // `Y⟦fill⟧` (ASCII alias `Y[[fill]]`): the whole text must be one bracketed fill
    const rest = t.slice(cm[0].length - cm[2].length);
    const [open, close] = cm[2] === '⟦' ? ['⟦', '⟧'] : ['[', ']'];
    const body =
      cm[2] === '⟦'
        ? isWrapped(rest, open, close)
          ? rest.slice(1, -1)
          : null
        : isWrapped(rest, '[', ']') && isWrapped(rest.slice(1, -1), '[', ']')
          ? rest.slice(2, -2)
          : null;
    if (body === null) throw new ParseError(`Malformed context '${t}': expected ${cm[1]}⟦…⟧`);
    if (ctx.opts.holes !== true) {
      throw new ParseError(
        `Context '${cm[1]}⟦…⟧' needs a calculus with sequent.holes: true (not enabled here)`,
      );
    }
    needVars(ctx, `Context '${cm[1]}⟦…⟧'`);
    return { kind: 'ctx', name: cm[1], fill: sub(body) };
  }
  if (SVAR_S.test(t)) {
    needVars(ctx, `Structure variable '${t}'`);
    return { kind: 'svar', name: t };
  }
  return { kind: 'sleaf', pat: formulaOne(ctx)(t) };
}

function parseStructSequent(text: string, ctx: Ctx): SequentPat {
  const t = text.trim();
  const glyphs = structGlyphs(ctx.sig);
  let cut: { idx: number; len: number } | null = null;
  if (ctx.opts.arrow !== undefined && ctx.opts.arrow !== '⇒') cut = findCustomArrow(t, ctx.opts.arrow);
  if (cut === null) {
    const arrows = findArrows(t);
    if (arrows.length !== 1) throw new ParseError(`Expected exactly one arrow in '${text}'`);
    const a = arrows[0] as Arrow;
    if (a.anti || a.level !== undefined) throw new ParseError(`Unsupported arrow in '${text}'`);
    cut = { idx: a.idx, len: a.baseLen };
  }
  const side = (s: string): StructPat => {
    const r = parseStruct(s, ctx, glyphs);
    if (r.kind === 'restname') throw new ParseError(`'…' must be an operand of an ac operator: '${text}'`);
    return r;
  };
  const result: SequentPat = {
    fmt: 'struct',
    left: side(t.slice(0, cut.idx)),
    right: side(t.slice(cut.idx + cut.len)),
  };
  const clash = ctxNameClashes(result, []);
  if (clash.length > 0) {
    throw new ParseError(
      `'${clash.join("', '")}' is used both as a context ${clash[0]}⟦…⟧ and as a structure variable in '${text}'`,
    );
  }
  return result;
}

function parseSequentCtx(text: string, ctx: Ctx): SequentPat {
  const t = text.trim();
  const hparts = splitHyper(t);
  if (hparts.length > 1) return parseHyper(hparts, ctx);
  const formulas = formulaOne(ctx);
  const fitems = (s: string): Item<FormulaPat>[] => parseItems(s, ctx, formulas);
  if (ctx.opts.arrow !== undefined && ctx.opts.arrow !== '⇒') {
    const ca = findCustomArrow(t, ctx.opts.arrow);
    if (ca !== null) {
      return {
        fmt: 'two',
        left: fitems(t.slice(0, ca.idx)),
        right: fitems(t.slice(ca.idx + ca.len)),
      };
    }
  }
  if (t.startsWith('⊢') || t.startsWith('|-')) {
    return { fmt: 'one', items: fitems(t.slice(t.startsWith('⊢') ? 1 : 2)) };
  }
  const arrows = findArrows(t);
  if (arrows.length > 1) throw new ParseError(`More than one arrow in '${text}'`);
  const a0 = arrows[0];
  if (a0 !== undefined) {
    const lhs = t.slice(0, a0.idx);
    let a: Arrow = a0;
    let rhs = t.slice(a0.idx + a0.len);
    if (a0.level !== undefined && a0.ambiguous) {
      // `=>1` is a level only if some side is written in [ ], or both sides are empty;
      // otherwise the digit belongs to the right-hand side (the constant 1: `p =>1` is `p ⇒ 1`).
      const bracketed = [lhs, rhs].some((s) => s.trim().startsWith('['));
      const bothEmpty = lhs.trim() === '' && rhs.trim() === '';
      if (!bracketed && !bothEmpty) {
        const { level: _drop, ...rest } = a0;
        a = { ...rest, len: a0.baseLen, ambiguous: false };
        rhs = t.slice(a0.idx + a0.baseLen);
      }
    }
    if (a.level !== undefined) {
      if (a.level < 1) throw new ParseError(`Level must be at least 1 in '${text}'`);
      return {
        fmt: 'meta',
        level: a.level,
        anti: a.anti,
        premises: parseMetaSide(lhs, ctx),
        conclusions: parseMetaSide(rhs, ctx),
      };
    }
    const hasLabels = [lhs, rhs].some((s) =>
      splitTop(s, ',').some((p) => topColon(p) >= 0 || ANNOTATED_INF.test(p)),
    );
    if (hasLabels) {
      if (a.anti) throw new ParseError('Labelled antisequents are not supported');
      return {
        fmt: 'labelled',
        left: parseLabelledSide(lhs, ctx),
        right: parseLabelledSide(rhs, ctx),
      };
    }
    return { fmt: a.anti ? 'anti' : 'two', left: fitems(lhs), right: fitems(rhs) };
  }
  const bars = splitTop(t, '|');
  if (bars.length === 3) {
    const [z, h, o] = bars as [string, string, string];
    return { fmt: 'three', zero: fitems(z), half: fitems(h), one: fitems(o) };
  }
  if (SVAR.test(t)) {
    needVars(ctx, `Sequent variable '${t}'`);
    return { fmt: 'svar', name: t };
  }
  throw new ParseError(`Cannot parse sequent '${text}'`);
}

/** Parse the text of a sequent pattern (rule schemas) or, with `vars: false`, a concrete sequent. */
export function parseSequentPat(
  text: string,
  sig: Signature,
  opts: PatOpts = { vars: true },
): SequentPat {
  const c: Ctx = { sig, opts };
  if (opts.struct === true) return parseStructSequent(text, c);
  if (opts.hyper === true) {
    return text.trim() === '' ? { fmt: 'hyper', components: [] } : parseHyper(splitHyper(text), c);
  }
  return parseSequentCtx(text, c);
}

/** Source form of a variadic premise (the YAML `each` block). */
export type EachPremiseSrc = {
  readonly each: {
    readonly bind: string;
    readonly over: string;
    readonly split?: { readonly connective: string; readonly into: readonly string[] };
    readonly rest?: { readonly name: string; readonly from: string; readonly only: string };
  };
  readonly seq: string;
};

/**
 * A premise: a sequent pattern, or the variadic form `{ each: { bind, over, split?, rest? }, seq }`
 * (`split` and `rest` are the projections used by the rule SR⊃ of G3LC; see docs/logic-format.md §9.6).
 */
export function parsePremisePat(
  src: string | EachPremiseSrc,
  sig: Signature,
  opts: PatOpts = { vars: true },
): PremisePat {
  if (typeof src === 'string') return parseSequentPat(src, sig, opts);
  return {
    fmt: 'each',
    bind: src.each.bind,
    over: src.each.over,
    ...(src.each.split !== undefined
      ? { split: { op: src.each.split.connective, into: src.each.split.into } }
      : {}),
    ...(src.each.rest !== undefined
      ? { rest: { name: src.each.rest.name, from: src.each.rest.from, only: src.each.rest.only } }
      : {}),
    pat: parseSequentPat(src.seq, sig, opts),
  };
}

// ---------------------------------------------------------------- conditions

function parseClass(text: string): FormulaClass {
  const t = text.trim();
  if (t === 'atom' || t === 'negAtom' || t === 'literal' || t === 'const' || t === 'pred') return t;
  if (t === 'atomic') return t;
  const m = /^(const|negConst|head|pred|built):(\w+)$/.exec(t);
  if (m?.[1] === 'pred' && m[2] !== undefined) return { pred: m[2] };
  if (m?.[1] === 'const' && m[2] !== undefined) return { const: m[2] };
  if (m?.[1] === 'negConst' && m[2] !== undefined) return { negConst: m[2] };
  if (m?.[1] === 'head' && m[2] !== undefined) return { head: m[2] };
  if (m?.[1] === 'built' && m[2] !== undefined) return { built: m[2] };
  throw new ParseError(`Unknown formula class '${text}'`);
}

const parseClasses = (text: string): FormulaClass[] => text.split('|').map(parseClass);

/**
 * Parse a rule condition such as `atom(P)`, `each(Γ, literal|const)` or `not(empty(Γ))`. `scope` is
 * the id of the owning rule, recorded in the `fresh` conditions (also nested ones).
 */
export function parseCondition(text: string, sig: Signature, scope?: string): Condition {
  const t = text.trim();
  const m = /^([A-Za-z]+)\s*\((.*)\)$/s.exec(t);
  if (m?.[1] === undefined || m[2] === undefined)
    throw new ParseError(`Cannot parse condition '${text}'`);
  const name = m[1];
  if (name === 'valid') {
    // the argument is a whole sequent, whose commas must not be split
    const seq = parseSequentPat(m[2], sig, { vars: true });
    if (seq.fmt !== 'two') {
      throw new ParseError(`'valid' expects a two-sided sequent 'A ⇒ B' in '${text}'`);
    }
    return { kind: 'semValid', seq: { fmt: 'two', left: seq.left, right: seq.right } };
  }
  const args = splitTop(m[2], ',').map((s) => s.trim());
  const arg = (i: number): string => {
    const v = args[i];
    if (v === undefined || v === '') throw new ParseError(`Missing argument ${i + 1} in '${text}'`);
    return v;
  };
  const arity = (n: number): void => {
    if (args.length !== n) throw new ParseError(`'${name}' expects ${n} argument(s) in '${text}'`);
  };
  switch (name) {
    case 'atom':
    case 'negAtom':
    case 'literal':
    case 'const':
      arity(1);
      return { kind: 'is', fvar: arg(0), cls: [name] };
    case 'is':
      arity(2);
      return { kind: 'is', fvar: arg(0), cls: parseClasses(arg(1)) };
    case 'each':
      arity(2);
      return { kind: 'each', cvar: arg(0), cls: parseClasses(arg(1)) };
    case 'nonempty':
    case 'empty':
      arity(1);
      return { kind: name, cvar: arg(0) };
    case 'disjoint':
      arity(2);
      return { kind: 'disjoint', a: arg(0), b: arg(1) };
    case 'noComplementary':
      arity(1);
      return { kind: 'noComplementary', cvar: arg(0) };
    case 'contains':
    case 'lacks':
      arity(2);
      return { kind: name, cvar: arg(0), pat: parseFormulaPat(arg(1), sig, { vars: true }) };
    case 'notEmptySequent':
      arity(1);
      return { kind: 'notEmptySequent', svar: arg(0) };
    case 'axiomInstances':
      arity(2);
      return { kind: 'axiomInstances', cvar: arg(0), calculus: arg(1) };
    case 'fresh':
      arity(1);
      return { kind: 'fresh', tvar: arg(0), ...(scope !== undefined ? { scope } : {}) };
    case 'not':
      arity(1);
      return { kind: 'not', c: parseCondition(arg(0), sig, scope) };
    case 'any':
      return { kind: 'any', cs: args.map((a) => parseCondition(a, sig, scope)) };
    default:
      throw new ParseError(`Unknown condition '${name}'`);
  }
}
