// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Tokens: the pieces a sequent is built from in the builder. A sequent is a list of tokens that
// is turned into text and read by the ordinary parser; nothing here knows what a token means.

import type { SequentArrow } from '../../core/sequents/types';
import { symbolTable } from '../../core/syntax/signature';
import type { Signature } from '../../core/syntax/signature';

export type TokenKind =
  'atom' | 'connective' | 'constant' | 'structure' | 'paren' | 'label' | 'text' | 'hole';

/** What a hole of an axiom block stands for. */
export type HoleSort = 'formula' | 'context' | 'label' | 'sequent';

export type Token = {
  readonly kind: TokenKind;
  readonly text: string;
  /** Postfix connectives attach to the formula before them (`p^⊥`). */
  readonly postfix?: true;
  /** A quantifier: it comes with its bound variable and never fills a hole by itself. */
  readonly binder?: true;
  /** Only for `hole`: the kind of thing that fills it. The text is the name of the variable. */
  readonly sort?: HoleSort;
};

export const TOKEN_KINDS: readonly TokenKind[] = [
  'atom',
  'connective',
  'constant',
  'structure',
  'paren',
  'label',
  'text',
  'hole',
];

export const HOLE_SORTS: readonly HoleSort[] = ['formula', 'context', 'label', 'sequent'];

/** MIME types of what the palette drags. */
export const TOKEN_MIME = 'application/x-cqent-token';
export const RULE_MIME = 'application/x-cqent-rule';
/** An axiom block: the payload is only the id of the rule (the schema is looked up, not trusted). */
export const AXIOM_MIME = 'application/x-cqent-axiom';

export const MAX_TOKEN_TEXT = 64;

const NO_SPACE_BEFORE = new Set([',', ';', ')', ']', '⌝']);
const NO_SPACE_AFTER = new Set(['(', '[', '⌜']);

/** The text of a list of tokens, as the parser expects it. */
export function tokensToText(tokens: readonly Token[]): string {
  let out = '';
  tokens.forEach((tk, i) => {
    const prev = tokens[i - 1];
    const glue =
      i === 0 ||
      tk.postfix === true ||
      NO_SPACE_BEFORE.has(tk.text) ||
      (prev !== undefined && NO_SPACE_AFTER.has(prev.text));
    // a label hole is shown with its colon, as the label that fills it will be
    out += (glue ? '' : ' ') + (tk.kind === 'hole' && tk.sort === 'label' ? `${tk.text}:` : tk.text);
  });
  return out;
}

// ------------------------------------------------------------------ editing

export type Edited = { readonly tokens: readonly Token[]; readonly caret: number };

const clamp = (caret: number, n: number): number => Math.max(0, Math.min(caret, n));

export function insertTokens(
  tokens: readonly Token[],
  caret: number,
  ins: readonly Token[],
): Edited {
  const at = clamp(caret, tokens.length);
  return {
    tokens: [...tokens.slice(0, at), ...ins, ...tokens.slice(at)],
    caret: at + ins.length,
  };
}

const isComma = (t: Token | undefined): boolean => t !== undefined && t.text === ',' && t.kind === 'structure';

/**
 * Remove the token at `i`. Emptying a context hole also removes the comma next to it (the one
 * after it, or else the one before it), so no dangling comma is left. `caret` is where the
 * caret goes when it was at `i` (or just after it).
 */
function removeAt(tokens: readonly Token[], i: number): Edited {
  const gone = tokens[i];
  if (isHole(gone) && gone.sort === 'context') {
    if (isComma(tokens[i + 1])) {
      return { tokens: [...tokens.slice(0, i), ...tokens.slice(i + 2)], caret: i };
    }
    if (i > 0 && isComma(tokens[i - 1])) {
      return { tokens: [...tokens.slice(0, i - 1), ...tokens.slice(i + 1)], caret: i - 1 };
    }
  }
  return { tokens: [...tokens.slice(0, i), ...tokens.slice(i + 1)], caret: i };
}

/** Backspace: remove the token before the caret. */
export function deleteBefore(tokens: readonly Token[], caret: number): Edited {
  const at = clamp(caret, tokens.length);
  if (at === 0) return { tokens, caret: 0 };
  return removeAt(tokens, at - 1);
}

/** Delete: remove the token after the caret. */
export function deleteAfter(tokens: readonly Token[], caret: number): Edited {
  const at = clamp(caret, tokens.length);
  if (at >= tokens.length) return { tokens, caret: at };
  const r = removeAt(tokens, at);
  return { tokens: r.tokens, caret: Math.min(at, r.caret) };
}

// ------------------------------------------------------------------ holes of an axiom block

export type Hole = Token & { readonly kind: 'hole'; readonly sort: HoleSort };

export const isHole = (t: Token | undefined): t is Hole =>
  t !== undefined && t.kind === 'hole' && t.sort !== undefined;

export const hasHoles = (tokens: readonly Token[]): boolean => tokens.some(isHole);

/** Indexes of the holes, left to right. */
export const holeIndexes = (tokens: readonly Token[]): number[] =>
  tokens.flatMap((t, i) => (isHole(t) ? [i] : []));

/** Does `fill` read as one parenthesised group, `( … )`? */
function isGroup(fill: readonly Token[]): boolean {
  if (fill.length < 2 || fill[0]?.text !== '(' || fill[fill.length - 1]?.text !== ')') return false;
  let depth = 0;
  for (let i = 0; i < fill.length; i++) {
    const text = fill[i]?.kind === 'paren' ? fill[i]?.text : undefined;
    if (text === '(') depth++;
    else if (text === ')') depth--;
    if (depth === 0 && i < fill.length - 1) return false;
  }
  return depth === 0;
}

/**
 * Fill the hole at `index` (and every hole of the same name and sort: they are bound). A compound
 * filling of a formula hole goes between parentheses. Null when `fill` does not suit the hole.
 * The caret goes just after the next hole that is still open, or to the end.
 */
export function fillHole(
  tokens: readonly Token[],
  index: number,
  fill: readonly Token[],
): Edited | null {
  const hole = tokens[index];
  if (!isHole(hole) || fill.length === 0 || fill.some((t) => isHole(t))) return null;
  // `∀ x` alone is not a formula
  if (fill.length <= 2 && fill[0]?.binder === true) return null;
  const single = fill.length === 1 ? fill[0] : undefined;
  if (hole.sort === 'label') {
    if (single === undefined || single.kind !== 'label') return null;
  } else if (hole.sort !== 'sequent' && single !== undefined) {
    if (single.kind !== 'atom' && single.kind !== 'constant') return null;
  }
  const put: readonly Token[] =
    hole.sort === 'formula' && fill.length > 1 && !isGroup(fill)
      ? [{ kind: 'paren', text: '(' }, ...fill, { kind: 'paren', text: ')' }]
      : fill;
  const out = tokens.flatMap((t) =>
    isHole(t) && t.text === hole.text && t.sort === hole.sort ? put : [t],
  );
  const next = out.findIndex(isHole);
  return { tokens: out, caret: next >= 0 ? next + 1 : out.length };
}

/** Fill the hole that is selected (the one just before the caret), if there is one. */
export function fillAtCaret(
  tokens: readonly Token[],
  caret: number,
  fill: readonly Token[],
): Edited | null {
  const at = clamp(caret, tokens.length);
  return at > 0 && isHole(tokens[at - 1]) ? fillHole(tokens, at - 1, fill) : null;
}

/**
 * Tab (`dir` 1) and Shift+Tab (-1) between holes: the new caret (just after the hole that is
 * reached), or null when there is no other hole in that direction.
 */
export function moveToHole(tokens: readonly Token[], caret: number, dir: 1 | -1): number | null {
  const at = clamp(caret, tokens.length);
  const here = at > 0 && isHole(tokens[at - 1]) ? at - 1 : -1;
  const holes = holeIndexes(tokens);
  const target =
    dir === 1
      ? holes.find((i) => i > (here >= 0 ? here : at - 1))
      : [...holes].reverse().find((i) => i < (here >= 0 ? here : at));
  return target === undefined ? null : target + 1;
}

// ------------------------------------------------------------------ typed text

const SUB = '₀₁₂₃₄₅₆₇₈₉';
const toSub = (digits: string): string =>
  [...digits].map((d) => SUB.charAt(Number(d))).join('');

const IDENT = /^[A-Za-z][A-Za-z0-9_'′]*/;
const ARROW = /^(⇒|⇏|=\/>|=>)(?:_\{(\d+)\}|_(\d+)|([₀-₉]+))?/;
const LABEL = /^(?:~?[st]|[uvwxyz][0-9]*)(?=\s*:)/;

const structure = (text: string): Token => ({ kind: 'structure', text });
const c0 = (s: string): string => s.charAt(0);

/**
 * Read what the user typed into tokens. Anything unknown stays as `text`, and the parser says why.
 * `arrow` is the turnstile of the sequent format of the logic: `|∼` (also typed `|~`) is one
 * structural token only in a logic that has it, since `|` alone separates the parts of a
 * three-sided sequent and `∼` is a connective.
 */
export function tokenize(text: string, sig: Signature, arrow?: SequentArrow): Token[] {
  const table = symbolTable(sig);
  // the structural operators of display calculi and bunches, longest glyph or alias first
  const structural = [...sig.structOps.values()]
    .flatMap((op) =>
      [op.unicode, ...(op.aliases ?? [])].map((text) => ({ text, postfix: op.fixity === 'postfix', unicode: op.unicode })),
    )
    .sort((a, b) => b.text.length - a.text.length);
  const isWordChar = (ch: string): boolean => /[A-Za-z0-9_'′]/.test(ch);
  const out: Token[] = [];
  let pos = 0;
  while (pos < text.length) {
    const rest = text.slice(pos);
    const ws = /^\s+/.exec(rest);
    if (ws !== null) {
      pos += ws[0].length;
      continue;
    }
    const arrowAt = ARROW.exec(rest);
    if (arrowAt !== null) {
      const head = arrowAt[1] === '⇏' || arrowAt[1] === '=/>' ? '⇏' : '⇒';
      const level = arrowAt[2] ?? arrowAt[3];
      const sub = arrowAt[4] ?? (level !== undefined ? toSub(level) : '');
      out.push(structure(head + sub));
      pos += arrowAt[0].length;
      continue;
    }
    if (arrow === '|∼' && (rest.startsWith('|∼') || rest.startsWith('|~'))) {
      out.push(structure('|∼'));
      pos += 2;
      continue;
    }
    // a word glyph (`I`) is an operator only as a whole word
    const op = structural.find(
      (g) =>
        rest.startsWith(g.text) &&
        !(/^[A-Za-z]/.test(g.text) && isWordChar(rest.charAt(g.text.length))),
    );
    if (op !== undefined) {
      out.push({ kind: 'structure', text: op.unicode, ...(op.postfix ? { postfix: true as const } : {}) });
      pos += op.text.length;
      continue;
    }
    if (c0(rest) === '‖') {
      out.push(structure('‖'));
      pos += 1;
      continue;
    }
    if (rest.startsWith('|-')) {
      out.push(structure('⊢'));
      pos += 2;
      continue;
    }
    const c = rest.charAt(0);
    if (c === '⊢' || c === '|') {
      out.push(structure(c));
      pos += 1;
      continue;
    }
    if (c === ',' || c === ';') {
      out.push({ kind: 'structure', text: c });
      pos += 1;
      continue;
    }
    if (c === '(' || c === ')' || c === '[' || c === ']' || c === '⌜' || c === '⌝') {
      out.push({ kind: 'paren', text: c });
      pos += 1;
      continue;
    }
    const lab = LABEL.exec(rest);
    if (lab !== null) {
      const colon = rest.indexOf(':', lab[0].length);
      out.push({ kind: 'label', text: `${lab[0]}:` });
      pos += colon + 1;
      continue;
    }
    const id = IDENT.exec(rest);
    if (id !== null) {
      const word = table.words.get(id[0]);
      if (word !== undefined) {
        out.push(connectiveToken(word.unicode, word.arity, word.fixity));
      } else {
        out.push({ kind: 'atom', text: id[0] });
      }
      pos += id[0].length;
      continue;
    }
    const sym = table.symbols.find((s) => rest.startsWith(s.text));
    if (sym !== undefined) {
      out.push(connectiveToken(sym.decl.unicode, sym.decl.arity, sym.decl.fixity));
      pos += sym.text.length;
      continue;
    }
    out.push({ kind: 'text', text: c });
    pos += 1;
  }
  return out;
}

export function connectiveToken(unicode: string, arity: number, fixity: string): Token {
  if (arity === 0) return { kind: 'constant', text: unicode };
  return fixity === 'postfix'
    ? { kind: 'connective', text: unicode, postfix: true }
    : { kind: 'connective', text: unicode };
}

// ------------------------------------------------------------------ validation of foreign data

/** Is `x` a well formed token (it may come from a drag or from a file)? */
export function isToken(x: unknown): x is Token {
  if (typeof x !== 'object' || x === null) return false;
  const o = x as { kind?: unknown; text?: unknown; postfix?: unknown; binder?: unknown; sort?: unknown };
  return (
    typeof o.kind === 'string' &&
    (TOKEN_KINDS as readonly string[]).includes(o.kind) &&
    typeof o.text === 'string' &&
    o.text.length > 0 &&
    o.text.length <= MAX_TOKEN_TEXT &&
    (o.postfix === undefined || o.postfix === true) &&
    (o.binder === undefined || o.binder === true) &&
    // a hole says what fills it; nothing else carries a sort
    (o.kind === 'hole'
      ? typeof o.sort === 'string' && (HOLE_SORTS as readonly string[]).includes(o.sort)
      : o.sort === undefined) &&
    Object.keys(o).every((k) => k === 'kind' || k === 'text' || k === 'postfix' || k === 'binder' || k === 'sort')
  );
}

/** A copy of a valid token with only its known members. */
export function cleanToken(t: Token): Token {
  return {
    kind: t.kind,
    text: t.text,
    ...(t.postfix === true ? { postfix: true as const } : {}),
    ...(t.binder === true ? { binder: true as const } : {}),
    ...(t.sort !== undefined ? { sort: t.sort } : {}),
  };
}

/** The rule id of an axiom block being dragged, or null when the payload is not ours. */
export function readDraggedAxiom(dt: Pick<DataTransfer, 'getData'> | null): string | null {
  if (dt === null) return null;
  const id = dt.getData(AXIOM_MIME);
  return id !== '' && id.length <= 200 ? id : null;
}

/** The tokens of a drag, or null when the payload is not ours. */
export function readDraggedTokens(dt: Pick<DataTransfer, 'getData'> | null): Token[] | null {
  if (dt === null) return null;
  const raw = dt.getData(TOKEN_MIME);
  if (raw === '') return null;
  try {
    const v: unknown = JSON.parse(raw);
    if (Array.isArray(v) && v.length > 0 && v.length <= 16 && v.every(isToken)) {
      return v.map(cleanToken);
    }
  } catch {
    // a foreign payload is simply not ours
  }
  return null;
}
