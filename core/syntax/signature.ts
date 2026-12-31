// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import type { Formula, FormulaPat, Term } from './formula';

export type Fixity = 'prefix' | 'postfix' | 'infixl' | 'infixr' | 'infixn';

export type ConnectiveDecl = {
  readonly id: string;
  readonly arity: number;
  readonly fixity: Fixity;
  readonly prec: number;
  readonly unicode: string;
  readonly aliases: readonly string[];
  /** LaTeX for the symbol. Postfix connectives: the exact suffix, e.g. `^{\perp}`. */
  readonly latex: string;
  /** Quantifier (∀, ∃): arity 1, prefix; written `∀x A` and binds the variable `x` in `A`. */
  readonly binder?: boolean;
};

/** Variables of first order: base names (x, y, z) and, if `indexed`, also x1, x2, x′. */
export type VariableSpec = { readonly names: ReadonlySet<string>; readonly indexed: boolean };

/** A predicate over terms: `tr` (T t) and `val` (Val(t, u)). */
export type PredicateDecl = {
  readonly id: string;
  readonly arity: number;
  readonly unicode: string;
  readonly aliases: readonly string[];
  readonly latex: string;
};

export type Abbreviation = {
  readonly params: readonly string[];
  readonly body: FormulaPat;
};

/** A structural operator of display calculi and bunches (V25): `I`, `*`, `∘`, `;` ... */
export type StructOpSpec = {
  readonly id: string;
  /** 0: a unit (I, ∅), 1 or 2. */
  readonly arity: number;
  readonly unicode: string;
  readonly aliases?: readonly string[];
  readonly latex: string;
  readonly fixity: 'nullary' | 'prefix' | 'postfix' | 'infixl' | 'infixr' | 'infixn';
  readonly prec: number;
  /** Associative and commutative (binary): canonicalised on construction. `set`: also idempotent. */
  readonly ac?: 'multiset' | 'set';
  /** LR of Paoli (P5.3c). */
  readonly sort?: 'both' | 'ant' | 'cons' | 'flip';
  readonly arg_sorts?: readonly ('ant' | 'cons' | 'both')[];
};

export type Signature = {
  readonly connectives: ReadonlyMap<string, ConnectiveDecl>; // includes constants (arity 0)
  readonly abbreviations: ReadonlyMap<string, Abbreviation>;
  readonly duals?: ReadonlyMap<string, string>; // tensor<->par with<->plus one<->bot top<->zero ofcourse<->whynot
  readonly atomNegation?: string; // 'lneg': p^⊥, only on atoms (negative normal form)
  readonly predicates: ReadonlyMap<string, PredicateDecl>;
  /** τ: the denotation of every declared name. Closed: it only mentions declared names. */
  readonly names: ReadonlyMap<string, Formula>;
  /** Structural operators (display, bunches); empty for formula-only logics. */
  readonly structOps: ReadonlyMap<string, StructOpSpec>;
  /** First-order variables (empty for propositional logics). */
  readonly variables: VariableSpec;
  /** First-order function symbols with their arity; constants have arity 0. */
  readonly functions: ReadonlyMap<string, number>;
};

const INDEX_SUFFIX = /(\d+|[′']+)$/;

/** Is `name` a variable of the signature (a base name, or a base name with an index or primes)? */
export function isVariable(sig: Signature, name: string): boolean {
  const { names, indexed } = sig.variables;
  if (names.has(name)) return true;
  if (!indexed) return false;
  const base = name.replace(INDEX_SUFFIX, '');
  return base !== name && names.has(base);
}

/** Base name of a variable (without index or primes), for fresh renaming. */
export const variableBase = (name: string): string => name.replace(INDEX_SUFFIX, '') || name;

/** Raised when the vocabulary of a signature is inconsistent (collisions, open name tables). */
export class SignatureError extends Error {
  constructor(message: string) {
    super(message);
    this.name = 'SignatureError';
  }
}

/** Spelling allowed for a name: no blanks, parentheses, commas or quotation marks. */
const NAME_TEXT = /^[^\s(),[\]⌜⌝]+$/;

const predTexts = (p: PredicateDecl): string[] => [p.unicode, ...p.aliases];

/**
 * Connectives with the aliases in `taken` removed (V7: a predicate or a name takes over the
 * alias of a connective, e.g. `T` of ⊤ or `λ` of ½). Primary glyphs are never taken: they raise
 * an error naming the culprit.
 */
function shadow(
  connectives: ReadonlyMap<string, ConnectiveDecl>,
  taken: ReadonlyMap<string, string>, // text -> what takes it (for the message)
): Map<string, ConnectiveDecl> {
  const out = new Map<string, ConnectiveDecl>();
  for (const d of connectives.values()) {
    const by = taken.get(d.unicode);
    if (by !== undefined) {
      throw new SignatureError(
        `${by} collides with the primary glyph '${d.unicode}' of connective '${d.id}'`,
      );
    }
    const aliases = d.aliases.filter((a) => !taken.has(a));
    out.set(d.id, aliases.length === d.aliases.length ? d : { ...d, aliases });
  }
  return out;
}

function checkPredicates(
  connectives: ReadonlyMap<string, ConnectiveDecl>,
  predicates: readonly PredicateDecl[],
): { map: Map<string, PredicateDecl>; connectives: Map<string, ConnectiveDecl> } {
  const map = new Map<string, PredicateDecl>();
  const taken = new Map<string, string>();
  for (const p of predicates) {
    if (map.has(p.id)) throw new SignatureError(`Duplicate predicate id '${p.id}'`);
    map.set(p.id, p);
    for (const text of predTexts(p)) {
      const prev = taken.get(text);
      if (prev !== undefined && prev !== `Predicate '${p.id}'`) {
        throw new SignatureError(`Symbol '${text}' is used by both ${prev} and predicate '${p.id}'`);
      }
      taken.set(text, `Predicate '${p.id}'`);
    }
  }
  return { map, connectives: shadow(connectives, taken) };
}

/** Structural operators: unique ids and glyphs, and no glyph shared with a connective or predicate (V25). */
function checkStructOps(
  specs: readonly StructOpSpec[],
  connectiveTexts: ReadonlyMap<string, string>,
  predicates: readonly PredicateDecl[],
): Map<string, StructOpSpec> {
  const out = new Map<string, StructOpSpec>();
  const seen = new Map<string, string>();
  const predText = new Set(predicates.flatMap(predTexts));
  for (const s of specs) {
    if (out.has(s.id)) throw new SignatureError(`Duplicate structural operator id '${s.id}'`);
    if (s.ac !== undefined && s.arity !== 2)
      throw new SignatureError(`The ac structural operator '${s.id}' must be binary`);
    if ((s.arity === 0) !== (s.fixity === 'nullary'))
      throw new SignatureError(`Structural operator '${s.id}': arity and fixity disagree`);
    out.set(s.id, s);
    for (const text of [s.unicode, ...(s.aliases ?? [])]) {
      const conn = connectiveTexts.get(text);
      if (conn !== undefined)
        throw new SignatureError(
          `Structural operator '${s.id}' uses the glyph '${text}' of connective '${conn}'`,
        );
      if (predText.has(text))
        throw new SignatureError(`Structural operator '${s.id}' uses a predicate symbol '${text}'`);
      const prev = seen.get(text);
      if (prev !== undefined && prev !== s.id)
        throw new SignatureError(`Glyph '${text}' is used by structural operators '${prev}' and '${s.id}'`);
      seen.set(text, s.id);
    }
  }
  return out;
}

/** Variables and function symbols: valid spelling, and no clash with glyphs, predicates or each other. */
function checkTermSymbols(
  variables: VariableSpec,
  functions: ReadonlyMap<string, number>,
  connectiveTexts: ReadonlyMap<string, string>,
  predicates: readonly PredicateDecl[],
): void {
  const predText = new Set(predicates.flatMap(predTexts));
  const check = (text: string, what: string): void => {
    if (!NAME_TEXT.test(text)) throw new SignatureError(`Invalid ${what} '${text}'`);
    const conn = connectiveTexts.get(text);
    if (conn !== undefined) {
      throw new SignatureError(`${what} '${text}' collides with connective '${conn}'`);
    }
    if (predText.has(text)) {
      throw new SignatureError(`${what} '${text}' collides with a predicate symbol`);
    }
  };
  for (const v of variables.names) {
    check(v, 'Variable');
    if (functions.has(v)) throw new SignatureError(`'${v}' is both a variable and a function symbol`);
  }
  for (const [f, n] of functions) {
    check(f, 'Function symbol');
    if (!Number.isInteger(n) || n < 0) throw new SignatureError(`Function '${f}' has a bad arity`);
  }
}

export function makeSignature(
  decls: readonly ConnectiveDecl[],
  opts: {
    readonly abbreviations?: ReadonlyMap<string, Abbreviation>;
    readonly duals?: ReadonlyMap<string, string>;
    readonly atomNegation?: string;
    readonly predicates?: readonly PredicateDecl[];
    readonly names?: ReadonlyMap<string, Formula>;
    readonly structOps?: readonly StructOpSpec[];
    readonly variables?: VariableSpec;
    readonly functions?: ReadonlyMap<string, number>;
  } = {},
): Signature {
  const connectives = new Map<string, ConnectiveDecl>();
  const seen = new Map<string, string>();
  for (const d of decls) {
    if (connectives.has(d.id)) throw new Error(`Duplicate connective id '${d.id}'`);
    if (d.binder === true && (d.arity !== 1 || d.fixity !== 'prefix')) {
      throw new SignatureError(`Quantifier '${d.id}' must be a prefix connective of arity 1`);
    }
    connectives.set(d.id, d);
    for (const text of [d.unicode, ...d.aliases]) {
      const prev = seen.get(text);
      if (prev !== undefined && prev !== d.id) {
        throw new Error(`Symbol '${text}' is used by both '${prev}' and '${d.id}'`);
      }
      seen.set(text, d.id);
    }
  }
  const structOps = checkStructOps(opts.structOps ?? [], seen, opts.predicates ?? []);
  const pr = checkPredicates(connectives, opts.predicates ?? []);
  const variables = opts.variables ?? { names: new Set<string>(), indexed: false };
  const functions = opts.functions ?? new Map<string, number>();
  checkTermSymbols(variables, functions, seen, opts.predicates ?? []);
  const base: Signature = {
    connectives: pr.connectives,
    abbreviations: opts.abbreviations ?? new Map(),
    ...(opts.duals !== undefined ? { duals: opts.duals } : {}),
    ...(opts.atomNegation !== undefined ? { atomNegation: opts.atomNegation } : {}),
    predicates: pr.map,
    names: new Map(),
    structOps,
    variables,
    functions,
  };
  return opts.names === undefined || opts.names.size === 0 ? base : withNames(base, opts.names);
}

/** Names mentioned by a formula (in term position), recursively through quotations. */
export function namesOf(f: Formula): string[] {
  const out: string[] = [];
  const goF = (g: Formula): void => {
    if (g.kind === 'app') g.args.forEach(goF);
    else if (g.kind === 'quant') goF(g.body);
    else if (g.kind === 'pred') g.args.forEach(goT);
  };
  const goT = (t: Term): void => {
    if (t.kind === 'name') out.push(t.id);
    else if (t.kind === 'quote') goF(t.body);
    else if (t.kind === 'fn') t.args.forEach(goT);
  };
  goF(f);
  return out;
}

/**
 * The signature extended with a table of names τ (V5-V7). Fails with a `SignatureError` when a
 * name is spelled like the primary glyph of a connective or like a predicate symbol, when its
 * spelling is not allowed, or when some denotation mentions an undeclared name (τ is closed).
 * A name takes over an alias of a connective (λ stops being ½ here; `½` still is).
 */
export function withNames(sig: Signature, names: ReadonlyMap<string, Formula>): Signature {
  const taken = new Map<string, string>();
  const predText = new Map<string, string>();
  for (const p of sig.predicates.values()) for (const t of predTexts(p)) predText.set(t, p.id);
  for (const id of names.keys()) {
    if (!NAME_TEXT.test(id)) throw new SignatureError(`Invalid name '${id}'`);
    const pid = predText.get(id);
    if (pid !== undefined) {
      throw new SignatureError(`Name '${id}' collides with the symbol of predicate '${pid}'`);
    }
    taken.set(id, `Name '${id}'`);
  }
  const connectives = shadow(sig.connectives, taken);
  const merged = new Map(sig.names);
  for (const [id, den] of names) merged.set(id, den);
  for (const [id, den] of merged) {
    for (const n of namesOf(den)) {
      if (!merged.has(n)) {
        throw new SignatureError(`The denotation of '${id}' mentions the undeclared name '${n}'`);
      }
    }
  }
  return { ...sig, connectives, names: merged };
}

export type SymbolEntry = { readonly text: string; readonly decl: ConnectiveDecl };
export type SymbolTable = {
  /** Word-like symbols (e.g. `par`, `T`): only recognised as whole identifiers. */
  readonly words: ReadonlyMap<string, ConnectiveDecl>;
  /** Other symbols, longest first, matched as prefixes. */
  readonly symbols: readonly SymbolEntry[];
  /** Word-like predicate symbols and names. */
  readonly predWords: ReadonlyMap<string, PredicateDecl>;
  readonly nameWords: ReadonlySet<string>;
  /** Other predicate symbols and names, longest first, matched as prefixes. */
  readonly predSymbols: readonly { readonly text: string; readonly decl: PredicateDecl }[];
  readonly nameSymbols: readonly string[];
};

const tableCache = new WeakMap<Signature, SymbolTable>();
const WORD = /^[A-Za-z][A-Za-z0-9_'′]*$/;

/** Symbol table of a signature (cached; signatures are immutable). */
export function symbolTable(sig: Signature): SymbolTable {
  const hit = tableCache.get(sig);
  if (hit !== undefined) return hit;
  const words = new Map<string, ConnectiveDecl>();
  const symbols: SymbolEntry[] = [];
  for (const decl of sig.connectives.values()) {
    for (const text of [decl.unicode, ...decl.aliases]) {
      if (text === '') continue;
      if (/^[A-Za-z][A-Za-z0-9_]*$/.test(text)) words.set(text, decl);
      else symbols.push({ text, decl });
    }
  }
  symbols.sort((a, b) => b.text.length - a.text.length);
  const predWords = new Map<string, PredicateDecl>();
  const predSymbols: { text: string; decl: PredicateDecl }[] = [];
  for (const decl of sig.predicates.values()) {
    for (const text of predTexts(decl)) {
      if (text === '') continue;
      if (WORD.test(text)) predWords.set(text, decl);
      else predSymbols.push({ text, decl });
    }
  }
  predSymbols.sort((a, b) => b.text.length - a.text.length);
  const nameWords = new Set<string>();
  const nameSymbols: string[] = [];
  for (const id of sig.names.keys()) {
    if (WORD.test(id)) nameWords.add(id);
    else nameSymbols.push(id);
  }
  nameSymbols.sort((a, b) => b.length - a.length);
  const table = { words, symbols, predWords, nameWords, predSymbols, nameSymbols };
  tableCache.set(sig, table);
  return table;
}
