// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import type { Formula, FormulaPat, Term, TermPat } from './formula';
import { denotation, dualize, substFormulaPat } from './formulas';
import type { ConnectiveDecl, PredicateDecl, Signature } from './signature';
import { isVariable, symbolTable } from './signature';

export class ParseError extends Error {
  constructor(
    message: string,
    readonly pos?: number,
  ) {
    super(message);
    this.name = 'ParseError';
  }
}

export type PatternParseOpts = {
  /** Accept metavariables (A, B′, P1) and `A^⊥` on non-atoms (pattern mode). */
  readonly vars: boolean;
};

const IDENT = /^[A-Za-z][A-Za-z0-9_'′]*/;
const FVAR = /^[A-Z][0-9'′]*$/;

type Sym =
  | { readonly kind: 'sym'; readonly decl: ConnectiveDecl; readonly len: number }
  | { readonly kind: 'pred'; readonly decl: PredicateDecl; readonly len: number }
  | { readonly kind: 'name'; readonly id: string; readonly len: number }
  | { readonly kind: 'ident'; readonly text: string; readonly len: number };

/** Quotation brackets: ⌜A⌝ (and the ASCII spelling [[A]]). */
const QUOTES: readonly (readonly [string, string])[] = [
  ['⌜', '⌝'],
  ['[[', ']]'],
];

function readSym(text: string, pos: number, sig: Signature): Sym | null {
  const rest = text.slice(pos);
  const table = symbolTable(sig);
  const id = IDENT.exec(rest);
  if (id !== null) {
    if (table.nameWords.has(id[0])) return { kind: 'name', id: id[0], len: id[0].length };
    const pw = table.predWords.get(id[0]);
    if (pw !== undefined) return { kind: 'pred', decl: pw, len: id[0].length };
    const word = table.words.get(id[0]);
    return word !== undefined
      ? { kind: 'sym', decl: word, len: id[0].length }
      : { kind: 'ident', text: id[0], len: id[0].length };
  }
  for (const n of table.nameSymbols) {
    if (rest.startsWith(n)) return { kind: 'name', id: n, len: n.length };
  }
  for (const s of table.predSymbols) {
    if (rest.startsWith(s.text)) return { kind: 'pred', decl: s.decl, len: s.text.length };
  }
  for (const s of table.symbols) {
    if (rest.startsWith(s.text)) return { kind: 'sym', decl: s.decl, len: s.text.length };
  }
  return null;
}

const isInfix = (d: ConnectiveDecl): boolean =>
  d.arity === 2 && (d.fixity === 'infixl' || d.fixity === 'infixr' || d.fixity === 'infixn');

class FormulaParser {
  private pos = 0;
  /** Inside `[t/x]`: the variables of `t` are term metavariables. */
  private termVars = false;

  constructor(
    private readonly text: string,
    private readonly sig: Signature,
    private readonly vars: boolean,
  ) {}

  private fail(msg: string, pos = this.pos): never {
    throw new ParseError(`${msg} at position ${pos} in '${this.text}'`, pos);
  }

  private ws(): void {
    while (this.pos < this.text.length && /\s/.test(this.text.charAt(this.pos))) this.pos++;
  }

  parseAll(): FormulaPat {
    const f = this.expr(0, undefined);
    this.ws();
    if (this.pos < this.text.length) {
      this.fail(`Unexpected '${this.text.charAt(this.pos)}'`);
    }
    return f;
  }

  private mk(decl: ConnectiveDecl, args: readonly FormulaPat[]): FormulaPat {
    const abbr = this.sig.abbreviations.get(decl.id);
    if (abbr !== undefined) {
      const env = new Map<string, FormulaPat>();
      abbr.params.forEach((p, i) => {
        const a = args[i];
        if (a !== undefined) env.set(p, a);
      });
      return substFormulaPat(abbr.body, env);
    }
    if (decl.id === this.sig.atomNegation) {
      const a = args[0];
      if (a === undefined) this.fail('Missing operand');
      return { kind: 'dual', arg: a };
    }
    return { kind: 'app', op: decl.id, args };
  }

  private peekChar(offset: number): string {
    let i = this.pos + offset;
    while (i < this.text.length && /\s/.test(this.text.charAt(i))) i++;
    return this.text.charAt(i);
  }

  /** Arguments of a predicate: `P t` (arity 1) or `P(t, u)`. */
  private predArgs(decl: PredicateDecl): TermPat[] {
    this.ws();
    const args: TermPat[] = [];
    if (this.text.charAt(this.pos) === '(') {
      this.pos++;
      for (;;) {
        args.push(this.term());
        this.ws();
        const c = this.text.charAt(this.pos);
        this.pos++;
        if (c === ')') break;
        if (c !== ',') this.fail("Expected ',' or ')'", this.pos - 1);
      }
    } else if (decl.arity === 1) {
      args.push(this.term());
    } else {
      this.fail(`Predicate '${decl.unicode}' needs its ${decl.arity} arguments in parentheses`);
    }
    if (args.length !== decl.arity) {
      this.fail(`Predicate '${decl.unicode}' has arity ${decl.arity}, got ${args.length}`);
    }
    return args;
  }

  /** Parenthesised, comma-separated terms: `(t, u)`. */
  private termList(): TermPat[] {
    this.ws();
    if (this.text.charAt(this.pos) !== '(') this.fail("Expected '('");
    this.pos++;
    const args: TermPat[] = [];
    for (;;) {
      args.push(this.term());
      this.ws();
      const c = this.text.charAt(this.pos);
      this.pos++;
      if (c === ')') return args;
      if (c !== ',') this.fail("Expected ',' or ')'", this.pos - 1);
    }
  }

  /** The variable bound by a quantifier: the longest declared variable at the cursor (`∀xP(x)`). */
  private binderVar(): string {
    this.ws();
    const rest = this.text.slice(this.pos);
    const { names, indexed } = this.sig.variables;
    let best = '';
    for (const base of names) {
      if (!rest.startsWith(base)) continue;
      const suffix = indexed ? (/^(\d+|[′']+)/.exec(rest.slice(base.length))?.[0] ?? '') : '';
      if (base.length + suffix.length > best.length) best = base + suffix;
    }
    if (best === '') this.fail('Expected a variable');
    this.pos += best.length;
    return best.replace(/'/g, '′');
  }

  /** A term: a declared name, a quotation, a variable, a function application, or (pattern mode) a term variable. */
  private term(): TermPat {
    this.ws();
    const start = this.pos;
    for (const [open, close] of QUOTES) {
      if (this.text.startsWith(open, this.pos)) {
        this.pos += open.length;
        const body = this.expr(0, undefined);
        this.ws();
        if (!this.text.startsWith(close, this.pos)) this.fail(`Expected '${close}'`);
        this.pos += close.length;
        return { kind: 'quote', body };
      }
    }
    const s = readSym(this.text, this.pos, this.sig);
    if (s !== null && s.kind === 'name') {
      this.pos += s.len;
      return { kind: 'name', id: s.id };
    }
    if (s !== null && s.kind === 'ident') {
      const arity = this.sig.functions.get(s.text);
      if (arity !== undefined) {
        this.pos += s.len;
        if (arity === 0) return { kind: 'fn', op: s.text, args: [] };
        const args = this.termList();
        if (args.length !== arity) {
          this.fail(`Function '${s.text}' has arity ${arity}, got ${args.length}`, start);
        }
        return { kind: 'fn', op: s.text, args };
      }
      if (isVariable(this.sig, s.text)) {
        this.pos += s.len;
        const name = s.text.replace(/'/g, '′');
        return this.termVars ? { kind: 'tvar', name } : { kind: 'var', name };
      }
      if (this.vars) {
        this.pos += s.len;
        return { kind: 'tvar', name: s.text };
      }
    }
    return this.fail('Expected a term (a name, a variable, a function or a quotation)', start);
  }

  /**
   * `[t/x]` after a formula (pattern mode): the variables of `t` are term metavariables (they are
   * bound by the application of the rule) and `x` names a bound-variable metavariable.
   */
  private substitution(body: FormulaPat): FormulaPat {
    this.pos++;
    const saved = this.termVars;
    this.termVars = true;
    const term = this.term();
    this.termVars = saved;
    this.ws();
    if (this.text.charAt(this.pos) !== '/') this.fail("Expected '/'");
    this.pos++;
    const v = this.binderVar();
    this.ws();
    if (this.text.charAt(this.pos) !== ']') this.fail("Expected ']'");
    this.pos++;
    return { kind: 'subst', body, v, term };
  }

  private expr(minPrec: number, parent: ConnectiveDecl | undefined): FormulaPat {
    let left = this.unary();
    let last: ConnectiveDecl | undefined;
    for (;;) {
      this.ws();
      const s = readSym(this.text, this.pos, this.sig);
      if (s === null || s.kind !== 'sym' || !isInfix(s.decl)) break;
      const d = s.decl;
      if (d.prec < minPrec) break;
      if (parent !== undefined && d.prec === parent.prec && d.fixity !== parent.fixity) {
        this.fail(`Cannot mix '${parent.unicode}' and '${d.unicode}' without parentheses`);
      }
      if (last !== undefined && d.prec === last.prec) {
        if (d.fixity !== last.fixity) {
          this.fail(`Cannot mix '${last.unicode}' and '${d.unicode}' without parentheses`);
        }
        if (last.fixity === 'infixn') {
          this.fail(`'${last.unicode}' is not associative: use parentheses`);
        }
      }
      this.pos += s.len;
      const right = this.expr(d.fixity === 'infixr' ? d.prec : d.prec + 1, d);
      left = this.mk(d, [left, right]);
      last = d;
    }
    return left;
  }

  private unary(): FormulaPat {
    this.ws();
    const start = this.pos;
    const ch = this.text.charAt(this.pos);
    let node: FormulaPat;
    if (ch === '(') {
      this.pos++;
      node = this.expr(0, undefined);
      this.ws();
      if (this.text.charAt(this.pos) !== ')') this.fail("Expected ')'");
      this.pos++;
    } else {
      const s = readSym(this.text, this.pos, this.sig);
      if (s === null) {
        this.fail(ch === '' ? 'Unexpected end of input' : `Unexpected '${ch}'`);
      } else if (s.kind === 'sym') {
        const d = s.decl;
        if (d.arity === 0) {
          this.pos += s.len;
          node = { kind: 'const', id: d.id };
        } else if (d.binder === true) {
          this.pos += s.len;
          const v = this.binderVar();
          // pattern mode: the bound variable is a metavariable (`qpat`)
          node = { kind: this.vars ? 'qpat' : 'quant', q: d.id, v, body: this.unary() };
        } else if (d.fixity === 'prefix' && d.arity === 1) {
          this.pos += s.len;
          node = this.mk(d, [this.unary()]);
        } else {
          this.fail(`Unexpected '${d.unicode}'`);
        }
      } else if (s.kind === 'pred') {
        this.pos += s.len;
        node = { kind: 'pred', op: s.decl.id, args: this.predArgs(s.decl) };
      } else if (s.kind === 'name') {
        // a name in formula position abbreviates its denotation (one step; τ is closed)
        this.pos += s.len;
        node = this.sig.names.get(s.id) ?? this.fail(`Unknown name '${s.id}'`, start);
      } else if (this.vars && s.text === 'den' && this.peekChar(s.len) === '(') {
        this.pos += s.len;
        this.ws();
        this.pos++;
        const term = this.term();
        this.ws();
        if (this.text.charAt(this.pos) !== ')') this.fail("Expected ')'");
        this.pos++;
        node = { kind: 'den', term };
      } else {
        this.pos += s.len;
        const first = s.text.charAt(0);
        if (first >= 'a' && first <= 'z') node = { kind: 'atom', name: s.text };
        else if (this.vars && FVAR.test(s.text)) node = { kind: 'fvar', name: s.text };
        else this.fail(`Unknown symbol '${s.text}'`, start);
      }
    }
    for (;;) {
      this.ws();
      if (this.vars && this.text.charAt(this.pos) === '[' && this.text.charAt(this.pos + 1) !== '[') {
        node = this.substitution(node);
        continue;
      }
      const s = readSym(this.text, this.pos, this.sig);
      if (s === null || s.kind !== 'sym' || s.decl.fixity !== 'postfix' || s.decl.arity !== 1)
        break;
      this.pos += s.len;
      node = this.mk(s.decl, [node]);
    }
    return node;
  }
}

function normalizeTerm(t: TermPat, sig: Signature): TermPat {
  if (t.kind === 'quote') return { kind: 'quote', body: normalizePat(t.body, sig) };
  if (t.kind === 'fn') return { kind: 'fn', op: t.op, args: t.args.map((a) => normalizeTerm(a, sig)) };
  return t;
}

/** Replace `dual(atom)` by the explicit negative atom (pattern normal form). */
export function normalizePat(pat: FormulaPat, sig: Signature): FormulaPat {
  switch (pat.kind) {
    case 'atom':
    case 'const':
    case 'fvar':
      return pat;
    case 'pred':
      return { kind: 'pred', op: pat.op, args: pat.args.map((t) => normalizeTerm(t, sig)) };
    case 'den':
      return { kind: 'den', term: normalizeTerm(pat.term, sig) };
    case 'app':
      return { kind: 'app', op: pat.op, args: pat.args.map((a) => normalizePat(a, sig)) };
    case 'quant':
      return { kind: 'quant', q: pat.q, v: pat.v, body: normalizePat(pat.body, sig) };
    case 'qpat':
      return { kind: 'qpat', q: pat.q, v: pat.v, body: normalizePat(pat.body, sig) };
    case 'subst':
      return {
        kind: 'subst',
        body: normalizePat(pat.body, sig),
        v: pat.v,
        term: normalizeTerm(pat.term, sig),
      };
    case 'dual': {
      const arg = normalizePat(pat.arg, sig);
      if (arg.kind === 'atom' && sig.atomNegation !== undefined) {
        return { kind: 'app', op: sig.atomNegation, args: [arg] };
      }
      return { kind: 'dual', arg };
    }
  }
}

function resolveTerm(t: TermPat, sig: Signature): Term {
  switch (t.kind) {
    case 'name':
      return t;
    case 'quote':
      return { kind: 'quote', body: resolvePat(t.body, sig) };
    case 'tvar':
      throw new ParseError(`Term variable '${t.name}' not allowed here`);
    case 'var':
      return t;
    case 'fn':
      return { kind: 'fn', op: t.op, args: t.args.map((a) => resolveTerm(a, sig)) };
  }
}

/** Evaluate a variable-free pattern to a concrete formula. */
export function resolvePat(pat: FormulaPat, sig: Signature): Formula {
  switch (pat.kind) {
    case 'atom':
    case 'const':
      return pat;
    case 'fvar':
      throw new ParseError(`Metavariable '${pat.name}' not allowed here`);
    case 'app':
      return { kind: 'app', op: pat.op, args: pat.args.map((a) => resolvePat(a, sig)) };
    case 'dual':
      return dualize(resolvePat(pat.arg, sig), sig);
    case 'pred':
      return { kind: 'pred', op: pat.op, args: pat.args.map((t) => resolveTerm(t, sig)) };
    case 'den':
      return denotation(resolveTerm(pat.term, sig), sig);
    case 'quant':
      return { kind: 'quant', q: pat.q, v: pat.v, body: resolvePat(pat.body, sig) };
    case 'qpat':
    case 'subst':
      throw new ParseError('A quantifier metavariable or a substitution is not allowed here');
  }
}

export function parseFormulaPat(
  text: string,
  sig: Signature,
  opts: PatternParseOpts = { vars: true },
): FormulaPat {
  return normalizePat(new FormulaParser(text, sig, opts.vars).parseAll(), sig);
}

/** Parse user input (atoms are `[a-z][a-z0-9_']*`; abbreviations are expanded). */
export function parseFormula(text: string, sig: Signature): Formula {
  return resolvePat(new FormulaParser(text, sig, false).parseAll(), sig);
}
