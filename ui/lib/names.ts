// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The environment of names of the interface (V5-V7): tables of the library (`kind: names`, with
// their parameters) and names defined by the user, applied to the signature of each logic that has
// a truth predicate. Everything is plain data (it travels to the compute worker) and pure: the
// signature with the table declared is built by `signatureWithNames`, and `namedRegistry` puts that
// signature in every logic the search, the table and the counter-models see, so that all of them
// read the same names. Nothing here knows a particular logic.

import { signatureWithNames } from '../../core/definitions/names';
import type { Registry } from '../../core/definitions/registry';
import type { CompiledLogic, NamesDoc } from '../../core/definitions/types';
import { DefinitionError } from '../../core/definitions/types';
import type { FamilyLogic } from '../../core/meta/families';
import type { Sequent } from '../../core/sequents/types';
import type { Formula, Term } from '../../core/syntax/formula';
import { parseFormula, ParseError } from '../../core/syntax/parse';
import { printFormula } from '../../core/syntax/print';
import { SignatureError } from '../../core/syntax/signature';
import type { Signature } from '../../core/syntax/signature';
import type { Inf } from '../../core/sequents/types';
import type { Key, Params } from '../i18n';

export type NamesTable = {
  /** Id of a `kind: names` document of the library. */
  readonly id: string;
  /** Text of the formula that stands for each parameter (`B` of the Curry sentence). */
  readonly args: Readonly<Record<string, string>>;
};

export type CustomName = { readonly name: string; readonly den: string };

export type NamesEnv = {
  readonly tables: readonly NamesTable[];
  readonly custom: readonly CustomName[];
};

export const NO_NAMES: NamesEnv = { tables: [], custom: [] };

export const isEmptyEnv = (e: NamesEnv | undefined): boolean =>
  e === undefined || (e.tables.length === 0 && e.custom.length === 0);

/** The environment could not be applied to a signature (the message is the core's, in English). */
export class NamesProblem extends Error {
  constructor(message: string) {
    super(message);
    this.name = 'NamesProblem';
  }
}

/** A logic admits names when its signature declares a predicate (the truth predicate). */
export const admitsNames = (sig: Signature): boolean => sig.predicates.size > 0;

// ------------------------------------------------------------------ the signature with the table

const customDoc = (custom: readonly CustomName[]): NamesDoc => ({
  cqent: 1,
  kind: 'names',
  id: 'custom',
  name: { es: 'Nombres propios', en: 'Own names' },
  names: Object.fromEntries(custom.map((c) => [c.name.trim(), c.den.trim()])),
});

/**
 * The signature `sig` with the environment declared: first the tables of the library, in order,
 * then the names of the user (which may mention the ones before them). A signature without a
 * predicate is returned as it is (names mean nothing there). Throws `NamesProblem`.
 */
export function signatureFor(reg: Registry, sig: Signature, env: NamesEnv): Signature {
  if (isEmptyEnv(env) || !admitsNames(sig)) return sig;
  let cur = sig;
  try {
    for (const tb of env.tables) {
      const doc = reg.namesDoc(tb.id);
      const args: Record<string, Formula> = {};
      for (const p of doc.params ?? []) {
        const text = (tb.args[p] ?? '').trim();
        if (text === '') throw new NamesProblem(`Names '${doc.id}': missing the parameter '${p}'`);
        try {
          args[p] = parseFormula(text, cur);
        } catch (e) {
          if (e instanceof ParseError) {
            throw new NamesProblem(`Names '${doc.id}': parameter '${p}': ${e.message}`);
          }
          throw e;
        }
      }
      for (const id of Object.keys(doc.names)) {
        if (cur.names.has(id)) throw new NamesProblem(`Name '${id}' is declared twice`);
      }
      cur = signatureWithNames(cur, doc, args);
    }
    const own = env.custom.filter((c) => c.name.trim() !== '' || c.den.trim() !== '');
    if (own.length > 0) {
      const seen = new Set<string>();
      for (const c of own) {
        const n = c.name.trim();
        if (n === '') throw new NamesProblem("Invalid name ''");
        if (c.den.trim() === '') throw new NamesProblem(`Names 'custom': denotation of '${n}': is empty`);
        if (seen.has(n) || cur.names.has(n)) throw new NamesProblem(`Name '${n}' is declared twice`);
        seen.add(n);
      }
      cur = signatureWithNames(cur, customDoc(own));
    }
    return cur;
  } catch (e) {
    if (e instanceof NamesProblem) throw e;
    if (e instanceof DefinitionError || e instanceof SignatureError || e instanceof ParseError) {
      throw new NamesProblem(e.message);
    }
    throw e;
  }
}

/** `signatureFor`, or null when the environment does not apply to that signature. */
export function trySignature(reg: Registry, sig: Signature, env: NamesEnv): Signature | null {
  try {
    return signatureFor(reg, sig, env);
  } catch (e) {
    if (e instanceof NamesProblem) return null;
    throw e;
  }
}

/** The denotations of a table, ready to show: `λ ↦ ¬T λ`. */
export function denotations(sig: Signature): readonly { readonly name: string; readonly text: string }[] {
  return [...sig.names].map(([name, f]) => {
    try {
      return { name, text: printFormula(f, sig, 'unicode') };
    } catch {
      return { name, text: '?' };
    }
  });
}

// ------------------------------------------------------------------ explaining the errors

/** A message of the core, as a key of the dictionary (with its parameters) for the interface to say. */
export function explainNames(message: string): { readonly key: Key; readonly params: Params } {
  const m = (re: RegExp): RegExpExecArray | null => re.exec(message);
  let r: RegExpExecArray | null;
  if ((r = m(/missing the parameter '([^']*)'/)) !== null) {
    return { key: 'names.err.missingParam', params: { param: r[1] ?? '' } };
  }
  if ((r = m(/parameter '([^']*)': (.*)$/s)) !== null) {
    return { key: 'names.err.param', params: { param: r[1] ?? '', detail: r[2] ?? '' } };
  }
  if (m(/declared twice/) !== null) {
    const n = /Name '([^']*)'/.exec(message)?.[1] ?? '';
    return { key: 'names.err.twice', params: { name: n } };
  }
  if ((r = m(/'([^']*(?:' -> '[^']*)*)': a name cannot abbreviate itself/)) !== null) {
    return { key: 'names.err.cycle', params: { path: (r[1] ?? '').split("' -> '").join(' → ') } };
  }
  if ((r = m(/undeclared name '([^']*)'/)) !== null) {
    return { key: 'names.err.undeclared', params: { name: r[1] ?? '' } };
  }
  if ((r = m(/Name '([^']*)' collides with the symbol of predicate '([^']*)'/)) !== null) {
    return { key: 'names.err.predicate', params: { name: r[1] ?? '', pred: r[2] ?? '' } };
  }
  if ((r = m(/Name '([^']*)' collides with the primary glyph '([^']*)'/)) !== null) {
    return { key: 'names.err.glyph', params: { name: r[1] ?? '', glyph: r[2] ?? '' } };
  }
  if ((r = m(/collides with the primary glyph '([^']*)'/)) !== null) {
    return { key: 'names.err.glyph', params: { name: '', glyph: r[1] ?? '' } };
  }
  if ((r = m(/Invalid name '([^']*)'/)) !== null) {
    return { key: 'names.err.invalid', params: { name: r[1] ?? '' } };
  }
  if ((r = m(/denotation of '([^']*)': is empty/)) !== null) {
    return { key: 'names.err.empty', params: { name: r[1] ?? '' } };
  }
  if ((r = m(/denotation of '([^']*)': (.*)$/s)) !== null) {
    return { key: 'names.err.denotation', params: { name: r[1] ?? '', detail: r[2] ?? '' } };
  }
  if ((r = m(/Unknown table of names '([^']*)'/)) !== null) {
    return { key: 'names.err.unknownTable', params: { id: r[1] ?? '' } };
  }
  return { key: 'names.err.other', params: { detail: message } };
}

// ------------------------------------------------------------------ what a query uses

export type Used = { readonly preds: ReadonlySet<string>; readonly names: ReadonlySet<string> };

function usedInFormula(f: Formula, out: { preds: Set<string>; names: Set<string> }): void {
  if (f.kind === 'app') f.args.forEach((a) => usedInFormula(a, out));
  else if (f.kind === 'quant') usedInFormula(f.body, out);
  else if (f.kind === 'pred') {
    out.preds.add(f.op);
    f.args.forEach((t: Term) => {
      if (t.kind === 'name') out.names.add(t.id);
      else if (t.kind === 'quote') usedInFormula(t.body, out);
    });
  }
}

function usedInInf(i: Inf, out: { preds: Set<string>; names: Set<string> }): void {
  if (i.kind === 'inf') [...i.left, ...i.right].forEach((x) => usedInInf(x, out));
  else usedInFormula(i, out);
}

/** Predicates and names that a sequent mentions (also inside quotations and metainferences). */
export function usedIn(
  s: Sequent,
  out: { preds: Set<string>; names: Set<string> } = { preds: new Set(), names: new Set() },
): Used {
  switch (s.fmt) {
    case 'two':
    case 'anti':
      [...s.left, ...s.right].forEach((f) => usedInFormula(f, out));
      break;
    case 'one':
      s.items.forEach((f) => usedInFormula(f, out));
      break;
    case 'three':
      [...s.zero, ...s.half, ...s.one].forEach((f) => usedInFormula(f, out));
      break;
    case 'labelled':
      [...s.left, ...s.right].forEach((it) => usedInInf(it.body, out));
      break;
    case 'meta':
      [...s.premises, ...s.conclusions].forEach((x) => usedIn(x, out));
      break;
  }
  return out;
}

export const nothingUsed = (u: Used | null): boolean =>
  u === null || (u.preds.size === 0 && u.names.size === 0);

// ------------------------------------------------------------------ the registry with the names

function withSignature(l: CompiledLogic, reg: Registry, env: NamesEnv): CompiledLogic {
  const own = (sig: Signature): Signature => trySignature(reg, sig, env) ?? sig;
  const calcSig = own(l.calculus.signature);
  return {
    ...l,
    calculus: calcSig === l.calculus.signature ? l.calculus : { ...l.calculus, signature: calcSig },
    ...(l.sem !== undefined ? { sem: { ...l.sem, signature: own(l.sem.signature) } } : {}),
    ...(l.fold !== undefined ? { fold: { ...l.fold, signature: own(l.fold.signature) } } : {}),
  };
}

/** Symbols of `used` that a signature lacks (the predicates by their text, the names as they are). */
export function missingIn(sig: Signature, used: Used, langSig: Signature): string[] {
  const out: string[] = [];
  for (const p of used.preds) {
    if (!sig.predicates.has(p)) out.push(langSig.predicates.get(p)?.unicode ?? p);
  }
  for (const n of used.names) if (!sig.names.has(n)) out.push(n);
  return out;
}

export type Named = {
  /** The registry whose logics have the environment declared. */
  readonly reg: Registry;
  /** Logics (and members of the generated families) that cannot speak about what the query uses. */
  readonly outside: ReadonlyMap<string, readonly string[]>;
  readonly outsideFamilies: ReadonlyMap<string, readonly string[]>;
};

/**
 * A view of `reg` where every logic with a predicate has the environment declared in its
 * signature(s). With `used` (what the query mentions), the logics that cannot speak about it are
 * left out of `logicIds()` and `familyLogics()` and reported in `outside` / `outsideFamilies`,
 * so that the table says «fuera del lenguaje» instead of evaluating what it cannot read.
 * The views delegate to the real registry (the proof replay, the semantics and the families are
 * the core's).
 */
export function namedRegistry(
  reg: Registry,
  env: NamesEnv,
  used: Used | null = null,
  langSig?: Signature,
): Named {
  if (isEmptyEnv(env) && nothingUsed(used)) {
    return { reg, outside: new Map(), outsideFamilies: new Map() };
  }
  const logics = new Map<string, CompiledLogic>();
  const outside = new Map<string, readonly string[]>();
  const outsideFamilies = new Map<string, readonly string[]>();
  const sigOf = (s: Signature): Signature => trySignature(reg, s, env) ?? s;
  const check = (sig: Signature): readonly string[] => {
    if (used === null || nothingUsed(used)) return [];
    // the environment must apply, or the names the query uses cannot be read
    if (admitsNames(sig) && !isEmptyEnv(env) && trySignature(reg, sig, env) === null) {
      return [...used.preds, ...used.names].map((x) => langSig?.predicates.get(x)?.unicode ?? x);
    }
    return missingIn(sigOf(sig), used, langSig ?? sig);
  };
  const named = (id: string): CompiledLogic => {
    const hit = logics.get(id);
    if (hit !== undefined) return hit;
    const l = withSignature(reg.logic(id), reg, env);
    logics.set(id, l);
    return l;
  };
  const families = new Map<string, readonly FamilyLogic[]>();
  const familiesFor = (opts: { readonly maxLevel?: number }): readonly FamilyLogic[] => {
    const key = String(opts.maxLevel ?? '');
    const hit = families.get(key);
    if (hit !== undefined) return hit;
    const all = reg.familyLogics(opts).map((f) => ({ ...f, signature: sigOf(f.signature) }));
    families.set(key, all);
    return all;
  };
  const ids: string[] = [];
  for (const id of reg.logicIds()) {
    const miss = check(reg.logic(id).calculus.signature);
    if (miss.length > 0) outside.set(id, miss);
    else ids.push(id);
  }
  const overrides: Record<string | symbol, unknown> = {
    logic: named,
    logicIds: () => ids,
    familyLogics: (opts: { readonly maxLevel?: number } = {}) =>
      familiesFor(opts).filter((f) => {
        const miss = check(f.signature);
        if (miss.length > 0) outsideFamilies.set(f.id, miss);
        return miss.length === 0;
      }),
    semLogic: (id: string, opts: { readonly maxLevel?: number } = {}) => {
      const fam = familiesFor(opts).find((f) => f.id === id);
      if (fam !== undefined) return fam;
      if (reg.hasLogic(id)) {
        const sem = named(id).sem;
        if (sem !== undefined) return sem;
      }
      return reg.semLogic(id, opts);
    },
  };
  const proxy = new Proxy(reg, {
    get(target, prop) {
      if (prop in overrides) return overrides[prop];
      const v: unknown = Reflect.get(target, prop, target);
      return typeof v === 'function' ? (v as (...a: unknown[]) => unknown).bind(target) : v;
    },
  });
  return { reg: proxy, outside, outsideFamilies };
}

/** The names the user may choose from: the library tables of the registry. */
export function libraryTables(reg: Registry): readonly NamesDoc[] {
  return reg.namesDocs();
}
