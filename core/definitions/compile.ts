// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Compilation of logic definitions (data) into calculi and semantic logics.
// Steps: resolve `extends`; build the signature; collect rules from `include` and `rules`;
// drop rules whose connective is outside the language or whose switch does not match;
// parse the surviving rules; build the semantics.

import { parseCondition, parsePremisePat, parseSequentPat } from '../rules/parsePattern';
import type { EachPremiseSrc, PatOpts } from '../rules/parsePattern';
import type { Calculus, Condition, PremisePat, RuleSchema, SequentPat, SourceRef } from '../rules/types';
import type { FoldCondition, FoldSemantics } from '../semantics/fold-reading';
import { DEFAULT_MAX_MODELS } from '../semantics/fo';
import type { FrameCond, KripkeSpec } from '../semantics/kripke';
import { MAX_PREF_ATOMS, MAX_PREF_STATES } from '../semantics/preferential';
import type { PrefKind } from '../semantics/preferential';
import { isDeterministic } from '../semantics/matrix';
import type { AtomValues, Matrix, OpTable } from '../semantics/matrix';
import type { ValSpace } from '../semantics/space';
import type { SequentSemantics, StructReading } from '../semantics/sequent-sem';
import { leaf, pairStd } from '../semantics/standard';
import type { SemLogic } from '../semantics/standard';
import type { Sequent, SequentFormat } from '../sequents/types';
import type { FormulaPat } from '../syntax/formula';
import type {
  Abbreviation,
  ConnectiveDecl,
  PredicateDecl,
  Signature,
  StructOpSpec,
  VariableSpec,
} from '../syntax/signature';
import { atom } from '../syntax/formula';
import { instFormulaPat } from '../syntax/formulas';
import { makeSignature } from '../syntax/signature';
import { parseFormulaPat } from '../syntax/parse';
import { deriveInverses } from './derive';
import { parseEncode } from './encodings';
import { premiseVars } from '../rules/patterns';
import type {
  AtomValuesDoc,
  CompiledLogic,
  ConnectiveSpec,
  FOLogicSpec,
  KlmMonotoneSpec,
  KlmSystem,
  PrefLogicSpec,
  TernaryLogicSpec,
  FormatName,
  LiftDoc,
  LogicDoc,
  InfectedMatrixDoc,
  MatrixDoc,
  PredicateSpec,
  ResolvedSwitches,
  RuleDoc,
  RuleDocSrc,
  RulesetDoc,
  SearchConfig,
  SemanticsDoc,
  SourceRefDoc,
  SwitchValue,
} from './types';
import { DefinitionError } from './types';

/** What the compiler needs from a registry of documents. */
export interface DefinitionSource {
  logicDoc(id: string): LogicDoc;
  ruleset(id: string): RulesetDoc;
  matrix(id: string): Matrix;
  vocabulary(): ReadonlyMap<string, ConnectiveSpec>;
  /** Predicates of the vocabulary (optional: a source without them has no truth predicate). */
  predicates?(): ReadonlyMap<string, PredicateSpec>;
  /** Structural operators of the vocabulary (optional: a source without them has no struct calculi). */
  structuralOperators?(): ReadonlyMap<string, StructOpSpec>;
  /**
   * Is `id` a semantic logic: a logic with semantics, or a member of a generated family?
   * Optional: a source that cannot tell does not get `rule_derivability` checked.
   */
  hasSemLogic?(id: string): boolean;
}

// ------------------------------------------------------------------ extends

type Json = Record<string, unknown>;
const isObj = (x: unknown): x is Json => typeof x === 'object' && x !== null && !Array.isArray(x);

/** Maps merge (child wins); lists and scalars are replaced. */
function deepMerge(parent: Json, child: Json): Json {
  const out: Json = { ...parent };
  for (const [k, v] of Object.entries(child)) {
    const p = out[k];
    out[k] = isObj(p) && isObj(v) ? deepMerge(p, v) : v;
  }
  return out;
}

export function resolveExtends(
  src: DefinitionSource,
  doc: LogicDoc,
  trail: readonly string[] = [],
): LogicDoc {
  if (doc.extends === undefined) return doc;
  if (trail.includes(doc.id)) {
    throw new DefinitionError(`Cyclic 'extends': ${[...trail, doc.id].join(' -> ')}`);
  }
  const parent = resolveExtends(src, src.logicDoc(doc.extends), [...trail, doc.id]);
  const { extends: _e, ...rest } = doc;
  const merged = deepMerge(parent as unknown as Json, rest as unknown as Json);
  // a bridge speaks of the language of the logic that declares it: it is never inherited
  if (rest.bridges === undefined) delete merged['bridges'];
  return merged as unknown as LogicDoc;
}

// ------------------------------------------------------------------ matrices

function flatten(t: unknown, depth: number, out: unknown[]): void {
  if (depth === 0) {
    out.push(t);
    return;
  }
  if (!Array.isArray(t)) throw new DefinitionError('Malformed operation table');
  for (const x of t) flatten(x, depth - 1, out);
}

/** Arity of a table given as nested arrays (non-deterministic tables end in arrays of values). */
function tableArity(table: unknown, nondet: boolean): number {
  let arity = 0;
  let cur: unknown = table;
  while (Array.isArray(cur) && (!nondet || Array.isArray(cur[0]))) {
    arity++;
    cur = cur[0];
  }
  return arity;
}

/**
 * The matrix `doc` describes as the infectious extension of `base` [TB25 Defs. 3.5.6-3.5.7, V30]: the value
 * `element` is appended to the domain and every table gives it whenever it is an argument. Pure: the result is a
 * plain matrix document.
 */
export function infectMatrixDoc(base: MatrixDoc, doc: InfectedMatrixDoc): MatrixDoc {
  const element = doc.infect.element;
  if (base.domain.includes(element)) {
    throw new DefinitionError(
      `Matrix '${doc.id}': the element '${element}' is already a value of '${base.id}'`,
    );
  }
  const n = base.domain.length;
  const nondet = base.nondeterministic === true;
  const ops: Record<string, unknown> = {};
  for (const [name, table] of Object.entries(base.ops)) {
    const arity = tableArity(table, nondet);
    const cell = (args: readonly number[]): unknown => {
      if (args.includes(n)) return nondet ? [n] : n;
      let cur: unknown = table;
      for (const a of args) cur = (cur as readonly unknown[])[a];
      return cur;
    };
    const build = (args: readonly number[]): unknown =>
      args.length === arity
        ? cell(args)
        : Array.from({ length: n + 1 }, (_, i) => build([...args, i]));
    ops[name] = build([]);
  }
  return {
    cqent: 1,
    kind: 'matrix',
    id: doc.id,
    domain: [...base.domain, element],
    ...(base.constants !== undefined ? { constants: base.constants } : {}),
    ops,
    ...(nondet ? { nondeterministic: true } : {}),
    ...(doc.atom_values !== undefined ? { atom_values: doc.atom_values } : {}),
    ...(doc.source !== undefined ? { source: doc.source } : {}),
  };
}

export function compileMatrix(doc: MatrixDoc): Matrix {
  const size = doc.domain.length;
  const nondet = doc.nondeterministic === true;
  const ops = new Map<string, OpTable>();
  for (const [name, table] of Object.entries(doc.ops)) {
    // deterministic: arity = array depth; non-deterministic: leaves are arrays of values
    const arity = tableArity(table, nondet);
    const cells: unknown[] = [];
    flatten(table, arity, cells);
    if (cells.length !== size ** arity) {
      throw new DefinitionError(`Matrix '${doc.id}': table of '${name}' has the wrong size`);
    }
    const inDomain = (x: unknown): number => {
      if (typeof x !== 'number' || !Number.isInteger(x) || x < 0 || x >= size) {
        throw new DefinitionError(`Matrix '${doc.id}': value ${String(x)} outside the domain`);
      }
      return x;
    };
    if (nondet) {
      ops.set(name, {
        kind: 'nondet',
        arity,
        out: cells.map((c) => {
          if (!Array.isArray(c)) throw new DefinitionError(`Matrix '${doc.id}': expected a set`);
          if (c.length === 0) {
            throw new DefinitionError(`Matrix '${doc.id}': an output set of '${name}' is empty`);
          }
          return [...new Set(c.map(inDomain))].sort((a, b) => a - b);
        }),
      });
    } else {
      ops.set(name, { kind: 'det', arity, out: cells.map(inDomain) });
    }
  }
  const constants = new Map<string, number>();
  for (const [name, v] of Object.entries(doc.constants ?? {})) {
    if (!Number.isInteger(v) || v < 0 || v >= size) {
      throw new DefinitionError(`Matrix '${doc.id}': constant '${name}' outside the domain`);
    }
    constants.set(name, v);
  }
  const atomValues = compileAtomValues(doc);
  return {
    id: doc.id,
    domain: [...doc.domain],
    constants,
    ops,
    ...(atomValues !== undefined ? { atomValues } : {}),
  };
}

/** Value names -> ascending, duplicate-free indices of the domain. */
function valueIndices(
  names: readonly string[],
  domain: readonly string[],
  where: string,
): readonly number[] {
  if (names.length === 0) throw new DefinitionError(`${where}: the list of values is empty`);
  const ix = names.map((n) => {
    const i = domain.indexOf(n);
    if (i < 0) throw new DefinitionError(`${where}: value '${n}' is not in the domain`);
    return i;
  });
  return [...new Set(ix)].sort((a, b) => a - b);
}

function compileAtomValues(doc: MatrixDoc): AtomValues | undefined {
  const av: AtomValuesDoc | undefined = doc.atom_values;
  if (av === undefined) return undefined;
  const where = `Matrix '${doc.id}': atom_values`;
  if (Array.isArray(av)) {
    return { default: valueIndices(av as readonly string[], doc.domain, where), classes: [] };
  }
  const obj = av as Exclude<AtomValuesDoc, readonly string[]>;
  return {
    ...(obj.default !== undefined
      ? { default: valueIndices(obj.default, doc.domain, `${where}.default`) }
      : {}),
    classes: (obj.classes ?? []).map((c, i) => {
      if (c.prefix === undefined && c.suffix === undefined) {
        throw new DefinitionError(`${where}.classes[${i}]: needs 'prefix' or 'suffix'`);
      }
      return {
        ...(c.prefix !== undefined ? { prefix: c.prefix } : {}),
        ...(c.suffix !== undefined ? { suffix: c.suffix } : {}),
        values: valueIndices(c.values, doc.domain, `${where}.classes[${i}]`),
      };
    }),
  };
}

// ------------------------------------------------------------------ signature

/** Default symbols of `language.terms` (R7.2). */
const DEFAULT_TERMS = {
  variables: ['x', 'y', 'z', 'u', 'v', 'w'],
  constants: ['a', 'b', 'c', 'd'],
  functions: { f: 1, g: 2 },
  predicates: { P: 1, Q: 1, R: 2 },
} as const;

type FirstOrder = {
  readonly variables: VariableSpec;
  readonly functions: ReadonlyMap<string, number>;
  readonly predicates: readonly PredicateDecl[];
};

const SYMBOL = /^[A-Za-z][A-Za-z0-9_]*$/;

/**
 * The first-order part of a language (R7.2), or undefined for a propositional logic. A symbol may
 * not be spelled like a truth predicate (`tr`, `val`), like a connective of the logic or like
 * another symbol (V7); a quantified language has no truth predicate in this version (V4).
 */
function firstOrderOf(
  src: DefinitionSource,
  doc: LogicDoc,
  decls: readonly ConnectiveDecl[],
): FirstOrder | undefined {
  const lang = doc.language ?? {};
  function at(m: string): never {
    throw new DefinitionError(`Logic '${doc.id}': ${m}`);
  }
  if ((lang.quantifiers ?? []).length === 0) {
    if (lang.terms !== undefined) at("'language.terms' needs 'language.quantifiers'");
    return undefined;
  }
  const truth = (lang.predicates ?? []).filter((p) => p === 'tr' || p === 'val');
  if (truth.length > 0) at(`a language with quantifiers cannot declare the predicate '${truth[0]}'`);
  const terms = lang.terms ?? {};
  const v = terms.variables ?? DEFAULT_TERMS.variables;
  const names = 'names' in v ? v.names : v;
  const indexed = 'names' in v && v.indexed === true;
  const constants = terms.constants ?? DEFAULT_TERMS.constants;
  const functions = Object.entries(terms.functions ?? DEFAULT_TERMS.functions);
  const predicates = Object.entries(terms.predicates ?? DEFAULT_TERMS.predicates);

  const taken = new Map<string, string>();
  for (const p of src.predicates?.().values() ?? []) {
    for (const t of [p.unicode, ...(p.aliases ?? [])]) taken.set(t, `the predicate '${p.id}'`);
  }
  for (const d of decls) {
    for (const t of [d.unicode, ...d.aliases]) taken.set(t, `the connective '${d.id}'`);
  }
  const declare = (text: string, what: string): void => {
    if (!SYMBOL.test(text)) at(`invalid ${what} '${text}'`);
    const prev = taken.get(text);
    if (prev !== undefined) at(`the ${what} '${text}' collides with ${prev}`);
    taken.set(text, `the ${what} '${text}'`);
  };
  names.forEach((t) => declare(t, 'variable'));
  constants.forEach((t) => declare(t, 'constant'));
  for (const [t, n] of functions) {
    declare(t, 'function symbol');
    if (!Number.isInteger(n) || n < 1) at(`the function symbol '${t}' needs an arity >= 1`);
  }
  for (const [t, n] of predicates) {
    declare(t, 'predicate symbol');
    if (!Number.isInteger(n) || n < 1) at(`the predicate symbol '${t}' needs an arity >= 1`);
  }
  return {
    variables: { names: new Set(names), indexed },
    functions: new Map<string, number>([
      ...constants.map((c): [string, number] => [c, 0]),
      ...functions,
    ]),
    predicates: predicates.map(([id, arity]) => ({ id, arity, unicode: id, aliases: [], latex: id })),
  };
}

function applyDisplay(spec: ConnectiveSpec, glyph: string | undefined): ConnectiveDecl {
  const aliases = spec.aliases ?? [];
  if (glyph === undefined || glyph === spec.unicode) {
    return { ...spec, aliases: [...aliases], unicode: spec.unicode };
  }
  const rest = [spec.unicode, ...aliases].filter((t) => t !== glyph);
  return {
    id: spec.id,
    arity: spec.arity,
    fixity: spec.fixity,
    prec: spec.prec,
    unicode: glyph,
    aliases: rest,
    latex: spec.latex_variants?.[glyph] ?? spec.latex,
    ...(spec.binder === true ? { binder: true } : {}),
  };
}

/** The structural operators `language.struct_ops` picks (only in a struct logic). */
function structOpsOf(src: DefinitionSource, doc: LogicDoc): StructOpSpec[] {
  const ids = doc.language?.struct_ops ?? [];
  if (ids.length === 0) return [];
  if (doc.sequent?.format !== 'struct') {
    throw new DefinitionError(
      `Logic '${doc.id}': 'language.struct_ops' only applies to the struct format`,
    );
  }
  const vocab = src.structuralOperators?.();
  return ids.map((id) => {
    const spec = vocab?.get(id);
    if (spec === undefined) {
      throw new DefinitionError(`Logic '${doc.id}': unknown structural operator '${id}'`);
    }
    return spec;
  });
}

export function buildSignature(src: DefinitionSource, doc: LogicDoc): Signature {
  const lang = doc.language;
  if (lang === undefined) throw new DefinitionError(`Logic '${doc.id}' has no 'language'`);
  const structOps = structOpsOf(src, doc);
  const vocab = src.vocabulary();
  const ids = [...(lang.connectives ?? []), ...(lang.constants ?? []), ...(lang.quantifiers ?? [])];
  const decls = ids.map((id) => {
    const spec = vocab.get(id);
    if (spec === undefined)
      throw new DefinitionError(`Logic '${doc.id}': unknown connective '${id}'`);
    if ((lang.quantifiers ?? []).includes(id) !== (spec.binder === true)) {
      throw new DefinitionError(
        spec.binder === true
          ? `Logic '${doc.id}': the quantifier '${id}' goes in 'language.quantifiers'`
          : `Logic '${doc.id}': '${id}' is not a quantifier`,
      );
    }
    if ((lang.constants ?? []).includes(id) && spec.arity !== 0) {
      throw new DefinitionError(`Logic '${doc.id}': '${id}' is not a constant`);
    }
    return applyDisplay(spec, lang.display?.[id]);
  });
  // `display` entries for connectives outside the language are ignored (they may be inherited)
  // The primary glyph of a connective of the language beats the aliases of the others
  // (`display: {imp: "→"}` turns `⊃` into an alias of imp, which an additive `aimp` keeps).
  const primary = new Set(decls.map((d) => d.unicode));
  for (let i = 0; i < decls.length; i++) {
    const d = decls[i];
    if (d === undefined) continue;
    const kept = d.aliases.filter((a) => !primary.has(a));
    if (kept.length !== d.aliases.length) decls[i] = { ...d, aliases: kept };
  }
  const predicates = (lang.predicates ?? []).map((id): PredicateDecl => {
    const spec = src.predicates?.().get(id);
    if (spec === undefined) {
      throw new DefinitionError(`Logic '${doc.id}': unknown predicate '${id}'`);
    }
    return {
      id: spec.id,
      arity: spec.arity,
      unicode: spec.unicode,
      aliases: spec.aliases ?? [],
      latex: spec.latex ?? `\\mathrm{${spec.unicode}}`,
    };
  });
  const firstOrder = firstOrderOf(src, doc, decls);
  if (firstOrder !== undefined) predicates.push(...firstOrder.predicates);
  const duals = lang.duals !== undefined ? new Map(Object.entries(lang.duals)) : undefined;
  const base = (abbreviations?: ReadonlyMap<string, Abbreviation>): Signature => {
    try {
      return makeSignature(decls, {
        ...(abbreviations !== undefined ? { abbreviations } : {}),
        ...(predicates.length > 0 ? { predicates } : {}),
        ...(structOps.length > 0 ? { structOps } : {}),
        ...(duals !== undefined ? { duals } : {}),
        ...(firstOrder !== undefined
          ? { variables: firstOrder.variables, functions: firstOrder.functions }
          : {}),
        ...(lang.atom_negation !== undefined ? { atomNegation: lang.atom_negation } : {}),
      });
    } catch (e) {
      throw new DefinitionError(`Logic '${doc.id}': ${e instanceof Error ? e.message : String(e)}`);
    }
  };
  const plain = base();
  if (lang.abbreviations === undefined) return plain;
  const abbr = new Map<string, Abbreviation>();
  for (const [id, def] of Object.entries(lang.abbreviations)) {
    const decl = plain.connectives.get(id);
    if (decl === undefined)
      throw new DefinitionError(`Logic '${doc.id}': abbreviation of unknown '${id}'`);
    const params = typeof def === 'string' ? (decl.arity === 1 ? ['A'] : ['A', 'B']) : def.params;
    const body = typeof def === 'string' ? def : def.body;
    try {
      abbr.set(id, { params, body: parseFormulaPat(body, plain, { vars: true }) });
    } catch (e) {
      throw new DefinitionError(
        `Logic '${doc.id}': abbreviation '${id}': ${e instanceof Error ? e.message : String(e)}`,
      );
    }
  }
  return base(abbr);
}

/**
 * The vocabulary as `connectives.yaml` declares it, restricted to the connectives of the logic:
 * no `display`. The patterns of a ruleset are read with this signature, never with the glyphs a
 * logic chose for itself (the glyph trap: a ruleset that writes `⊃` for `imp` must keep meaning
 * `imp` in a logic that also has `aimp` or that displays `imp` as `→`). When two connectives of
 * the vocabulary share a primary glyph (`imp` and `aimp` are both `⊃`), the one declared first in
 * the vocabulary keeps it and the other cannot be written in a ruleset: its rules go in the
 * logic's own `rules`, which are read with the logic's signature.
 */
export function buildCanonicalSignature(
  src: DefinitionSource,
  doc: LogicDoc,
  sig: Signature,
): Signature {
  if (Object.keys(doc.language?.display ?? {}).length === 0) return sig;
  const wanted = new Set(sig.connectives.keys());
  const specs = [...src.vocabulary().values()].filter((s) => wanted.has(s.id));
  const owner = new Map<string, string>();
  const kept: ConnectiveSpec[] = [];
  for (const spec of specs) {
    if (owner.has(spec.unicode)) continue; // primary glyph taken by an earlier connective
    owner.set(spec.unicode, spec.id);
    kept.push(spec);
  }
  const decls = kept.map((spec) => {
    const aliases = (spec.aliases ?? []).filter((a) => {
      const o = owner.get(a);
      if (o !== undefined && o !== spec.id) return false;
      owner.set(a, spec.id);
      return true;
    });
    return applyDisplay({ ...spec, aliases }, undefined);
  });
  return makeSignature(decls, {
    abbreviations: sig.abbreviations,
    predicates: [...sig.predicates.values()],
    variables: sig.variables,
    functions: sig.functions,
    ...(sig.structOps.size > 0 ? { structOps: [...sig.structOps.values()] } : {}),
    ...(sig.duals !== undefined ? { duals: sig.duals } : {}),
    ...(sig.atomNegation !== undefined ? { atomNegation: sig.atomNegation } : {}),
  });
}

// ------------------------------------------------------------------ switches

const SWITCH_VALUES: Readonly<Record<string, readonly string[]>> = {
  identity: ['on', 'off'],
  cut: ['off', 'split', 'shared'],
  weakening_left: ['on', 'off'],
  weakening_right: ['on', 'off'],
  contraction_left: ['on', 'off', 'bound'],
  contraction_right: ['on', 'off', 'bound'],
  exchange_left: ['on', 'off', 'implicit'],
  exchange_right: ['on', 'off', 'implicit'],
};

export function resolveSwitches(doc: LogicDoc, ctx: SequentFormat['ctx']): ResolvedSwitches {
  const out = new Map<string, SwitchValue>();
  for (const name of Object.keys(SWITCH_VALUES)) {
    out.set(name, name.startsWith('exchange') ? (ctx === 'sequence' ? 'off' : 'implicit') : 'off');
  }
  for (const [name, v] of Object.entries(doc.switches ?? {})) {
    const allowed = SWITCH_VALUES[name];
    if (allowed === undefined)
      throw new DefinitionError(`Logic '${doc.id}': unknown switch '${name}'`);
    const tag = typeof v === 'string' ? v : 'bound';
    if (!allowed.includes(tag)) {
      throw new DefinitionError(`Logic '${doc.id}': invalid value for switch '${name}'`);
    }
    if (typeof v === 'object' && (!Number.isInteger(v.bound) || v.bound < 1)) {
      throw new DefinitionError(`Logic '${doc.id}': bound of '${name}' must be an integer >= 1`);
    }
    if (name.startsWith('exchange')) {
      if (ctx !== 'sequence' && v !== 'implicit') {
        throw new DefinitionError(
          `Logic '${doc.id}': with ${ctx} contexts the only valid value of '${name}' is 'implicit'`,
        );
      }
      if (ctx === 'sequence' && v === 'implicit') {
        throw new DefinitionError(`Logic '${doc.id}': sequence contexts have explicit exchange`);
      }
    }
    out.set(name, v);
  }
  return out;
}

/** In a one-sided calculus the right-hand switches govern the single side; the left ones are meaningless. */
function checkOneSidedSwitches(doc: LogicDoc): void {
  for (const [name, v] of Object.entries(doc.switches ?? {})) {
    if ((name === 'weakening_left' || name === 'contraction_left') && v !== 'off') {
      throw new DefinitionError(
        `Logic '${doc.id}': a one-sided logic has no left side; use '${name.replace('left', 'right')}'`,
      );
    }
    if (name.startsWith('exchange') && v !== 'implicit') {
      throw new DefinitionError(
        `Logic '${doc.id}': one-sided logics use multisets, so '${name}' can only be 'implicit'`,
      );
    }
  }
}

/** Does the rule's `switch` (`name` or `name=value`) match the resolved switches? */
function switchActive(spec: string, sw: ResolvedSwitches): { active: boolean; n?: number } {
  const [name = '', want] = spec.split('=');
  const cur = sw.get(name);
  if (cur === undefined) throw new DefinitionError(`Rule refers to unknown switch '${name}'`);
  const n = typeof cur === 'object' ? cur.bound : undefined;
  const active =
    want === undefined ? cur === 'on' : want === 'bounded' ? typeof cur === 'object' : cur === want;
  return n === undefined ? { active } : { active, n };
}

// ------------------------------------------------------------------ rules

const toRef = (r: SourceRefDoc | undefined): SourceRef | undefined => r;

/** Does a condition (possibly nested in `not` / `any`) talk about the negation of atoms? */
function needsAtomNegation(c: Condition): boolean {
  switch (c.kind) {
    case 'noComplementary':
      return true;
    case 'is':
    case 'each':
      return c.cls.some((k) => k === 'negAtom' || k === 'literal');
    case 'not':
      return needsAtomNegation(c.c);
    case 'any':
      return c.cs.some(needsAtomNegation);
    default:
      return false;
  }
}

/** Ids of the connectives and constants a pattern mentions, at any depth (`A^⊥` mentions `lneg`). */
function mentionedIn(x: unknown, out: Set<string>): void {
  if (Array.isArray(x)) {
    for (const y of x) mentionedIn(y, out);
    return;
  }
  if (typeof x !== 'object' || x === null) return;
  const o = x as Record<string, unknown>;
  if (o['kind'] === 'app' && typeof o['op'] === 'string') out.add(o['op']);
  if ((o['kind'] === 'qpat' || o['kind'] === 'quant') && typeof o['q'] === 'string') out.add(o['q']);
  if (o['kind'] === 'const' && typeof o['id'] === 'string') out.add(o['id']);
  if (o['kind'] === 'dual') out.add('lneg');
  // `□Δ`: the connective of a mapped item
  if (o['kind'] === 'mapped' && typeof o['op'] === 'string') out.add(o['op']);
  // the `split` of a variadic premise (`op` with the names it binds) mentions its connective
  if (typeof o['op'] === 'string' && Array.isArray(o['into'])) out.add(o['op']);
  for (const v of Object.values(o)) mentionedIn(v, out);
}

/**
 * Collects the principal connectives of the formula patterns of a sequent pattern (the root of each
 * formula in a context slot, at any sequent depth)
 */
function principalHeads(x: unknown, out: Set<string>): void {
  if (Array.isArray(x)) {
    for (const y of x) principalHeads(y, out);
    return;
  }
  if (typeof x !== 'object' || x === null) return;
  const o = x as Record<string, unknown>;
  // the element of a variadic premise that `split` takes apart is a formula with this head
  if (typeof o['op'] === 'string' && Array.isArray(o['into'])) out.add(o['op']);
  if (
    (o['kind'] === 'one' || o['kind'] === 'copies' || o['kind'] === 'sleaf') &&
    typeof o['pat'] === 'object'
  ) {
    let p = o['pat'] as Record<string, unknown> | null;
    if (p !== null && 'body' in p && 'label' in p) p = p['body'] as Record<string, unknown> | null; // labelled item
    if (p !== null) {
      if (p['kind'] === 'app' && typeof p['op'] === 'string') out.add(p['op']);
      else if (p['kind'] === 'qpat' && typeof p['q'] === 'string') out.add(p['q']);
      else if (p['kind'] === 'const' && typeof p['id'] === 'string') out.add(p['id']);
      else if (p['kind'] === 'dual') out.add('lneg');
    }
  }
  for (const v of Object.values(o)) principalHeads(v, out);
}

/** Is there a formula metavariable anywhere inside `x`? */
function hasFormulaVar(x: unknown): boolean {
  if (Array.isArray(x)) return x.some(hasFormulaVar);
  if (typeof x !== 'object' || x === null) return false;
  const o = x as Record<string, unknown>;
  return o['kind'] === 'fvar' || Object.values(o).some(hasFormulaVar);
}

/**
 * In a rule pattern `∀x A` the `x` is a metavariable, so a concrete quantified formula (`∀x P(x)`,
 * no formula metavariable in the body) cannot be written: it would silently match any variable.
 */
function rejectConcreteQuantifiers(x: unknown): void {
  if (Array.isArray(x)) {
    x.forEach(rejectConcreteQuantifiers);
    return;
  }
  if (typeof x !== 'object' || x === null) return;
  const o = x as Record<string, unknown>;
  if ((o['kind'] === 'qpat' || o['kind'] === 'quant') && !hasFormulaVar(o['body'])) {
    throw new Error(
      "a concrete quantified formula cannot be written in a rule: the variable of '∀x' is a metavariable, so the body needs a formula metavariable (∀x A)",
    );
  }
  Object.values(o).forEach(rejectConcreteQuantifiers);
}

/** Formula metavariables as they are written: an upper-case letter with digits or primes. */
const FVAR_TOKEN = /(?<![A-Za-z0-9_'′:])[A-Z][0-9'′]*(?![A-Za-z0-9_'′])/g;
/** What follows a predicate symbol when it is applied: `P(t)`, `P x`, `T ⌜A⌝`. */
const APPLIED = /^\s*(\(|⌜|\[\[|[a-z])/;

/** A predicate symbol written where a formula metavariable goes (`is(P, atomic)` with `P` declared). */
function rejectPredicateAsMetavariable(spec: RuleDoc, sig: Signature): void {
  const symbols = new Set([...sig.predicates.values()].flatMap((p) => [p.unicode, ...p.aliases]));
  if (symbols.size === 0) return;
  const texts = [
    spec.conclusion,
    ...(spec.premises ?? []).map((p) => (typeof p === 'string' ? p : p.seq)),
    ...(spec.when ?? []),
  ];
  for (const text of texts) {
    for (const m of text.matchAll(FVAR_TOKEN)) {
      if (symbols.has(m[0]) && !APPLIED.test(text.slice(m.index + m[0].length))) {
        throw new Error(
          `'${m[0]}' is a predicate symbol of the logic, so it cannot be a formula metavariable in '${text}'`,
        );
      }
    }
  }
}

/** A variable, constant or function symbol that the patterns of a rule use as a formula metavariable. */
function rejectTermSymbolAsMetavariable(
  patterns: readonly PremisePat[],
  sig: Signature,
): void {
  for (const p of patterns) {
    for (const name of premiseVars(p).fvars) {
      if (/^[A-Z]/.test(name) && (sig.variables.names.has(name) || sig.functions.has(name))) {
        throw new Error(`'${name}' is a term symbol of the logic, so it cannot be a formula metavariable`);
      }
    }
  }
}

/** What a rule is read against: the sequent format of its logic and whether struct patterns may hold contexts. */
type RuleFormat = { readonly format: SequentFormat; readonly holes: boolean };

/** Reading options of the patterns of a rule: the arrow, and the `hyper` / `struct` readings of the format. */
function patOpts(
  fx: RuleFormat,
  params: Readonly<Record<string, number>>,
): PatOpts {
  const { format, holes } = fx;
  return {
    vars: true,
    params,
    ...(format.arrow !== undefined ? { arrow: format.arrow } : {}),
    // V24: with `PatOpts.hyper` a single component is a hypersequent too (not a two-sided sequent)
    ...(format.fmt === 'hyper' ? { hyper: true } : {}),
    ...(format.fmt === 'struct' ? { struct: true } : {}),
    ...(format.fmt === 'struct' && holes ? { holes: true } : {}),
  };
}

/** A hyper pattern remembers the context kind its components are rebuilt with (`format.component.ctx`). */
function withComponentCtx<T extends PremisePat>(p: T, fx: RuleFormat): T {
  const { format } = fx;
  if (format.fmt !== 'hyper') return p;
  const ctx = format.component?.ctx ?? format.ctx;
  const fix = (q: SequentPat): SequentPat => (q.fmt === 'hyper' ? { ...q, componentCtx: ctx } : q);
  if (p.fmt === 'each') return { ...p, pat: fix(p.pat) };
  return fix(p as SequentPat) as T;
}

function compileRule(
  spec: RuleDoc,
  sig: Signature,
  params: Readonly<Record<string, number>>,
  logicId: string,
  notInvertible: ReadonlySet<string>,
  fx: RuleFormat,
  fromRuleset: boolean,
): RuleSchema {
  const opts = patOpts(fx, params);
  const arrow = fx.format.arrow;
  const parsePremise = (p: string | EachPremiseSrc): PremisePat =>
    withComponentCtx(parsePremisePat(p, sig, opts), fx);
  try {
    const slot = spec.structural?.slot;
    if (slot === 'components' && fx.format.fmt !== 'hyper') {
      throw new Error("the slot 'components' only applies to the hyper format");
    }
    if (fx.format.fmt === 'hyper' && slot !== undefined && slot !== 'components') {
      // the search's `absorb` (weakening at an axiom) works on the formula slots of a sequent;
      // a hypersequent has none: its axioms with side context are written with Ξ
      throw new Error(
        `the slot '${slot}' does not exist in a hypersequent (use 'components' for EW and EC; an axiom with lateral context is written with Ξ, not absorbed)`,
      );
    }
    if (fx.format.fmt === 'struct' && slot !== undefined) {
      throw new Error(`a struct calculus has no formula slots: remove the slot '${slot}'`);
    }
    for (const p of spec.premises ?? []) {
      if (typeof p === 'string') continue;
      const names: [string, string][] = [];
      if (p.each.split !== undefined) names.push(['split.connective', p.each.split.connective]);
      if (p.each.rest !== undefined) names.push(['rest.only', p.each.rest.only]);
      for (const [what, id] of names) {
        if (!sig.connectives.has(id) && !sig.abbreviations.has(id)) {
          throw new Error(`'${what}' names '${id}', which is not a connective of the language`);
        }
      }
    }
    rejectPredicateAsMetavariable(spec, sig);
    const source = toRef(spec.source);
    const conditions = (spec.when ?? []).map((c) => parseCondition(c, sig, spec.id));
    if (
      conditions.some(needsAtomNegation) &&
      sig.atomNegation === undefined &&
      !sig.connectives.has('neg')
    ) {
      throw new Error(
        "uses negAtom / literal / noComplementary, but the signature has neither 'atom_negation' nor a 'neg' connective",
      );
    }
    const conclusion = withComponentCtx(parseSequentPat(spec.conclusion, sig, opts), fx);
    if (
      spec.search === true &&
      (spec.role !== 'structural' || spec.structural?.slot !== undefined)
    ) {
      throw new Error("'search: true' only applies to a structural rule without 'slot'");
    }
    if (spec.role === 'operational' && spec.connective !== undefined) {
      // an operational rule must be about the connective it names; a glyph read as another connective
      // (the glyph trap) leaves the named one out of the rule altogether
      const seen = new Set<string>();
      const premisePats = (spec.premises ?? []).map(parsePremise);
      mentionedIn([conclusion, conditions, ...premisePats], seen);
      // in a sequent rule (default arrow ⇒; Hilbert/ND systems declare ⊢) the connective must be principal somewhere
      const heads = new Set<string>();
      principalHeads([conclusion, ...premisePats], heads);
      if (
        arrow === undefined &&
        seen.has(spec.connective) &&
        !heads.has(spec.connective) &&
        !sig.abbreviations.has(spec.connective)
      ) {
        throw new Error(
          `the rule is declared about '${spec.connective}' but it is not the principal connective of any formula pattern of its conclusion or premises (principal: ${
            [...heads].map((r) => `'${r}'`).join(', ') || 'none'
          })`,
        );
      }
      if (!seen.has(spec.connective) && !sig.abbreviations.has(spec.connective)) {
        throw new Error(
          `the rule is declared about '${spec.connective}' but its patterns and conditions never mention it (they mention ${
            [...seen].map((r) => `'${r}'`).join(', ') || 'no connective'
          })` +
            (fromRuleset
              ? " (the patterns of a ruleset are read with the glyphs of connectives.yaml, not with the logic's display)"
              : ''),
        );
      }
    }
    const premises = (spec.premises ?? []).map(parsePremise);
    rejectConcreteQuantifiers([conclusion, premises, conditions]);
    rejectTermSymbolAsMetavariable([conclusion, ...premises], sig);
    return {
      id: spec.id,
      label: spec.label,
      premises,
      conclusion,
      conditions,
      role: spec.role,
      ...(spec.structural !== undefined ? { structural: spec.structural } : {}),
      ...(spec.connective !== undefined ? { connective: spec.connective } : {}),
      ...(spec.invertible === true && !notInvertible.has(spec.id) ? { invertible: true } : {}),
      ...(spec.search !== undefined ? { search: spec.search } : {}),
      ...(source !== undefined ? { source } : {}),
    };
  } catch (e) {
    throw new DefinitionError(
      `Logic '${logicId}', rule '${spec.id}': ${e instanceof Error ? e.message : String(e)}`,
    );
  }
}

// ------------------------------------------------------------------ lift and equivalent

const LIFT_CONTEXT = /Ξ|\bXi\d*\b/;

/** One rule of a two-sided ruleset lifted to hypersequents (`ruleset.lift`, V24). */
function liftRule(r: RuleDoc, lift: LiftDoc, rsId: string): RuleDoc {
  function at(m: string): never {
    throw new DefinitionError(`Ruleset '${rsId}': lift: rule '${r.id}': ${m}`);
  }
  const premises = r.premises ?? [];
  const texts = [r.conclusion, ...premises.map((p) => (typeof p === 'string' ? p : p.seq))];
  if (texts.some((t) => LIFT_CONTEXT.test(t))) at('it already uses the context Ξ');
  const additive = lift.context === 'additive';
  if (!additive && premises.some((p) => typeof p !== 'string')) {
    at('a variadic premise cannot be lifted multiplicatively');
  }
  const ctxName = (i: number): string => (additive ? 'Ξ' : `Ξ${i + 1}`);
  const lifted = premises.map((p, i): string | EachPremiseSrc =>
    typeof p === 'string' ? `${ctxName(i)} ‖ ${p}` : { each: p.each, seq: `${ctxName(i)} ‖ ${p.seq}` },
  );
  let conclusion: string;
  if (premises.length === 0) {
    conclusion = lift.axioms === 'context' ? `Ξ ‖ ${r.conclusion}` : r.conclusion;
  } else if (additive) {
    conclusion = `Ξ ‖ ${r.conclusion}`;
  } else {
    conclusion = `${premises.map((_, i) => ctxName(i)).join(' ‖ ')} ‖ ${r.conclusion}`;
  }
  // the formula slots (left, right, ...) do not exist in a hypersequent: the lifted rule has none
  const structural =
    r.structural !== undefined ? { structural: { kind: r.structural.kind } } : {};
  const { structural: _old, ...rest } = r;
  return { ...rest, ...structural, premises: lifted, conclusion };
}

/** The rules of a ruleset: its own, preceded by those it lifts from a two-sided ruleset (its own win). */
function rulesetRules(src: DefinitionSource, rs: RulesetDoc): readonly RuleDocSrc[] {
  if (rs.lift === undefined) return rs.rules;
  if (rs.format !== 'hyper') {
    throw new DefinitionError(`Ruleset '${rs.id}': 'lift' only applies to a hyper ruleset`);
  }
  const base = src.ruleset(rs.lift.ruleset);
  if (base.format !== 'two-sided') {
    throw new DefinitionError(
      `Ruleset '${rs.id}': lift: '${base.id}' is a ${base.format} ruleset, not a two-sided one`,
    );
  }
  const lift = rs.lift;
  const lifted = base.rules.flatMap((r) => ('equivalent' in r ? [] : [liftRule(r, lift, rs.id)]));
  return [...lifted, ...rs.rules];
}

/** A rule document as compilable rules: `equivalent` expands into one structural rule per ordered pair. */
function expandRule(r: RuleDocSrc, logicId: string, fmt: Sequent['fmt']): RuleDoc[] {
  if (!('equivalent' in r)) return [r];
  function at(m: string): never {
    throw new DefinitionError(`Logic '${logicId}', rule '${r.id}': ${m}`);
  }
  if (fmt !== 'struct') at("'equivalent' only applies to the struct format");
  if ('premises' in r || 'conclusion' in r || 'when' in r) {
    at("'equivalent' excludes 'premises', 'conclusion' and 'when'");
  }
  if (r.equivalent.length < 2) at("'equivalent' needs at least two sequents");
  const out: RuleDoc[] = [];
  r.equivalent.forEach((from, i) => {
    r.equivalent.forEach((to, j) => {
      if (i === j) return;
      out.push({
        id: `${r.id}:${i + 1}>${j + 1}`,
        label: r.label,
        premises: [from],
        conclusion: to,
        role: 'structural',
        structural: { kind: 'other' },
        search: false,
        ...(r.source !== undefined ? { source: r.source } : {}),
      });
    });
  });
  return out;
}

const FORMATS: Readonly<Record<FormatName, Sequent['fmt']>> = {
  'two-sided': 'two',
  'one-sided': 'one',
  'three-sided': 'three',
  labelled: 'labelled',
  antisequent: 'anti',
  meta: 'meta',
  hyper: 'hyper',
  struct: 'struct',
};

export function buildFormat(doc: LogicDoc): SequentFormat {
  const s = doc.sequent;
  if (s === undefined) throw new DefinitionError(`Logic '${doc.id}' has no 'sequent'`);
  if (s.arrow !== undefined && s.format !== 'two-sided') {
    throw new DefinitionError(
      `Logic '${doc.id}': 'sequent.arrow' only applies to the two-sided format`,
    );
  }
  if (s.min_right !== undefined && s.max_right !== undefined && s.min_right > s.max_right) {
    throw new DefinitionError(`Logic '${doc.id}': 'min_right' exceeds 'max_right'`);
  }
  const only = (field: string, format: FormatName): void => {
    if (s.format !== format) {
      throw new DefinitionError(`Logic '${doc.id}': 'sequent.${field}' only applies to the ${format} format`);
    }
  };
  if (s.component !== undefined) only('component', 'hyper');
  if (s.min_components !== undefined) only('min_components', 'hyper');
  if (s.holes !== undefined) only('holes', 'struct');
  if (s.right_formula !== undefined) only('right_formula', 'struct');
  // a struct sequent has no context kind: the field may be left out and is read as a multiset
  const ctx = s.context ?? (s.format === 'struct' ? 'multiset' : undefined);
  if (ctx === undefined) throw new DefinitionError(`Logic '${doc.id}': 'sequent' needs 'context'`);
  if (s.component !== undefined) {
    const c = s.component;
    if (c.min_right !== undefined && c.max_right !== undefined && c.min_right > c.max_right) {
      throw new DefinitionError(`Logic '${doc.id}': 'component.min_right' exceeds 'component.max_right'`);
    }
  }
  return {
    fmt: FORMATS[s.format],
    ctx,
    ...(s.component !== undefined
      ? {
          component: {
            fmt: 'two' as const,
            ctx: s.component.context,
            ...(s.component.min_left !== undefined ? { minLeft: s.component.min_left } : {}),
            ...(s.component.max_left !== undefined ? { maxLeft: s.component.max_left } : {}),
            ...(s.component.max_right !== undefined ? { maxRight: s.component.max_right } : {}),
            ...(s.component.min_right !== undefined ? { minRight: s.component.min_right } : {}),
          },
        }
      : {}),
    ...(s.min_components !== undefined ? { minComponents: s.min_components } : {}),
    ...(s.right_formula === true ? { rightFormula: true } : {}),
    ...(s.min_left !== undefined ? { minLeft: s.min_left } : {}),
    ...(s.max_left !== undefined ? { maxLeft: s.max_left } : {}),
    ...(s.max_right !== undefined ? { maxRight: s.max_right } : {}),
    ...(s.min_right !== undefined ? { minRight: s.min_right } : {}),
    ...(s.arrow !== undefined && s.arrow !== '⇒' ? { arrow: s.arrow } : {}),
    ...(s.level !== undefined ? { level: s.level } : {}),
    ...(s.max_conclusions !== undefined ? { maxConclusions: s.max_conclusions } : {}),
  };
}

// ------------------------------------------------------------------ semantics

/**
 * Space of valuations of a `standard` / `p_matrix` / `q_matrix` semantics (V16). A matrix with
 * non-deterministic operations needs `legal` or `uniform` valuations, because the value of a
 * compound formula is not fixed by the atoms.
 */
function compileSpace(
  logicId: string,
  doc: NonNullable<LogicDoc['semantics']>['valuations'],
  matrix: Matrix,
  sig: Signature,
): ValSpace | undefined {
  const base = doc?.base ?? 'atoms';
  if (doc?.fixpoint !== undefined) {
    // V10, V17: the fixpoint filter lives on the atoms of one deterministic matrix
    if (base !== 'atoms') {
      throw new DefinitionError(
        `Logic '${logicId}': 'valuations.fixpoint' needs the 'atoms' base (one deterministic matrix, V17)`,
      );
    }
    if (!sig.predicates.has(doc.fixpoint)) {
      throw new DefinitionError(
        `Logic '${logicId}': 'valuations.fixpoint' names the predicate '${doc.fixpoint}', which the language does not declare`,
      );
    }
    if (!isDeterministic(matrix)) {
      throw new DefinitionError(
        `Logic '${logicId}': matrix '${matrix.id}' is non-deterministic: it cannot take a fixpoint space (V17)`,
      );
    }
    return { base: 'atoms', fixpoint: doc.fixpoint };
  }
  if (base === 'atoms' && !isDeterministic(matrix)) {
    throw new DefinitionError(
      `Logic '${logicId}': matrix '${matrix.id}' is non-deterministic: use 'valuations: {base: legal}' or 'uniform'`,
    );
  }
  return base === 'atoms' ? undefined : { base };
}

function compileSemantics(
  src: DefinitionSource,
  doc: LogicDoc,
  sig: Signature,
  name: { es: string; en: string },
  sources: readonly SourceRef[],
): SemLogic | undefined {
  const sem = doc.semantics;
  if (
    sem === undefined ||
    sem.kind === 'none' ||
    sem.kind === 'fold-reading' ||
    sem.kind === 'fold' ||
    sem.kind === 'three-sided' ||
    sem.kind === 'labelled' ||
    sem.kind === 'hyper' ||
    sem.kind === 'struct-reading' ||
    sem.kind === 'kripke' ||
    sem.kind === 'fo' ||
    sem.kind === 'preferential' ||
    sem.kind === 'klm-monotone' ||
    sem.kind === 'ternary'
  ) {
    // these readings take the fixpoint filter only (over the atoms)
    if (sem !== undefined && sem.valuations !== undefined && sem.valuations.base !== 'atoms') {
      throw new DefinitionError(
        `Logic '${doc.id}': 'valuations' only applies to standard, p_matrix and q_matrix semantics (three-sided, labelled and fold take only 'fixpoint' over 'atoms')`,
      );
    }
    return undefined;
  }
  if (sem.kind !== 'standard' && sem.kind !== 'p_matrix' && sem.kind !== 'q_matrix') {
    throw new DefinitionError(
      `Logic '${doc.id}': semantics kind '${sem.kind}' is not supported yet`,
    );
  }
  if (sem.matrix === undefined) {
    throw new DefinitionError(`Logic '${doc.id}': semantics needs 'matrix'`);
  }
  const matrix = src.matrix(sem.matrix);
  const names = (values: readonly string[]): readonly string[] => {
    for (const v of values) {
      if (!matrix.domain.includes(v)) {
        throw new DefinitionError(`Logic '${doc.id}': value '${v}' not in '${matrix.id}'`);
      }
    }
    return values;
  };
  const mk = (values: readonly string[]): ReturnType<typeof leaf> =>
    leaf(
      matrix,
      names(values).map((v) => matrix.domain.indexOf(v)),
      `{${values.join(',')}}`,
    );
  const need = (v: readonly string[] | undefined, what: string): readonly string[] => {
    if (v === undefined || v.length === 0) {
      throw new DefinitionError(`Logic '${doc.id}': ${sem.kind} semantics needs '${what}'`);
    }
    return v;
  };
  let prem: readonly string[];
  let conc: readonly string[];
  if (sem.kind === 'standard') {
    if (sem.standard === undefined) {
      throw new DefinitionError(`Logic '${doc.id}': semantics needs 'matrix' and 'standard'`);
    }
    prem = sem.standard.prem.values;
    conc = sem.standard.conc.values;
  } else if (sem.kind === 'p_matrix') {
    // p-matrix <M, Dp, Dc>: premises in Dp, conclusions in Dc (D18)
    prem = need(sem.premises, 'premises');
    conc = need(sem.conclusions, 'conclusions');
  } else {
    // q-matrix (Malinowski): premises are the values that are not rejected, conclusions the accepted (D18)
    const rejected = names(need(sem.rejected, 'rejected'));
    conc = need(sem.accepted, 'accepted');
    const clash = conc.find((v) => rejected.includes(v));
    if (clash !== undefined) {
      throw new DefinitionError(
        `Logic '${doc.id}': value '${clash}' is both rejected and accepted`,
      );
    }
    prem = matrix.domain.filter((v) => !rejected.includes(v));
  }
  if (sem.sound_only === true && sem.exact === true) {
    throw new DefinitionError(`Logic '${doc.id}': 'sound_only' and 'exact' are incompatible`);
  }
  const space = compileSpace(doc.id, sem.valuations, matrix, sig);
  return {
    id: doc.id,
    name,
    signature: sig,
    std: pairStd(mk(prem), mk(conc)),
    ...(space !== undefined ? { space } : {}),
    defaultNotion: { kind: sem.default_notion ?? 'local' },
    sources,
    tags: doc.tags ?? [],
    ...(sem.sound_only === true ? { soundOnly: true } : {}),
    ...(sem.semantic_source !== undefined ? { semanticSource: sem.semantic_source } : {}),
  };
}

/** Semantics of three-sided (3SK) and labelled (G3SK, G3SKω) sequents. */
function compileSeqSem(
  src: DefinitionSource,
  doc: LogicDoc,
  sig: Signature,
): SequentSemantics | undefined {
  const sem = doc.semantics;
  if (sem?.kind === 'hyper') return compileHyperSem(src, doc, sig, sem);
  if (sem?.kind === 'struct-reading') return compileStructReading(src, doc, sig, sem);
  if (sem === undefined || (sem.kind !== 'three-sided' && sem.kind !== 'labelled'))
    return undefined;
  if (sem.matrix === undefined) {
    throw new DefinitionError(`Logic '${doc.id}': semantics '${sem.kind}' needs 'matrix'`);
  }
  const matrix = src.matrix(sem.matrix);
  const set = (values: readonly string[], what: string): ReadonlySet<number> =>
    new Set(
      values.map((v) => {
        const i = matrix.domain.indexOf(v);
        if (i < 0) {
          throw new DefinitionError(
            `Logic '${doc.id}': value '${v}' of '${what}' not in '${matrix.id}'`,
          );
        }
        return i;
      }),
    );
  const space = compileSpace(doc.id, sem.valuations, matrix, sig);
  if (sem.kind === 'three-sided') {
    if (sem.slots === undefined) {
      throw new DefinitionError(`Logic '${doc.id}': three-sided semantics needs 'slots'`);
    }
    const reading = sem.reading;
    if (reading !== undefined && reading !== 'disjunctive' && reading !== 'negated-conjunctive') {
      throw new DefinitionError(`Logic '${doc.id}': unknown reading '${String(reading)}'`);
    }
    return {
      kind: 'three-sided',
      matrix,
      ...(reading !== undefined ? { reading } : {}),
      ...(space !== undefined ? { space } : {}),
      slots: {
        zero: set(sem.slots.zero, 'slots.zero'),
        half: set(sem.slots.half, 'slots.half'),
        one: set(sem.slots.one, 'slots.one'),
      },
    };
  }
  if (sem.labels === undefined) {
    throw new DefinitionError(`Logic '${doc.id}': labelled semantics needs 'labels'`);
  }
  return {
    kind: 'labelled',
    matrix,
    ...(space !== undefined ? { space } : {}),
    labels: { s: set(sem.labels.s, 'labels.s'), t: set(sem.labels.t, 'labels.t') },
  };
}

/** Semantics of hypersequents (V24): every component is read by the fold semantics `component`. */
function compileHyperSem(
  src: DefinitionSource,
  doc: LogicDoc,
  sig: Signature,
  sem: SemanticsDoc,
): SequentSemantics {
  if (doc.sequent?.format !== 'hyper') {
    throw new DefinitionError(`Logic '${doc.id}': 'semantics.kind: hyper' needs 'sequent.format: hyper'`);
  }
  const comp = sem.component;
  if (comp === undefined) {
    throw new DefinitionError(`Logic '${doc.id}': hyper semantics needs 'component'`);
  }
  if (comp.kind !== 'fold' && comp.kind !== 'fold-reading') {
    throw new DefinitionError(
      `Logic '${doc.id}': hyper semantics reads its components with 'fold' or 'fold-reading', not '${comp.kind}'`,
    );
  }
  const component = compileFold(src, doc, sig, comp);
  return {
    kind: 'hyper',
    matrix: component.matrix,
    ...(component.space !== undefined ? { space: component.space } : {}),
    component,
  };
}

/** The matrix must interpret every connective and constant of the language of `doc`. */
function checkMatrixCovers(src: DefinitionSource, doc: LogicDoc, matrix: Matrix, kind: string): void {
  for (const id of [...(doc.language?.connectives ?? []), ...(doc.language?.constants ?? [])]) {
    const arity = src.vocabulary().get(id)?.arity ?? 0;
    if (
      arity === 0
        ? !matrix.constants.has(id)
        : !matrix.ops.has(id) && !(doc.language?.abbreviations ?? {})[id]
    ) {
      throw new DefinitionError(
        `Logic '${doc.id}': ${kind}: matrix '${matrix.id}' does not interpret '${id}'`,
      );
    }
  }
}

/**
 * Semantics of struct sequents (V25): `X ⇒ Y` holds when `a(X) imp c(Y)` is valid. In the reading of
 * an operator, `a($i)` and `c($i)` (the antecedent and succedent reading of its argument i) are
 * written as the variables `A<i>` and `C<i>` of the formula pattern.
 */
function compileStructReading(
  src: DefinitionSource,
  doc: LogicDoc,
  sig: Signature,
  sem: SemanticsDoc,
): SequentSemantics {
  function at(m: string): never {
    throw new DefinitionError(`Logic '${doc.id}': struct-reading: ${m}`);
  }
  if (doc.sequent?.format !== 'struct') at("it needs 'sequent.format: struct'");
  if (sem.matrix === undefined) at("it needs 'matrix'");
  const matrix = src.matrix(sem.matrix as string);
  if (sem.standard === undefined) at("it needs 'standard'");
  const designated = new Set(
    valueIndices(sem.standard?.conc.values ?? [], matrix.domain, `Logic '${doc.id}': standard.conc`),
  );
  // the premise standard is not used (the reading is of one formula) but its values must exist
  valueIndices(sem.standard?.prem.values ?? [], matrix.domain, `Logic '${doc.id}': standard.prem`);
  if (sem.imp === undefined) at("it needs 'imp'");
  const imp = sem.imp as string;
  if (!sig.connectives.has(imp) || (src.vocabulary().get(imp)?.arity ?? 0) !== 2) {
    at(`'imp' must be a binary connective of the language, got '${imp}'`);
  }
  if (!matrix.ops.has(imp)) at(`the matrix '${matrix.id}' has no operation '${imp}'`);
  if (sem.sound_only === true && sem.exact === true) at("'sound_only' and 'exact' are incompatible");
  if (sem.exact !== true && sem.sound_only !== true) at("it needs 'sound_only: true' or 'exact: true'");
  if (sem.exact === true && sem.semantic_source === undefined) at("an exact reading needs 'semantic_source'");
  checkMatrixCovers(src, doc, matrix, 'struct-reading');
  const rd = sem.reading;
  if (rd === undefined || typeof rd === 'string') at("it needs 'reading', a map from operators to their readings");
  const readings = rd as Readonly<Record<string, { readonly ant: string; readonly cons: string }>>;
  for (const id of Object.keys(readings)) {
    if (!sig.structOps.has(id)) at(`'reading' names '${id}', which is not a structural operator of the logic`);
  }
  const reading = new Map<string, StructReading>();
  for (const [id, op] of sig.structOps) {
    const r = readings[id];
    if (r === undefined) at(`the structural operator '${id}' has no reading`);
    const allowed = new Set(
      Array.from({ length: op.arity }, (_, i) => [`A${i + 1}`, `C${i + 1}`]).flat(),
    );
    const parse = (text: string, what: string): FormulaPat => {
      const t = text.replace(/\b([ac])\(\$([12])\)/g, (_m, k: string, i: string) => `${k.toUpperCase()}${i}`);
      let pat: FormulaPat;
      try {
        pat = parseFormulaPat(t, sig, { vars: true });
        instFormulaPat(
          pat,
          (name) => {
            if (!allowed.has(name)) throw new Error(`the variable '${name}' is not an argument of '${id}'`);
            return atom('p');
          },
          sig,
        );
      } catch (e) {
        return at(`reading of '${id}' (${what}): ${e instanceof Error ? e.message : String(e)}`);
      }
      return pat;
    };
    const { ant, cons } = r as { readonly ant: string; readonly cons: string };
    reading.set(id, { ant: parse(ant, 'ant'), cons: parse(cons, 'cons') });
  }
  const space = compileSpace(doc.id, sem.valuations, matrix, sig);
  return {
    kind: 'struct-reading',
    matrix,
    ...(space !== undefined ? { space } : {}),
    signature: sig,
    imp,
    designated,
    ops: sig.structOps,
    reading,
    soundOnly: sem.exact !== true,
    ...(sem.semantic_source !== undefined ? { semanticSource: sem.semantic_source } : {}),
  };
}

const FRAME_CONDS: readonly FrameCond[] = ['reflexive', 'transitive', 'symmetric', 'serial', 'euclidean'];

/**
 * `kind: kripke` (P5.1c, V35): a sound refuter of two-sided sequents over finite Kripke models with
 * classical clauses at each world. It never proves a sequent, so `sound_only: true` is required.
 */
function compileKripke(src: DefinitionSource, doc: LogicDoc, sig: Signature): KripkeSpec | undefined {
  const sem = doc.semantics;
  if (sem?.kind !== 'kripke') return undefined;
  function at(m: string): never {
    throw new DefinitionError(`Logic '${doc.id}': kripke: ${m}`);
  }
  if (doc.sequent?.format !== 'two-sided') at("it needs 'sequent.format: two-sided'");
  if (sem.sound_only !== true) at("it is a sound refuter only: set 'sound_only: true'");
  if (sem.exact === true) at("'exact' does not apply: a Kripke reading only refutes");
  if (sem.semantic_source === undefined) at("it needs 'semantic_source'");
  if (sem.matrix === undefined) at("it needs 'matrix' (the classical clauses at each world)");
  const matrix = src.matrix(sem.matrix as string);
  if (matrix.domain.length !== 2 || !isDeterministic(matrix)) {
    at(`the matrix '${matrix.id}' must be a deterministic two-valued matrix`);
  }
  if (sem.modal === undefined) at("it needs 'modal: { box, dia? }'");
  const { box, dia } = sem.modal as { readonly box: string; readonly dia?: string };
  const known = (id: string): boolean => sig.connectives.has(id) || sig.abbreviations.has(id);
  if (!known(box)) at(`'modal.box' names '${box}', which is not in the language`);
  if (dia !== undefined && !known(dia)) at(`'modal.dia' names '${dia}', which is not in the language`);
  if (sem.frame === undefined) at("it needs 'frame' (a list of frame conditions, possibly empty)");
  const frame = (sem.frame ?? []).map((c) => {
    if (!(FRAME_CONDS as readonly string[]).includes(c)) {
      return at(`unknown frame condition '${c}' (expected one of ${FRAME_CONDS.join(', ')})`);
    }
    return c as FrameCond;
  });
  const bound = (v: number | undefined, what: string): number => {
    const n = v ?? 3;
    if (!Number.isInteger(n) || n < 1) at(`'${what}' must be an integer >= 1`);
    return n;
  };
  return {
    box,
    ...(dia !== undefined ? { dia } : {}),
    frame,
    maxWorlds: bound(sem.max_worlds, 'max_worlds'),
    maxAtoms: bound(sem.max_atoms, 'max_atoms'),
  };
}

// ------------------------------------------------------------------ refuters of the Tanda 6 (R7.2, R12)

/** Common checks of a refuter: its citation and the flag that says what it can answer. */
function refuterSource(
  doc: LogicDoc,
  sem: SemanticsDoc,
  flag: 'sound_only' | 'exact',
): SourceRefDoc {
  function at(m: string): never {
    throw new DefinitionError(`Logic '${doc.id}': ${sem.kind}: ${m}`);
  }
  const other = flag === 'exact' ? 'sound_only' : 'exact';
  if (sem[flag] !== true) at(`it needs '${flag}: true'`);
  if (sem[other] === true) at(`'${other}' does not apply`);
  if (sem.semantic_source === undefined) at("it needs 'semantic_source'");
  return sem.semantic_source as SourceRefDoc;
}

/** A bound of a refuter: an integer in 1..`max`, or the default. */
function bound(doc: LogicDoc, v: number | undefined, def: number, what: string, max?: number): number {
  const n = v ?? def;
  if (!Number.isInteger(n) || n < 1 || (max !== undefined && n > max)) {
    throw new DefinitionError(
      `Logic '${doc.id}': '${what}' must be an integer >= 1${max !== undefined ? ` and <= ${max}` : ''}`,
    );
  }
  return n;
}

/** The matrix of a refuter that reads formulas classically: two values, deterministic, covering. */
function classicalMatrix(src: DefinitionSource, doc: LogicDoc, sem: SemanticsDoc): Matrix {
  function at(m: string): never {
    throw new DefinitionError(`Logic '${doc.id}': ${sem.kind}: ${m}`);
  }
  if (sem.matrix === undefined) at("it needs 'matrix'");
  const matrix = src.matrix(sem.matrix as string);
  if (matrix.domain.length !== 2 || !isDeterministic(matrix)) {
    at(`the matrix '${matrix.id}' must be a deterministic two-valued matrix`);
  }
  checkMatrixCovers(src, doc, matrix, sem.kind);
  return matrix;
}

function compileFOSemantics(src: DefinitionSource, doc: LogicDoc): FOLogicSpec | undefined {
  const sem = doc.semantics;
  if (sem?.kind !== 'fo') return undefined;
  function at(m: string): never {
    throw new DefinitionError(`Logic '${doc.id}': fo: ${m}`);
  }
  if (doc.sequent?.format !== 'two-sided') at("it needs 'sequent.format: two-sided'");
  const quantified = doc.language?.quantifiers ?? [];
  if (quantified.length === 0) at("it needs 'language.quantifiers'");
  const semanticSource = refuterSource(doc, sem, 'sound_only');
  if (sem.matrix === undefined) at("it needs 'matrix'");
  const matrix = src.matrix(sem.matrix as string);
  if (!isDeterministic(matrix)) at(`the matrix '${matrix.id}' is non-deterministic`);
  checkMatrixCovers(src, doc, matrix, 'fo');
  if (sem.standard === undefined) at("it needs 'standard'");
  const set = (values: readonly string[] | undefined, what: string): ReadonlySet<number> =>
    new Set(valueIndices(values ?? [], matrix.domain, `Logic '${doc.id}': ${what}`));
  const map = sem.quantifiers ?? {};
  for (const id of Object.keys(map)) {
    if (!quantified.includes(id)) at(`'quantifiers' names '${id}', which is not a quantifier of the language`);
  }
  const quantifiers = new Map<string, string>();
  for (const id of quantified) {
    const op = map[id];
    if (op === undefined) at(`'quantifiers' does not say how to read '${id}'`);
    const table = matrix.ops.get(op as string);
    if (table === undefined || table.arity !== 2) {
      at(`'quantifiers.${id}' must name a binary operation of '${matrix.id}'`);
    }
    quantifiers.set(id, op as string);
  }
  return {
    matrix,
    premDesignated: set(sem.standard?.prem.values, 'standard.prem'),
    concDesignated: set(sem.standard?.conc.values, 'standard.conc'),
    quantifiers,
    maxDomain: bound(doc, sem.max_domain, 3, 'max_domain'),
    maxModels: bound(doc, sem.max_models, DEFAULT_MAX_MODELS, 'max_models'),
    semanticSource,
  };
}

/** The KLM refuters and M: conditional assertions `A |∼ B`, one formula on each side. */
function checkAssertionFormat(doc: LogicDoc): void {
  if (doc.sequent?.format !== 'two-sided' || doc.sequent.arrow !== '|∼') {
    throw new DefinitionError(
      `Logic '${doc.id}': ${doc.semantics?.kind}: it needs 'sequent: { format: two-sided, arrow: "|∼" }'`,
    );
  }
}

/**
 * The classes of models that may be searched for each system (plan v1.1 R7.2): a countermodel of
 * one of them refutes in that system [KLM90 Thms. 3, 5 and 6]. M is decided by `klm-monotone`.
 */
const KLM_KINDS: Readonly<Record<KlmSystem, readonly PrefKind[]>> = {
  c: ['preferential', 'preferential-simple', 'simple-cumulative'],
  cl: ['preferential', 'preferential-simple', 'simple-cumulative'],
  p: ['preferential', 'preferential-simple'],
  cm: ['simple-cumulative', 'preferential-simple'],
};

function compilePreferential(src: DefinitionSource, doc: LogicDoc): PrefLogicSpec | undefined {
  const sem = doc.semantics;
  if (sem?.kind !== 'preferential') return undefined;
  function at(m: string): never {
    throw new DefinitionError(`Logic '${doc.id}': preferential: ${m}`);
  }
  checkAssertionFormat(doc);
  const semanticSource = refuterSource(doc, sem, 'sound_only');
  const matrix = classicalMatrix(src, doc, sem);
  const allowed = sem.system === undefined ? undefined : KLM_KINDS[sem.system];
  if (allowed === undefined) at(`it needs 'system', one of ${Object.keys(KLM_KINDS).join(', ')}`);
  const kinds = sem.model_kinds ?? [];
  if (kinds.length === 0) at("it needs 'model_kinds'");
  const modelKinds = kinds.map((k) => {
    const kind = (allowed as readonly PrefKind[]).find((x) => x === k);
    if (kind === undefined) {
      at(`the class '${k}' is not allowed for the system '${sem.system}' (allowed: ${(allowed as readonly string[]).join(', ')})`);
    }
    return kind as PrefKind;
  });
  return {
    matrix,
    modelKinds,
    maxStates: bound(doc, sem.max_states, 4, 'max_states', MAX_PREF_STATES),
    maxAtoms: bound(doc, sem.max_atoms, 3, 'max_atoms', MAX_PREF_ATOMS),
    semanticSource,
  };
}

function compileKlmMonotone(src: DefinitionSource, doc: LogicDoc): KlmMonotoneSpec | undefined {
  const sem = doc.semantics;
  if (sem?.kind !== 'klm-monotone') return undefined;
  checkAssertionFormat(doc);
  const semanticSource = refuterSource(doc, sem, 'exact');
  return { matrix: classicalMatrix(src, doc, sem), semanticSource };
}

/** `kind: ternary` (R12.3): every id it mentions must be declared by the logic, with its arity. */
function compileTernary(doc: LogicDoc, sig: Signature): TernaryLogicSpec | undefined {
  const sem = doc.semantics;
  if (sem?.kind !== 'ternary') return undefined;
  function at(m: string): never {
    throw new DefinitionError(`Logic '${doc.id}': ternary: ${m}`);
  }
  if (doc.sequent?.format !== 'struct' || doc.sequent.right_formula !== true) {
    at("it needs 'sequent: { format: struct, right_formula: true }'");
  }
  const semanticSource = refuterSource(doc, sem, 'sound_only');
  const ops = sem.structural;
  if (ops === undefined) at("it needs 'structural: { seq, comma?, unit }'");
  const { seq, comma, unit } = ops as NonNullable<SemanticsDoc['structural']>;
  const structOp = (id: string, arity: number, what: string): string => {
    const spec = sig.structOps.get(id);
    if (spec === undefined) at(`'structural.${what}' names '${id}', which is not a structural operator of the logic`);
    if (spec?.arity !== arity) at(`'structural.${what}' needs an operator of arity ${arity}`);
    return id;
  };
  const ARITY: Readonly<Record<string, number>> = {
    imp: 2,
    lpm: 2,
    fuse: 2,
    and: 2,
    or: 2,
    t: 0,
    top: 0,
    bot: 0,
  };
  const connectives: Record<string, string> = {};
  for (const [role, id] of Object.entries(sem.connectives ?? {})) {
    const arity = ARITY[role];
    if (arity === undefined) at(`unknown role 'connectives.${role}'`);
    const decl = sig.connectives.get(id);
    if (decl === undefined) at(`'connectives.${role}' names '${id}', which is not a connective of the logic`);
    if (decl?.arity !== arity) at(`'connectives.${role}' needs a connective of arity ${arity}`);
    connectives[role] = id;
  }
  return {
    syntax: {
      seq: structOp(seq, 2, 'seq'),
      // no extensional comma in the logic: an id that no structure can carry
      comma: comma === undefined ? '' : structOp(comma, 2, 'comma'),
      unit: structOp(unit, 0, 'unit'),
      ...connectives,
    },
    maxPoints: bound(doc, sem.max_points, 3, 'max_points', 4),
    maxNodes: bound(doc, sem.max_nodes, 1500, 'max_nodes'),
    maxValuations: bound(doc, sem.max_valuations, 2000, 'max_valuations'),
    semanticSource,
  };
}

/** The two-sided identity of a binary operation of a matrix (`op(u, x) = op(x, u) = x`), if any. */
function unitOfOperation(matrix: Matrix, opName: string): number | undefined {
  const t = matrix.ops.get(opName);
  if (t === undefined || t.kind !== 'det' || t.arity !== 2) return undefined;
  const n = matrix.domain.length;
  for (let u = 0; u < n; u++) {
    let ok = true;
    for (let x = 0; x < n && ok; x++) ok = t.out[u * n + x] === x && t.out[x * n + u] === x;
    if (ok) return u;
  }
  return undefined;
}

/**
 * Fold semantics (V20): `fold` and its alias `fold-reading` (the implication reading, sound only).
 * Either `sound_only: true` (it only refutes) or `exact: true` with `semantic_source`.
 */
function compileFold(
  src: DefinitionSource,
  doc: LogicDoc,
  sig: Signature,
  sem: NonNullable<LogicDoc['semantics']>,
): FoldSemantics {
  const kind = sem.kind;
  const need = <T>(v: T | undefined, what: string): T => {
    if (v === undefined) throw new DefinitionError(`Logic '${doc.id}': ${kind} needs '${what}'`);
    return v;
  };
  const matrix = src.matrix(need(sem.matrix, 'matrix'));
  const op = (name: string, what: string): string => {
    if (!matrix.ops.has(name)) {
      throw new DefinitionError(
        `Logic '${doc.id}': matrix '${matrix.id}' has no operation '${name}' (${what})`,
      );
    }
    return name;
  };
  const cn = (name: string, what: string): string => {
    if (!matrix.constants.has(name)) {
      throw new DefinitionError(
        `Logic '${doc.id}': matrix '${matrix.id}' has no constant '${name}' (${what})`,
      );
    }
    return name;
  };
  const values = (names: readonly string[], what: string): ReadonlySet<number> =>
    new Set(valueIndices(names, matrix.domain, `Logic '${doc.id}': ${what}`));
  if (sem.sound_only === true && sem.exact === true) {
    throw new DefinitionError(`Logic '${doc.id}': 'sound_only' and 'exact' are incompatible`);
  }
  if (kind === 'fold-reading' && sem.sound_only !== true) {
    throw new DefinitionError(
      `Logic '${doc.id}': fold-reading is a sound refuter only: set 'sound_only: true'`,
    );
  }
  const soundOnly = sem.exact !== true;
  if (soundOnly && sem.sound_only !== true) {
    throw new DefinitionError(`Logic '${doc.id}': fold needs 'sound_only: true' or 'exact: true'`);
  }
  if (!soundOnly && sem.semantic_source === undefined) {
    throw new DefinitionError(`Logic '${doc.id}': an exact fold needs 'semantic_source'`);
  }
  // the matrix must interpret every connective and constant of the logic
  for (const id of [...(doc.language?.connectives ?? []), ...(doc.language?.constants ?? [])]) {
    const arity = src.vocabulary().get(id)?.arity ?? 0;
    if (
      arity === 0
        ? !matrix.constants.has(id)
        : !matrix.ops.has(id) && !(doc.language?.abbreviations ?? {})[id]
    ) {
      throw new DefinitionError(
        `Logic '${doc.id}': matrix '${matrix.id}' does not interpret '${id}'`,
      );
    }
  }
  const leftFold = sem.left_fold ?? sem.fold;
  const rightFold = sem.right_fold ?? sem.fold;
  const emptyLeft = sem.empty_left ?? sem.empty;
  const emptyRight = sem.empty_right ?? sem.empty;
  if (sem.unit === true && (emptyLeft !== undefined || emptyRight !== undefined)) {
    throw new DefinitionError(`Logic '${doc.id}': 'unit' and 'empty' are incompatible`);
  }
  // the empty side is the unit of its fold when no constant is given [R3 point 6] (conditional readings)
  const unit = (
    empty: string | undefined,
    opName: string | undefined,
    what: string,
  ): number | undefined => {
    if (empty !== undefined) return undefined;
    if (sem.unit !== true && sem.conditions === undefined) return undefined;
    if (sem.conditions === undefined) {
      throw new DefinitionError(
        `Logic '${doc.id}': 'unit' needs 'conditions' (the implication reading builds a formula)`,
      );
    }
    const u = opName === undefined ? undefined : unitOfOperation(matrix, opName);
    if (u === undefined) {
      throw new DefinitionError(
        `Logic '${doc.id}': the operation '${String(opName)}' of ${what} has no unit: give 'empty'`,
      );
    }
    return u;
  };
  const unitLeft = unit(emptyLeft, leftFold, 'left_fold');
  const unitRight = unit(emptyRight, rightFold, 'right_fold');
  const space = compileSpace(doc.id, sem.valuations, matrix, sig);
  const pat = (text: string | undefined, what: string): FormulaPat | undefined => {
    if (text === undefined) return undefined;
    try {
      return parseFormulaPat(text, sig, { vars: true });
    } catch (e) {
      throw new DefinitionError(
        `Logic '${doc.id}': items.${what}: ${e instanceof Error ? e.message : String(e)}`,
      );
    }
  };
  const itemLeft = pat(sem.items?.left, 'left');
  const itemRight = pat(sem.items?.right, 'right');
  const conditional = sem.conditions !== undefined;
  if (conditional && sem.imp !== undefined) {
    throw new DefinitionError(`Logic '${doc.id}': fold has both 'imp' and 'conditions'`);
  }
  if (!conditional && sem.imp === undefined) {
    throw new DefinitionError(`Logic '${doc.id}': ${kind} needs 'imp' (or 'conditions')`);
  }
  let designated: ReadonlySet<number> = new Set();
  let conditions: FoldCondition[] | undefined;
  if (conditional) {
    conditions = (sem.conditions ?? []).map((c, i) => ({
      if: values(c.if, `conditions[${i}].if`),
      then: values(c.then, `conditions[${i}].then`),
    }));
  } else {
    if (sem.designated === undefined || sem.designated.length === 0) {
      throw new DefinitionError(`Logic '${doc.id}': ${kind} needs 'designated' (or 'conditions')`);
    }
    designated = values(sem.designated, 'designated');
  }
  return {
    id: doc.id,
    matrix,
    signature: sig,
    leftFold: op(need(leftFold, 'left_fold or fold'), 'left_fold'),
    rightFold: op(need(rightFold, 'right_fold or fold'), 'right_fold'),
    ...(sem.imp !== undefined ? { imp: op(sem.imp, 'imp') } : {}),
    ...(unitLeft === undefined
      ? { emptyLeft: cn(need(emptyLeft, 'empty_left or empty'), 'empty_left') }
      : { unitLeft }),
    ...(unitRight === undefined
      ? { emptyRight: cn(need(emptyRight, 'empty_right or empty'), 'empty_right') }
      : { unitRight }),
    ...(space !== undefined ? { space } : {}),
    designated,
    ...(conditions !== undefined ? { conditions } : {}),
    ...(itemLeft !== undefined ? { itemLeft } : {}),
    ...(itemRight !== undefined ? { itemRight } : {}),
    soundOnly,
    ...(sem.semantic_source !== undefined ? { semanticSource: sem.semantic_source } : {}),
  };
}

// ------------------------------------------------------------------ logics

/** `search.instances` (R7.2): term depth 0 or 1, instances of one formula per branch >= 1. */
function compileInstances(
  doc: LogicDoc,
  i: { readonly term_depth?: number; readonly per_formula?: number },
): NonNullable<SearchConfig['instances']> {
  const depth = i.term_depth;
  if (depth !== undefined && depth !== 0 && depth !== 1) {
    throw new DefinitionError(`Logic '${doc.id}': 'search.instances.term_depth' must be 0 or 1`);
  }
  return {
    ...(depth !== undefined ? { termDepth: depth } : {}),
    ...(i.per_formula !== undefined
      ? { perFormula: bound(doc, i.per_formula, 2, 'search.instances.per_formula') }
      : {}),
  };
}

export function compileLogic(src: DefinitionSource, doc0: LogicDoc): CompiledLogic {
  const doc = resolveExtends(src, doc0);
  // `rule_derivability` names a semantic logic: it must exist (a typo would silently never apply)
  if (
    doc.rule_derivability !== undefined &&
    src.hasSemLogic !== undefined &&
    !src.hasSemLogic(doc.rule_derivability.semlogic)
  ) {
    throw new DefinitionError(
      `Logic '${doc.id}': rule_derivability.semlogic '${doc.rule_derivability.semlogic}' is not a logic with semantics`,
    );
  }
  const format = buildFormat(doc);
  const signature = buildSignature(src, doc);
  const switches = resolveSwitches(doc, format.ctx);
  if (format.fmt === 'one') checkOneSidedSwitches(doc);
  const language = new Set([
    ...(doc.language?.connectives ?? []),
    ...(doc.language?.constants ?? []),
    ...(doc.language?.quantifiers ?? []),
  ]);
  const notInvertible = new Set(doc.search?.not_invertible ?? []);

  // rules: rulesets first (in `include` order), then the logic's own (same id overrides)
  const specs = new Map<string, { readonly spec: RuleDoc; readonly fromRuleset: boolean }>();
  for (const rsId of doc.include ?? []) {
    const rs = src.ruleset(rsId);
    if (FORMATS[rs.format] !== format.fmt) {
      throw new DefinitionError(`Logic '${doc.id}': ruleset '${rsId}' is for '${rs.format}'`);
    }
    if (!rs.context_compat.includes(format.ctx)) {
      throw new DefinitionError(
        `Logic '${doc.id}': ruleset '${rsId}' does not support ${format.ctx}`,
      );
    }
    for (const r0 of rulesetRules(src, rs)) {
      for (const r of expandRule(r0, doc.id, format.fmt)) specs.set(r.id, { spec: r, fromRuleset: true });
    }
  }
  for (const r0 of doc.rules ?? []) {
    for (const r of expandRule(r0, doc.id, format.fmt)) specs.set(r.id, { spec: r, fromRuleset: false });
  }
  const canonical = buildCanonicalSignature(src, doc, signature);
  const fx: RuleFormat = { format, holes: doc.sequent?.holes === true };

  const rules = new Map<string, RuleSchema>();
  for (const { spec, fromRuleset } of specs.values()) {
    if (spec.connective !== undefined && !language.has(spec.connective)) continue;
    let params: Readonly<Record<string, number>> = {};
    if (spec.switch !== undefined) {
      const sw = switchActive(spec.switch, switches);
      if (!sw.active) continue;
      if (sw.n !== undefined) params = { n: sw.n };
    }
    const sig = fromRuleset ? canonical : signature;
    rules.set(
      spec.id,
      compileRule(spec, sig, params, doc.id, notInvertible, fx, fromRuleset),
    );
  }

  if (doc.derive !== undefined) {
    for (const g of deriveInverses(rules, doc.derive, doc.id)) {
      if (rules.has(g.id)) {
        throw new DefinitionError(
          `Logic '${doc.id}': derive.inverses generates the rule '${g.id}', which already exists`,
        );
      }
      rules.set(g.id, g);
    }
  }

  const calculus: Calculus = {
    id: doc.id,
    signature,
    format,
    rules,
    subcalculi: new Map(),
  };
  const name = doc.name ?? { es: doc.id, en: doc.id };
  const sources: SourceRef[] = [...(doc.sources ?? [])];
  const sem = compileSemantics(src, doc, signature, name, sources);
  const fold =
    doc.semantics?.kind === 'fold-reading' || doc.semantics?.kind === 'fold'
      ? compileFold(src, doc, signature, doc.semantics)
      : undefined;
  if (doc.scope !== undefined && doc.scope.fragment && (doc.scope.omitted ?? []).length === 0) {
    // a fragment must say what it leaves out (omitted) or what it lacks (missing_sources)
    if ((doc.scope.missing_sources ?? []).length === 0) {
      throw new DefinitionError(
        `Logic '${doc.id}': a scope with 'fragment: true' needs 'omitted' or 'missing_sources'`,
      );
    }
  }
  const seqSem = compileSeqSem(src, doc, signature);
  const kripke = compileKripke(src, doc, signature);
  const fo = compileFOSemantics(src, doc);
  const preferential = compilePreferential(src, doc);
  const klmMonotone = compileKlmMonotone(src, doc);
  const ternary = compileTernary(doc, signature);
  if (doc.encode?.to === 'struct' && format.fmt !== 'struct') {
    throw new DefinitionError(`Logic '${doc.id}': encode to 'struct' needs 'sequent.format: struct'`);
  }
  const encode =
    doc.encode !== undefined ? parseEncode(doc.encode, doc.id, signature.structOps) : undefined;
  const s = doc.search ?? {};
  if (s.complete === true && s.incomplete_source !== undefined) {
    throw new DefinitionError(
      `Logic '${doc.id}': 'search.incomplete_source' contradicts 'search.complete: true'`,
    );
  }
  if (s.strategy === 'none' && (s.complete === true || s.complete_source !== undefined)) {
    throw new DefinitionError(
      `Logic '${doc.id}': 'search.strategy: none' does not run a search, so it cannot be 'complete'`,
    );
  }
  const search: SearchConfig = {
    ...(s.strategy === 'none' ? { strategy: 'none' as const } : {}),
    complete: s.complete ?? false,
    ...(s.complete === true && s.complete_source !== undefined
      ? { completeSource: s.complete_source }
      : {}),
    ...(s.complete !== true && s.incomplete_source !== undefined
      ? { incompleteSource: s.incomplete_source }
      : {}),
    contractionBudget: s.contraction_budget ?? 2,
    depth: s.depth ?? 40,
    loopModuloContraction: s.loop_modulo_contraction ?? false,
    ...(s.instances !== undefined ? { instances: compileInstances(doc, s.instances) } : {}),
  };
  return {
    id: doc.id,
    name,
    sources,
    calculus,
    ...(sem !== undefined ? { sem } : {}),
    ...(fold !== undefined ? { fold } : {}),
    ...(seqSem !== undefined ? { seqSem } : {}),
    ...(kripke !== undefined ? { kripke } : {}),
    ...(fo !== undefined ? { fo } : {}),
    ...(preferential !== undefined ? { preferential } : {}),
    ...(klmMonotone !== undefined ? { klmMonotone } : {}),
    ...(ternary !== undefined ? { ternary } : {}),
    ...(encode !== undefined ? { encode } : {}),
    search,
    equivalentTo: (doc.equivalent_to ?? []).map((e) => ({
      logic: e.logic,
      ...(e.source !== undefined ? { source: e.source } : {}),
    })),
    bridges: (doc.bridges ?? []).map((b) => ({
      translation: b.translation,
      target: b.target,
      ...(b.source !== undefined ? { source: b.source } : {}),
    })),
    admissible: (doc.admissible ?? []).map((a) => ({
      rule: a.rule,
      ...(a.source !== undefined ? { source: a.source } : {}),
    })),
    tags: doc.tags ?? [],
    ...(doc.rule_derivability !== undefined ? { ruleDerivability: doc.rule_derivability } : {}),
    ...(doc.scope !== undefined ? { scope: doc.scope } : {}),
    latexMacros: doc.latex?.macros ?? {},
    switches,
    doc,
  };
}
