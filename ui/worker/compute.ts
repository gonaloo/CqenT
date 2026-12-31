// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The heavy computations of the interface (proof search, the table «¿en qué lógicas vale?»),
// as pure functions of a request. They run in a Web Worker (compute.worker.ts); in environments
// without Workers (tests) the same functions run inline.

import type { Registry } from '../../core/definitions/registry';
import type { CompiledLogic } from '../../core/definitions/types';
import { toJSON } from '../../core/export/json';
import type { Proof } from '../../core/kernel';
import { objectLevel } from '../../core/meta/levels';
import { checkSchema, SchemaError } from '../../core/meta/schemas';
import { deriveFromHypotheses } from '../../core/search/hyp';
import { MatchError } from '../../core/rules/match';
import { SearchInconsistencyError, SequentFormatError, searchLogic } from '../../core/search/backward';
import { hasModelRefuter, missingSymbols, whereValid } from '../../core/search/compare';
import type { Row } from '../../core/search/compare';
import { LevelError } from '../../core/meta/levels';
import { check } from '../../core/meta/validity';
import type { Notion, SemLogic } from '../../core/semantics/standard';
import { SemanticsError } from '../../core/semantics/validity0';
import { printSequent } from '../../core/sequents/print';
import { parseSequent } from '../../core/sequents/parse';
import type { Sequent } from '../../core/sequents/types';
import { cst } from '../../core/syntax/formula';
import { ParseError } from '../../core/syntax/parse';
import type { Signature } from '../../core/syntax/signature';
import { DefinitionError } from '../../core/definitions/types';
import { LoadError } from '../../loader/load';
import { buildRegistry } from '../registry';
import { NO_NAMES, NamesProblem, namedRegistry, signatureFor, usedIn } from '../lib/names';
import { parseGoal } from '../prover/goal';
import { parseOptionsFor } from '../lib/parse-options';
import { counterView, domainAt, groupOf, matrixOf, modelView, printValuation, refuteOnlyOf, ternaryView } from '../lib/describe';
import type { Group } from '../lib/describe';
import { objectAtomsSafe } from '../lib/atoms';
import { defaultLogicId } from '../lib/defaults';
import { assertSorts } from '../prover/goal';
import type {
  ComputeRequest,
  ComputeResponse,
  ErrorView,
  Extras,
  NotionChoice,
  RowView,
  HypRequest,
  SearchRequest,
  SearchView,
  TableRequest,
} from './protocol';

// ------------------------------------------------------------------ registry cache

let cached: { readonly key: string; readonly reg: Registry } | undefined;

/** The registry for a set of user definitions (cached: building it parses every YAML file). */
export function registryFor(extras: Extras): Registry {
  const key = JSON.stringify(Object.entries(extras).sort());
  if (cached?.key === key) return cached.reg;
  const reg = buildRegistry(extras);
  cached = { key, reg };
  return reg;
}

// ------------------------------------------------------------------ helpers

/** Indented text of a proof: one line per step. */
export function proofOutline(p: Proof, depth = 0): string[] {
  const sig = p.calculus.signature;
  const rule = p.rule === null ? 'hyp' : (p.calculus.rules.get(p.rule)?.label.unicode ?? p.rule);
  const line = `${'  '.repeat(depth)}${printSequent(p.conclusion, sig, 'unicode', p.calculus.format.arrow)}   [${rule}]`;
  return [line, ...p.premises.flatMap((q) => proofOutline(q, depth + 1))];
}

export function errorView(e: unknown): ErrorView {
  if (e instanceof SearchInconsistencyError) return { kind: 'inconsistency', message: e.message };
  if (e instanceof SequentFormatError) return { kind: 'format', message: e.message };
  if (e instanceof MatchError) return { kind: 'match', message: e.message };
  if (e instanceof ParseError) return { kind: 'parse', message: e.message };
  if (e instanceof NamesProblem) return { kind: 'names', message: e.message };
  if (e instanceof DefinitionError || e instanceof LoadError) {
    return { kind: 'definition', message: e.message };
  }
  return { kind: 'other', message: e instanceof Error ? e.message : String(e) };
}

function citationOf(l: CompiledLogic, via: string): string | undefined {
  const src = l.equivalentTo.find((e) => e.logic === via)?.source;
  return src === undefined ? undefined : `${src.ref}, ${src.where}`;
}

// ------------------------------------------------------------------ search

/** The logic of a request with its names declared: the registry the search, the replay and the models see. */
function withNames(
  base: Registry,
  logicId: string,
  names: HypRequest['names'],
): { readonly reg: Registry; readonly logic: CompiledLogic } {
  const env = names ?? NO_NAMES;
  // an environment that does not apply to the logic is an error to explain, not to ignore
  signatureFor(base, base.logic(logicId).calculus.signature, env);
  const reg = namedRegistry(base, env).reg;
  return { reg, logic: reg.logic(logicId) };
}

export function computeSearch(base: Registry, req: SearchRequest): SearchView {
  let l: CompiledLogic;
  let reg: Registry;
  try {
    ({ reg, logic: l } = withNames(base, req.logicId, req.names));
  } catch (e) {
    return { status: 'error', error: errorView(e) };
  }
  try {
    const r = searchLogic(reg, req.logicId, req.goal, {
      maxNodes: req.maxNodes ?? 50_000,
    });
    switch (r.status) {
      case 'proved':
        return { status: 'proved', proof: toJSON(r.proof) };
      case 'unknown':
        return {
          status: 'unknown',
          reason: r.reason,
          detail: r.detail,
          ...(r.detail === 'no-completeness-theorem' && l.search.incompleteSource !== undefined
            ? { citation: l.search.incompleteSource }
            : {}),
        };
      case 'refuted': {
        const citation = r.via !== undefined ? citationOf(l, r.via) : undefined;
        const m = matrixOf(l);
        // counter-models come from semantics only; a sound-only reading is labelled as such
        const model =
          r.countermodel !== undefined && m !== undefined
            ? modelView(r.countermodel, m.domain, l.calculus.signature)
            : undefined;
        return {
          status: 'refuted',
          basis: r.basis,
          ...(r.via !== undefined ? { via: r.via } : {}),
          ...(citation !== undefined ? { citation } : {}),
          ...(model !== undefined ? { model } : {}),
          ...(model !== undefined && refuteOnlyOf(l) ? { refuteOnly: true } : {}),
        };
      }
    }
  } catch (e) {
    return { status: 'error', error: errorView(e) };
  }
}

// ------------------------------------------------------------------ the table

function notionOf(n: NotionChoice): Notion | undefined {
  switch (n) {
    case 'default':
      return undefined;
    case 'absGlobal':
      return { kind: 'absGlobal', family: 'powerset' };
    case 'globalSubst':
      return { kind: 'global' };
    default:
      return { kind: n };
  }
}

type Meta = {
  readonly name: { readonly es: string; readonly en: string };
  readonly group: Group;
  readonly tags: readonly string[];
};

function metaOf(
  reg: Registry,
  fams: ReadonlyMap<string, SemLogic & { tags: readonly string[] }>,
  id: string,
): Meta {
  if (reg.hasLogic(id)) {
    const l = reg.logic(id);
    return { name: l.name, group: groupOf(l.tags), tags: l.tags };
  }
  const f = fams.get(id);
  if (f !== undefined) return { name: f.name, group: groupOf(f.tags), tags: f.tags };
  // the generated calculi S⁺_{X/Y}
  return { name: { es: id, en: id }, group: 'calculi', tags: ['calculus'] };
}

function rowView(
  reg: Registry,
  meta: Meta,
  row: Row,
  obj: Sequent,
  fams: ReadonlyMap<string, SemLogic>,
): RowView {
  const base = {
    logicId: row.logicId,
    name: meta.name,
    group: meta.group,
    tags: meta.tags,
    kind: row.kind,
    ...(row.notion !== undefined ? { notion: row.notion } : {}),
    ...(row.note !== undefined ? { note: row.note } : {}),
    ...(row.encodedAs !== undefined
      ? {
          encodedAs: printSequent(
            row.encodedAs,
            reg.hasLogic(row.logicId)
              ? reg.logic(row.logicId).calculus.signature
              : fallbackSig(reg),
            'unicode',
          ),
        }
      : {}),
  } as const;
  const o = row.outcome;
  const compiled = reg.hasLogic(row.logicId) ? reg.logic(row.logicId) : undefined;
  const domain =
    compiled !== undefined
      ? (matrixOf(compiled)?.domain ?? [])
      : (() => {
          const f = fams.get(row.logicId);
          return f !== undefined ? domainAt(f, obj) : [];
        })();
  const refuteOnly = compiled !== undefined && refuteOnlyOf(compiled);
  const sig = compiled?.calculus.signature;
  // first-order and KLM refuters (R13.4): a countermodel, or nothing (never «valid»)
  if ('status' in o && o.status === 'countermodel') {
    return {
      ...base,
      status: 'invalid',
      model: counterView(o.counter),
      // the decision of M [KLM90 Cor. 4] is exact; the other two only refute
      ...(o.counter.kind !== 'klm-monotone' ? { refuteOnly: true } : {}),
    };
  }
  if ('status' in o && o.status === 'no-countermodel') {
    return {
      ...base,
      status: 'unknown',
      how: o.bound?.exhausted === true ? 'budget' : 'incomplete',
      ...(o.bound !== undefined ? { model: { kind: 'fo-bound' as const, ...o.bound } } : {}),
    };
  }
  if ('status' in o) {
    // a ternary-frame countermodel (P5.4d) shows the sequent is not derivable, by soundness
    if (row.ternary !== undefined && (o.status === 'refuted' || o.status === 'unknown')) {
      return {
        ...base,
        status: 'not-derivable',
        how: o.status === 'refuted' && o.basis !== 'equivalence' ? 'search-exhaustive' : 'calculus-decision',
        model: ternaryView(row.ternary),
      };
    }
    switch (o.status) {
      case 'out-of-language':
        return { ...base, status: 'out-of-language', missing: o.missing };
      case 'proved':
        return {
          ...base,
          status: 'derivable',
          outline: proofOutline(o.proof),
          ...(reg.hasLogic(row.logicId) ? { proof: toJSON(o.proof) } : {}),
        };
      case 'unknown':
        return {
          ...base,
          status: 'unknown',
          how: o.reason === 'budget' ? 'budget' : 'incomplete',
          detail: o.detail,
          ...(o.detail === 'no-completeness-theorem' &&
          compiled?.search.incompleteSource !== undefined
            ? { citation: compiled.search.incompleteSource }
            : {}),
        };
      case 'refuted': {
        const citation =
          compiled !== undefined && o.via !== undefined ? citationOf(compiled, o.via) : undefined;
        return {
          ...base,
          status: 'not-derivable',
          how:
            o.basis === 'equivalence'
              ? 'equivalence'
              : compiled === undefined
                ? 'calculus-decision'
                : 'search-exhaustive',
          ...(o.via !== undefined ? { via: o.via } : {}),
          ...(citation !== undefined ? { citation } : {}),
          ...(o.countermodel !== undefined
            ? {
                model: modelView(o.countermodel, domain, sig),
                ...(refuteOnly ? { refuteOnly } : {}),
              }
            : {}),
        };
      }
    }
  }
  if (o.valid) {
    return {
      ...base,
      status: 'valid',
      how: o.method === 'exhaustive' ? 'exhaustive' : 'theorem',
      ...(o.method !== 'exhaustive'
        ? { citation: `${o.method.theorem.ref}, ${o.method.theorem.where}` }
        : {}),
    };
  }
  // an empty space of valuations is a state of its own, never «valid» and never an ordinary refutation
  if (o.counterexample.kind === 'vacuous') return { ...base, status: 'vacuous', model: { kind: 'vacuous' } };
  return {
    ...base,
    status: 'invalid',
    model: modelView(o.counterexample, domain, sig ?? fams.get(row.logicId)?.signature),
    ...(refuteOnly ? { refuteOnly } : {}),
  };
}

function fallbackSig(reg: Registry) {
  return reg.logic(defaultLogicId(reg)).calculus.signature;
}

/**
 * The row «by cited theorem» of a calculus that declares `rule_derivability`: the sequent is
 * derivable iff it is valid in the semantics the theorem names. It is the answer of the semantics,
 * quoted with its source; the calculus never produced a proof, so there is none to verify.
 */
function theoremRow(
  reg: Registry,
  l: CompiledLogic,
  meta: Meta,
  obj: Sequent,
  maxLevel: number,
): RowView | null {
  const rd = l.ruleDerivability;
  if (rd === undefined || (obj.fmt !== 'two' && obj.fmt !== 'meta')) return null;
  try {
    const sem = reg.semLogic(rd.semlogic, { maxLevel });
    if (missingSymbols(obj, sem.signature).length > 0) return null;
    const verdict = check(sem, obj, notionOf(rd.notion) ?? { kind: 'local' });
    const base = {
      logicId: l.id,
      name: meta.name,
      group: meta.group,
      tags: meta.tags,
      kind: 'theorem',
      how: 'theorem',
      via: rd.semlogic,
      citation: `${rd.source.ref}, ${rd.source.where}`,
      notion: rd.notion,
    } as const;
    return verdict.valid
      ? { ...base, status: 'derivable' }
      : {
          ...base,
          status: 'not-derivable',
          model: modelView(verdict.counterexample, domainAt(sem, obj), sem.signature),
        };
  } catch (e) {
    if (e instanceof SemanticsError || e instanceof LevelError || e instanceof DefinitionError) {
      return null;
    }
    throw e;
  }
}

const hasTag = (tags: readonly string[], want: readonly string[] | undefined): boolean =>
  want === undefined || want.length === 0 || tags.some((t) => want.includes(t));

/**
 * The rows of the logics that cannot read what the query uses (a truth predicate or a name their
 * language lacks): «fuera del lenguaje», one per way of answering that the logic would have had.
 */
function outsideRows(
  base: Registry,
  named: ReturnType<typeof namedRegistry>,
  obj: Sequent,
  level: number | null,
  maxLevel: number,
  tags: readonly string[] | undefined,
): Row[] {
  const rows: Row[] = [];
  const out = (missing: readonly string[]) => ({ status: 'out-of-language' as const, missing });
  for (const [id, missing] of named.outside) {
    const l = base.logic(id);
    if (!hasTag(l.tags, tags)) continue;
    const semantic =
      (l.sem !== undefined && !l.tags.includes('calculus')) ||
      (l.fold !== undefined && obj.fmt === 'two') ||
      hasModelRefuter(l, obj);
    if (semantic) rows.push({ logicId: id, kind: 'semantic', outcome: out(missing) });
    const e = l.encode;
    const encodable =
      e !== undefined &&
      (e.from === 'two-sided' ? obj.fmt === 'two' : obj.fmt === 'two' || (obj.fmt === 'meta' && !obj.anti));
    if (encodable || obj.fmt === l.calculus.format.fmt) {
      rows.push({ logicId: id, kind: 'calculus', outcome: out(missing) });
    }
  }
  if (level !== null) {
    const fams = new Map(base.familyLogics({ maxLevel }).map((f) => [f.id, f]));
    for (const [id, missing] of named.outsideFamilies) {
      const f = fams.get(id);
      if (f === undefined || !hasTag(f.tags, tags)) continue;
      if (f.level !== undefined && f.level !== level) continue;
      rows.push({ logicId: id, kind: 'semantic', outcome: out(missing) });
    }
  }
  return rows;
}

/**
 * Global validity of a schema, with the constants of each language put for its letters
 * [CERvR20 n. 8]: «valid» is exact only when the theorem of the source applies (the verdict says
 * so); a counter-instance is always genuine. The text keeps its formula variables, so each logic
 * reads it with its own signature.
 */
function computeSchemaTable(base: Registry, req: TableRequest): ComputeResponse {
  let named: ReturnType<typeof namedRegistry>;
  try {
    const sig0 = base.logic(req.language).calculus.signature;
    signatureFor(base, sig0, req.names ?? NO_NAMES);
    named = namedRegistry(base, req.names ?? NO_NAMES);
  } catch (e) {
    return { kind: 'error', error: errorView(e) };
  }
  const reg = named.reg;
  const famAll = new Map(base.familyLogics({ maxLevel: req.maxLevel }).map((f) => [f.id, f]));
  const rows: RowView[] = [];
  let firstError: unknown;
  const one = (sem: SemLogic, meta: Meta): void => {
    const consts = [...sem.signature.connectives.values()]
      .filter((d) => d.arity === 0 && !sem.signature.abbreviations.has(d.id))
      .map((d) => cst(d.id));
    try {
      const v = checkSchema(sem, req.text, {
        notion: { kind: 'global' },
        ...(consts.length > 0 ? { pool: consts } : {}),
        randomInstances: 0,
        maxInstances: 4000,
      });
      const common = {
        logicId: sem.id,
        name: meta.name,
        group: meta.group,
        tags: meta.tags,
        kind: 'semantic' as const,
        notion: consts.length > 0 ? 'globalSubst' : 'global',
      };
      if (v.valid) {
        rows.push({ ...common, status: 'valid', how: 'exhaustive', ...(v.exact ? {} : { inexact: true as const }) });
        return;
      }
      const ce = v.counterexample;
      const domain = ce === undefined ? [] : domainAt(sem, ce.instance);
      rows.push({
        ...common,
        status: 'invalid',
        ...(ce !== undefined
          ? {
              model: {
                kind: 'instance' as const,
                instance: printSequent(ce.instance, sem.signature, 'unicode'),
                ...(ce.valuation !== undefined
                  ? { text: printValuation(ce.valuation, domain, sem.signature) }
                  : {}),
              },
            }
          : {}),
      });
    } catch (e) {
      if (
        e instanceof SchemaError ||
        e instanceof ParseError ||
        e instanceof SemanticsError ||
        e instanceof LevelError ||
        e instanceof DefinitionError
      ) {
        firstError ??= e;
        return;
      }
      throw e;
    }
  };
  try {
    for (const id of reg.logicIds()) {
      const l = reg.logic(id);
      if (l.sem === undefined || l.tags.includes('calculus') || !hasTag(l.tags, req.tags)) continue;
      one(l.sem, { name: l.name, group: groupOf(l.tags), tags: l.tags });
    }
    for (const f of reg.familyLogics({ maxLevel: req.maxLevel })) {
      if (!hasTag(f.tags, req.tags)) continue;
      const meta = famAll.get(f.id) ?? f;
      one(f, { name: meta.name, group: groupOf(meta.tags), tags: meta.tags });
    }
  } catch (e) {
    return { kind: 'error', error: errorView(e) };
  }
  if (rows.length === 0 && firstError !== undefined) {
    return { kind: 'error', error: errorView(firstError) };
  }
  return { kind: 'table', table: { parsed: req.text.trim(), level: null, atoms: 0, rows } };
}

export function computeTable(base: Registry, req: TableRequest): ComputeResponse {
  if (req.notion === 'globalSubst') return computeSchemaTable(base, req);
  const env = req.names ?? NO_NAMES;
  let obj: Sequent;
  let langSig: Signature;
  try {
    // the input is read as the calculus of the chosen language reads its sequents (`⊢ A`, `|∼`),
    // with the names of the environment declared (V5)
    const { signature, format } = base.logic(req.language).calculus;
    langSig = signatureFor(base, signature, env);
    obj = parseSequent(req.text, langSig, 'set', format.arrow, parseOptionsFor(format));
    assertSorts(langSig, obj);
  } catch (e) {
    return { kind: 'error', error: errorView(e) };
  }
  // every logic reads the names with its own signature; the ones that cannot read what the
  // query uses are listed apart, as «fuera del lenguaje»
  const named = namedRegistry(base, env, usedIn(obj), langSig);
  const reg = named.reg;
  const notion = notionOf(req.notion);
  const level = ((): number | null => {
    try {
      return obj.fmt === 'two' || obj.fmt === 'meta' ? objectLevel(obj) : null;
    } catch {
      return null;
    }
  })();
  let rows: readonly Row[];
  try {
    rows = [
      ...whereValid(reg, obj, {
        ...(notion !== undefined ? { notion } : {}),
        maxLevel: req.maxLevel,
        ...(req.tags !== undefined && req.tags.length > 0 ? { tags: req.tags } : {}),
        search: { maxNodes: 10_000 },
      }),
      ...outsideRows(base, named, obj, level, req.maxLevel, req.tags),
    ];
  } catch (e) {
    return { kind: 'error', error: errorView(e) };
  }
  const fams = new Map<string, SemLogic & { tags: readonly string[] }>(
    base.familyLogics({ maxLevel: req.maxLevel }).map((f) => [f.id, f]),
  );
  for (const f of reg.familyLogics({ maxLevel: req.maxLevel })) fams.set(f.id, f);
  // the generated calculi S⁺ read neither the predicate nor the names (their rows would be made up)
  const readsTruth = usedIn(obj);
  const noTruth = readsTruth.preds.size === 0 && readsTruth.names.size === 0;
  const views = rows.flatMap((r): RowView[] => {
    const meta = metaOf(reg, fams, r.logicId);
    if (!noTruth && !reg.hasLogic(r.logicId) && !fams.has(r.logicId)) {
      const missing = [...readsTruth.preds].map((p) => langSig.predicates.get(p)?.unicode ?? p);
      return [rowView(reg, meta, { ...r, outcome: { status: 'out-of-language', missing } }, obj, fams)];
    }
    const view = rowView(reg, meta, r, obj, fams);
    // a calculus that cites a theorem about its derivable sequents gets a row of its own
    if (r.kind !== 'calculus' || !reg.hasLogic(r.logicId) || view.status === 'out-of-language') {
      return [view];
    }
    const by = theoremRow(reg, reg.logic(r.logicId), meta, obj, req.maxLevel);
    return by === null ? [view] : [view, by];
  });
  const lang = reg.logic(req.language).calculus;
  return {
    kind: 'table',
    table: {
      parsed: printSequent(obj, lang.signature, 'unicode', lang.format.arrow),
      level,
      atoms: objectAtomsSafe(obj),
      rows: views,
    },
  };
}

// ------------------------------------------------------------------ derivability from hypotheses

/**
 * A derivation of the goal whose leaves are the hypotheses [Fre16 §4]. It only ever says «proved»
 * or «unknown»: not finding one never shows that the goal is not derivable from them.
 */
export function computeHyp(base: Registry, req: HypRequest): SearchView {
  try {
    const { reg, logic: l } = withNames(base, req.logicId, req.names);
    const hyps = req.hypotheses
      .map((h) => h.trim())
      .filter((h) => h !== '')
      .map((h) => parseGoal(reg, l, h).goal);
    const r = deriveFromHypotheses(l.calculus, hyps, req.goal, {
      maxDepth: l.search.depth,
      contractionBudget: l.search.contractionBudget,
    });
    if (r.status === 'proved') return { status: 'proved', proof: toJSON(r.proof) };
    return {
      status: 'unknown',
      reason: 'incomplete-search',
      detail: r.status === 'unknown' ? r.detail : 'no-completeness-theorem',
    };
  } catch (e) {
    return { status: 'error', error: errorView(e) };
  }
}

// ------------------------------------------------------------------ dispatch

export function compute(req: ComputeRequest): ComputeResponse {
  let reg: Registry;
  try {
    reg = registryFor(req.extras);
  } catch (e) {
    return { kind: 'error', error: errorView(e) };
  }
  if (req.kind === 'search') return { kind: 'search', result: computeSearch(reg, req) };
  if (req.kind === 'hyp') return { kind: 'search', result: computeHyp(reg, req) };
  return computeTable(reg, req);
}
