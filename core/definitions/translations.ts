// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Compiler of `kind: translation` documents (V29): checks a document against the languages it
// speaks about and produces the spec that core/transform/translate.ts interprets.

import { parseTerm, TranslateError } from '../transform/translate';
import type { ConstClause, MapClause, Term, TranslationSpec, TranslationTarget } from '../transform/translate';
import type { Signature } from '../syntax/signature';
import type { Registry } from './registry';
import type { CompiledTranslation, TranslationDoc } from './types';
import { DefinitionError } from './types';

type Source = Pick<Registry, 'hasLogic' | 'logic'>;

const fieldsOf: Readonly<Record<TranslationDoc['type'], readonly (keyof TranslationDoc)[]>> = {
  maps: ['maps', 'clauses', 'constants', 'sequent'],
  descent: ['fold', 'steps'],
  correlate: [],
};

function signatureOf(src: Source, id: string, what: string, doc: string): Signature {
  if (!src.hasLogic(id)) {
    throw new DefinitionError(`Translation '${doc}': the ${what} names the unknown logic '${id}'`);
  }
  return src.logic(id).calculus.signature;
}

/** Primitive connectives of a signature with at least one argument. */
const primitives = (sig: Signature): string[] =>
  [...sig.connectives.values()]
    .filter((c) => c.arity > 0 && !sig.abbreviations.has(c.id))
    .map((c) => c.id);

function checkTerm(
  t: Term,
  where: string,
  to: Signature,
  maps: ReadonlySet<string>,
  arity: number,
): void {
  switch (t.t) {
    case 'const': {
      const c = to.connectives.get(t.id);
      if (c === undefined || c.arity !== 0) {
        throw new DefinitionError(`${where}: '${t.id}' is not a constant of the target language`);
      }
      return;
    }
    case 'arg':
    case 'map':
      if (t.i >= arity) throw new DefinitionError(`${where}: argument #${t.i} out of range`);
      if (t.t === 'map' && !maps.has(t.map)) {
        throw new DefinitionError(`${where}: unknown map '${t.map}'`);
      }
      return;
    case 'op': {
      const c = to.connectives.get(t.op);
      if (c === undefined || to.abbreviations.has(t.op)) {
        throw new DefinitionError(`${where}: '${t.op}' is not a connective of the target language`);
      }
      if (c.arity !== t.args.length) {
        throw new DefinitionError(`${where}: '${t.op}' has arity ${c.arity}, not ${t.args.length}`);
      }
      t.args.forEach((x) => checkTerm(x, where, to, maps, arity));
    }
  }
}

function parse(text: string, where: string): Term {
  try {
    return parseTerm(text);
  } catch (e) {
    if (e instanceof TranslateError) throw new DefinitionError(`${where}: ${e.message}`);
    throw e;
  }
}

function compileMaps(src: Source, doc: TranslationDoc): { spec: TranslationSpec; target: TranslationTarget } {
  const at = (m: string): string => `Translation '${doc.id}': ${m}`;
  if (doc.from === undefined || doc.to === undefined) {
    throw new DefinitionError(at("type 'maps' needs the source and the target logics"));
  }
  if (doc.maps === undefined || doc.maps.length === 0 || doc.clauses === undefined) {
    throw new DefinitionError(at("type 'maps' needs 'maps' and 'clauses'"));
  }
  if (doc.sequent === undefined) throw new DefinitionError(at("type 'maps' needs 'sequent'"));
  const from = signatureOf(src, doc.from, 'source', doc.id);
  const to = signatureOf(src, doc.to, 'target', doc.id);
  const maps = new Set(doc.maps);
  if (maps.size !== doc.maps.length) throw new DefinitionError(at('duplicate map name'));
  const seen = new Set<string>();
  const clauses: MapClause[] = doc.clauses.map((c) => {
    const where = at(`clause ${c.map}/${c.connective}`);
    if (!maps.has(c.map)) throw new DefinitionError(`${where}: unknown map '${c.map}'`);
    const decl = from.connectives.get(c.connective);
    if (decl === undefined || decl.arity === 0 || from.abbreviations.has(c.connective)) {
      throw new DefinitionError(`${where}: '${c.connective}' is not a primitive connective of '${doc.from}'`);
    }
    if (seen.has(`${c.map}/${c.connective}`)) throw new DefinitionError(`${where}: duplicate clause`);
    seen.add(`${c.map}/${c.connective}`);
    const image = parse(c.image, where);
    checkTerm(image, where, to, maps, decl.arity);
    return { map: c.map, connective: c.connective, image };
  });
  for (const m of maps) {
    for (const c of primitives(from)) {
      if (!seen.has(`${m}/${c}`)) {
        throw new DefinitionError(at(`map '${m}' has no clause for '${c}' of '${doc.from}'`));
      }
    }
  }
  const constants: ConstClause[] = (doc.constants ?? []).map((c) => {
    const where = at(`constant clause ${c.map}/${c.constant}`);
    if (!maps.has(c.map)) throw new DefinitionError(`${where}: unknown map '${c.map}'`);
    if (from.connectives.get(c.constant)?.arity !== 0) {
      throw new DefinitionError(`${where}: '${c.constant}' is not a constant of '${doc.from}'`);
    }
    const image = parse(c.image, where);
    checkTerm(image, where, to, maps, 0);
    return { map: c.map, constant: c.constant, image };
  });
  const side = (s: { map: string; wrap?: string }, name: string): { map: string; wrap?: string } => {
    if (!maps.has(s.map)) throw new DefinitionError(at(`sequent.${name}: unknown map '${s.map}'`));
    if (s.wrap !== undefined && to.connectives.get(s.wrap)?.arity !== 1) {
      throw new DefinitionError(at(`sequent.${name}: '${s.wrap}' is not a unary connective of '${doc.to}'`));
    }
    return s.wrap === undefined ? { map: s.map } : { map: s.map, wrap: s.wrap };
  };
  const left = side(doc.sequent.left, 'left');
  const right = side(doc.sequent.right, 'right');
  const format = src.logic(doc.to).calculus.format;
  if (format.fmt !== 'two' && format.fmt !== 'one') {
    throw new DefinitionError(at(`the target '${doc.to}' has sequents of format '${format.fmt}'`));
  }
  const neg = doc.sequent.negation;
  if (format.fmt === 'one') {
    if (neg === undefined || to.connectives.get(neg)?.arity !== 1) {
      throw new DefinitionError(at("a one-sided target needs a unary 'sequent.negation'"));
    }
    if (to.duals === undefined) throw new DefinitionError(at(`'${doc.to}' has no duals for the normal form`));
  }
  return {
    spec: {
      type: 'maps',
      maps: doc.maps,
      clauses,
      constants,
      left,
      right,
      ...(neg !== undefined ? { negation: neg } : {}),
    },
    target: { fmt: format.fmt, ctx: format.ctx, sig: to },
  };
}

/** Compile a translation document against the logics of `src`; `DefinitionError` if incoherent. */
export function compileTranslation(src: Source, doc: TranslationDoc): CompiledTranslation {
  const at = (m: string): string => `Translation '${doc.id}': ${m}`;
  for (const [type, fields] of Object.entries(fieldsOf)) {
    if (type === doc.type) continue;
    for (const f of fields) {
      if (doc[f] !== undefined) throw new DefinitionError(at(`'${f}' does not belong to type '${doc.type}'`));
    }
  }
  for (const [what, id] of [['source', doc.from], ['target', doc.to]] as const) {
    if (id !== undefined) signatureOf(src, id, what, doc.id);
  }
  let spec: TranslationSpec;
  let target: TranslationTarget | undefined;
  switch (doc.type) {
    case 'maps': {
      const c = compileMaps(src, doc);
      spec = c.spec;
      target = c.target;
      break;
    }
    case 'descent': {
      if (doc.fold === undefined) throw new DefinitionError(at("type 'descent' needs 'fold'"));
      const steps = doc.steps;
      if (steps === undefined || (steps !== 'full' && (!Number.isInteger(steps) || steps < 1))) {
        throw new DefinitionError(at("'steps' must be an integer >= 1 or 'full'"));
      }
      spec = { type: 'descent', empty: doc.fold.empty, steps };
      break;
    }
    case 'correlate':
      spec = { type: 'correlate' };
      break;
  }
  return {
    id: doc.id,
    name: doc.name,
    ...(doc.from !== undefined ? { from: doc.from } : {}),
    ...(doc.to !== undefined ? { to: doc.to } : {}),
    spec,
    ...(target !== undefined ? { target } : {}),
    sources: doc.sources ?? [],
    doc,
  };
}
