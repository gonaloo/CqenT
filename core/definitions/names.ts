// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Tables of names (V5-V7): compile the `kind: names` documents into the table τ of a signature.
// A name used in formula position inside a denotation abbreviates that denotation (one step);
// used as an argument of a predicate it is the name itself.

import type { Calculus } from '../rules/types';
import type { Formula, FormulaPat, Term } from '../syntax/formula';
import { checkFormula, FormulaError, substFormulaPat } from '../syntax/formulas';
import { parseFormulaPat, ParseError, resolvePat } from '../syntax/parse';
import { SignatureError, withNames } from '../syntax/signature';
import type { Signature } from '../syntax/signature';
import { DefinitionError } from './types';
import type { NamesDoc } from './types';

/** Marker of a name in formula position while the table is being read (never leaves this file). */
const REF = '\u0000ref';

const refOf = (id: string): Formula => ({ kind: 'pred', op: REF, args: [{ kind: 'name', id }] });
const refId = (f: Formula): string | undefined =>
  f.kind === 'pred' && f.op === REF && f.args[0]?.kind === 'name' ? f.args[0].id : undefined;

/** The names of a table, in declaration order. */
export function nameIds(doc: NamesDoc): string[] {
  return Object.keys(doc.names);
}

/**
 * The table τ of a document: name -> denotation, with the parameters replaced by `args` and the
 * names in formula position expanded. Does not check collisions with a signature: `withNames`
 * does.
 */
export function compileNames(
  doc: NamesDoc,
  sig: Signature,
  args: Readonly<Record<string, Formula>> = {},
): ReadonlyMap<string, Formula> {
  const fail = (m: string): never => {
    throw new DefinitionError(`Names '${doc.id}': ${m}`);
  };
  for (const p of doc.params ?? []) {
    if (args[p] === undefined) fail(`missing the parameter '${p}'`);
  }
  for (const a of Object.keys(args)) {
    if (!(doc.params ?? []).includes(a)) fail(`unknown parameter '${a}'`);
  }
  // 1. read every denotation, with the names of the table recognised (as markers)
  const markers = new Map<string, Formula>();
  for (const id of Object.keys(doc.names)) markers.set(id, refOf(id));
  let probe: Signature;
  try {
    probe = withNames(sig, markers);
  } catch (e) {
    if (e instanceof SignatureError) return fail(e.message);
    throw e;
  }
  const env = new Map<string, FormulaPat>(Object.entries(args));
  const raw = new Map<string, Formula>();
  for (const [id, text] of Object.entries(doc.names)) {
    try {
      const pat = substFormulaPat(parseFormulaPat(text, probe, { vars: true }), env);
      raw.set(id, resolvePat(pat, probe));
    } catch (e) {
      if (e instanceof ParseError) fail(`denotation of '${id}': ${e.message}`);
      throw e;
    }
  }
  // 2. expand the names in formula position (V6), detecting cycles
  const done = new Map<string, Formula>();
  const expandF = (f: Formula, trail: readonly string[]): Formula => {
    const ref = refId(f);
    if (ref !== undefined) return expandName(ref, trail);
    if (f.kind === 'app') return { kind: 'app', op: f.op, args: f.args.map((a) => expandF(a, trail)) };
    if (f.kind === 'quant') return { kind: 'quant', q: f.q, v: f.v, body: expandF(f.body, trail) };
    if (f.kind === 'pred') {
      return { kind: 'pred', op: f.op, args: f.args.map((t) => expandT(t, trail)) };
    }
    return f;
  };
  const expandT = (t: Term, trail: readonly string[]): Term => {
    if (t.kind === 'quote') return { kind: 'quote', body: expandF(t.body, trail) };
    if (t.kind === 'fn') return { kind: 'fn', op: t.op, args: t.args.map((a) => expandT(a, trail)) };
    return t;
  };
  const expandName = (id: string, trail: readonly string[]): Formula => {
    const hit = done.get(id);
    if (hit !== undefined) return hit;
    if (trail.includes(id)) {
      return fail(`'${[...trail, id].join("' -> '")}': a name cannot abbreviate itself`);
    }
    const body = raw.get(id);
    if (body === undefined) return fail(`undeclared name '${id}'`);
    const out = expandF(body, [...trail, id]);
    done.set(id, out);
    return out;
  };
  for (const id of raw.keys()) expandName(id, []);
  // 3. the table must be well formed over the signature
  let table: Signature;
  try {
    table = withNames(sig, done);
    for (const [id, f] of done) {
      try {
        checkFormula(f, table);
      } catch (e) {
        if (e instanceof FormulaError) fail(`denotation of '${id}': ${e.message}`);
        throw e;
      }
    }
  } catch (e) {
    if (e instanceof SignatureError) return fail(e.message);
    throw e;
  }
  return done;
}

/** The signature with the table of `doc` declared. */
export function signatureWithNames(
  sig: Signature,
  doc: NamesDoc,
  args: Readonly<Record<string, Formula>> = {},
): Signature {
  try {
    return withNames(sig, compileNames(doc, sig, args));
  } catch (e) {
    if (e instanceof SignatureError) throw new DefinitionError(`Names '${doc.id}': ${e.message}`);
    throw e;
  }
}

/** The calculus over the signature of the table: same rules, with the names declared. */
export function calculusWithNames(
  calc: Calculus,
  doc: NamesDoc,
  args: Readonly<Record<string, Formula>> = {},
): Calculus {
  return { ...calc, signature: signatureWithNames(calc.signature, doc, args) };
}
