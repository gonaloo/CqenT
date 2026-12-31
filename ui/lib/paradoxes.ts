// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The data behind the tab «Paradojas» (P3.2): which tables of the library are finite systems of
// sentences (those tagged `sentence-system`), which values they ask for (parameters and free
// atoms), and the analysis of one system with one method. Pure; the analysis itself is the core's
// (`analyseSentences`, `classifyNames`): nothing is recomputed here. Nothing here knows a
// particular system or method: they come from the registry.

import { analyseSentences } from '../../core/definitions/sentences';
import type { SchemeResult, SentenceValues } from '../../core/definitions/sentences';
import type { Registry } from '../../core/definitions/registry';
import { DefinitionError } from '../../core/definitions/types';
import type { NamesDoc, TruthSchemeDoc } from '../../core/definitions/types';
import { classifyNames, showValuation } from '../../core/semantics/sentences';
import type { SystemLabels, Valuation } from '../../core/semantics/sentences';
import type { Key, Params } from '../i18n';

/** The tag of `kind: names` that marks a finite system of sentences. */
export const SENTENCE_SYSTEM_TAG = 'sentence-system';

export const isSentenceSystem = (d: NamesDoc): boolean =>
  (d.tags ?? []).includes(SENTENCE_SYSTEM_TAG);

/**
 * The tables the tab offers (Annex R8.1): first those tagged `sentence-system`, then every other
 * table of the library that the core reads as a system of sentences (with every value at 0).
 */
export const sentenceSystemDocs = (reg: Registry): readonly NamesDoc[] => {
  const docs = reg.namesDocs();
  const readable = (d: NamesDoc): boolean => {
    const zero = Object.fromEntries(valueInputs(reg, d).map((i) => [i.name, 0 as const]));
    try {
      reg.sentenceSystem(d.id, zero);
      return true;
    } catch {
      return false;
    }
  };
  return [
    ...docs.filter(isSentenceSystem),
    ...docs.filter((d) => !isSentenceSystem(d) && readable(d)),
  ];
};

/** An input of the tab: a parameter of the table or a free atom of its denotations. */
export type ValueInput = { readonly name: string; readonly kind: 'param' | 'atom' };

const MISSING = /missing the value of the (parameter|atom) '([^']*)'/;

/**
 * The values a system asks for: its parameters, then the free atoms of its denotations (found by
 * reading the table with every value known so far set to 0, until the core stops asking).
 */
export function valueInputs(reg: Registry, doc: NamesDoc): readonly ValueInput[] {
  const found: ValueInput[] = (doc.params ?? []).map((name) => ({ name, kind: 'param' }));
  const probe: Record<string, 0 | 1> = Object.fromEntries(found.map((i) => [i.name, 0 as const]));
  for (let guard = 0; guard < 64; guard++) {
    try {
      reg.sentenceSystem(doc.id, probe);
      return found;
    } catch (e) {
      const m = e instanceof DefinitionError ? MISSING.exec(e.message) : null;
      const name = m?.[2];
      if (name === undefined || probe[name] !== undefined) return found;
      found.push({ name, kind: 'atom' });
      probe[name] = 0;
    }
  }
  return found;
}

// ------------------------------------------------------------------ the analysis

export type ParadoxView = {
  readonly names: readonly string[];
  readonly scheme: TruthSchemeDoc;
  readonly result: SchemeResult;
  /** The labels of decision R5(3) (strong Kleene), one row per name. */
  readonly labels: SystemLabels;
};

export type ParadoxFailure = { readonly key: Key; readonly params: Params };

export type ParadoxOutcome =
  | { readonly ok: true; readonly view: ParadoxView }
  | { readonly ok: false; readonly error: ParadoxFailure };

/** A message of the core about a system or a scheme, as a key of the dictionary. */
export function explainSentenceError(message: string): ParadoxFailure {
  let r: RegExpExecArray | null;
  if ((r = MISSING.exec(message)) !== null) {
    return {
      key: r[1] === 'parameter' ? 'paradox.err.missingParam' : 'paradox.err.missingAtom',
      params: { name: r[2] ?? '' },
    };
  }
  if (/needs the pairs 'neg_of'/.test(message)) return { key: 'paradox.err.negOf', params: {} };
  if (/unsupported connective|unsupported constant|only the predicate T/.test(message)) {
    return { key: 'paradox.err.fragment', params: { detail: message } };
  }
  return { key: 'paradox.err.other', params: { detail: message } };
}

/** Analyse system `systemId` with scheme `schemeId`; a `DefinitionError` becomes an `error`. */
export function analyse(
  reg: Registry,
  systemId: string,
  schemeId: string,
  values: SentenceValues,
): ParadoxOutcome {
  try {
    const sys = reg.sentenceSystem(systemId, values);
    const scheme = reg.truthScheme(schemeId);
    const result = analyseSentences(sys, scheme);
    return { ok: true, view: { names: sys.names, scheme, result, labels: classifyNames(sys) } };
  } catch (e) {
    if (e instanceof DefinitionError) return { ok: false, error: explainSentenceError(e.message) };
    throw e;
  }
}

// ------------------------------------------------------------------ showing

export type Exactness = 'exact' | 'star' | 'relative';

/**
 * How exact a result is, copied from the `exact` flag of the core (R5): S* is a finite
 * approximation, the variants (b) and (c) of the supervaluation are relative to the system.
 */
export function exactnessOf(r: SchemeResult): Exactness {
  if (r.method === 'revision-star') return 'star';
  if (r.method === 'supervaluation' && !r.exact) return 'relative';
  return 'exact';
}

const VAL_TEXT = { 0: '0', 0.5: '½', 1: '1' } as const;

/** `a=1, b=½`. */
export function valuationText(names: readonly string[], v: Valuation): string {
  return names.map((n, i) => `${n}=${VAL_TEXT[v[i] ?? 0.5]}`).join(', ');
}

/** Compact keys of a list of valuations, in the order of the core (`data-valuations`). */
export const valuationKeys = (vs: readonly Valuation[]): string => vs.map(showValuation).join(',');
