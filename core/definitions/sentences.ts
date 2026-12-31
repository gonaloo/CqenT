// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Finite systems of sentences as data (P3.1b): a `kind: names` table read as a SentenceSystem
// (core/semantics/sentences.ts) and a `kind: truth-scheme` document applied to it.

import {
  acceptableAssignments,
  acceptableKind,
  fixedPoints,
  greatestIntrinsic,
  intrinsicFixedPoints,
  leastFixedPoint,
  maximalFixedPoints,
  reflexiveHypotheses,
  revisionAnalysis,
  revisionClassification,
} from '../semantics/sentences';
import type {
  AcceptableKind,
  JumpScheme,
  RevisionLabel,
  SFormula,
  SentenceSystem,
  Valuation,
} from '../semantics/sentences';
import type { Formula } from '../syntax/formula';
import { cst } from '../syntax/formula';
import { buildSignature } from './compile';
import type { DefinitionSource } from './compile';
import { compileNames } from './names';
import { DefinitionError } from './types';
import type { LogicDoc, NamesDoc, TruthSchemeDoc } from './types';

/** Classical values of the parameters and of the free atoms of a table (the `β` of the sheet, 2.1). */
export type SentenceValues = Readonly<Record<string, 0 | 1>>;

/** The language of the systems: negation, conjunction, disjunction, conditional, ⊤, ⊥ and `T`. */
const SENTENCE_LANGUAGE: LogicDoc = {
  cqent: 1,
  kind: 'logic',
  id: '(sentence-systems)',
  name: { es: 'Sistemas de oraciones', en: 'Sentence systems' },
  language: {
    connectives: ['neg', 'and', 'or', 'imp'],
    constants: ['top', 'bot'],
    predicates: ['tr'],
  },
} as unknown as LogicDoc;

const constOf = (v: 0 | 1): Formula => cst(v === 1 ? 'top' : 'bot');

/**
 * Read a table of names as a finite sentence system. The parameters (`params`) and the atoms of
 * the denotations take their classical value from `values`; a missing one is an error.
 */
export function compileSentenceSystem(
  src: DefinitionSource,
  doc: NamesDoc,
  values: SentenceValues = {},
): SentenceSystem {
  const fail = (m: string): never => {
    throw new DefinitionError(`Sentence system '${doc.id}': ${m}`);
  };
  const sig = buildSignature(src, SENTENCE_LANGUAGE);
  const args: Record<string, Formula> = {};
  for (const p of doc.params ?? []) {
    const v = values[p];
    if (v === undefined) fail(`missing the value of the parameter '${p}'`);
    else args[p] = constOf(v);
  }
  const table = compileNames(doc, sig, args);
  const conv = (f: Formula): SFormula => {
    switch (f.kind) {
      case 'atom': {
        const v = values[f.name];
        if (v === undefined) return fail(`missing the value of the atom '${f.name}'`);
        return { kind: 'const', value: v };
      }
      case 'const':
        if (f.id === 'top') return { kind: 'const', value: 1 };
        if (f.id === 'bot') return { kind: 'const', value: 0 };
        return fail(`unsupported constant '${f.id}'`);
      case 'pred': {
        const t = f.args[0];
        if (f.op !== 'tr' || t === undefined || t.kind !== 'name')
          return fail(`only the predicate T applied to a name is supported (got '${f.op}')`);
        return { kind: 'T', name: t.id };
      }
      case 'app': {
        const [a, b] = f.args;
        if (f.op === 'neg' && a !== undefined) return { kind: 'not', arg: conv(a) };
        if (a !== undefined && b !== undefined) {
          if (f.op === 'and') return { kind: 'and', left: conv(a), right: conv(b) };
          if (f.op === 'or') return { kind: 'or', left: conv(a), right: conv(b) };
          if (f.op === 'imp')
            return { kind: 'or', left: { kind: 'not', arg: conv(a) }, right: conv(b) };
        }
        return fail(`unsupported connective '${f.op}'`);
      }
      case 'quant':
        return fail('quantifiers are not supported in a sentence system');
    }
  };
  const names = Object.keys(doc.names);
  const den: Record<string, SFormula> = {};
  for (const n of names) {
    const f = table.get(n);
    if (f === undefined) return fail(`name '${n}' has no denotation`);
    den[n] = conv(f);
  }
  for (const [a, b] of doc.neg_of ?? []) {
    if (a === undefined || b === undefined || !names.includes(a) || !names.includes(b))
      fail(`neg_of pair (${String(a)}, ${String(b)}) mentions an undeclared name`);
  }
  const negOf = (doc.neg_of ?? []).map(([a, b]) => [a, b] as const);
  return negOf.length === 0 ? { names, den } : { names, den, negOf };
}

// ------------------------------------------------------------------- the schemes

/** Check the coherence of a `truth-scheme` document (the format does not fix it by itself). */
export function checkTruthScheme(doc: TruthSchemeDoc): void {
  const fail = (m: string): never => {
    throw new DefinitionError(`Truth scheme '${doc.id}': ${m}`);
  };
  const kripke = doc.method.startsWith('kripke-');
  if (kripke && doc.matrix === 'classical')
    fail(`the method '${doc.method}' needs the matrix 'sk' or 'wk'`);
  if (!kripke && doc.matrix !== 'classical')
    fail(`the method '${doc.method}' is classical by construction: matrix must be 'classical'`);
  if (doc.variant !== undefined && doc.method !== 'supervaluation')
    fail(`'variant' only applies to the method 'supervaluation'`);
  if (doc.method === 'revision-n' && doc.n === undefined) fail(`the method 'revision-n' needs 'n'`);
  if (doc.n !== undefined && doc.method !== 'revision-n')
    fail(`'n' only applies to the method 'revision-n'`);
}

export type SchemeResult =
  | {
      readonly method: 'acceptable';
      readonly assignments: readonly Valuation[];
      readonly verdict: AcceptableKind;
    }
  | {
      readonly method: 'kripke-least';
      readonly valuation: Valuation;
      readonly levels: readonly (number | null)[];
    }
  | { readonly method: 'kripke-all'; readonly fixedPoints: readonly Valuation[] }
  | { readonly method: 'kripke-maximal'; readonly maximal: readonly Valuation[] }
  | {
      readonly method: 'kripke-intrinsic';
      readonly intrinsic: readonly Valuation[];
      readonly greatest: Valuation;
    }
  | {
      readonly method: 'supervaluation';
      readonly variant: 'a' | 'b' | 'c';
      readonly least: Valuation;
      readonly fixedPoints: readonly Valuation[];
      /** False for (b) and (c): relative to the sentences of the system (decision R5(2)). */
      readonly exact: boolean;
    }
  | {
      readonly method: 'revision-n';
      readonly n: number;
      /** R_n of GB93 5A.1: S_n validates what is true in all of them (vacuously when empty). */
      readonly hypotheses: readonly Valuation[];
      readonly exact: true;
    }
  | {
      readonly method: 'revision-sharp' | 'revision-star';
      /** Per (S#) or the approximation Rec_Gamma (S*, completeness not proved). */
      readonly hypotheses: readonly Valuation[];
      readonly classification: ReadonlyMap<string, RevisionLabel>;
      /** S#: exact. S*: only refutations are exact. */
      readonly exact: boolean;
    };

const jumpOf = (doc: TruthSchemeDoc): JumpScheme =>
  doc.matrix === 'wk' ? 'wk' : 'sk';

/** Apply a `truth-scheme` document to a system of sentences. */
export function analyseSentences(sys: SentenceSystem, doc: TruthSchemeDoc): SchemeResult {
  checkTruthScheme(doc);
  switch (doc.method) {
    case 'acceptable':
      return {
        method: 'acceptable',
        assignments: acceptableAssignments(sys),
        verdict: acceptableKind(sys),
      };
    case 'kripke-least': {
      const l = leastFixedPoint(sys, jumpOf(doc));
      return { method: 'kripke-least', valuation: l.valuation, levels: l.levels };
    }
    case 'kripke-all':
      return { method: 'kripke-all', fixedPoints: fixedPoints(sys, jumpOf(doc)) };
    case 'kripke-maximal':
      return {
        method: 'kripke-maximal',
        maximal: maximalFixedPoints(fixedPoints(sys, jumpOf(doc))),
      };
    case 'kripke-intrinsic': {
      const fps = fixedPoints(sys, jumpOf(doc));
      return {
        method: 'kripke-intrinsic',
        intrinsic: intrinsicFixedPoints(fps),
        greatest: greatestIntrinsic(fps),
      };
    }
    case 'supervaluation': {
      const variant = doc.variant ?? 'a';
      if (variant !== 'a' && (sys.negOf ?? []).length === 0)
        throw new DefinitionError(
          `Truth scheme '${doc.id}': the variant (${variant}) needs the pairs 'neg_of' of the table`,
        );
      const scheme: JumpScheme = variant === 'a' ? 'sv' : variant === 'b' ? 'sv-b' : 'sv-c';
      return {
        method: 'supervaluation',
        variant,
        least: leastFixedPoint(sys, scheme).valuation,
        fixedPoints: fixedPoints(sys, scheme),
        exact: variant === 'a',
      };
    }
    case 'revision-n':
      return {
        method: 'revision-n',
        n: doc.n ?? 0,
        // S_0 validates what is true in every periodic hypothesis (GB93 5D.4 and the sheet, 5.4)
        hypotheses:
          (doc.n ?? 0) === 0 ? revisionAnalysis(sys).periodic : reflexiveHypotheses(sys, doc.n ?? 0),
        exact: true,
      };
    case 'revision-sharp': {
      const r = revisionAnalysis(sys);
      return {
        method: 'revision-sharp',
        hypotheses: r.periodic,
        classification: revisionClassification(sys, 'S#'),
        exact: true,
      };
    }
    case 'revision-star': {
      const r = revisionAnalysis(sys);
      return {
        method: 'revision-star',
        hypotheses: r.recurrentApprox,
        classification: revisionClassification(sys, 'S*'),
        exact: false,
      };
    }
  }
}
