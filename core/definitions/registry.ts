// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { generateFamilies } from '../meta/families';
import type { FamilyLogic, FamilyOptions } from '../meta/families';
import type { SentenceSystem } from '../semantics/sentences';
import type { StructOpSpec } from '../syntax/signature';
import type { Matrix } from '../semantics/matrix';
import type { SemLogic } from '../semantics/standard';
import { compileSentenceSystem } from './sentences';
import { compileTranslation } from './translations';
import type { SentenceValues } from './sentences';
import { compileLogic, compileMatrix, infectMatrixDoc, resolveExtends } from './compile';
import type { DefinitionSource } from './compile';
import type {
  CompiledLogic,
  CompiledTranslation,
  ConnectiveSpec,
  Doc,
  LogicDoc,
  InfectedMatrixDoc,
  MatrixDoc,
  NamesDoc,
  OtherDoc,
  PredicateSpec,
  SchemaEntryDoc,
  TranslationDoc,
  TruthSchemeDoc,
  RulesetDoc,
} from './types';
import { DefinitionError } from './types';

/** An immutable collection of validated definition documents, with lazy compilation. */
export class Registry implements DefinitionSource {
  readonly #vocab = new Map<string, ConnectiveSpec>();
  readonly #predicates = new Map<string, PredicateSpec>();
  readonly #structOps = new Map<string, StructOpSpec>();
  readonly #matrixDocs = new Map<string, MatrixDoc | InfectedMatrixDoc>();
  readonly #matrices = new Map<string, Matrix>();
  readonly #rulesets = new Map<string, RulesetDoc>();
  readonly #logicDocs = new Map<string, LogicDoc>();
  readonly #logics = new Map<string, CompiledLogic>();
  readonly #translations = new Map<string, CompiledTranslation>();
  readonly others: readonly OtherDoc[];
  readonly #families = new Map<string, readonly FamilyLogic[]>();

  constructor(docs: readonly Doc[]) {
    const others: OtherDoc[] = [];
    const add = <T>(m: Map<string, T>, id: string, v: T, what: string): void => {
      if (m.has(id)) throw new DefinitionError(`Duplicate ${what} '${id}'`);
      m.set(id, v);
    };
    for (const d of docs) {
      switch (d.kind) {
        case 'vocabulary':
          for (const c of d.connectives) add(this.#vocab, c.id, c, 'connective');
          for (const p of d.predicates ?? []) add(this.#predicates, p.id, p, 'predicate');
          for (const o of d.structural_operators ?? [])
            add(this.#structOps, o.id, o, 'structural operator');
          break;
        case 'matrix':
          add(this.#matrixDocs, d.id, d, 'matrix');
          break;
        case 'ruleset':
          add(this.#rulesets, d.id, d, 'ruleset');
          break;
        case 'logic':
          add(this.#logicDocs, d.id, d, 'logic');
          break;
        default:
          others.push(d);
      }
    }
    this.others = others;
  }

  vocabulary(): ReadonlyMap<string, ConnectiveSpec> {
    return this.#vocab;
  }

  predicates(): ReadonlyMap<string, PredicateSpec> {
    return this.#predicates;
  }

  /** Structural operators of the vocabulary (display calculi and bunches). */
  structuralOperators(): ReadonlyMap<string, StructOpSpec> {
    return this.#structOps;
  }

  /** The tables of names (`kind: names`) of the library. */
  namesDocs(): readonly NamesDoc[] {
    return this.others.flatMap((d) => (d.kind === 'names' ? [d] : []));
  }

  namesDoc(id: string): NamesDoc {
    const d = this.namesDocs().find((x) => x.id === id);
    if (d === undefined) throw new DefinitionError(`Unknown table of names '${id}'`);
    return d;
  }

  /** The analysis methods (`kind: truth-scheme`) of the library. */
  truthSchemes(): readonly TruthSchemeDoc[] {
    return this.others.flatMap((d) => (d.kind === 'truth-scheme' ? [d] : []));
  }

  truthScheme(id: string): TruthSchemeDoc {
    const d = this.truthSchemes().find((x) => x.id === id);
    if (d === undefined) throw new DefinitionError(`Unknown truth scheme '${id}'`);
    return d;
  }

  /** The translations (`kind: translation`) of the library, as documents. */
  translationDocs(): readonly TranslationDoc[] {
    return this.others.flatMap((d) => (d.kind === 'translation' ? [d] : []));
  }

  hasTranslation(id: string): boolean {
    return this.translationDocs().some((x) => x.id === id);
  }

  /** A compiled translation (cached); `DefinitionError` if it does not exist or is incoherent. */
  translation(id: string): CompiledTranslation {
    const hit = this.#translations.get(id);
    if (hit !== undefined) return hit;
    const d = this.translationDocs().find((x) => x.id === id);
    if (d === undefined) throw new DefinitionError(`Unknown translation '${id}'`);
    const c = compileTranslation(this, d);
    this.#translations.set(id, c);
    return c;
  }

  /** A table of names read as a finite system of sentences (parameters and atoms from `values`). */
  sentenceSystem(id: string, values: SentenceValues = {}): SentenceSystem {
    return compileSentenceSystem(this, this.namesDoc(id), values);
  }

  /** The plain document of a matrix: an infectious extension (V30) is computed from its base. */
  matrixDoc(id: string, via: readonly string[] = []): MatrixDoc {
    const doc = this.#matrixDocs.get(id);
    if (doc === undefined) throw new DefinitionError(`Unknown matrix '${id}'`);
    if (!('infect' in doc)) return doc;
    if (via.includes(id)) {
      throw new DefinitionError(`Matrix '${id}': cyclic infect (${[...via, id].join(' -> ')})`);
    }
    return infectMatrixDoc(this.matrixDoc(doc.infect.base, [...via, id]), doc);
  }

  matrix(id: string): Matrix {
    const hit = this.#matrices.get(id);
    if (hit !== undefined) return hit;
    const m = compileMatrix(this.matrixDoc(id));
    this.#matrices.set(id, m);
    return m;
  }

  ruleset(id: string): RulesetDoc {
    const r = this.#rulesets.get(id);
    if (r === undefined) throw new DefinitionError(`Unknown ruleset '${id}'`);
    return r;
  }

  logicDoc(id: string): LogicDoc {
    const d = this.#logicDocs.get(id);
    if (d === undefined) throw new DefinitionError(`Unknown logic '${id}'`);
    return d;
  }

  hasLogic(id: string): boolean {
    return this.#logicDocs.has(id);
  }

  logicIds(): string[] {
    return [...this.#logicDocs.keys()];
  }

  /** Compiled logic (cached). */
  logic(id: string): CompiledLogic {
    const hit = this.#logics.get(id);
    if (hit !== undefined) return hit;
    const c = compileLogic(this, this.logicDoc(id));
    // cached first: a bridge's translation compiles against the logic it speaks of
    this.#logics.set(id, c);
    try {
      for (const b of c.bridges) {
        const t = this.translation(b.translation);
        if (!this.hasLogic(b.target)) {
          throw new DefinitionError(`Logic '${id}': bridge target '${b.target}' is not a logic`);
        }
        if (t.to !== undefined && t.to !== b.target) {
          throw new DefinitionError(
            `Logic '${id}': translation '${t.id}' goes into '${t.to}', not into '${b.target}'`,
          );
        }
      }
    } catch (e) {
      this.#logics.delete(id);
      throw e;
    }
    return c;
  }

  /** Logics generated by the `family` documents (cached per option set). */
  familyLogics(opts: FamilyOptions = {}): readonly FamilyLogic[] {
    const key = String(opts.maxLevel ?? '');
    const hit = this.#families.get(key);
    if (hit !== undefined) return hit;
    const made = generateFamilies(this, this.others, opts);
    this.#families.set(key, made);
    return made;
  }

  /** Semantic logic by id: a generated family member, or the semantics of a compiled logic. */
  semLogic(id: string, opts: FamilyOptions = {}): SemLogic {
    const fam = this.familyLogics(opts).find((l) => l.id === id);
    if (fam !== undefined) return fam;
    if (this.hasLogic(id)) {
      const sem = this.logic(id).sem;
      if (sem !== undefined) return sem;
      throw new DefinitionError(`Logic '${id}' has no semantics`);
    }
    throw new DefinitionError(`Unknown semantic logic '${id}'`);
  }

  /**
   * Is `id` a semantic logic (what `semLogic` returns): a registered logic whose definition has a
   * standard, p-matrix or q-matrix semantics (own or inherited), or a member of a generated family?
   * Does not compile the logic it asks about.
   */
  hasSemLogic(id: string): boolean {
    if (this.hasLogic(id)) {
      const kind = resolveExtends(this, this.logicDoc(id)).semantics?.kind;
      return (
        kind !== undefined &&
        kind !== 'none' &&
        kind !== 'fold' &&
        kind !== 'fold-reading' &&
        kind !== 'three-sided' &&
        kind !== 'labelled' &&
        kind !== 'hyper' &&
        kind !== 'struct-reading' &&
        kind !== 'kripke' &&
        kind !== 'fo' &&
        kind !== 'preferential' &&
        kind !== 'klm-monotone' &&
        kind !== 'ternary'
      );
    }
    return this.familyLogics().some((f) => f.id === id);
  }

  /** Structural and other metainferential schemas of every `schemas` document. */
  schemas(): readonly SchemaEntryDoc[] {
    return this.others.flatMap((d) => (d.kind === 'schemas' ? d.schemas : []));
  }

  /** Compile an unregistered document (editor, tests); `extends` resolves against this registry. */
  compileDoc(doc: LogicDoc): CompiledLogic {
    return compileLogic(this, doc);
  }
}
