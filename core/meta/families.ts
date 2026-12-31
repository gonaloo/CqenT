// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Generation of the metainferential logics from data (`semantic-base` and `family` documents):
// `product` (every combination of the parameters) and `star-hierarchy` (L_n = L_{n-1}* / L_{n-1},
// with an optional replacement of level 1). Each leaf of a standard carries its own scheme
// (strong or weak Kleene), see decision D19. `truth: transparent` adds the truth predicate `tr`
// and the fixpoint space (R12 Def. 2.3, Rip13 Defs. 2-3, G23 §2): it needs one matrix (V17).

import { buildSignature } from '../definitions/compile';
import type { DefinitionSource } from '../definitions/compile';
import { DefinitionError } from '../definitions/types';
import type {
  FamilyDoc,
  LogicDoc,
  OtherDoc,
  SemanticBaseDoc,
  SourceRefDoc,
  StdSpecDoc,
} from '../definitions/types';
import type { ValSpace } from '../semantics/space';
import { leaf, pairStd, stdLeaves, stdLevel } from '../semantics/standard';
import type { SemLogic, Std } from '../semantics/standard';
import type { Signature } from '../syntax/signature';
import { hierarchy, omega } from './levels';

/** A generated logic, with where it came from. */
export type FamilyLogic = SemLogic & {
  readonly family: string;
  /** Level of the logic (undefined for `ω`: it has every level). */
  readonly level: number | undefined;
  readonly omega: boolean;
};

export type FamilyOptions = {
  /** Overrides `max_level` of every star hierarchy (the UI can raise it). */
  readonly maxLevel?: number;
};

const mark = (scheme: string): string =>
  scheme === 'strong' ? '' : scheme === 'weak' ? 'w' : `[${scheme}]`;

// ------------------------------------------------------------------ standards from data

class BaseKit {
  readonly #sigs = new Map<string, Signature>();
  constructor(
    readonly src: DefinitionSource,
    readonly doc: SemanticBaseDoc,
  ) {}

  canonical(name: string): string {
    return this.doc.aliases?.[name] ?? name;
  }

  /** `pair(prem leaf, conc leaf)`: the standard of a level-0 logic such as ST or TSw. */
  inference(name: string, scheme: string): Std {
    const n = this.canonical(name);
    const pair = this.doc.inference_standards[n];
    if (pair === undefined) throw new DefinitionError(`Base '${this.doc.id}': unknown standard '${name}'`);
    const matrixId = this.doc.schemes[scheme];
    if (matrixId === undefined) throw new DefinitionError(`Base '${this.doc.id}': unknown scheme '${scheme}'`);
    const matrix = this.src.matrix(matrixId);
    const mk = (fname: string): ReturnType<typeof leaf> => {
      const values = this.doc.formula_standards[fname];
      if (values === undefined) throw new DefinitionError(`Base '${this.doc.id}': unknown formula standard '${fname}'`);
      const ix = values.map((v) => {
        const i = matrix.domain.indexOf(v);
        if (i < 0) throw new DefinitionError(`Base '${this.doc.id}': value '${v}' not in '${matrixId}'`);
        return i;
      });
      return leaf(matrix, ix, `${fname}${mark(scheme)}`);
    };
    return pairStd(mk(pair[0]), mk(pair[1]));
  }

  std(spec: StdSpecDoc, env: Readonly<Record<string, string>> = {}): Std {
    if ('std' in spec) return this.inference(subst(spec.std, env), subst(spec.scheme, env));
    return pairStd(this.std(spec.prem, env), this.std(spec.conc, env));
  }

  label(spec: StdSpecDoc, env: Readonly<Record<string, string>> = {}): string {
    if ('std' in spec) return this.canonical(subst(spec.std, env)) + mark(subst(spec.scheme, env));
    const side = (s: StdSpecDoc): string => {
      const l = this.label(s, env);
      return 'std' in s ? l : `(${l})`;
    };
    return `${side(spec.prem)}/${side(spec.conc)}`;
  }

  signature(constants: readonly string[], truth = false): Signature {
    const key = constants.join(',') + (truth ? '|tr' : '');
    const hit = this.#sigs.get(key);
    if (hit !== undefined) return hit;
    const lang = this.doc.language;
    const doc: LogicDoc = {
      cqent: 1,
      kind: 'logic',
      id: `${this.doc.id}${key === '' ? '' : `+${key}`}`,
      language: {
        ...lang,
        constants: [...new Set([...(lang.constants ?? []), ...constants])],
        ...(truth ? { predicates: [...new Set([...(lang.predicates ?? []), 'tr'])] } : {}),
      },
    };
    const sig = buildSignature(this.src, doc);
    this.#sigs.set(key, sig);
    return sig;
  }

  suffix(constants: readonly string[]): string {
    if (constants.length === 0) return '';
    const vocab = this.src.vocabulary();
    return `+${constants.map((c) => vocab.get(c)?.unicode ?? c).join('')}`;
  }
}

function subst(text: string, env: Readonly<Record<string, string>>): string {
  return text.replace(/\{(\w+)\}/g, (m, k: string) => env[k] ?? m);
}

/**
 * The space of a family with `truth: transparent`: fixpoint over the atoms of a standard of one
 * matrix (V17). `undefined` when the family has no truth predicate.
 */
function truthSpace(fam: FamilyDoc, std: Std): ValSpace | undefined {
  if (fam.truth === undefined) return undefined;
  const matrices = new Set(stdLeaves(std).map((l) => l.matrix.id));
  if (matrices.size > 1) {
    throw new DefinitionError(
      `Family '${fam.id}': 'truth: transparent' needs a standard with one matrix (V17), got ${[...matrices].join(', ')}`,
    );
  }
  return { base: 'atoms', fixpoint: 'tr' };
}

function combos(params: Readonly<Record<string, readonly string[]>>): Record<string, string>[] {
  let acc: Record<string, string>[] = [{}];
  for (const [k, values] of Object.entries(params)) {
    acc = acc.flatMap((env) => values.map((v) => ({ ...env, [k]: v })));
  }
  return acc;
}

// ------------------------------------------------------------------ generators

function refs(...lists: (readonly SourceRefDoc[] | undefined)[]): SourceRefDoc[] {
  return lists.flatMap((l) => [...(l ?? [])]);
}

function genProduct(kit: BaseKit, fam: FamilyDoc, out: FamilyLogic[]): void {
  if (fam.params === undefined || fam.standard === undefined) {
    throw new DefinitionError(`Family '${fam.id}': a product needs 'params' and 'standard'`);
  }
  const variants = fam.variants?.constants ?? [[]];
  for (const env of combos(fam.params)) {
    const std = kit.std(fam.standard, env);
    const label = kit.label(fam.standard, env);
    const space = truthSpace(fam, std);
    for (const consts of variants) {
      const name = `${label}${kit.suffix(consts)}${space !== undefined ? '⁺' : ''}`;
      out.push({
        id: `${fam.id}:${name.toLowerCase()}`,
        name: { es: name, en: name },
        signature: kit.signature(consts, space !== undefined),
        ...(space !== undefined ? { space } : {}),
        std,
        defaultNotion: { kind: fam.default_notion ?? 'local' },
        sources: refs(fam.sources, kit.doc.sources),
        tags: [...(fam.tags ?? []), fam.id],
        family: fam.id,
        level: stdLevel(std),
        omega: false,
      });
    }
  }
}

function genHierarchy(kit: BaseKit, fam: FamilyDoc, opts: FamilyOptions, out: FamilyLogic[]): void {
  if (fam.level0 === undefined) {
    throw new DefinitionError(`Family '${fam.id}': a star hierarchy needs 'level0'`);
  }
  const maxLevel = opts.maxLevel ?? fam.max_level ?? 6;
  const h = hierarchy(kit.std(fam.level0), fam.level1 !== undefined ? kit.std(fam.level1) : undefined);
  const template = fam.name ?? `${fam.id}_{n}`;
  const variants = fam.variants?.constants ?? [[]];
  const truth = fam.truth !== undefined;
  const common = (consts: readonly string[], name: string) => ({
    signature: kit.signature(consts, truth),
    defaultNotion: { kind: fam.default_notion ?? 'local' } as const,
    sources: refs(fam.sources, kit.doc.sources),
    tags: [...(fam.tags ?? []), fam.id],
    family: fam.id,
    name: {
      es: `${name}${kit.suffix(consts)}${truth ? '⁺' : ''}`,
      en: `${name}${kit.suffix(consts)}${truth ? '⁺' : ''}`,
    },
  });
  for (const consts of variants) {
    const sfx = kit.suffix(consts);
    for (let n = 0; n <= maxLevel; n++) {
      const name = subst(template, { n: String(n) });
      out.push({
        ...common(consts, name),
        id: `${fam.id}:${n}${sfx}`,
        std: h(n),
        ...(truth ? { space: truthSpace(fam, h(n)) as ValSpace } : {}),
        level: n,
        omega: false,
      });
    }
    if (fam.omega === true) {
      const name = subst(template, { n: 'ω' });
      out.push({
        ...common(consts, name),
        id: `${fam.id}:omega${sfx}`,
        std: omega(h),
        ...(truth ? { space: { base: 'atoms' as const, fixpoint: 'tr' } } : {}),
        level: undefined,
        omega: true,
      });
    }
  }
}

/** Generate every logic of the `family` documents among `docs` (each over its `semantic-base`). */
export function generateFamilies(
  src: DefinitionSource,
  docs: readonly OtherDoc[],
  opts: FamilyOptions = {},
): FamilyLogic[] {
  const bases = new Map<string, BaseKit>();
  for (const d of docs) if (d.kind === 'semantic-base') bases.set(d.id, new BaseKit(src, d));
  const out: FamilyLogic[] = [];
  for (const d of docs) {
    if (d.kind !== 'family') continue;
    const kit = bases.get(d.base);
    if (kit === undefined) throw new DefinitionError(`Family '${d.id}': unknown base '${d.base}'`);
    if (d.generator === 'product') genProduct(kit, d, out);
    else genHierarchy(kit, d, opts, out);
  }
  const seen = new Set<string>();
  return out.filter((l) => !seen.has(l.id) && (seen.add(l.id), true));
}
