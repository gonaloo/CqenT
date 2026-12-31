// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

/**
 * C1 (plan v1.1 R7.5.1): audit of the definition format.
 * (1) Every property of logics/schema.json, at any depth, appears in docs/logic-format.md.
 * (2) Every v1.1 addition has a YAML example that compiles. Decision: the YAML blocks of the
 * document that start with `# compila` are complete documents; they are validated against the
 * schema and compiled on top of the library. The other blocks are fragments (one field, one rule):
 * they are only required to be well-formed YAML.
 */
import { readFileSync } from 'node:fs';
import { describe, expect, it } from 'vitest';
import { parseAllDocuments } from 'yaml';
import type { Doc } from '../../core/definitions/types';
import { parseDefinitions, registryFromTexts } from '../../loader/load';
import { readDefinitionTexts } from '../../loader/fs';
import schema from '../../logics/schema.json';

const DOC = readFileSync('docs/logic-format.md', 'utf8').replace(/\r\n/g, '\n');
const BLOCKS = [...DOC.matchAll(/^```yaml\n([\s\S]*?)^```$/gm)].map((m) => m[1] as string);
const COMPILABLE = BLOCKS.filter((b) => b.startsWith('# compila'));

/** Property names declared anywhere under `node`. */
function propertyNames(node: unknown, out = new Set<string>()): Set<string> {
  if (Array.isArray(node)) node.forEach((x) => propertyNames(x, out));
  else if (typeof node === 'object' && node !== null) {
    for (const [k, v] of Object.entries(node)) {
      if (k === 'properties') Object.keys(v as object).forEach((p) => out.add(p));
      propertyNames(v, out);
    }
  }
  return out;
}

const escape = (s: string): string => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');

/** Every mapping key and string scalar of a parsed YAML value. */
function tokens(value: unknown, out: Set<string>): void {
  if (typeof value === 'string') out.add(value);
  else if (Array.isArray(value)) value.forEach((x) => tokens(x, out));
  else if (typeof value === 'object' && value !== null) {
    for (const [k, v] of Object.entries(value)) {
      out.add(k);
      if (v === false) out.add(`${k}: false`);
      tokens(v, out);
    }
  }
}

const DOCS: readonly Doc[] = COMPILABLE.flatMap((b, i) => parseDefinitions(b, `example ${i + 1}`));
const TOKENS = new Set<string>();
tokens(DOCS, TOKENS);

/** Additions of v1.1 (Tandas 1-6): keys or values that the compiled examples must use. */
const ADDITIONS = [
  // formats of sequent, rules and search
  'arrow',
  'min_right',
  'search: false',
  'scope',
  'derive',
  'tags',
  'rule_derivability',
  // semantics and matrices
  'infect',
  'atom_values',
  'p_matrix',
  'q_matrix',
  'sound_only',
  'semantic_source',
  'fold',
  'valuations',
  'fixpoint',
  'kripke',
  // terms, truth, translations
  'names',
  'truth-scheme',
  'predicates',
  'translation',
  'bridges',
  'constant',
  // Tanda 5
  'split',
  'rest',
  'each',
  'hyper',
  'component',
  'min_components',
  'struct',
  'structural_operators',
  'sort',
  'arg_sorts',
  'holes',
  'right_formula',
  'struct-reading',
  'equivalent',
  'ternary',
  // Tanda 6
  'fo',
  'quantifiers',
  'terms',
  'indexed',
  'instances',
  'invertible',
  'preferential',
  'system',
  'klm-monotone',
];
/** Conditions of `when`, written inside a string. */
const CONDITIONS = ['fresh(', 'valid('];

describe('format audit: schema keys', () => {
  it('documents every property of logics/schema.json', () => {
    const missing = [...propertyNames(schema)].filter(
      (k) => !new RegExp(`(?<![A-Za-z0-9_-])${escape(k)}(?![A-Za-z0-9_-])`).test(DOC),
    );
    expect(missing).toEqual([]);
  });
});

describe('format audit: examples', () => {
  it('has well-formed YAML in every block of the document', () => {
    for (const block of BLOCKS) {
      for (const d of parseAllDocuments(block)) expect(d.errors, block).toEqual([]);
    }
  });

  it('compiles every document of the complete examples', () => {
    const lib = readDefinitionTexts('logics');
    const extra = Object.fromEntries(COMPILABLE.map((b, i) => [`example-${i}`, b]));
    const reg = registryFromTexts({ ...lib, ...extra });
    let compiled = 0;
    for (const d of DOCS) {
      if (d.kind === 'logic') reg.logic(d.id);
      else if (d.kind === 'matrix') reg.matrix(d.id);
      else if (d.kind === 'translation') reg.translation(d.id);
      else if (d.kind === 'names') reg.sentenceSystem(d.id);
      else if (d.kind === 'truth-scheme') reg.truthScheme(d.id);
      else continue; // vocabulary and ruleset: compiled through the logics that use them
      compiled++;
    }
    expect(compiled).toBeGreaterThan(20);
  });

  it('has a compiled example of every v1.1 addition', () => {
    const inStrings = [...TOKENS];
    expect([
      ...ADDITIONS.filter((a) => !TOKENS.has(a)),
      ...CONDITIONS.filter((c) => !inStrings.some((s) => s.startsWith(c))),
    ]).toEqual([]);
  });
});
