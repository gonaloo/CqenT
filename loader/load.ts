// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The only door through which YAML enters the system: parse, validate against
// logics/schema.json (Ajv) and hand typed documents to core/definitions.

import Ajv from 'ajv';
import type { ErrorObject, ValidateFunction } from 'ajv';
import { parseAllDocuments } from 'yaml';
import { Registry } from '../core/definitions/registry';
import type { Doc } from '../core/definitions/types';
import schema from '../logics/schema.json';

export class LoadError extends Error {
  constructor(
    message: string,
    readonly source: string,
  ) {
    super(message);
    this.name = 'LoadError';
  }
}

const KINDS = new Set([
  'vocabulary',
  'matrix',
  'ruleset',
  'logic',
  'semantic-base',
  'family',
  'schemas',
  'names',
  'truth-scheme',
  'translation',
]);
const KIND_SCHEMA: Readonly<Record<string, string>> = {
  'semantic-base': 'semanticBase',
  family: 'family',
  schemas: 'schemas',
  'truth-scheme': 'truthScheme',
};

let validators: Map<string, ValidateFunction> | undefined;

function validatorFor(kind: string): ValidateFunction {
  if (validators === undefined) {
    const ajv = new Ajv({ allErrors: true, strict: false });
    ajv.addSchema(schema, 'cqent');
    validators = new Map();
    for (const k of KINDS) {
      const def = KIND_SCHEMA[k] ?? k;
      const v = ajv.getSchema(`cqent#/definitions/${def}`);
      if (v === undefined) throw new Error(`schema.json lacks the definition '${def}'`);
      validators.set(k, v);
    }
  }
  const v = validators.get(kind);
  if (v === undefined) throw new Error(`Unknown kind '${kind}'`);
  return v;
}

function describe(e: ErrorObject): string {
  const where = e.instancePath === '' ? '(document)' : e.instancePath;
  const extra =
    e.keyword === 'additionalProperties'
      ? ` '${String((e.params as { additionalProperty?: string }).additionalProperty)}'`
      : e.keyword === 'enum'
        ? ` ${JSON.stringify((e.params as { allowedValues?: unknown }).allowedValues)}`
        : '';
  return `${where}: ${e.message ?? 'invalid'}${extra}`;
}

/** Parse the text of a YAML file (several `---` documents allowed) into validated documents. */
export function parseDefinitions(text: string, source = '<input>'): Doc[] {
  const docs: Doc[] = [];
  const parsed = parseAllDocuments(text);
  parsed.forEach((d, i) => {
    const label = `${source}, document ${i + 1}`;
    if (d.errors.length > 0) {
      throw new LoadError(`${label}: YAML error: ${d.errors[0]?.message ?? 'unknown'}`, source);
    }
    const value: unknown = d.toJS();
    if (value === null || value === undefined) return; // empty document
    if (typeof value !== 'object' || Array.isArray(value)) {
      throw new LoadError(`${label}: a definition must be a mapping`, source);
    }
    const kind = (value as { kind?: unknown }).kind;
    if (typeof kind !== 'string' || !KINDS.has(kind)) {
      throw new LoadError(
        `${label}: missing or unknown 'kind' (expected one of ${[...KINDS].join(', ')})`,
        source,
      );
    }
    const validate = validatorFor(kind);
    if (!validate(value)) {
      const msgs = (validate.errors ?? []).map(describe);
      throw new LoadError(`${label} (kind '${kind}'): ${msgs.join('; ')}`, source);
    }
    docs.push(value as Doc);
  });
  return docs;
}

/** Build a registry from several named YAML texts. */
export function registryFromTexts(files: Readonly<Record<string, string>>): Registry {
  const docs: Doc[] = [];
  for (const [name, text] of Object.entries(files)) docs.push(...parseDefinitions(text, name));
  return new Registry(docs);
}
