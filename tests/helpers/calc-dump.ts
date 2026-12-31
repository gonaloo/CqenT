// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Glyph-independent description of a compiled calculus: formulas are dumped as ASTs (connective
// ids), never as printed text, so a change of display glyph does not show up but a rule that
// changes meaning does. Used by the snapshot test of the glyph trap (plan v1.1, anexo R2, punto 3).

import { createHash } from 'node:crypto';
import type { CompiledLogic } from '../../core/definitions/types';

function sortKeys(x: unknown): unknown {
  if (Array.isArray(x)) return x.map(sortKeys);
  if (x instanceof Map) return sortKeys(Object.fromEntries(x));
  if (typeof x === 'object' && x !== null) {
    return Object.fromEntries(
      Object.entries(x as Record<string, unknown>)
        .sort(([a], [b]) => (a < b ? -1 : 1))
        .map(([k, v]) => [k, sortKeys(v)]),
    );
  }
  return x;
}

/** Readable, deterministic text of the compiled calculus of `l` (rules in id order). */
export function dumpCalculus(l: CompiledLogic): string {
  const c = l.calculus;
  const out: string[] = [];
  out.push(`logic ${l.id}`);
  out.push(`format ${JSON.stringify(sortKeys(c.format))}`);
  out.push(`connectives ${[...c.signature.connectives.keys()].sort().join(',')}`);
  out.push(`switches ${JSON.stringify(sortKeys(Object.fromEntries(l.switches)))}`);
  out.push(`search ${JSON.stringify(sortKeys(l.search))}`);
  for (const id of [...c.rules.keys()].sort()) {
    const r = c.rules.get(id);
    if (r === undefined) continue;
    const { id: _id, label, ...rest } = r;
    out.push(`rule ${id} ${JSON.stringify(sortKeys({ label: label.unicode, ...rest }))}`);
  }
  return out.join('\n') + '\n';
}

export function digest(text: string): string {
  return createHash('sha256').update(text).digest('hex').slice(0, 16);
}
