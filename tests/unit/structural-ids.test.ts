// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// C2 (Annex R11): structural operator ids are global in the registry. The same id in several
// documents must carry the same definition, and two ids of one document must not share a glyph.

import { describe, expect, it } from 'vitest';
import { parseAllDocuments } from 'yaml';
import { readDefinitionTexts } from '../../loader/fs';

interface Op {
  readonly id: string;
  readonly unicode: unknown;
  readonly arity: unknown;
  readonly sort: unknown;
  readonly ac: unknown;
  readonly fixity: unknown;
}

function opsOf(texts: Record<string, string>): { file: string; doc: number; op: Op }[] {
  const out: { file: string; doc: number; op: Op }[] = [];
  for (const [file, text] of Object.entries(texts)) {
    parseAllDocuments(text).forEach((d, doc) => {
      const j: unknown = d.toJS();
      if (typeof j !== 'object' || j === null) return;
      const list = (j as { structural_operators?: unknown }).structural_operators;
      if (!Array.isArray(list)) return;
      for (const o of list as Record<string, unknown>[]) {
        out.push({
          file,
          doc,
          op: {
            id: String(o.id),
            unicode: o.unicode,
            arity: o.arity,
            sort: o.sort,
            ac: o.ac,
            fixity: o.fixity,
          },
        });
      }
    });
  }
  return out;
}

/** Problems found in a set of definition texts (empty when consistent). */
function structuralIdProblems(texts: Record<string, string>): string[] {
  const problems: string[] = [];
  const all = opsOf(texts);
  const first = new Map<string, { file: string; op: Op }>();
  for (const { file, op } of all) {
    const prev = first.get(op.id);
    if (prev === undefined) {
      first.set(op.id, { file, op });
      continue;
    }
    const key = (o: Op): string => JSON.stringify([o.unicode, o.arity, o.sort, o.ac]);
    if (key(prev.op) !== key(op)) {
      problems.push(
        `structural operator '${op.id}' defined differently in ${prev.file} ${key(prev.op)} and ${file} ${key(op)}`,
      );
    }
  }
  const byDoc = new Map<string, Map<string, string>>();
  for (const { file, doc, op } of all) {
    const k = `${file}#${doc}`;
    const glyphs = byDoc.get(k) ?? new Map<string, string>();
    byDoc.set(k, glyphs);
    const g = `${String(op.unicode)}` + ' (' + String(op.fixity) + ')';
    const other = glyphs.get(g);
    if (other !== undefined && other !== op.id) {
      problems.push(`ids '${other}' and '${op.id}' share the glyph and fixity '${g}' in ${file}`);
    }
    glyphs.set(g, op.id);
  }
  return problems;
}

describe('structural operator ids (C2)', () => {
  it('logics/: same id means same definition, no repeated glyphs in a document', () => {
    const texts = readDefinitionTexts('logics');
    expect(opsOf(texts).length).toBeGreaterThan(0);
    expect(structuralIdProblems(texts)).toEqual([]);
  });

  it('detects the old clash (same id, with and without ac) naming id and files', () => {
    const a = `kind: vocabulary\nstructural_operators:\n  - { id: lr_semi, arity: 2, unicode: ";", ac: multiset }\n`;
    const b = `kind: vocabulary\nstructural_operators:\n  - { id: lr_semi, arity: 2, unicode: ";" }\n`;
    const p = structuralIdProblems({ 'a.yaml': a, 'b.yaml': b });
    expect(p).toHaveLength(1);
    expect(p[0]).toContain('lr_semi');
    expect(p[0]).toContain('a.yaml');
    expect(p[0]).toContain('b.yaml');
  });

  it('detects two ids with one glyph in the same document', () => {
    const a = `kind: vocabulary\nstructural_operators:\n  - { id: x_semi, arity: 2, unicode: ";" }\n  - { id: x_semi2, arity: 2, unicode: ";" }\n`;
    const p = structuralIdProblems({ 'a.yaml': a });
    expect(p).toHaveLength(1);
    expect(p[0]).toContain('x_semi2');
  });
});
