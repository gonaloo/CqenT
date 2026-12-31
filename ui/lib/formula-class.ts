// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The column «clasificación de la fórmula» [BP21 p. 267] of the table: only for the question `⇒ A`,
// and only in the rows answered by a semantics. The classification itself is in core/meta.

import type { Registry } from '../../core/definitions/registry';
import { classifyFormula } from '../../core/meta/classify';
import type { FormulaClass } from '../../core/meta/classify';
import { parseSequent } from '../../core/sequents/parse';
import type { Formula } from '../../core/syntax/formula';
import { atoms } from '../../core/syntax/formulas';
import type { RowView } from '../worker/protocol';
import { parseOptionsFor } from './parse-options';

/** Above this the two semantic checks per row would freeze the page. */
const MAX_ATOMS = 8;

/** `A` when the text is the sequent `⇒ A` of the logic of the input, else null. */
export function theoremOf(reg: Registry, language: string, text: string): Formula | null {
  try {
    const { signature, format } = reg.logic(language).calculus;
    const s = parseSequent(text, signature, format.ctx, format.arrow, parseOptionsFor(format));
    if (s.fmt !== 'two' || s.left.length !== 0 || s.right.length !== 1) return null;
    const a = s.right[0] as Formula;
    return atoms(a).length > MAX_ATOMS ? null : a;
  } catch {
    return null;
  }
}

/** The class of `A` by logic id; a logic that cannot read it (language, no semantics) has none. */
export function classesOf(
  reg: Registry,
  rows: readonly RowView[],
  a: Formula,
): ReadonlyMap<string, FormulaClass> {
  const out = new Map<string, FormulaClass>();
  for (const r of rows) {
    if (r.kind !== 'semantic' || r.status === 'out-of-language' || r.status === 'unknown') continue;
    if (out.has(r.logicId)) continue;
    try {
      out.set(r.logicId, classifyFormula(reg.semLogic(r.logicId), a));
    } catch {
      // a generated family member or a semantics that does not read this formula: no class
    }
  }
  return out;
}
