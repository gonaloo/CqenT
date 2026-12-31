// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The logics chosen when nothing has been chosen yet. They are found by their data (tags, format,
// structural rules), so that no page names a logic.

import type { Registry } from '../../core/definitions/registry';

const NEEDED = ['identity', 'cut', 'weakening', 'contraction'] as const;

/** The classical two-sided calculus of the first stage with all the structural rules. */
export function defaultLogicId(reg: Registry): string {
  const found = reg.logicIds().find((id) => {
    const l = reg.logic(id);
    if (!l.tags.includes('classical') || !l.tags.includes('stage1')) return false;
    if (l.calculus.format.fmt !== 'two') return false;
    const kinds = new Set([...l.calculus.rules.values()].map((r) => r.structural?.kind));
    return NEEDED.every((k) => kinds.has(k));
  });
  return found ?? reg.logicIds()[0] ?? '';
}

/** The default language of the table: a level-0 calculus of the metainferential family. */
export function defaultTableLanguage(reg: Registry): string {
  return reg.logicIds().find((id) => reg.logic(id).tags.includes('level-0')) ?? defaultLogicId(reg);
}
