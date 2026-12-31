// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Recognition of presets: given a logic (typically assembled in memory by the switch editor
// of the interface), find the registered logics with the very same structural profile:
// language (connective and constant ids, not glyphs), sequent format and context kind,
// resolved switches and the ids of the rules. The ids tell apart two logics that only differ in
// an extra rule (LR_ND and LRM_ND); the rule patterns themselves are not compared.

import type { SequentFormat } from '../sequents/types';
import type { Registry } from './registry';
import type { CompiledLogic, ResolvedSwitches } from './types';

function switchesKey(sw: ResolvedSwitches): string {
  return [...sw.entries()]
    .sort(([a], [b]) => (a < b ? -1 : 1))
    .map(([k, v]) => `${k}=${typeof v === 'object' ? `bound:${v.bound}` : v}`)
    .join(';');
}

function formatKey(f: SequentFormat): string {
  return JSON.stringify([
    f.fmt,
    f.ctx,
    f.minLeft ?? null,
    f.maxLeft ?? null,
    f.maxRight ?? null,
    f.level ?? null,
    f.maxConclusions ?? null,
  ]);
}

/** Canonical description of the structural profile of a compiled logic (rule ids included). */
export function presetKey(l: CompiledLogic): string {
  const ids = [...l.calculus.signature.connectives.keys()].sort().join(',');
  const rules = [...l.calculus.rules.keys()].sort().join(',');
  return `${formatKey(l.calculus.format)}|${ids}|${switchesKey(l.switches)}|${rules}`;
}

/**
 * Ids of the registered logics whose profile equals that of `l` (itself excluded). Logics
 * that only differ in their rules (for instance G3cp against a Gentzen LK without switches)
 * are told apart by the connectives and the format, not by the rules.
 */
export function recognizePresets(reg: Registry, l: CompiledLogic): readonly string[] {
  const key = presetKey(l);
  return reg
    .logicIds()
    .filter((id) => id !== l.id && presetKey(reg.logic(id)) === key)
    .sort();
}
