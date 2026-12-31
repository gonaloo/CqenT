// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { expect } from 'vitest';
import type { Registry } from '../../core/definitions/registry';
import type { CompiledLogic } from '../../core/definitions/types';
import { Proof } from '../../core/kernel';
import { equalSequent } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import type { Sequent } from '../../core/sequents/types';
import { search, searchLogic } from '../../core/search/backward';
import type { SearchOptions, SearchResult } from '../../core/search/result';
import { loadRegistry } from '../../loader/fs';

export const reg: Registry = loadRegistry('logics');

/** Parse a sequent with the signature and context of logic `id`. */
export function seqOf(id: string, text: string): Sequent {
  const l = reg.logic(id);
  return parseSequent(text, l.calculus.signature, l.calculus.format.ctx);
}

export function run(id: string, text: string, opts?: SearchOptions): SearchResult {
  return searchLogic(reg, id, seqOf(id, text), opts);
}

/** Expect a kernel-verified proof of the goal. */
export function expectProved(id: string, text: string): void {
  const r = run(id, text);
  expect(r.status, `${id}: ${text}`).toBe('proved');
  if (r.status === 'proved') {
    expect(Proof.isProof(r.proof)).toBe(true);
    expect(equalSequent(r.proof.conclusion, seqOf(id, text))).toBe(true);
    expect(r.proof.hypotheses).toEqual([]);
  }
}

export function expectRefuted(
  id: string,
  text: string,
  basis?: 'exhaustive-cut-free' | 'equivalence',
): void {
  const r = run(id, text);
  expect(r.status, `${id}: ${text}`).toBe('refuted');
  if (r.status === 'refuted' && basis !== undefined) expect(r.basis).toBe(basis);
}

/** Search in a compiled but unregistered logic (variants built with `reg.compileDoc`). */
export function runCalc(l: CompiledLogic, text: string, opts?: SearchOptions): SearchResult {
  const s = parseSequent(text, l.calculus.signature, l.calculus.format.ctx);
  return search(l.calculus, s, {
    maxDepth: l.search.depth,
    contractionBudget: l.search.contractionBudget,
    complete: l.search.complete,
    loopModuloContraction: l.search.loopModuloContraction,
    ...opts,
  });
}
