// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { describe, expect, it } from 'vitest';
import { DefinitionError } from '../../core/definitions/types';
import { recognizePresets } from '../../core/definitions/switches';
import { refuteByFold } from '../../core/semantics/fold-reading';
import { reg, seqOf } from '../helpers/registry';

describe('preset recognition', () => {
  it('LK without Cut is recognised as ST (LK without Cut)', () => {
    const l = reg.compileDoc({
      cqent: 1,
      kind: 'logic',
      id: 'mine',
      extends: 'lk',
      switches: { cut: 'off' },
    });
    expect(recognizePresets(reg, l)).toEqual(['st-lk']);
  });
  it('LK without identity is TS; plain LK switches give LK', () => {
    const ts = reg.compileDoc({ cqent: 1, kind: 'logic', id: 'mine', extends: 'lk', switches: { identity: 'off' } });
    expect(recognizePresets(reg, ts)).toEqual(['ts-lk']);
    const lk = reg.compileDoc({ cqent: 1, kind: 'logic', id: 'mine', extends: 'lk' });
    expect(recognizePresets(reg, lk)).toEqual(['lk']);
  });
  it('LL with weakening is LA; with contraction (and fewer units) is LR_ND', () => {
    const la = reg.compileDoc({ cqent: 1, kind: 'logic', id: 'mine', extends: 'll', switches: { weakening_left: 'on', weakening_right: 'on' } });
    expect(recognizePresets(reg, la)).toEqual(['la']);
    const r = reg.compileDoc({
      cqent: 1,
      kind: 'logic',
      id: 'mine',
      extends: 'll',
      language: { connectives: ['neg', 'and', 'or', 'tensor', 'par', 'imp'], constants: ['one', 'bot'] },
      switches: { contraction_left: 'on', contraction_right: 'on' },
    });
    expect(recognizePresets(reg, r)).toEqual(['lrnd']);
  });
  it('a profile that matches nothing is not recognised', () => {
    const l = reg.compileDoc({ cqent: 1, kind: 'logic', id: 'mine', extends: 'll', switches: { weakening_left: 'on' } });
    expect(recognizePresets(reg, l)).toEqual([]);
  });
  it('Lambek and Lambek-P differ by context kind', () => {
    expect(recognizePresets(reg, reg.logic('lambek'))).toEqual([]);
    expect(recognizePresets(reg, reg.logic('lambek-p'))).toEqual([]);
  });
});

describe('fold-reading semantics', () => {
  it('only refutes, never claims validity', () => {
    const fold = reg.logic('ll').fold;
    if (fold === undefined) throw new Error('ll has no fold');
    expect(fold.soundOnly).toBe(true);
    expect(refuteByFold(fold, seqOf('ll', 'p ⇒ p')).refuted).toBe(false);
    expect(refuteByFold(fold, seqOf('ll', 'p → (p → r) ⇒ p → r')).refuted).toBe(true);
    // L3 validates weakening (LL is read through LA's matrix), so it cannot refute p ⇒ q → p:
    // "not refuted" is no verdict of validity, and the result type carries none.
    expect(refuteByFold(fold, seqOf('ll', 'p ⇒ q → p'))).toEqual({ refuted: false });
    expect(refuteByFold(fold, seqOf('ll', '⇒ 1'))).toEqual({ refuted: false });
  });
  it('rejects a fold-reading without sound_only and a matrix that lacks an operation', () => {
    const base = reg.logicDoc('ll');
    expect(() => reg.compileDoc({ ...base, id: 'x', semantics: { ...base.semantics!, sound_only: false } })).toThrow(DefinitionError);
    expect(() => reg.compileDoc({ ...base, id: 'x', semantics: { ...base.semantics!, matrix: 'cl2' } })).toThrow(DefinitionError);
  });
});
