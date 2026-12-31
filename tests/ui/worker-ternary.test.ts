// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// P5.5: the worker hands the ternary-frame countermodel of a row (Row.ternary, P5.4d) to the
// interface. The core does not fill `Row.ternary` yet, so the row of bn-r is completed here with
// the counter-model of the refuter (Res99 Thm. 11.20; tests/derived/bunch.derived.test.ts).

import { describe, expect, it, vi } from 'vitest';
import type { Row } from '../../core/search/compare';
import { refuteByTernaryFrames } from '../../core/search/frame-search';
import { A, B, CATALOGUE, SYN, imp, logicRules, seqFF } from '../helpers/bunch-frames';

const goal = seqFF(A, imp(imp(A, B), B));
const r = refuteByTernaryFrames(logicRules('bn-r'), SYN, goal, { catalogue: CATALOGUE, maxPoints: 0 });
if (r.status !== 'refuted') throw new Error('the refuter must refute A ⇒ (A→B)→B in bn-r');
const counter = r.counter;

vi.mock('../../core/search/compare', async (orig) => {
  const actual = await orig<typeof import('../../core/search/compare')>();
  return {
    ...actual,
    whereValid: (...args: Parameters<typeof actual.whereValid>): Row[] =>
      actual.whereValid(...args).map((row) => (row.logicId === 'bn-r' ? { ...row, ternary: counter } : row)),
  };
});

describe('worker: ternary countermodel', () => {
  it('a sequent not derivable in bn-r is delivered as a ternary ModelView', async () => {
    const { compute } = await import('../../ui/worker/compute');
    const res = compute({
      kind: 'table',
      extras: {},
      text: 'p ⇒ (p → q) → q',
      language: 'bn-r',
      notion: 'default',
      maxLevel: 1,
    });
    expect(res.kind === 'error' ? res.error : res.kind).toBe('table');
    if (res.kind !== 'table') return;
    const row = res.table.rows.find((x) => x.logicId === 'bn-r');
    expect(row?.status).toBe('not-derivable');
    expect(row?.model).toMatchObject({ kind: 'ternary', frameId: counter.frameId, point: counter.point });
  });
});
