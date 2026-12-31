// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// `infect` (V30) of matrix documents and the satisfaction of nested anti-objects (V21).

import { describe, expect, it } from 'vitest';
import { Registry } from '../../core/definitions/registry';
import type { Doc, MatrixDoc } from '../../core/definitions/types';
import { DefinitionError } from '../../core/definitions/types';
import { atLevel } from '../../core/meta/levels';
import { satisfies } from '../../core/meta/satisfy';
import { anti, meta, two } from '../../core/sequents/construct';
import { atom } from '../../core/syntax/formula';
import { parseDefinitions } from '../../loader/load';

const base: MatrixDoc = {
  cqent: 1,
  kind: 'matrix',
  id: 'two',
  domain: ['0', '1'],
  ops: { neg: [1, 0], and: [[0, 0], [0, 1]] },
};
const regOf = (...docs: Doc[]): Registry => new Registry([base, ...docs]);

describe('infect: infectious extension of a matrix (V30)', () => {
  it('adds the value last and makes every operation infectious', () => {
    const m = regOf({ cqent: 1, kind: 'matrix', id: 'two-e', infect: { base: 'two', element: 'e' } }).matrix('two-e');
    expect(m.domain).toEqual(['0', '1', 'e']);
    expect(m.ops.get('neg')).toEqual({ kind: 'det', arity: 1, out: [1, 0, 2] });
    expect(m.ops.get('and')).toEqual({ kind: 'det', arity: 2, out: [0, 0, 2, 0, 1, 2, 2, 2, 2] });
  });

  it('the extension of an extension and a non-deterministic base work', () => {
    const r = regOf(
      { cqent: 1, kind: 'matrix', id: 'a', infect: { base: 'two', element: 'e' } },
      { cqent: 1, kind: 'matrix', id: 'b', infect: { base: 'a', element: 'f' } },
      {
        cqent: 1,
        kind: 'matrix',
        id: 'nd',
        domain: ['0', '1'],
        nondeterministic: true,
        ops: { neg: [[1], [0, 1]] },
      },
      { cqent: 1, kind: 'matrix', id: 'nd-e', infect: { base: 'nd', element: 'e' } },
    );
    expect(r.matrix('b').domain).toEqual(['0', '1', 'e', 'f']);
    expect(r.matrix('nd-e').ops.get('neg')).toEqual({ kind: 'nondet', arity: 1, out: [[1], [0, 1], [2]] });
  });

  it('rejects an element that is already a value and cyclic chains', () => {
    expect(() => regOf({ cqent: 1, kind: 'matrix', id: 'x', infect: { base: 'two', element: '1' } }).matrix('x')).toThrow(
      DefinitionError,
    );
    const cyc = regOf(
      { cqent: 1, kind: 'matrix', id: 'c1', infect: { base: 'c2', element: 'e' } },
      { cqent: 1, kind: 'matrix', id: 'c2', infect: { base: 'c1', element: 'e' } },
    );
    expect(() => cyc.matrix('c1')).toThrow(/cyclic/);
  });

  it('the schema accepts infect without domain and rejects it together with domain', () => {
    const ok = `cqent: 1\nkind: matrix\nid: m\ninfect: { base: cl2, element: "½" }\n`;
    expect(parseDefinitions(ok)).toHaveLength(1);
    const bad = `cqent: 1\nkind: matrix\nid: m\ndomain: ["0", "1"]\ninfect: { base: cl2, element: "½" }\n`;
    expect(() => parseDefinitions(bad)).toThrow();
    expect(() => parseDefinitions(`cqent: 1\nkind: matrix\nid: m\n`)).toThrow();
  });
});

describe('satisfaction of anti-objects nested in metainferences (V21)', () => {
  const p = atom('p');
  const q = atom('q');
  // a classical level-0 standard: designated = {1}
  const m = new Registry([base]).matrix('two');
  const d = { kind: 'leaf', matrix: m, designated: new Set([1]), tag: 'cl' } as const;
  const std0 = { kind: 'pair', prem: d, conc: d } as const;
  const one = new Map([['p', 1], ['q', 0]]);

  it('an anti-inference holds exactly when the inference does not', () => {
    const inf = two('set', [p], [q]);
    expect(satisfies(one, inf, std0)).toBe(false);
    expect(satisfies(one, anti('set', [p], [q]), std0)).toBe(true);
    expect(satisfies(new Map([['p', 0], ['q', 0]]), anti('set', [p], [q]), std0)).toBe(false);
  });

  it('works as a premise and as a conclusion of a level-1 sequent, and for a level-1 anti', () => {
    const std1 = atLevel(std0, 1);
    const tok = meta(1, false, [anti('set', [p], [q])], [two('set', [], [p])]);
    expect(satisfies(one, tok, std1)).toBe(true);
    expect(satisfies(new Map([['p', 0], ['q', 0]]), tok, std1)).toBe(true); // the premise fails
    const premises = [anti('set', [p], [q])];
    const conclusions = [two('set', [], [q])];
    const pos = meta(1, false, premises, conclusions);
    const neg = meta(1, true, premises, conclusions);
    expect(satisfies(one, neg, std1)).toBe(!satisfies(one, pos, std1));
  });
});
