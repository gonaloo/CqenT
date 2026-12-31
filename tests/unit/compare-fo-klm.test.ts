// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// R13.4: the countermodels of first order and KLM in the table «¿en qué lógicas vale?». The first
// order and preferential refuters only refute (otherwise «unknown»); the decision of M [KLM90
// Cor. 4] is exact in both directions.

import { describe, expect, it } from 'vitest';
import { whereValid } from '../../core/search/compare';
import { parseSequent } from '../../core/sequents/parse';
import { computeTable } from '../../ui/worker/compute';
import type { RowView } from '../../ui/worker/protocol';
import { reg } from '../helpers/registry';

function table(language: string, text: string): readonly RowView[] {
  const r = computeTable(reg, {
    kind: 'table',
    extras: {},
    text,
    language,
    notion: 'default',
    maxLevel: 1,
  });
  if (r.kind !== 'table') throw new Error(JSON.stringify(r));
  return r.table.rows;
}

const semantic = (rows: readonly RowView[], id: string): RowView => {
  const row = rows.find((r) => r.logicId === id && r.kind === 'semantic');
  if (row === undefined) throw new Error(`no semantic row of ${id}`);
  return row;
};

const FO = ['fo-g3c', 'fo-g3i', 'fo-g0c', 'fo-g0i', 'fo-lpq'];
const PREF = ['klm-c', 'klm-cl', 'klm-p', 'klm-cm'];

describe('first order: the finite-domain refuter in the table', () => {
  // FO-G3C-03 (NvP01 ch. 4): ∃x P(x) does not give ∀x P(x); a two-element domain refutes it
  it('gives a countermodel with its domain and tables', () => {
    const rows = table('fo-g3c', '∃x P(x) ⇒ ∀x P(x)');
    for (const id of FO) {
      const row = semantic(rows, id);
      expect(row.status, id).toBe('invalid');
      expect(row.refuteOnly).toBe(true);
      expect(row.model?.kind).toBe('fo');
    }
    const m = semantic(rows, 'fo-g3c').model;
    if (m?.kind !== 'fo') throw new Error('model');
    expect(m.domain).toEqual(['0', '1']);
    expect(m.predicates).toHaveLength(1);
    expect(m.predicates[0]).toMatch(/^P = \{[01]\}$/);
    // many-valued reading: one value per element
    const lpq = semantic(rows, 'fo-lpq').model;
    if (lpq?.kind !== 'fo') throw new Error('model');
    expect(lpq.predicates[0]).toMatch(/^P\(0\) = (0|½|1)$/);
  });

  it('prints free variables, and a one-element countermodel', () => {
    const m = semantic(table('fo-g3c', 'P(x) ⇒ Q(x)'), 'fo-g3c').model;
    if (m?.kind !== 'fo') throw new Error('model');
    expect(m.domain).toEqual(['0']);
    expect(m.predicates).toEqual(['P = {0}', 'Q = {}']);
    expect(m.assignment).toEqual(['x = 0']);
  });

  it('never says «valid»: without a countermodel the row is «unknown» with its bound', () => {
    const rows = table('fo-g3c', '∀x P(x) ⇒ ∃x P(x)');
    for (const id of FO) {
      const row = semantic(rows, id);
      expect(row.status, id).toBe('unknown');
      expect(row.model).toEqual({ kind: 'fo-bound', upTo: 3, exhausted: false });
    }
  });

  it('is out of language in a logic without the symbols', () => {
    // fo-lpq declares only unary predicates
    const rows = table('fo-g3c', 'R(x, y) ⇒ R(x, y)');
    expect(semantic(rows, 'fo-lpq')).toMatchObject({ status: 'out-of-language', missing: ['R'] });
    expect(rows.filter((r) => r.logicId === 'klm-m').every((r) => r.status === 'out-of-language')).toBe(true);
  });
});

describe('KLM: preferential refuter and the decision of M', () => {
  // KLM90 p. 10: a conditional assertion whose antecedent does not classically give the consequent
  // has a preferential countermodel over the empty base
  it('refutes p |∼ q with a preferential model, and M with a world', () => {
    const rows = table('klm-p', 'p |∼ q');
    for (const id of PREF) {
      const row = semantic(rows, id);
      expect(row.status, id).toBe('invalid');
      expect(row.refuteOnly).toBe(true);
      expect(row.model?.kind).toBe('preferential');
    }
    const m = semantic(rows, 'klm-p').model;
    if (m?.kind !== 'preferential') throw new Error('model');
    expect(m.modelKind).toBe('preferential');
    expect(m.states).toEqual([{ name: 's1', worlds: ['p=1, q=0'] }]);
    expect(m.order).toEqual([]);
    const mono = semantic(rows, 'klm-m');
    expect(mono.status).toBe('invalid');
    expect(mono.refuteOnly).toBeUndefined();
    expect(mono.model).toEqual({ kind: 'klm-monotone', valuation: 'p=1, q=0' });
  });

  // KLM90 Cor. 4: from the empty base, M gives a |∼ b iff a → b is a tautology
  it('decides M positively; the preferential refuter only says «unknown»', () => {
    const rows = table('klm-p', 'p ∧ q |∼ p');
    expect(semantic(rows, 'klm-m')).toMatchObject({ status: 'valid', how: 'theorem' });
    expect(semantic(rows, 'klm-m').citation).toContain('KLM90');
    for (const id of PREF) expect(semantic(rows, id).status, id).toBe('unknown');
  });

  it('answers only assertions with one antecedent and one consequent', () => {
    const c = reg.logic('lk').calculus;
    const rows = whereValid(reg, parseSequent('p, q ⇒ r', c.signature, 'set'), { tags: ['klm'] });
    expect(rows.filter((r) => r.kind === 'semantic')).toEqual([]);
  });
});
