// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Spaces of valuations in the definition format (P1.1, V16): `semantics.valuations`, Nmatrices
// as documents, the registered logics `st-sch` and `st-sch-u`, and the comparison table.
// Every example of logic-format.md §9.10 is here.

import { describe, expect, it } from 'vitest';
import { compileMatrix } from '../../core/definitions/compile';
import { DefinitionError } from '../../core/definitions/types';
import type { LogicDoc, MatrixDoc } from '../../core/definitions/types';
import { whereValid } from '../../core/search/compare';
import { parseSequent } from '../../core/sequents/parse';
import { check } from '../../core/meta/validity';
import { LoadError, parseDefinitions } from '../../loader/load';
import { reg } from '../helpers/registry';

const HEAD = 'cqent: 1\n';

const logicOf = (text: string, id: string) => {
  const doc = parseDefinitions(text).find((d) => d.kind === 'logic' && d.id === id);
  if (doc === undefined) throw new Error(`no logic ${id}`);
  return reg.compileDoc(doc as LogicDoc);
};

const BASE = (semantics: string): string => `${HEAD}kind: logic
id: sp-test
language: { connectives: [neg, and, or, imp], constants: [] }
sequent: { format: two-sided, context: set }
semantics:
${semantics}
`;

describe('semantics.valuations', () => {
  it('logic-format §9.10: a Nmatrix with legal valuations (CLuN)', () => {
    const l = logicOf(
      BASE(`  kind: standard
  matrix: clun
  standard: { prem: { values: ["t"] }, conc: { values: ["t"] } }
  valuations: { base: legal }`),
      'sp-test',
    );
    expect(l.sem?.space).toEqual({ base: 'legal' });
    const s = parseSequent('p, ¬p ⇒ q', l.calculus.signature, 'set');
    expect(l.sem !== undefined && check(l.sem, s).valid).toBe(false);
  });

  it('logic-format §9.10: uniform valuations, and the default space is `atoms`', () => {
    const u = logicOf(
      BASE(`  kind: p_matrix
  matrix: schutte
  premises: ["1"]
  conclusions: ["1", "½"]
  valuations: { base: uniform }`),
      'sp-test',
    );
    expect(u.sem?.space).toEqual({ base: 'uniform' });
    expect(reg.logic('st-lk').sem?.space).toBeUndefined();
    expect(reg.logic('cl').sem?.space).toBeUndefined();
  });

  it('a non-deterministic matrix needs legal or uniform valuations', () => {
    expect(() =>
      logicOf(
        BASE(`  kind: standard
  matrix: clun
  standard: { prem: { values: ["t"] }, conc: { values: ["t"] } }`),
        'sp-test',
      ),
    ).toThrow(DefinitionError);
    expect(() =>
      logicOf(
        BASE(`  kind: standard
  matrix: clun
  standard: { prem: { values: ["t"] }, conc: { values: ["t"] } }
  valuations: { base: atoms }`),
        'sp-test',
      ),
    ).toThrow(/non-deterministic/);
  });

  it('`fixpoint` needs the atoms base (V17: one deterministic matrix; see truth-engine.test.ts)', () => {
    expect(() =>
      logicOf(
        BASE(`  kind: standard
  matrix: schutte
  standard: { prem: { values: ["1"] }, conc: { values: ["1"] } }
  valuations: { base: legal, fixpoint: tr }`),
        'sp-test',
      ),
    ).toThrow(/fixpoint/);
  });

  it('only standard, p_matrix and q_matrix take a space of valuations', () => {
    expect(() =>
      logicOf(
        BASE(`  kind: three-sided
  matrix: sk
  slots: { zero: ["0"], half: ["½"], one: ["1"] }
  valuations: { base: legal }`),
        'sp-test',
      ),
    ).toThrow(/only applies/);
  });

  it('the schema rejects an unknown base', () => {
    let msg = '';
    try {
      parseDefinitions(
        BASE(`  kind: standard
  matrix: sk
  standard: { prem: { values: ["1"] }, conc: { values: ["1"] } }
  valuations: { base: sideways }`),
        'fixture.yaml',
      );
    } catch (e) {
      expect(e).toBeInstanceOf(LoadError);
      msg = (e as Error).message;
    }
    expect(msg).not.toBe('');
  });
});

describe('Nmatrix documents', () => {
  const doc = (ops: Record<string, unknown>): MatrixDoc => ({
    cqent: 1,
    kind: 'matrix',
    id: 'toy',
    domain: ['0', '1'],
    nondeterministic: true,
    ops,
  });

  it('output sets are sorted, without repeats, and never empty', () => {
    const m = compileMatrix(doc({ neg: [[1, 0, 1], [0]] }));
    expect(m.ops.get('neg')).toEqual({ kind: 'nondet', arity: 1, out: [[0, 1], [0]] });
    expect(() => compileMatrix(doc({ neg: [[], [0]] }))).toThrow(/empty/);
  });

  it('the shipped Nmatrices are all registered', () => {
    for (const id of ['schutte', 'schutte-strong', 'clun', 'cmin', 'lrn-r2', 'lrn-l4']) {
      expect(reg.matrix(id).ops.get('neg')?.kind, id).toBe('nondet');
    }
    expect(reg.matrix('schutte').domain).toEqual(['0', '½', '1']);
    expect(reg.matrix('cmin').domain).toEqual(['f', 't', '⊤']);
  });
});

describe('registered logics st-sch and st-sch-u (and no ts-sch, ts-ssch: annex R1)', () => {
  it('are semantic logics over Schütte, legal and uniform', () => {
    expect(reg.logic('st-sch').sem?.space).toEqual({ base: 'legal' });
    expect(reg.logic('st-sch-u').sem?.space).toEqual({ base: 'uniform' });
    expect(reg.hasLogic('ts-sch')).toBe(false);
    expect(reg.hasLogic('ts-ssch')).toBe(false);
  });

  it('the comparison table lists them, and refutes Cut in both', () => {
    const l = reg.logic('st-lk');
    const cut = parseSequent('[⇒ p ; p ⇒] ⇒₁ [⇒]', l.calculus.signature, 'set');
    const rows = whereValid(reg, cut);
    for (const id of ['st-sch', 'st-sch-u', 'st-lk']) {
      const r = rows.find((x) => x.logicId === id && x.kind === 'semantic');
      expect(r, id).toBeDefined();
      expect(r?.outcome && 'valid' in r.outcome && r.outcome.valid, id).toBe(false);
    }
    const cl = rows.find((x) => x.logicId === 'cl' && x.kind === 'semantic');
    expect(cl?.outcome && 'valid' in cl.outcome && cl.outcome.valid).toBe(true);
  });
});
