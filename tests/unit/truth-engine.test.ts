// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// P2.2: the engine of the truth predicate: the fixpoint space (V10), the vacuous verdict (R3 point 8),
// `fold.unit` (R3 point 6), the three-sided readings and `truth: transparent` in the families. The
// rest of the evidence is tests/facts/truth.facts.test.ts and tests/derived/truth.derived.test.ts.

import { describe, expect, it } from 'vitest';
import { signatureWithNames } from '../../core/definitions/names';
import { DefinitionError } from '../../core/definitions/types';
import type { LogicDoc } from '../../core/definitions/types';
import { generateFamilies } from '../../core/meta/families';
import { check } from '../../core/meta/validity';
import { whereValid } from '../../core/search/compare';
import { evalFormula } from '../../core/semantics/evaluate';
import { spaceValuations, SpaceError } from '../../core/semantics/space';
import { isVacuous, leaf, pairStd, VACUOUS } from '../../core/semantics/standard';
import { parseSequent } from '../../core/sequents/parse';
import { formulaKey } from '../../core/syntax/formulas';
import { parseFormula } from '../../core/syntax/parse';
import { LoadError, parseDefinitions } from '../../loader/load';
import { loadRegistry } from '../../loader/fs';
import { infOf, query, reg, sigWith } from '../helpers/truth';

const FIX = { base: 'atoms' as const, fixpoint: 'tr' };
const sk = reg.matrix('sk');

describe('the fixpoint space', () => {
  it('without names or T it is the space of the atoms', () => {
    const sig = reg.logic('st-t').calculus.signature;
    const n = [...spaceValuations(FIX, sk, [parseFormula('p ∧ q', sig)], undefined, sig)].length;
    expect(n).toBe(9);
  });

  it('T⌜A⌝ takes the value of A directly, with no entry in the valuation', () => {
    const sig = reg.logic('st-t').calculus.signature;
    const f = parseFormula('T⌜p ∧ q⌝', sig);
    const v = new Map([['p', 2], ['q', 1]]);
    expect(evalFormula(sk, f, v)).toBe(1);
    expect(evalFormula(sk, parseFormula('T⌜T⌜p⌝⌝', sig), v)).toBe(2);
  });

  it('the language of the query is the whole table: the names the formula does not mention count too', () => {
    const sig = sigWith('st-t', 'liar-pair');
    const vs = [...spaceValuations(FIX, sk, [parseFormula('p', sig)], undefined, sig)];
    // 3 values of p, and the pair of liars has the single solution ½, ½
    expect(vs).toHaveLength(3);
    for (const v of vs) {
      expect(v.get(formulaKey(parseFormula('T m', sig)))).toBe(1);
      expect(v.get(formulaKey(parseFormula('T n', sig)))).toBe(1);
    }
  });

  it('a name that is not in the table is an error, not a silent empty space', () => {
    const sig = reg.logic('st-t').calculus.signature;
    const bad = { kind: 'pred', op: 'tr', args: [{ kind: 'name', id: 'zz' }] } as const;
    expect(() => [...spaceValuations(FIX, sk, [bad], undefined, sig)]).toThrow(SpaceError);
  });

  it('only over the atoms base', () => {
    const sig = reg.logic('st-t').calculus.signature;
    expect(() => [...spaceValuations({ base: 'legal', fixpoint: 'tr' }, sk, [], undefined, sig)]).toThrow(SpaceError);
  });

  it('the T n of the closure take the values allowed to an atom (the six pairs of NC)', () => {
    const m = reg.matrix('nc-dual');
    const sig = sigWith('nc', 'truth-teller');
    const vs = [...spaceValuations(FIX, m, [], undefined, sig)];
    expect(vs).toHaveLength(6);
  });
});

describe('the vacuous verdict', () => {
  const cl2 = (names: string) => {
    const st = reg.semLogic('kleene-truth:st⁺');
    const m = reg.matrix('cl2');
    return {
      ...st,
      signature: signatureWithNames(st.signature, reg.namesDoc(names)),
      std: pairStd(leaf(m, [1], 'c'), leaf(m, [1], 'c')),
    };
  };

  it('is a verdict of an invalid kind, never a valid one, in every notion', () => {
    expect(VACUOUS.valid).toBe(false);
    expect(isVacuous(VACUOUS)).toBe(true);
    const liar = cl2('liar');
    for (const notion of [{ kind: 'local' }, { kind: 'global' }, { kind: 'global2' }, { kind: 'absGlobal', family: 'powerset' }] as const) {
      const v = check(liar, infOf(liar, '⇒ p'), notion);
      expect(v.valid).toBe(false);
      expect(isVacuous(v)).toBe(true);
    }
  });

  it('three-sided sequents and folds say it too', () => {
    const m = reg.matrix('vnc-p');
    const q = query('nc', 'iterated-liar');
    const sem = { ...q.logic.fold!, matrix: m };
    expect(sem.space).toEqual(FIX);
    // the table of ι has no solution on the diagonal
    const vs = [...spaceValuations(FIX, m, [], undefined, q.calc.signature)];
    expect(vs).toHaveLength(0);
  });

  it('whereValid propagates it: the row is not valid and carries the vacuous counter-model', () => {
    const reg2 = loadRegistry('logics');
    const nc = reg2.logic('nc');
    const q = query('nc', 'iterated-liar');
    // a copy of the compiled logic whose semantics is the diagonal one over the table of ι (a registry logic has no names)
    Object.assign(nc, { fold: { ...nc.fold!, matrix: reg2.matrix('vnc-p'), signature: q.calc.signature } });
    const obj = parseSequent('p ⇒ p', q.calc.signature, 'multiset');
    const row = whereValid(reg2, obj, { tags: ['dual'] }).find((r) => r.logicId === 'nc' && r.kind === 'semantic');
    expect(row).toBeDefined();
    expect(row?.outcome).toEqual(VACUOUS);
    expect('valid' in (row?.outcome ?? {}) && (row?.outcome as { valid: boolean }).valid).toBe(false);
  });
});

describe('fold.unit and the empty side', () => {
  const ncDoc = reg.logicDoc('nc');
  const withSem = (extra: Record<string, unknown>, drop: string[] = []): LogicDoc => {
    const sem = { ...ncDoc.semantics } as Record<string, unknown>;
    for (const k of drop) delete sem[k];
    return { ...ncDoc, id: 'nc-test', semantics: { ...sem, ...extra } } as LogicDoc;
  };

  it('the unit of the fold is the empty side: ⋀∅ is the maximum and ⋁∅ the minimum of the pairs', () => {
    const l = reg.logic('nc');
    expect(l.fold?.unitLeft).toBe(reg.matrix('nc-dual').domain.indexOf('(1,1)'));
    expect(l.fold?.unitRight).toBe(reg.matrix('nc-dual').domain.indexOf('(0,0)'));
    expect(l.fold?.emptyLeft).toBeUndefined();
  });

  it('an operation without unit is a compilation error', () => {
    expect(() => reg.compileDoc(withSem({ left_fold: 'neg', fold: 'neg' }))).toThrow(DefinitionError);
    expect(() => reg.compileDoc(withSem({ left_fold: 'neg', fold: 'neg' }))).toThrow(/has no unit/);
  });

  it('unit and empty are incompatible; unit needs the conditional reading', () => {
    expect(() => reg.compileDoc(withSem({ empty: 'top' }))).toThrow(/'unit' and 'empty' are incompatible/);
    expect(() =>
      reg.compileDoc(withSem({ unit: true, empty: undefined, conditions: undefined, imp: 'or', designated: ['(1,1)'] }, ['conditions'])),
    ).toThrow(DefinitionError);
  });

  it('without unit and without constants the default is still the unit of the operation', () => {
    const l = reg.compileDoc(withSem({ unit: undefined }));
    expect(l.fold?.unitLeft).toBeDefined();
  });
});

describe('the format: fixpoint, reading and truth in the definitions', () => {
  const base = (sem: string): string => `cqent: 1
kind: logic
id: fx-test
language: { connectives: [neg, and, or, imp], constants: [], predicates: [tr] }
sequent: { format: three-sided, context: set }
semantics:
${sem}
`;
  const compile = (text: string) => {
    const doc = parseDefinitions(text).find((d) => d.kind === 'logic') as LogicDoc;
    return reg.compileDoc(doc);
  };

  it('the readings of a three-sided semantics', () => {
    const l = compile(base(`  kind: three-sided
  reading: negated-conjunctive
  matrix: sk
  slots: { zero: ["0"], half: ["½"], one: ["1"] }
  valuations: { base: atoms, fixpoint: tr }`));
    expect(l.seqSem?.kind === 'three-sided' && l.seqSem.reading).toBe('negated-conjunctive');
    expect(l.seqSem?.space).toEqual(FIX);
    expect(() => parseDefinitions(base('  kind: three-sided\n  reading: nonsense\n  matrix: sk\n  slots: { zero: ["0"], half: ["½"], one: ["1"] }'))).toThrow(LoadError);
  });

  it('the fixpoint predicate has to be declared by the language and the matrix deterministic', () => {
    const noTr = base(`  kind: three-sided
  matrix: sk
  slots: { zero: ["0"], half: ["½"], one: ["1"] }
  valuations: { base: atoms, fixpoint: val }`);
    expect(() => compile(noTr)).toThrow(/names the predicate 'val'/);
    expect(() =>
      compile(base(`  kind: three-sided
  matrix: clun
  slots: { zero: ["f"], half: ["f"], one: ["t"] }
  valuations: { base: atoms, fixpoint: tr }`)),
    ).toThrow(/non-deterministic/);
  });

  it('three-sided, labelled and fold semantics take no space other than atoms', () => {
    expect(() =>
      compile(base(`  kind: three-sided
  matrix: sk
  slots: { zero: ["0"], half: ["½"], one: ["1"] }
  valuations: { base: legal }`)),
    ).toThrow(/only applies/);
  });
});

describe('truth: transparent in the families', () => {
  const kleene = reg.others.filter((d) => d.kind === 'semantic-base');
  const fam = (extra: Record<string, unknown>) =>
    ({ cqent: 1, kind: 'family', id: 'ft', generator: 'product', base: 'kleene', params: { X: ['ST'], scheme: ['strong'] }, standard: { std: '{X}', scheme: '{scheme}' }, truth: 'transparent', ...extra }) as never;

  it('adds the predicate and the fixpoint space to every generated logic', () => {
    const out = generateFamilies(reg, [...kleene, fam({})]);
    expect(out).toHaveLength(1);
    expect(out[0]?.space).toEqual(FIX);
    expect(out[0]?.signature.predicates.has('tr')).toBe(true);
    expect(out[0]?.name.en).toBe('ST⁺');
  });

  it('a hybrid standard (strong and weak) has no truth predicate (V17)', () => {
    expect(() =>
      generateFamilies(reg, [...kleene, fam({ standard: { prem: { std: 'ST', scheme: 'strong' }, conc: { std: 'ST', scheme: 'weak' } }, params: { X: ['ST'] } })]),
    ).toThrow(/needs a standard with one matrix/);
  });

  it('the schema accepts only `transparent`', () => {
    expect(() =>
      parseDefinitions('cqent: 1\nkind: family\nid: f\ngenerator: product\nbase: kleene\nparams: { X: [ST] }\nstandard: { std: "{X}", scheme: strong }\ntruth: opaque\n'),
    ).toThrow(LoadError);
  });
});

describe('the logics of P2.2 are registered with their sources and scopes', () => {
  const ids = ['ik', 'ikt', 'ikt-s', 'ikw-all', 'ikt-tf', 'st-t', 'st-3sk-t', 'k3t', 'lpt', 'r12-nc', 'nc', 'g3c-vncp', 'clnwtt'];

  it('every logic cites its source and says what it leaves out', () => {
    for (const id of ids) {
      const l = reg.logic(id);
      expect(l.sources.length, id).toBeGreaterThan(0);
      expect(l.scope?.fragment, id).toBeDefined();
    }
  });

  it('missing_sources: Zar14 in ikt-tf and Rosenblatt 2017 in nc', () => {
    expect(reg.logic('ikt-tf').scope?.missing_sources).toEqual(['Zar14']);
    expect(reg.logic('nc').scope?.missing_sources).toEqual(['Rosenblatt2017']);
  });

  it('ikw-atomic does not exist (V2: no source)', () => {
    expect(reg.hasLogic('ikw-atomic')).toBe(false);
  });

  it('r12-nc omits ∨ and ⊃ and says so', () => {
    expect(reg.logic('r12-nc').scope?.omitted?.join(' ')).toMatch(/∨/);
    expect(reg.logic('r12-nc').calculus.signature.connectives.has('or')).toBe(false);
  });
});
