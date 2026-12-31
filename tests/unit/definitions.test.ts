// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { describe, expect, it } from 'vitest';
import { DefinitionError } from '../../core/definitions/types';
import type { LogicDoc } from '../../core/definitions/types';
import { checkSequent0 } from '../../core/semantics/validity0';
import { LoadError, parseDefinitions, registryFromTexts } from '../../loader/load';
import { reg, seqOf } from '../helpers/registry';

const HEAD = 'cqent: 1\n';

describe('loader: validation against schema.json', () => {
  const bad = (yaml: string): string => {
    try {
      parseDefinitions(yaml, 'fixture.yaml');
    } catch (e) {
      expect(e).toBeInstanceOf(LoadError);
      return (e as Error).message;
    }
    throw new Error('expected a LoadError');
  };

  it('accepts every definition shipped in logics/', () => {
    expect(reg.logicIds()).toEqual(
      expect.arrayContaining(['lk', 'lj', 'st-lk', 'ts-lk', 'g3cp', 'g3ip']),
    );
  });

  it('rejects an unknown field and says which one', () => {
    const m = bad(`${HEAD}kind: logic\nid: x\nbogus: 1\n`);
    expect(m).toMatch(/fixture\.yaml, document 1/);
    expect(m).toMatch(/bogus/);
  });

  it('rejects a bad enum value, a bad switch and a missing required field', () => {
    expect(
      bad(`${HEAD}kind: logic\nid: x\nsequent: { format: two-sided, context: bag }\n`),
    ).toMatch(/context/);
    expect(bad(`${HEAD}kind: logic\nid: x\nswitches: { cut: maybe }\n`)).toMatch(/switches/);
    expect(bad(`${HEAD}kind: logic\n`)).toMatch(/id/);
  });

  it('rejects a fold-reading semantics that is not marked sound_only: true', () => {
    const m = bad(
      `${HEAD}kind: logic\nid: x\nsemantics: { kind: fold-reading, matrix: l3, left_fold: tensor, right_fold: par, imp: imp, empty_left: one, empty_right: bot, designated: ['1'], sound_only: false }\n`,
    );
    expect(m).toMatch(/sound_only/);
  });

  it('rejects unknown kinds, missing kinds, non-mappings and YAML syntax errors', () => {
    expect(bad(`${HEAD}kind: potato\n`)).toMatch(/kind/);
    expect(bad(`${HEAD}id: x\n`)).toMatch(/kind/);
    expect(bad('- 1\n- 2\n')).toMatch(/mapping/);
    expect(bad(`${HEAD}kind: logic\nid: [unclosed\n`)).toMatch(/YAML/);
  });

  it('reports the document number in a multi-document file', () => {
    const m = bad(`${HEAD}kind: logic\nid: ok\n---\n${HEAD}kind: logic\nid: bad\nfoo: 1\n`);
    expect(m).toMatch(/document 2/);
  });
});

describe('compile: switches select the rules', () => {
  const ids = (id: string): string[] => [...reg.logic(id).calculus.rules.keys()];

  it('LK has Id, Cut, W and C; ST drops Cut; TS drops Id; LJ drops CR', () => {
    expect(ids('lk')).toEqual(expect.arrayContaining(['id', 'cut_split', 'WL', 'WR', 'CL', 'CR']));
    expect(ids('st-lk')).not.toContain('cut_split');
    expect(ids('st-lk')).toContain('id');
    expect(ids('ts-lk')).not.toContain('id');
    expect(ids('ts-lk')).toContain('cut_split');
    expect(ids('lj')).not.toContain('CR');
    expect(ids('lj')).toContain('CL');
    expect(reg.logic('lj').calculus.format.maxRight).toBe(1);
  });

  it('drops rules whose connective is outside the language', () => {
    const l = reg.compileDoc({
      ...reg.logicDoc('lk'),
      id: 'lk-neg-only',
      extends: 'lk',
      language: { connectives: ['neg'], constants: [] },
      rules: [],
    });
    expect([...l.calculus.rules.keys()].some((r) => r.startsWith('and_'))).toBe(false);
    expect(l.calculus.rules.has('neg_L')).toBe(true);
  });

  it('inherits `extends` (maps merge, lists are replaced) and marks invertibility', () => {
    const lj = reg.logic('lj');
    expect(lj.calculus.rules.get('neg_L')?.invertible).toBeUndefined();
    expect(reg.logic('lk').calculus.rules.get('neg_L')?.invertible).toBe(true);
    expect(lj.sem).toBeUndefined();
    expect(reg.logic('lk').sem).toBeDefined();
  });

  it('bounded contraction instantiates A{n+1} with the bound', () => {
    const l = reg.compileDoc({
      ...reg.logicDoc('lk'),
      id: 'lk-bounded',
      extends: 'lk',
      switches: { contraction_left: { bound: 2 }, contraction_right: 'off' },
    });
    expect(l.calculus.rules.has('CLn')).toBe(true);
    expect(l.calculus.rules.has('CL')).toBe(false);
    const rule = l.calculus.rules.get('CLn');
    expect(rule?.conclusion).toMatchObject({
      fmt: 'two',
      left: [{ kind: 'copies', n: 2 }, { kind: 'cvar' }],
    });
  });

  const derive =
    (patch: Partial<LogicDoc>): (() => unknown) =>
    () =>
      reg.compileDoc({ ...reg.logicDoc('lk'), id: 'broken', extends: 'lk', ...patch });

  it('rejects inconsistent definitions with readable errors', () => {
    expect(derive({ switches: { exchange_left: 'on' } })).toThrow(/implicit/);
    expect(derive({ switches: { cut: 'on' } })).toThrow(DefinitionError);
    expect(derive({ language: { connectives: ['nope'] } })).toThrow(/unknown connective 'nope'/);
    expect(derive({ include: ['no-such-ruleset'] })).toThrow(/Unknown ruleset/);
    expect(derive({ extends: 'no-such-logic' })).toThrow(/Unknown logic/);
    expect(
      derive({
        semantics: {
          kind: 'standard',
          matrix: 'cl2',
          standard: { prem: { values: ['7'] }, conc: { values: ['1'] } },
        },
      }),
    ).toThrow(/value '7'/);
    expect(
      derive({
        rules: [
          { id: 'bad', role: 'axiom', label: { unicode: 'x', latex: 'x' }, conclusion: 'A ⇒ ∘' },
        ],
      }),
    ).toThrow(/rule 'bad'/);
  });

  it('rejects left-side switches in a one-sided logic', () => {
    const one = (switches: NonNullable<LogicDoc['switches']>): (() => unknown) => () =>
      reg.compileDoc({ ...reg.logicDoc('mall'), id: 'broken1', extends: 'mall', switches });
    expect(one({ weakening_left: 'on' })).toThrow(/one-sided logic has no left side/);
    expect(one({ contraction_left: { bound: 2 } })).toThrow(DefinitionError);
    expect(one({ exchange_right: 'on' })).toThrow(/implicit/);
    expect(one({ weakening_right: 'on' })).not.toThrow();
  });

  it('detects cyclic extends and duplicate ids', () => {
    const r = registryFromTexts({
      'a.yaml': `${HEAD}kind: logic\nid: a\nextends: b\n---\n${HEAD}kind: logic\nid: b\nextends: a\n`,
    });
    expect(() => r.logic('a')).toThrow(/Cyclic/);
    expect(() =>
      registryFromTexts({
        'a.yaml': `${HEAD}kind: logic\nid: a\n---\n${HEAD}kind: logic\nid: a\n`,
      }),
    ).toThrow(/Duplicate logic/);
  });

  it('a bad exchange value is rejected only with explicit contexts rules', () => {
    // sequences have explicit exchange: 'implicit' is invalid there
    expect(
      derive({
        sequent: { format: 'two-sided', context: 'sequence' },
        switches: { exchange_left: 'implicit' },
      }),
    ).toThrow(/explicit exchange/);
  });
});

describe('matrices and level-0 validity', () => {
  it('compiles the shipped matrices (row-major tables)', () => {
    const sk = reg.matrix('sk');
    expect(sk.domain).toEqual(['0', '½', '1']);
    const imp = sk.ops.get('imp');
    expect(imp).toMatchObject({ kind: 'det', arity: 2 });
    expect(imp?.out).toEqual([2, 2, 2, 1, 1, 2, 0, 1, 2]);
    expect(reg.matrix('l3').ops.get('imp')?.out).toEqual([2, 2, 2, 1, 2, 2, 0, 1, 2]);
    expect(reg.matrix('wk').ops.get('and')?.out).toEqual([0, 1, 0, 1, 1, 1, 0, 1, 2]);
  });

  it('compiles non-deterministic tables', () => {
    const r = registryFromTexts({
      'm.yaml': `${HEAD}kind: matrix\nid: nd\ndomain: ["0", "1"]\nnondeterministic: true\nops:\n  neg: [[1], [0, 1]]\n`,
    });
    expect(r.matrix('nd').ops.get('neg')).toEqual({ kind: 'nondet', arity: 1, out: [[1], [0, 1]] });
  });

  it('rejects a table of the wrong size or outside the domain', () => {
    const mk =
      (ops: string): (() => unknown) =>
      () =>
        registryFromTexts({
          'm.yaml': `${HEAD}kind: matrix\nid: bad\ndomain: ["0", "1"]\nops:\n  ${ops}\n`,
        }).matrix('bad');
    expect(mk('neg: [1, 0, 1]')).toThrow(/wrong size/);
    expect(mk('neg: [1, 5]')).toThrow(/outside the domain/);
  });

  it('enumerates valuations with the first atom varying slowest', () => {
    const s = seqOf('st-lk', 'p ∨ q ⇒ p');
    const v = checkSequent0(reg.logic('st-lk').sem!, s);
    expect(v.valid).toBe(false);
    if (!v.valid && v.counterexample.kind === 'valuation') {
      // first refuting valuation in enumeration order: p = 0, q = 2 (value 1)
      expect([...v.counterexample.v.entries()]).toEqual([
        ['p', 0],
        ['q', 2],
      ]);
    }
  });
});

describe('T5 additions to the format: encode, slots, labels and ids', () => {
  const bad = (yaml: string): string => {
    try {
      parseDefinitions(yaml, 'fixture.yaml');
    } catch (e) {
      return (e as Error).message;
    }
    throw new Error('expected a LoadError');
  };

  it('accepts ids that start with a digit (3sk) and the shipped three-sided and labelled logics', () => {
    expect(reg.logicIds()).toEqual(
      expect.arrayContaining(['3sk', 'st-3sk', 'g3sk', 'g3sk-omega', 's-plus-k3', 's-minus-lp']),
    );
    expect(reg.logic('3sk').seqSem?.kind).toBe('three-sided');
    expect(reg.logic('g3sk').seqSem?.kind).toBe('labelled');
    expect(reg.logic('3sk').sem).toBeUndefined();
  });

  it('validates the encode field', () => {
    expect(bad(`${HEAD}kind: logic\nid: x\nencode: { from: two-sided }\n`)).toMatch(/to/);
    expect(bad(`${HEAD}kind: logic\nid: x\nencode: { from: two-sided, to: three-sided, zero: [X] }\n`)).toMatch(/zero/);
    expect(bad(`${HEAD}kind: logic\nid: x\nencode: { from: meta, to: labelled, bogus: 1 }\n`)).toMatch(/bogus/);
    const doc = (encode: LogicDoc['encode']): LogicDoc => ({ ...reg.logicDoc('st-3sk'), id: 'x-enc', ...(encode ? { encode } : {}) });
    expect(() => reg.compileDoc(doc({ from: 'two-sided', to: 'three-sided', zero: ['L'] }))).toThrow(DefinitionError);
    expect(() => reg.compileDoc(doc({ from: 'two-sided', to: 'labelled', left: 's' }))).toThrow(/right/);
    expect(() => reg.compileDoc(doc({ from: 'meta', to: 'labelled' }))).toThrow(/label_from/);
    expect(() => reg.compileDoc(doc({ from: 'two-sided', to: 'three-sided', zero: ['L'], half: [], one: ['R'] }))).not.toThrow();
  });

  it('three-sided and labelled semantics need their tables', () => {
    expect(bad(`${HEAD}kind: logic\nid: x\nsemantics: { kind: three-sided, matrix: sk }\n`)).toMatch(/slots/);
    expect(bad(`${HEAD}kind: logic\nid: x\nsemantics: { kind: labelled, matrix: sk }\n`)).toMatch(/labels/);
    const doc = (semantics: NonNullable<LogicDoc['semantics']>): LogicDoc => ({ ...reg.logicDoc('3sk'), id: 'x-sem', semantics });
    expect(() => reg.compileDoc(doc({ kind: 'three-sided', matrix: 'sk', slots: { zero: ['9'], half: [], one: [] } }))).toThrow(/not in/);
  });

  it('the search refuses a goal of another format with a typed SequentFormatError', async () => {
    const { search, SequentFormatError } = await import('../../core/search/backward');
    const run = (): unknown => search(reg.logic('g3sk').calculus, seqOf('lk', 'p ⇒ p'));
    expect(run).toThrow(SequentFormatError);
    expect(run).toThrow(/labelled/);
    try {
      run();
    } catch (e) {
      expect(e).toBeInstanceOf(SequentFormatError);
      expect(e).toMatchObject({ expected: 'labelled', got: 'two' });
    }
  });

  it('rejects a logic that declares both complete: true and incomplete_source', () => {
    const search = (s: NonNullable<LogicDoc['search']>): (() => unknown) =>
      () => reg.compileDoc({ ...reg.logicDoc('lk'), id: 'broken2', extends: 'lk', search: s });
    expect(search({ complete: true, complete_source: 'src', incomplete_source: 'why not' })).toThrow(
      /incomplete_source/,
    );
    expect(search({ complete: false, incomplete_source: 'why not' })).not.toThrow();
    expect(search({ complete: true, complete_source: 'src' })).not.toThrow();
  });

  it('a rule using negAtom / literal / noComplementary needs atom_negation or a neg connective', () => {
    const rule = (when: string): NonNullable<LogicDoc['rules']> => [
      { id: 'r', role: 'axiom', label: { unicode: 'r', latex: 'r' }, conclusion: 'Γ ⇒ Δ', when: [when] },
    ];
    const derive =
      (patch: Partial<LogicDoc>): (() => unknown) =>
      () =>
        reg.compileDoc({ ...reg.logicDoc('lk'), id: 'broken', extends: 'lk', ...patch });
    const noNeg = (when: string): (() => unknown) =>
      derive({ language: { connectives: ['and', 'or'] }, rules: rule(when) });
    for (const w of ['each(Γ, literal)', 'each(Γ, negAtom)', 'noComplementary(Γ)']) {
      expect(noNeg(w)).toThrow(DefinitionError);
      expect(noNeg(w)).toThrow(/atom_negation/);
    }
    // wrapped in not(...) it is still detected; without those classes it compiles
    expect(noNeg('not(each(Γ, literal))')).toThrow(DefinitionError);
    expect(noNeg('each(Γ, atom)')).not.toThrow();
    // with a neg connective the same rules compile
    expect(derive({ rules: rule('each(Γ, literal)') })).not.toThrow();
    expect(derive({ rules: rule('noComplementary(Γ)') })).not.toThrow();
  });
});
