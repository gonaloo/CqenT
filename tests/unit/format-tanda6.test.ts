// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

/**
 * P6.0b (plan v1.1 R7.2, R9.5 and R12.3): compilation of first order, KLM and the ternary-frame
 * reading of bunches. Minimal documents in memory; one test per DefinitionError; the `fresh`
 * condition of every rule that declares it; and the `bn-*` rows of the table «¿en qué lógicas vale?».
 */
import { describe, expect, it } from 'vitest';
import { assume, infer, KernelError } from '../../core/kernel';
import type { Registry } from '../../core/definitions/registry';
import { DefinitionError } from '../../core/definitions/types';
import { whereValid } from '../../core/search/compare';
import type { Row } from '../../core/search/compare';
import { parseSequent } from '../../core/sequents/parse';
import { refuteFO } from '../../core/semantics/fo';
import { parseFormula } from '../../core/syntax/parse';
import { registryFromTexts } from '../../loader/load';
import { readDefinitionTexts } from '../../loader/fs';
import { reg as full } from '../helpers/registry';

const LIB = readDefinitionTexts('logics');
const BASE: Record<string, string> = Object.fromEntries(
  ['connectives.yaml', 'matrices/cl2.yaml', 'bunches.yaml', 'rulesets/bunch-res99.yaml'].map((k) => [
    k,
    LIB[k] as string,
  ]),
);

const regWith = (yaml: string): Registry =>
  registryFromTexts({ ...BASE, extra: `cqent: 1\n${yaml}` });

/** The message of the DefinitionError that compiling logic `m` raises. */
function defError(yaml: string): string {
  const r = regWith(yaml);
  try {
    r.logic('m');
  } catch (e) {
    expect(e).toBeInstanceOf(DefinitionError);
    return (e as Error).message;
  }
  throw new Error('the logic compiled');
}

const RULE = (id: string, concl: string, extra: string, premises = ''): string =>
  `  - { id: ${id}, role: ${premises === '' ? 'axiom' : 'operational'}, label: { unicode: "${id}", latex: "${id}" }, ${
    premises === '' ? '' : `premises: ["${premises}"], `
  }conclusion: "${concl}"${extra} }\n`;

type FOParts = { terms?: string; rules?: string; extra?: string; language?: string };

/** A minimal first-order logic. */
const fo = (p: FOParts = {}): string => `kind: logic
id: m
language:
  connectives: [neg, and, or, imp]
  quantifiers: [forall, exists]
${p.terms ?? ''}${p.language ?? ''}sequent: { format: two-sided, context: multiset }
rules:
${
  p.rules ??
  RULE('ax', 'C, Γ ⇒ Δ, C', ', when: ["is(C, atomic)"]') +
    RULE(
      'R_all',
      'Γ ⇒ Δ, ∀x A',
      ', connective: forall, invertible: true, when: ["fresh(y)"]',
      'Γ ⇒ Δ, A[y/x]',
    ) +
    RULE('L_ex', '∃x A, Γ ⇒ Δ', ', connective: exists, when: ["fresh(y)"]', 'A[y/x], Γ ⇒ Δ')
}${p.extra ?? ''}`;

const FO_SEM = `semantics:
  kind: fo
  matrix: cl2
  standard: { prem: { values: ["1"] }, conc: { values: ["1"] } }
  quantifiers: { forall: and, exists: or }
  max_domain: 2
  sound_only: true
  semantic_source: { ref: NvP01, where: "Def. 4.4.1" }
`;

describe('first order: compilation', () => {
  it('builds the signature with the default symbols, the rules and the refuter spec', () => {
    const l = regWith(fo({ extra: `${FO_SEM}search: { instances: { term_depth: 1, per_formula: 3 } }\n` })).logic('m');
    const sig = l.calculus.signature;
    expect(sig.connectives.get('forall')?.binder).toBe(true);
    expect([...sig.variables.names]).toEqual(['x', 'y', 'z', 'u', 'v', 'w']);
    expect(sig.variables.indexed).toBe(false);
    expect(sig.functions.get('a')).toBe(0);
    expect(sig.functions.get('g')).toBe(2);
    expect(sig.predicates.get('R')?.arity).toBe(2);
    expect(l.calculus.rules.get('R_all')?.invertible).toBe(true);
    expect(l.calculus.rules.get('L_ex')?.invertible).toBeUndefined();
    expect(l.search.instances).toEqual({ termDepth: 1, perFormula: 3 });
    expect(l.fo?.maxDomain).toBe(2);
    expect(l.fo?.quantifiers.get('exists')).toBe('or');
    expect(l.sem).toBeUndefined();
    const s = parseSequent('∃x P(x) ⇒ ∀x P(x)', sig, 'multiset');
    if (s.fmt !== 'two') throw new Error('two-sided');
    expect(refuteFO(s, { maxSize: 2 }).kind).toBe('counter');
  });

  it('declares its own symbols; `indexed: true` admits x1 and x′', () => {
    const l = regWith(
      fo({
        terms: '  terms: { variables: { names: [x, y], indexed: true }, constants: [c], predicates: { S: 1 } }\n',
      }),
    ).logic('m');
    const sig = l.calculus.signature;
    expect(() => parseFormula('∀x1 S(x1)', sig)).not.toThrow();
    expect(sig.functions.get('c')).toBe(0);
    expect(sig.predicates.has('P')).toBe(false);
  });

  it('`fresh` carries the id of its own rule and is checked against that conclusion', () => {
    const l = regWith(fo()).logic('m');
    const calc = l.calculus;
    for (const id of ['R_all', 'L_ex']) {
      expect(calc.rules.get(id)?.conditions).toEqual([{ kind: 'fresh', tvar: 'y', scope: id }]);
    }
    const S = (t: string) => parseSequent(t, calc.signature, 'multiset');
    const y = { kind: 'var', name: 'y' } as const;
    const all = parseFormula('∀x P(x)', calc.signature);
    const ex = parseFormula('∃x P(x)', calc.signature);
    const su = (ctx: Record<string, readonly string[]>) => ({
      f: new Map<string, ReturnType<typeof parseFormula> | typeof y>([
        ['y', y],
        ['A', parseFormula('P(x)', calc.signature)],
      ]),
      c: new Map(
        Object.entries(ctx).map(([k, v]) => [k, v.map((t) => parseFormula(t, calc.signature))]),
      ),
      l: new Map(),
      v: new Map([['x', 'x']]),
    });
    // R∀: y free in the context Γ
    expect(() =>
      infer(calc, 'R_all', su({ Γ: ['Q(y)'], Δ: [] }), [assume(calc, S('Q(y) ⇒ P(y)'))]),
    ).toThrow(KernelError);
    expect(infer(calc, 'R_all', su({ Γ: ['Q(z)'], Δ: [] }), [assume(calc, S('Q(z) ⇒ P(y)'))]).conclusion).toBeDefined();
    expect(all.kind).toBe('quant');
    // L∃: the same violation, in the other rule that declares `fresh(y)`
    expect(() =>
      infer(calc, 'L_ex', su({ Γ: [], Δ: ['Q(y)'] }), [assume(calc, S('P(y) ⇒ Q(y)'))]),
    ).toThrow(KernelError);
    expect(infer(calc, 'L_ex', su({ Γ: [], Δ: ['Q(z)'] }), [assume(calc, S('P(y) ⇒ Q(z)'))]).conclusion).toBeDefined();
    expect(ex.kind).toBe('quant');
  });

  it('derive.inverses skips the quantifier rules: their inverses would need the term', () => {
    const l = regWith(fo({ extra: 'derive: { inverses: all }\n' })).logic('m');
    expect([...l.calculus.rules.keys()].filter((id) => id.includes('_up'))).toEqual([]);
  });
});

describe('first order: errors', () => {
  it('(5) a formula metavariable spelled like a predicate or term symbol', () => {
    expect(defError(fo({ rules: RULE('ax', 'P, Γ ⇒ Δ, P', ', when: ["is(P, atomic)"]') }))).toContain(
      'predicate symbol',
    );
    expect(
      defError(fo({ terms: '  terms: { constants: [C] }\n', rules: RULE('ax', 'C, Γ ⇒ Δ, C', '') })),
    ).toContain('term symbol');
  });

  it('(7) a concrete quantified formula in a rule pattern', () => {
    expect(defError(fo({ rules: RULE('ax', '∀x P(x), Γ ⇒ Δ', '') }))).toContain('concrete quantified');
  });

  it('(8) a symbol spelled like tr / val or like a connective', () => {
    expect(defError(fo({ terms: '  terms: { predicates: { T: 1 } }\n' }))).toContain("predicate 'tr'");
    expect(defError(fo({ terms: '  terms: { predicates: { Val: 2 } }\n' }))).toContain("predicate 'val'");
    expect(defError(fo({ terms: '  terms: { constants: [exists] }\n' }))).toContain("connective 'exists'");
    expect(defError(fo({ language: '  predicates: [tr]\n' }))).toContain("cannot declare the predicate 'tr'");
  });

  it('quantifiers and connectives keep to their lists', () => {
    const misplaced = fo()
      .replace('[neg, and, or, imp]', '[neg, and, or, imp, exists]')
      .replace('[forall, exists]', '[forall]');
    expect(defError(misplaced)).toContain("goes in 'language.quantifiers'");
    expect(defError(fo().replace('[forall, exists]', '[forall, exists, top]'))).toContain('is not a quantifier');
  });
});

// ------------------------------------------------------------------ KLM

const klm = (semantics: string, arrow = '"|∼"'): string => `kind: logic
id: m
language: { connectives: [neg, and, or, imp] }
sequent: { format: two-sided, context: multiset, min_left: 1, max_left: 1, min_right: 1, max_right: 1, arrow: ${arrow} }
rules:
${RULE('lle', 'B |∼ C', ', when: ["valid(A ⇒ B)", "valid(B ⇒ A)"]', 'A |∼ C')}search: { strategy: none }
semantics:
${semantics}`;

const PREF = (system: string, kinds: string): string => `  kind: preferential
  matrix: cl2
  system: ${system}
  model_kinds: [${kinds}]
  sound_only: true
  semantic_source: { ref: KLM90, where: "Teor. 3" }
`;

describe('KLM: compilation', () => {
  it('preferential and monotone semantics, with valid(…) conditions', () => {
    const p = regWith(klm(PREF('p', 'preferential, preferential-simple'))).logic('m');
    expect(p.preferential).toMatchObject({
      modelKinds: ['preferential', 'preferential-simple'],
      maxStates: 4,
      maxAtoms: 3,
    });
    expect(p.calculus.rules.get('lle')?.conditions[0]?.kind).toBe('semValid');
    const m = regWith(
      klm('  kind: klm-monotone\n  matrix: cl2\n  exact: true\n  semantic_source: { ref: KLM90, where: "Cor. 4" }\n'),
    ).logic('m');
    expect(m.klmMonotone?.matrix.id).toBe('cl2');
  });

  it('rejects a class that is not a model of the system, a missing system and the wrong format', () => {
    expect(defError(klm(PREF('p', 'simple-cumulative')))).toContain('not allowed for the system');
    expect(defError(klm(PREF('cm', 'preferential')))).toContain('not allowed for the system');
    expect(() => regWith(klm(PREF('c', 'preferential').replace('  system: c\n', ''))).logic('m')).toThrow();
    const noArrow = klm(PREF('p', 'preferential'), '"⇒"').replace(/rules:\n.*\n/, '');
    expect(defError(noArrow)).toContain('two-sided');
  });
});

// ------------------------------------------------------------------ ternary

const bunch = (structural: string, connectives: string): string => `kind: logic
id: m
language:
  connectives: [imp, bn_fuse]
  struct_ops: [bn_zero, bn_semi]
sequent: { format: struct, holes: true, right_formula: true }
include: [bunch-ops]
search: { strategy: none }
semantics:
  kind: ternary
  structural: ${structural}
  connectives: ${connectives}
  sound_only: true
  semantic_source: { ref: Res99, where: "Teor. 11.20" }
`;

describe('ternary semantics', () => {
  it('compiles the syntax of the frames from the ids of the logic', () => {
    const l = regWith(bunch('{ seq: bn_semi, unit: bn_zero }', '{ imp: imp, fuse: bn_fuse }')).logic('m');
    expect(l.ternary?.syntax).toEqual({ seq: 'bn_semi', comma: '', unit: 'bn_zero', imp: 'imp', fuse: 'bn_fuse' });
  });

  it('(11) an id that the logic does not declare', () => {
    expect(defError(bunch('{ seq: bn_semi, comma: bn_comma, unit: bn_zero }', '{ imp: imp }'))).toContain(
      "'structural.comma' names 'bn_comma'",
    );
    expect(defError(bunch('{ seq: bn_semi, unit: bn_zero }', '{ and: and }'))).toContain(
      "'connectives.and' names 'and'",
    );
    expect(defError(bunch('{ seq: bn_zero, unit: bn_zero }', '{ imp: imp }'))).toContain('arity 2');
  });

  const bunchIds = full.logicIds().filter((id) => id.startsWith('bn-'));
  const rowsOf = (text: string): readonly Row[] => {
    const l = full.logic('bn-r');
    const goal = parseSequent(text, l.calculus.signature, l.calculus.format.ctx, undefined, {
      struct: true,
    });
    return whereValid(full, goal, { tags: ['bunch'] }).filter((r) => r.logicId.startsWith('bn-'));
  };

  it('every bn-* logic declares it', () => {
    expect(bunchIds).toHaveLength(13);
    for (const id of bunchIds) expect(full.logic(id).ternary, id).toBeDefined();
  });

  it('p ⇒ q and p ⇒ (p → q) → q are not derivable in bn-r, with a frame; p ⇒ p has none', () => {
    for (const text of ['p ⇒ q', 'p ⇒ (p → q) → q']) {
      const row = rowsOf(text).find((r) => r.logicId === 'bn-r');
      expect(row?.ternary?.point, text).toBeDefined();
      expect(row?.outcome).toMatchObject({ status: 'unknown', detail: 'no-search' });
    }
    const rows = rowsOf('p ⇒ p');
    expect(rows.length).toBe(13);
    for (const r of rows) {
      expect(r.ternary, r.logicId).toBeUndefined();
      expect('status' in r.outcome && r.outcome.status).toBe('unknown');
    }
  }, 60_000);

  it('a logic without the symbols of the sequent gives no frame', () => {
    const rows = rowsOf('p ⇒ ⊥');
    expect(rows.find((r) => r.logicId === 'bn-l')?.ternary).toBeUndefined();
    expect(rows.find((r) => r.logicId === 'bn-r')?.ternary).toBeDefined();
  }, 60_000);
});
