// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Results of the literature on the matrix logics of v1.1 (docs/fichas/matrices-varias.md): Sugihara
// chains, FDE, the q-matrices of Malinowski, the B3 of Bochvar and the external connectives of
// Szmuc and Ferguson, Lukasiewicz L_n, the refutation matrix of da Costa and LP of Priest. Only the
// facts marked [F] on the sheet live here; the reader's deductions [D] are in
// tests/derived/matrices.derived.test.ts. Pages are the printed ones. Facts the sources leave
// unverified or undefined are registered as `todo` (annex R1, point 8).

import { describe, expect } from 'vitest';
import { two } from '../../core/sequents/construct';
import { app, atom } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { atoms } from '../../core/syntax/formulas';
import { check } from '../../core/meta/validity';
import { fact, factTodo } from '../helpers/fact';
import {
  cmIn,
  designatedNames,
  foldCm,
  foldSatisfiedBy,
  foldValid,
  multisetsUpTo,
  opValue,
  refutedBy,
  reg,
  sameValues,
  validIn,
  valueIn,
} from '../helpers/matrices';
import { expectProved } from '../helpers/registry';
import { semOf } from '../helpers/nmatrix';
import { obj } from '../helpers/meta';

// ------------------------------------------------------------------ helpers

/** Check an operation table given row by row, with `order` the names of the rows and of the columns. */
function expectTable(matrix: string, op: string, order: readonly string[], rows: readonly (readonly string[])[]): void {
  rows.forEach((row, i) =>
    row.forEach((out, j) => {
      const [a, b] = [order[i] ?? '', order[j] ?? ''];
      expect(opValue(matrix, op, a, b), `${op}(${a}, ${b})`).toBe(out);
    }),
  );
}

function expectUnary(matrix: string, op: string, table: Readonly<Record<string, string>>): void {
  for (const [x, out] of Object.entries(table)) expect(opValue(matrix, op, x), `${op}(${x})`).toBe(out);
}

const CL = reg.semLogic('cl');
const M3 = semOf({ matrix: 'l3', prem: ['1'], conc: ['1'], id: 'test-m3' }); // the ordinary matrix M3 of Malinowski

/** Formula pools as ASTs: atoms, negations and the binary compounds of two atoms (depth 1). */
function pool1(names: readonly string[]): Formula[] {
  const as = names.map(atom);
  return [
    ...as,
    ...as.map((a) => app('neg', a)),
    ...as.flatMap((a) => as.flatMap((b) => [app('and', a, b), app('or', a, b)])),
  ];
}

/** The translation (.)ext of [SZMMD p. 15]: negation, conjunction and disjunction become external. */
function ext(f: Formula): Formula {
  if (f.kind !== 'app') return f;
  const args = f.args.map(ext);
  const op = f.op === 'neg' ? 'excl_neg' : f.op === 'and' ? 'ext_and' : f.op === 'or' ? 'ext_or' : f.op;
  return app(op, ...args);
}

const atomNames = (fs: readonly Formula[]): string[] => [...new Set(fs.flatMap((f) => [...atoms(f)]))].sort();

/** `left ⇒ right` valid in the logic `id`, for formulas given as ASTs. */
function validAst(id: string, left: readonly Formula[], right: readonly Formula[]): boolean {
  return check(reg.semLogic(id), two('set', left, right)).valid;
}

/** The inferences `Γ ⇒ φ` of a pool: Γ with at most `maxPremises` formulas and one conclusion. */
function inferences(pool: readonly Formula[], maxPremises: number): { gamma: Formula[]; phi: Formula }[] {
  const idx = multisetsUpTo(pool.map((_, i) => String(i)), maxPremises);
  return idx.flatMap((g) => pool.map((phi) => ({ gamma: g.map((i) => pool[Number(i)] as Formula), phi })));
}

const POOL2 = pool1(['p', 'q']);
const POOL3 = pool1(['p', 'q', 'r']);
const DISTINGUISHED = pool1(['p_d', 'q_d']);

// ------------------------------------------------------------------ Sugihara

describe('MAT-SUG: Sugihara chains (AB92 sec. 74.11)', () => {
  fact('MAT-SUG-01', 'AB92 sec. 74.11, pp. 469-470: tables of -> for S2 and S3; the designated values are the positive ones', () => {
    expectTable('sug2', 'imp', ['-2', '-1', '1', '2'], [
      ['2', '2', '2', '2'],
      ['-2', '1', '1', '2'],
      ['-2', '-1', '1', '2'],
      ['-2', '-2', '-2', '2'],
    ]);
    expectTable('sug3', 'imp', ['-3', '-2', '-1', '1', '2', '3'], [
      ['3', '3', '3', '3', '3', '3'],
      ['-3', '2', '2', '2', '2', '3'],
      ['-3', '-2', '1', '1', '2', '3'],
      ['-3', '-2', '-1', '1', '2', '3'],
      ['-3', '-2', '-2', '-2', '2', '3'],
      ['-3', '-3', '-3', '-3', '-3', '3'],
    ]);
    expect(designatedNames('sugihara-1')).toEqual(['1']);
    expect(designatedNames('sugihara-2')).toEqual(['1', '2']);
    expect(designatedNames('sugihara-3')).toEqual(['1', '2', '3']);
  });
});

// ------------------------------------------------------------------ FDE

const N4 = ['N', 'F', 'T', 'B'];

describe('MAT-FDE: FDE of Belnap with the corrected negation', () => {
  fact('MAT-FDE-01', 'Bel77 p. 14 (and, or); DR02 sec. 3.3 and AB92 p. 513 (negation: N and B are fixed)', () => {
    expectTable('fde', 'and', N4, [
      ['N', 'F', 'N', 'F'],
      ['F', 'F', 'F', 'F'],
      ['N', 'F', 'T', 'B'],
      ['F', 'F', 'B', 'B'],
    ]);
    expectTable('fde', 'or', N4, [
      ['N', 'N', 'T', 'T'],
      ['N', 'F', 'T', 'B'],
      ['T', 'T', 'T', 'T'],
      ['T', 'B', 'T', 'B'],
    ]);
    expectUnary('fde', 'neg', { N: 'N', F: 'T', T: 'F', B: 'B' });
  });

  fact('MAT-FDE-02', 'Bel77 p. 16, Obs. IV: A and not-A does not entail B (p = B, q in {N, F})', () => {
    expect(validIn('fde', 'p ∧ ¬p ⇒ q')).toBe(false);
    for (const q of ['N', 'F']) expect(refutedBy('fde', 'p ∧ ¬p ⇒ q', { p: 'B', q }), `q = ${q}`).toBe(true);
    const cm = cmIn('fde', 'p ∧ ¬p ⇒ q');
    expect(cm?.p).toBe('B');
    expect(['N', 'F']).toContain(cm?.q);
  });

  fact('MAT-FDE-03', 'Bel77 p. 16, Obs. IV: A does not entail B or not-B (p = T, q = N)', () => {
    expect(validIn('fde', 'p ⇒ q ∨ ¬q')).toBe(false);
    expect(refutedBy('fde', 'p ⇒ q ∨ ¬q', { p: 'T', q: 'N' })).toBe(true);
    expect(cmIn('fde', 'p ⇒ q ∨ ¬q')?.q).toBe('N');
  });

  // the principles of pp. 15-16, on a pool of 12 formulas over p and q
  const POOL = ['p', 'q', '¬p', '¬q', 'p ∧ q', 'p ∨ q', '¬p ∧ q', 'p ∧ ¬q', '¬p ∨ q', 'p ∨ ¬q', '¬(p ∧ q)', '¬(p ∨ q)'];
  const w = (a: string): string => `(${a})`;
  const ent = (a: string, b: string): boolean => validIn('fde', `${a} ⇒ ${b}`);
  const mutual = (a: string, b: string): boolean => ent(a, b) && ent(b, a);

  fact('MAT-FDE-07', 'Bel77 pp. 15-16: sharing, the rules for disjunction and conjunction, contraposition, transitivity, lattice and De Morgan laws', () => {
    for (const a of POOL) {
      // sharing: if some Ai is some Bj, the inference holds
      expect(validIn('fde', `${a}, p ⇒ ${a}, q`), `sharing ${a}`).toBe(true);
      for (const b of POOL) {
        // A ⊨ B iff ¬B ⊨ ¬A
        expect(ent(a, b), `contraposition ${a} / ${b}`).toBe(ent(`¬${w(b)}`, `¬${w(a)}`));
        // A ⊨ B iff A ≡ A ∧ B iff A ∨ B ≡ B
        expect(ent(a, b), `lattice ${a} / ${b}`).toBe(mutual(a, `${w(a)} ∧ ${w(b)}`));
        expect(ent(a, b), `lattice dual ${a} / ${b}`).toBe(mutual(`${w(a)} ∨ ${w(b)}`, b));
        for (const c of POOL) {
          // A ∨ B ⊨ C iff A ⊨ C and B ⊨ C;  A ⊨ B ∧ C iff A ⊨ B and A ⊨ C
          expect(ent(`${w(a)} ∨ ${w(b)}`, c), `∨ ${a} ${b} ${c}`).toBe(ent(a, c) && ent(b, c));
          expect(ent(a, `${w(b)} ∧ ${w(c)}`), `∧ ${a} ${b} ${c}`).toBe(ent(a, b) && ent(a, c));
          // transitivity
          if (ent(a, b) && ent(b, c)) expect(ent(a, c), `transitivity ${a} ${b} ${c}`).toBe(true);
        }
      }
    }
    // commutativity, associativity, distribution, double negation, De Morgan: mutual entailments
    const laws: [string, string][] = [
      ['p ∧ q', 'q ∧ p'],
      ['p ∨ q', 'q ∨ p'],
      ['p ∧ (q ∧ r)', '(p ∧ q) ∧ r'],
      ['p ∨ (q ∨ r)', '(p ∨ q) ∨ r'],
      ['p ∧ (q ∨ r)', '(p ∧ q) ∨ (p ∧ r)'],
      ['p ∨ (q ∧ r)', '(p ∨ q) ∧ (p ∨ r)'],
      ['¬¬p', 'p'],
      ['¬(p ∧ q)', '¬p ∨ ¬q'],
      ['¬(p ∨ q)', '¬p ∧ ¬q'],
    ];
    for (const [a, b] of laws) expect(mutual(a, b), `${a} / ${b}`).toBe(true);
  });
});
factTodo('MAT-FDE-09', 'DR02 p. 56 Theorem: FDE is the calculus R_fde (R_fde is not in the project)');

// ------------------------------------------------------------------ Malinowski

describe('MAT-M3, MAT-L4: q-matrices of Malinowski (Mal04)', () => {
  fact('MAT-M3-01', 'Mal04 p. 11: tables of L3 (the biconditional is read as (p -> q) and (q -> p))', () => {
    const O = ['0', '½', '1'];
    expectUnary('l3', 'neg', { '0': '1', '½': '½', '1': '0' });
    expectTable('l3', 'imp', O, [['1', '1', '1'], ['½', '1', '1'], ['0', '½', '1']]);
    expectTable('l3', 'or', O, [['0', '½', '1'], ['½', '½', '1'], ['1', '1', '1']]);
    expectTable('l3', 'and', O, [['0', '0', '0'], ['0', '½', '½'], ['0', '½', '1']]);
    const iff = [['1', '½', '0'], ['½', '1', '½'], ['0', '½', '1']];
    iff.forEach((row, i) =>
      row.forEach((out, j) =>
        expect(valueIn('l3-star', '(p → q) ∧ (q → p)', { p: O[i] ?? '', q: O[j] ?? '' })).toBe(out),
      ),
    );
  });

  fact('MAT-M3-02', 'Mal04 p. 11: with the ordinary matrix M3, {a, not-a} entails b', () => {
    expect(check(M3, obj(M3, 'p, ¬p ⇒ q')).valid).toBe(true);
  });

  fact('MAT-M3-03', 'Mal04 p. 11: with the q-matrix M3*, {p, not-p} does not entail q (p = q = 1/2; also p = 1/2, q = 0)', () => {
    expect(validIn('l3-star', 'p, ¬p ⇒ q')).toBe(false);
    expect(refutedBy('l3-star', 'p, ¬p ⇒ q', { p: '½', q: '½' })).toBe(true);
    expect(refutedBy('l3-star', 'p, ¬p ⇒ q', { p: '½', q: '0' })).toBe(true);
  });

  fact('MAT-M3-04', 'Mal04 p. 11: modus ponens is not a rule of M3*', () => {
    expect(validIn('l3-star', 'p, p → q ⇒ q')).toBe(false);
    for (const [p, q] of [['½', '0'], ['½', '½'], ['1', '½']] as const) {
      expect(refutedBy('l3-star', 'p, p → q ⇒ q', { p, q }), `p = ${p}, q = ${q}`).toBe(true);
    }
  });

  fact('MAT-M3-05', 'Mal04 sec. 3.1, p. 10: the content of M3* is the content of M3 (tautologies of L3)', () => {
    const pool = ['p', 'q', '¬p', '¬q', 'p → q', 'q → p', 'p ∨ q', 'p ∧ q', '¬p ∨ q', 'p → (q → p)', '(p → q) → p', 'p ∨ ¬p', 'p → p'];
    for (const f of pool) {
      expect(validIn('l3-star', `⇒ ${f}`), f).toBe(check(M3, obj(M3, `⇒ ${f}`)).valid);
    }
    expect(validIn('l3-star', '⇒ p → p')).toBe(true);
    expect(validIn('l3-star', '⇒ p ∨ ¬p')).toBe(false);
  });

  fact('MAT-L4-01', 'Mal04 p. 12: tables of the algebra L', () => {
    const O = ['1', '2', '3', '4'];
    expectUnary('l4', 'neg', { '1': '4', '2': '3', '3': '2', '4': '1' });
    expectUnary('l4', 'delta', { '1': '1', '2': '1', '3': '3', '4': '3' });
    expectUnary('l4', 'nabla', { '1': '1', '2': '2', '3': '1', '4': '2' });
    expectTable('l4', 'imp', O, [
      ['1', '2', '3', '4'],
      ['1', '1', '3', '3'],
      ['1', '2', '1', '2'],
      ['1', '1', '1', '1'],
    ]);
  });

  fact('MAT-L4-02', 'Mal04 sec. 4.1, p. 12: these formulas are in L', () => {
    for (const f of ['△(p → △p)', '△(△p → p)', '▽(p → ▽p)', '▽(▽p → p)', 'p → p', 'p → △p', 'p → ▽p']) {
      expect(validIn('l4', `⇒ ${f}`), f).toBe(true);
    }
  });

  fact('MAT-L4-03', 'Mal04 sec. 4.2, p. 12: delta p -> p and nabla p -> p are not in L', () => {
    expect(validIn('l4', '⇒ △p → p')).toBe(false);
    expect(validIn('l4', '⇒ ▽p → p')).toBe(false);
    // the counter-valuations of the sheet: delta p -> p fails at 2 and 4; nabla p -> p at 3 and 4
    for (const p of ['2', '4']) expect(refutedBy('l4', '⇒ △p → p', { p }), `△p → p at ${p}`).toBe(true);
    for (const p of ['3', '4']) expect(refutedBy('l4', '⇒ ▽p → p', { p }), `▽p → p at ${p}`).toBe(true);
    for (const p of ['1', '3']) expect(refutedBy('l4', '⇒ △p → p', { p }), `△p → p at ${p}`).toBe(false);
    for (const p of ['1', '2']) expect(refutedBy('l4', '⇒ ▽p → p', { p }), `▽p → p at ${p}`).toBe(false);
  });
});
factTodo('MAT-L4-07', 'Mal04 pp. 13-14, Defs. 4.5-4.8: W_Delta and W_Nabla are intensional q-consequences (relations of sec. 2, not a validity of a sequent)');

// ------------------------------------------------------------------ B3 of Bochvar

// the external connectives of [Boc81] (D4-D8, p. 92) in terms of Ⓣ and the internal ones
const T = (a: string): string => `Ⓣ(${a})`;
const andE = (a: string, b: string): string => `(${T(a)} ∧ ${T(b)})`; // D4: a ∧ b := ⊢a ∩ ⊢b
const orE = (a: string, b: string): string => `(${T(a)} ∨ ${T(b)})`; // D5: a ∨ b := ⊢a ∪ ⊢b
const impE = (a: string, b: string): string => `(${T(a)} ⊃ ${T(b)})`; // D6: a → b := ⊢a ⊃ ⊢b
const iffE = (a: string, b: string): string => `(${impE(a, b)} ∧ ${impE(b, a)})`; // D7: a ↔ b
const eqv = (a: string, b: string): string => `(${iffE(a, b)} ∧ ${iffE(`¬(${a})`, `¬(${b})`)})`; // D8: a ≡ b
const nonsense = (a: string): string => `(${a})↑`; // Bochvar's "a is meaningless" (D9)
const notTrue = (a: string): string => `∼(${a})`; // Bochvar's "a is not true" (D10)
const F = (a: string): string => `Ⓕ(${a})`; // Bochvar's external negation

const B3 = 'bochvar-ext';
const validB3 = (f: string): boolean => validIn(B3, `⇒ ${f}`);

describe('MAT-B3: B3 of Bochvar (Boc81)', () => {
  fact('MAT-B3-00', 'Boc81 pp. 91-93, tables 1-6: internal connectives and external operators', () => {
    const O = ['t', 'f', 'n'];
    expectUnary('wke', 'neg', { t: 'f', f: 't', n: 'n' });
    expectTable('wke', 'and', O, [['t', 'f', 'n'], ['f', 'f', 'n'], ['n', 'n', 'n']]); // ∩
    expectTable('wke', 'or', O, [['t', 't', 'n'], ['t', 'f', 'n'], ['n', 'n', 'n']]); // ∪
    expectTable('wke', 'imp', O, [['t', 'f', 'n'], ['t', 't', 'n'], ['n', 'n', 'n']]); // ⊃
    expectUnary('wke', 'ext_t', { t: 't', f: 'f', n: 'f' }); // ⊢
    expectUnary('wke', 'ext_f', { t: 'f', f: 't', n: 'f' }); // ⌐
    expectUnary('wke', 'meaningless', { t: 'f', f: 'f', n: 't' }); // ↓ of Boc81 (D9)
    expectUnary('wke', 'excl_neg', { t: 'f', f: 't', n: 't' }); // ā (D10)
  });

  fact('MAT-B3-01', 'Boc81 Thm. I, p. 94: no formula built with the internal connectives only is valid', () => {
    const fs = [
      'p ∨ ¬p', 'p ⊃ p', '¬(p ∧ ¬p)', 'p ⊃ (q ⊃ p)', '(p ⊃ q) ⊃ (¬q ⊃ ¬p)', '¬¬p ⊃ p', '(p ∧ q) ⊃ p', 'p ⊃ (p ∨ q)',
      '¬(p ∨ q) ⊃ (¬p ∧ ¬q)', '((p ⊃ q) ∧ (q ⊃ r)) ⊃ (p ⊃ r)',
    ];
    for (const f of fs) {
      expect(validB3(f), f).toBe(false);
      // every row with a value N gives N: the valuation that gives N to every atom refutes it
      const names = [...new Set(f.match(/[pqr]/g) ?? [])];
      expect(refutedBy(B3, `⇒ ${f}`, Object.fromEntries(names.map((n) => [n, 'n']))), f).toBe(true);
    }
  });

  fact('MAT-B3-02', 'Boc81 Thm. II, p. 95: no contradiction is valid (examples: a and not-true a, a ≡ F a, a ↔ not-true a take F in all three rows)', () => {
    const cs = [`(${T('a')} ∧ ${T(F('a'))})`, eqv('a', F('a')), iffE('a', notTrue('a'))];
    for (const c of cs) {
      expect(validB3(c), c).toBe(false);
      for (const a of ['t', 'f', 'n']) expect(valueIn(B3, c, { a }), `${c} at ${a}`).toBe('f');
    }
  });

  fact('MAT-B3-03', 'Boc81 Thm. V and (13)-(17), p. 97: classical equivalences hold with the external ≡ and →', () => {
    const fs = [
      eqv('a', '¬¬a'),
      eqv('¬(a ∧ b)', '(¬a ∨ ¬b)'),
      eqv('¬(a ∨ b)', '(¬a ∧ ¬b)'),
      eqv('¬(a ⊃ b)', '(a ∧ ¬b)'),
      impE('(a ⊃ ¬a)', '¬a'),
    ];
    for (const f of fs) expect(validB3(f), f).toBe(true);
  });

  fact('MAT-B3-04', 'Boc81 Thm. VI, formulas (1)-(12), p. 96: tautologies of the external logic', () => {
    const fs = [
      impE('a', '(a ∧ a)'), // (1)
      impE('(a ∧ b)', '(b ∧ a)'), // (2)
      impE(impE('a', 'b'), impE('(a ∧ c)', '(b ∧ c)')), // (3)
      impE(`(${impE('a', 'b')} ∧ ${impE('b', 'c')})`, impE('a', 'c')), // (4)
      impE('b', impE('a', 'b')), // (5)
      impE(`(a ∧ ${impE('a', 'b')})`, 'b'), // (6)
      impE('a', orE('a', 'b')), // (7)
      impE(orE('a', 'b'), orE('b', 'a')), // (8)
      impE(`(${impE('a', 'c')} ∧ ${impE('b', 'c')})`, impE(orE('a', 'b'), 'c')), // (9)
      impE(notTrue('a'), impE('a', 'b')), // (10)
      impE(`(${impE('a', 'b')} ∧ ${impE('a', notTrue('b'))})`, notTrue('a')), // (11)
      orE('a', notTrue('a')), // (12)
    ];
    fs.forEach((f, i) => expect(validB3(f), `(${i + 1}) ${f}`).toBe(true));
  });

  fact('MAT-B3-05', 'Boc81 (18)-(22), p. 97: the external connectives against the internal ones', () => {
    for (const f of [
      iffE('a', T('a')), // (18)
      iffE('¬a', F('a')), // (19)
      iffE('(a ∧ b)', andE('a', 'b')), // (20)
      impE('(a ∨ b)', orE('a', 'b')), // (21)
      impE('(a ⊃ b)', impE('a', 'b')), // (22)
    ]) {
      expect(validB3(f), f).toBe(true);
    }
  });

  fact('MAT-B3-06', 'Boc81 (23)-(25), p. 98: meaninglessness', () => {
    for (const f of [
      eqv(nonsense('a'), nonsense('¬a')), // (23)
      impE(nonsense('a'), F(F('a'))), // (24)
      impE(nonsense('a'), F(T('a'))), // (25)
    ]) {
      expect(validB3(f), f).toBe(true);
    }
  });

  fact('MAT-B3-07', 'Boc81 p. 98, formulas (31), (32), (35), (36) of the sheet (for the paradoxes): equivalences with a ≡ meaninglessness', () => {
    for (const f of [
      eqv(eqv('a', '¬a'), nonsense('a')),
      eqv(iffE('a', '¬a'), nonsense('a')),
      eqv(iffE('a', F('a')), nonsense('a')),
      eqv(eqv(T('a'), F('a')), nonsense('a')),
    ]) {
      expect(validB3(f), f).toBe(true);
    }
  });

  fact('MAT-B3-08', 'Boc81 p. 98, after (36): (a ≡ F a) ≡ meaningless(a) does not hold (a = N)', () => {
    const f = eqv(eqv('a', F('a')), nonsense('a'));
    expect(validB3(f)).toBe(false);
    expect(refutedBy(B3, `⇒ ${f}`, { a: 'n' })).toBe(true);
    expect(valueIn(B3, nonsense('a'), { a: 'n' })).toBe('t');
    expect(valueIn(B3, eqv('a', F('a')), { a: 'n' })).toBe('f');
  });

  fact('MAT-B3-09', 'Boc81 (39)-(43), p. 99', () => {
    for (const f of [
      impE('¬a', impE('a', 'b')), // (39)
      impE(F('a'), impE('a', 'b')), // (40)
      impE(nonsense('a'), impE('a', 'b')), // (41)
      impE(eqv('a', 'b'), eqv('¬a', '¬b')), // (42)
      impE(eqv('a', 'b'), eqv(nonsense('a'), nonsense('b'))), // (43)
    ]) {
      expect(validB3(f), f).toBe(true);
    }
  });

  fact('MAT-B3-11', 'Boc81 p. 92 D9 and p. 93 tables 5-6: meaningless(a) is T only for a = N; not-true(a) is F only for a = T', () => {
    for (const a of ['t', 'f', 'n']) {
      expect(valueIn(B3, nonsense('a'), { a }) === 't', `↓ at ${a}`).toBe(a === 'n');
      expect(valueIn(B3, notTrue('a'), { a }) === 'f', `ā at ${a}`).toBe(a === 't');
    }
  });
});
for (const n of ['(26)', '(27)', '(28)', '(29)', '(30)', '(33)', '(34)']) {
  factTodo(`MAT-B3-07/${n}`, `Boc81 p. 98, formula ${n}: not verified by the reader (parse of dots and bars in the image)`);
}

// ------------------------------------------------------------------ external connectives of Szmuc and Ferguson

describe('MAT-EXT: weak Kleene with external connectives (SZMMD)', () => {
  fact('MAT-EXT-01', 'SZMMD Fig. 2, p. 12: tables of the external connectives', () => {
    const O = ['t', 'n', 'f'];
    expectUnary('wke', 'ext_t', { t: 't', n: 'f', f: 'f' });
    expectUnary('wke', 'ext_f', { t: 'f', n: 'f', f: 't' });
    expectUnary('wke', 'meaningful', { t: 't', n: 'f', f: 't' });
    expectUnary('wke', 'meaningless', { t: 'f', n: 't', f: 'f' });
    expectUnary('wke', 'excl_neg', { t: 'f', n: 't', f: 't' });
    expectTable('wke', 'ext_and', O, [['t', 'f', 'f'], ['f', 'f', 'f'], ['f', 'f', 'f']]);
    expectTable('wke', 'ext_or', O, [['t', 't', 't'], ['t', 'f', 'f'], ['t', 'f', 'f']]);
  });

  fact('MAT-EXT-02', 'SZMMD pp. 12-14: p ⊓ q = Tp ∧ Tq, p ⊔ q = Tp ∨ Tq, ↑p = ¬(Tp ∨ Fp), ↓p = Tp ∨ Fp, ∼p = ¬Tp', () => {
    const id = 'bochvar-ext';
    expect(sameValues(id, 'p ⊓ q', 'Ⓣp ∧ Ⓣq')).toBe(true);
    expect(sameValues(id, 'p ⊔ q', 'Ⓣp ∨ Ⓣq')).toBe(true);
    expect(sameValues(id, 'p↑', '¬(Ⓣp ∨ Ⓕp)')).toBe(true);
    expect(sameValues(id, 'p↓', 'Ⓣp ∨ Ⓕp')).toBe(true);
    expect(sameValues(id, '∼p', '¬Ⓣp')).toBe(true);
  });

  fact('MAT-EXT-03', 'SZMMD Obs. 1, p. 8: Kw3 has no tautologies (p ∨ not-p fails at p = n)', () => {
    expect(validIn('kw3', '⇒ p ∨ ¬p')).toBe(false);
    expect(refutedBy('kw3', '⇒ p ∨ ¬p', { p: 'n' })).toBe(true);
    // weak Kleene is infectious: the valuation that gives n to every atom refutes every formula of a pool
    for (const f of [...POOL3, ...POOL3.map((g) => app('neg', g)), ...POOL3.map((g) => app('and', g, g))]) {
      expect(validAst('kw3', [], [f]), JSON.stringify(f)).toBe(false);
    }
  });

  fact('MAT-EXT-04', 'SZMMD Obs. 2, p. 9: PWK has the same tautologies as CL', () => {
    for (const f of [...POOL3, ...POOL3.map((g) => app('neg', g)), app('or', atom('p'), app('neg', atom('p')))]) {
      expect(validAst('pwk', [], [f]), JSON.stringify(f)).toBe(check(CL, two('set', [], [f])).valid);
    }
  });

  fact('MAT-EXT-07', 'SZMMD Obs. 3, p. 15: (Γ)ext |= (φ)ext in the external logic of Bochvar iff Γ |= φ in CL', () => {
    let valid = 0;
    for (const { gamma, phi } of inferences(POOL3, 1)) {
      const inCL = validAst('cl', gamma, [phi]);
      if (inCL) valid++;
      expect(validAst('bochvar-ext', gamma.map(ext), [ext(phi)]), JSON.stringify([gamma, phi])).toBe(inCL);
    }
    expect(valid).toBeGreaterThan(20);
  });

  fact('MAT-EXT-08', 'SZMMD Obs. 4, p. 15: p1↓, ..., pn↓, Γ |= φ in C iff Γ |= φ in CL', () => {
    for (const { gamma, phi } of inferences(POOL2, 2)) {
      const names = atomNames([...gamma, phi]);
      const guards = names.map((n) => app('meaningful', atom(n)));
      expect(validAst('halden-ext', [...guards, ...gamma], [phi]), JSON.stringify([gamma, phi])).toBe(validAst('cl', gamma, [phi]));
    }
  });

  fact('MAT-EXT-09', 'SZMMD Obs. 5, p. 18: for formulas with distinguished variables, Γ |= φ in S0 iff Γ |= φ in CL', () => {
    for (const { gamma, phi } of inferences(DISTINGUISHED, 2)) {
      expect(validAst('s0', gamma, [phi]), JSON.stringify([gamma, phi])).toBe(validAst('cl', gamma, [phi]));
    }
  });

  fact('MAT-EXT-10', 'SZMMD Thm. 6, p. 21: wST has the same valid inferences as CL', () => {
    let rejected = 0;
    for (const { gamma, phi } of inferences(POOL2, 2)) {
      const inCL = validAst('cl', gamma, [phi]);
      if (!inCL) rejected++;
      expect(validAst('wst', gamma, [phi]), JSON.stringify([gamma, phi])).toBe(inCL);
    }
    expect(rejected).toBeGreaterThan(20);
  });

  fact('MAT-EXT-11', 'SZMMD Obs. 7, p. 22: wST has the same tautologies as CL (p, not-p |= q and |= p ∨ not-p are valid)', () => {
    expect(validIn('wst', 'p, ¬p ⇒ q')).toBe(true);
    expect(validIn('wst', '⇒ p ∨ ¬p')).toBe(true);
    for (const f of POOL3) expect(validAst('wst', [], [f]), JSON.stringify(f)).toBe(validAst('cl', [], [f]));
  });

  fact('MAT-EXT-12', 'SZMMD Thm. 8, p. 24: (Γ)ext |= (φ)ext in wSTE iff Γ |= φ in wST', () => {
    for (const { gamma, phi } of inferences(POOL2, 2)) {
      expect(validAst('wste', gamma.map(ext), [ext(phi)]), JSON.stringify([gamma, phi])).toBe(validAst('wst', gamma, [phi]));
    }
  });

  fact('MAT-EXT-13', 'SZMMD Thm. 9, p. 24: p1↓, ..., pn↓, Γ |= φ in wSTE iff Γ |= φ in wST', () => {
    for (const { gamma, phi } of inferences(POOL2, 2)) {
      const guards = atomNames([...gamma, phi]).map((n) => app('meaningful', atom(n)));
      expect(validAst('wste', [...guards, ...gamma], [phi]), JSON.stringify([gamma, phi])).toBe(validAst('wst', gamma, [phi]));
    }
  });

  fact('MAT-EXT-14', 'SZMMD Thm. 10, p. 25: Γ |= φ in wST iff Γ |= φ in S0, for formulas with distinguished variables', () => {
    const a = inferences(POOL2, 2);
    const b = inferences(DISTINGUISHED, 2);
    expect(b).toHaveLength(a.length);
    a.forEach((x, i) => {
      const y = b[i];
      if (y === undefined) throw new Error('pools differ');
      expect(validAst('s0', y.gamma, [y.phi]), JSON.stringify([x.gamma, x.phi])).toBe(validAst('wst', x.gamma, [x.phi]));
    });
  });
});

// ------------------------------------------------------------------ Lukasiewicz L_n

describe('MAT-LN: Lukasiewicz L_n (TB25 sec. 5.3.1.1)', () => {
  fact('MAT-LN-00', 'TB25 p. 189: v(¬a) = 1-v(a), min, max, a→b = min(1-a+b, 1), a⊃b = max(1-a, b), a∘b = max(a+b-1, 0), a+b = min(a+b, 1) (the generated matrices)', () => {
    for (const [id, m] of [['l3', 2], ['ln4', 3], ['ln5', 4]] as const) {
      const dom = reg.matrix(id).domain;
      const name = (k: number): string => dom[k] ?? '?';
      for (let a = 0; a <= m; a++) {
        expect(opValue(id, 'neg', name(a)), `${id} neg ${a}`).toBe(name(m - a));
        for (let b = 0; b <= m; b++) {
          const at = `${id} ${a},${b}`;
          expect(opValue(id, 'and', name(a), name(b)), `and ${at}`).toBe(name(Math.min(a, b)));
          expect(opValue(id, 'or', name(a), name(b)), `or ${at}`).toBe(name(Math.max(a, b)));
          expect(opValue(id, 'imp', name(a), name(b)), `imp ${at}`).toBe(name(Math.min(m - a + b, m)));
          expect(opValue(id, 'aimp', name(a), name(b)), `aimp ${at}`).toBe(name(Math.max(m - a, b)));
          expect(opValue(id, 'tensor', name(a), name(b)), `tensor ${at}`).toBe(name(Math.max(a + b - m, 0)));
          expect(opValue(id, 'par', name(a), name(b)), `par ${at}`).toBe(name(Math.min(a + b, m)));
        }
      }
    }
  });

  fact('MAT-LN-01', 'TB25 p. 188: ⇒ (p → (p → q)) → (p → q) is not valid in L3 (p = 1/2, q = 0)', () => {
    const s = '⇒ (p → (p → q)) → (p → q)';
    expect(foldValid('ln3', s)).toBe(false);
    expect(foldSatisfiedBy('ln3', s, { p: '½', q: '0' })).toBe(false);
    expect(foldCm('ln3', s)).toEqual({ p: '½', q: '0' });
  });

  fact('MAT-LN-02', 'TB25 p. 188: ⇒ (p → (p → (p → q))) → (p → (p → q)) is not valid in L4 (p = 2/3, q = 0)', () => {
    const s = '⇒ (p → (p → (p → q))) → (p → (p → q))';
    expect(foldValid('ln4', s)).toBe(false);
    expect(foldSatisfiedBy('ln4', s, { p: '2/3', q: '0' })).toBe(false);
  });

  // the five axioms of L3, as sequents of the Def. 5.3.1 (the squares are a ⊗ a, the doubles a ⅋ a)
  const D = (a: string): string => `((${a} ∧ ¬${a}) ⅋ (${a} ∧ ¬${a}))`; // 2(a ∧ ¬a)
  const S = (a: string): string => `(${a} ⊗ ${a})`;
  const AB = '(p ∨ q)';
  const DOUBLE_OR = `(((${AB}) ∧ ¬(${AB})) ⅋ ((${AB}) ∧ ¬(${AB})))`;
  const PLUS = '(p ⅋ q)';
  const DOUBLE_PLUS = `((${PLUS} ∧ ¬${PLUS}) ⅋ (${PLUS} ∧ ¬${PLUS}))`;
  const AXIOMS: readonly (readonly [string, string])[] = [
    ['(a)', `${D('p')} ∧ ${S('¬q')} ⇒ ${DOUBLE_OR}`],
    ['(b)', `${D('p')} ∧ ${D('q')} ⇒ ${DOUBLE_OR}`],
    ['(c)', `${D('p')} ⊗ ${S('¬q')} ⇒ ${DOUBLE_PLUS}`],
    ['(d)', `${D('p')} ⊗ ${D('q')} ⇒ p ⅋ q`],
    ['(e)', `⇒ (${S('p')} ∨ ${S(D('p'))}) ∨ ${S('¬p')}`],
  ];

  fact('MAT-LN-04', 'TB25 p. 188: the axioms (a)-(e) are valid in L3, and they are the axioms of the registered calculus', () => {
    for (const [name, s] of AXIOMS) {
      expect(foldValid('ln3', s), `axiom ${name}`).toBe(true);
      expectProved('ln3', s); // the rule instance is accepted by the kernel
    }
  });
});
factTodo('MAT-LN-06', 'TB25 p. 189: Cut is not eliminable in the calculus of L_n (non-derivability without Cut is not decidable here)');
factTodo('MAT-LN-08', 'TB25 p. 189: L_n admits no transparent truth predicate (needs T)');

// ------------------------------------------------------------------ da Costa

describe('MAT-DC: refutation matrix of da Costa for C1 (dC74 Thm. 2)', () => {
  // [id, schema, counter-valuation (A, B)]: values of the matrix {1, 2} designated
  const CASES: readonly (readonly [string, string, Record<string, string>])[] = [
    ['MAT-DC-01', '¬p ⊃ (p ⊃ q)', { p: '2', q: '3' }],
    ['MAT-DC-02', '¬p ⊃ (p ⊃ ¬q)', { p: '2', q: '1' }],
    ['MAT-DC-03', 'p ⊃ (¬p ⊃ q)', { p: '2', q: '3' }],
    ['MAT-DC-04', 'p ⊃ (¬p ⊃ ¬q)', { p: '2', q: '1' }],
    ['MAT-DC-05', 'p ∧ ¬p ⊃ q', { p: '2', q: '3' }],
    ['MAT-DC-06', 'p ∧ ¬p ⊃ ¬q', { p: '2', q: '1' }],
    ['MAT-DC-07', '(p ⊃ q) ⊃ ((p ⊃ ¬q) ⊃ ¬p)', { p: '1', q: '2' }],
    ['MAT-DC-08', 'p ⊃ ¬¬p', { p: '2' }],
    ['MAT-DC-11', '¬(p ∧ ¬p)', { p: '2' }],
    ['MAT-DC-12', '(p ∨ q) ∧ ¬p ⊃ q', { p: '2', q: '3' }],
    ['MAT-DC-13', 'p ∨ q ⊃ (¬p ⊃ q)', { p: '2', q: '3' }],
    ['MAT-DC-14', '(p ⊃ q) ⊃ (¬q ⊃ ¬p)', { p: '1', q: '2' }],
  ];
  for (const [id, schema, cm] of CASES) {
    fact(id, `dC74 Thm. 2, p. 499: ${schema} is refuted by the matrix`, () => {
      expect(validIn('c1-matrix', `⇒ ${schema}`)).toBe(false);
      expect(refutedBy('c1-matrix', `⇒ ${schema}`, cm)).toBe(true);
    });
  }
});
for (const id of ['MAT-DC-09', 'MAT-DC-10', 'MAT-DC-15']) {
  factTodo(id, 'dC74 Thm. 2, p. 499: the schema uses the equivalence ∼, which the pages read do not define');
}

// ------------------------------------------------------------------ Priest

describe('MAT-LP: LP of Priest with → and ↔ (Pri79)', () => {
  const LP = 'kleene-basic:lp';
  // t = 1, p = 1/2, f = 0
  const V: Readonly<Record<string, string>> = { t: '1', p: '½', f: '0' };
  const vn = (x: string): string => V[x] ?? '';
  const ord = ['t', 'p', 'f'];

  fact('MAT-LP-01', 'Pri79 III.5-III.7, pp. 226-227: tables of ¬, ∧, ∨, → and ↔', () => {
    expect(['t', 'p', 'f'].map((x) => valueIn(LP, '¬a', { a: vn(x) }))).toEqual(['f', 'p', 't'].map(vn));
    const tbl = (f: string, rows: readonly string[][]): void =>
      rows.forEach((row, i) =>
        row.forEach((out, j) =>
          expect(valueIn(LP, f, { a: vn(ord[i] ?? ''), b: vn(ord[j] ?? '') }), `${f} ${ord[i]},${ord[j]}`).toBe(vn(out)),
        ),
      );
    tbl('a ∧ b', [['t', 'p', 'f'], ['p', 'p', 'f'], ['f', 'f', 'f']]);
    tbl('a ∨ b', [['t', 't', 't'], ['t', 'p', 'p'], ['t', 'p', 'f']]);
    tbl('a → b', [['t', 'p', 'f'], ['t', 'p', 'p'], ['t', 't', 't']]);
    tbl('(a → b) ∧ (b → a)', [['t', 'p', 'f'], ['p', 'p', 'p'], ['f', 'p', 't']]);
  });

  fact('MAT-LP-02', 'Pri79 III.8, p. 228: the tautologies of LP are those of CL (p ∨ not-p, not-(p ∧ not-p), p → p)', () => {
    for (const f of ['p ∨ ¬p', '¬(p ∧ ¬p)', 'p → p']) expect(validIn(LP, `⇒ ${f}`), f).toBe(true);
  });

  fact('MAT-LP-03', 'Pri79 III.9, p. 228: the valid inferences', () => {
    const valid = [
      'p ⇒ p ∨ q', 'p, q ⇒ p ∧ q', 'p → q ⇒ ¬q → ¬p', 'p → (q → r) ⇒ q → (p → r)', 'p ⇒ q → p',
      '¬p, ¬q ⇒ ¬(p ∨ q)', '¬p → ¬q ⇒ q → p', '¬(p ∨ q) ⇒ ¬p', 'p ⇒ ¬¬p', '¬¬p ⇒ p', '¬p ⇒ ¬(p ∧ q)',
      '¬(p → q) ⇒ p', 'p ∧ q ⇒ p', 'p, ¬q ⇒ ¬(p → q)', 'p → q ⇒ p ∧ r → q ∧ r', '¬p ⇒ p → q',
      'p → (p → q) ⇒ p → q', 'p → ¬p ⇒ ¬p',
    ];
    for (const s of valid) expect(validIn(LP, s), s).toBe(true);
  });

  fact('MAT-LP-04', 'Pri79 III.9, p. 228: the invalid inferences, with their counter-valuations', () => {
    const invalid: readonly (readonly [string, Record<string, string>])[] = [
      ['p ∧ ¬p ⇒ q', { p: '½', q: '0' }],
      ['p → q, q → r ⇒ p → r', { p: '1', q: '½', r: '0' }],
      ['p, ¬p ∨ q ⇒ q', { p: '½', q: '0' }],
      ['p, p → q ⇒ q', { p: '½', q: '0' }],
      ['p → q, ¬q ⇒ ¬p', { p: '1', q: '½' }],
      ['(p → q) ∧ ¬q ⇒ ¬p', { p: '1', q: '½' }],
    ];
    for (const [s, cm] of invalid) {
      expect(validIn(LP, s), s).toBe(false);
      expect(refutedBy(LP, s, cm), s).toBe(true);
    }
  });

  fact('MAT-LP-05', 'Pri79 III.10, p. 229: without shared variables, A does not entail B when B can be false', () => {
    expect(validIn(LP, 'p ⇒ q')).toBe(false);
    expect(validIn(LP, 'p ∨ q ⇒ r')).toBe(false);
    expect(refutedBy(LP, 'p ⇒ q', { p: '½', q: '0' })).toBe(true); // every variable of A at p
  });

  fact('MAT-LP-06', 'Pri79 III.11, p. 229: if A1, ..., An |= B then A1, ..., An-1 |= An → B', () => {
    const pool = ['p', 'q', '¬p', 'p ∧ q', 'p ∨ q', 'p → q', '¬p ∨ q', '¬(p ∧ q)'];
    let hits = 0;
    for (const a of pool) {
      for (const b of pool) {
        if (validIn(LP, `${a} ⇒ ${b}`)) {
          hits++;
          expect(validIn(LP, `⇒ (${a}) → (${b})`), `${a} / ${b}`).toBe(true);
        }
        for (const c of pool) {
          if (validIn(LP, `${a}, ${b} ⇒ ${c}`)) {
            expect(validIn(LP, `${a} ⇒ (${b}) → (${c})`), `${a}, ${b} / ${c}`).toBe(true);
          }
        }
      }
    }
    expect(hits).toBeGreaterThan(5);
  });
});
