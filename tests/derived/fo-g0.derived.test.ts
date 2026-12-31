// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Results of the reader on first-order G0c, G0i and LPQ (docs/fichas/primer-orden.md, [D], and the
// properties of the three new logics). FO-G0C-05 is not in the source: G3c is built here in memory
// (NvP01 p. 67) and compared with G0c on a small pool; no equivalence is declared.

import { describe, expect } from 'vitest';
import { infer, Proof } from '../../core/kernel';
import { ruleCandidates } from '../../core/rules/match';
import type { RuleSchema } from '../../core/rules/types';
import { search, searchLogic } from '../../core/search/backward';
import { refuteFO } from '../../core/semantics/fo';
import { fnTerm, varTerm } from '../../core/syntax/formula';
import { mkCalculus, mkRule } from '../helpers/calc';
import { derived } from '../helpers/fact';
import { expectProofOf, goalOf, readingOf, step, twoOf } from '../helpers/fo-g0';
import { reg, runCalc } from '../helpers/registry';

const G0C = reg.logic('fo-g0c');
const G0I = reg.logic('fo-g0i');
const sig = G0C.calculus.signature;

const rule = (id: string, conclusion: string, premises: string[] = [], when: string[] = []): RuleSchema => ({
  ...mkRule(sig, { id, conclusion, premises, when }),
  invertible: id !== 'L∀' && id !== 'R∃',
});

const G3C = mkCalculus('fo-g3c-pool', sig, G0C.calculus.format, [
  rule('ax', 'C, Γ ⇒ Δ, C', [], ['is(C, atomic)']),
  rule('L⊥', '⊥, Γ ⇒ Δ'),
  rule('L∧', 'A ∧ B, Γ ⇒ Δ', ['A, B, Γ ⇒ Δ']),
  rule('R∧', 'Γ ⇒ Δ, A ∧ B', ['Γ ⇒ Δ, A', 'Γ ⇒ Δ, B']),
  rule('L∨', 'A ∨ B, Γ ⇒ Δ', ['A, Γ ⇒ Δ', 'B, Γ ⇒ Δ']),
  rule('R∨', 'Γ ⇒ Δ, A ∨ B', ['Γ ⇒ Δ, A, B']),
  rule('L⊃', 'A ⊃ B, Γ ⇒ Δ', ['Γ ⇒ Δ, A', 'B, Γ ⇒ Δ']),
  rule('R⊃', 'Γ ⇒ Δ, A ⊃ B', ['A, Γ ⇒ Δ, B']),
  rule('L∀', '∀x A, Γ ⇒ Δ', ['A[t/x], ∀x A, Γ ⇒ Δ']),
  rule('R∀', 'Γ ⇒ Δ, ∀x A', ['Γ ⇒ Δ, A[y/x]'], ['fresh(y)']),
  rule('L∃', '∃x A, Γ ⇒ Δ', ['A[y/x], Γ ⇒ Δ'], ['fresh(y)']),
  rule('R∃', 'Γ ⇒ Δ, ∃x A', ['Γ ⇒ Δ, ∃x A, A[t/x]']),
]);

const g3 = (text: string) =>
  search(G3C, goalOf('fo-g0c', text), { maxDepth: 12, contractionBudget: 1, complete: false });

describe('FO-G0C-05: G0c and G3c on a small pool', () => {
  const derivable = [
    '∀x P(x) ⇒ ∃x P(x)',
    '∀x P(x) ⇒ P(a)',
    'P(a) ⇒ ∃x P(x)',
    '∀x (P(x) ∧ Q(x)) ⇒ ∀x P(x)',
    '∃x P(x) ⇒ ∃x (P(x) ∨ Q(x))',
    '⇒ ∀x (P(x) ⊃ P(x))',
  ];
  const refutable = [
    '∃x P(x) ⇒ ∀x P(x)',
    '∀x ∃y R(x, y) ⇒ ∃y ∀x R(x, y)',
    '∀x (P(x) ∨ Q(x)) ⇒ ∀x P(x) ∨ ∀x Q(x)',
    '⇒ ⊥',
  ];

  derived('FO-G0C-05 (derivables)', 'NvP01 §4.1 and §5.1, lectura [D]: both find a proof', () => {
    for (const s of derivable) {
      for (const r of [g3(s), searchLogic(reg, 'fo-g0c', goalOf('fo-g0c', s))]) {
        expect(r.status, s).toBe('proved');
        if (r.status === 'proved') expect(Proof.isProof(r.proof)).toBe(true);
      }
    }
  });

  derived('FO-G0C-05 (no derivables)', 'NvP01 Thm. 4.4.3, lectura [D]: a finite countermodel', () => {
    for (const s of refutable) {
      expect(refuteFO(twoOf('fo-g0c', s), { maxSize: 2, reading: readingOf('fo-g0c') }).kind, s).toBe(
        'counter',
      );
      expect(g3(s).status, s).not.toBe('proved');
      expect(searchLogic(reg, 'fo-g0c', goalOf('fo-g0c', s), { maxDepth: 6 }).status, s).not.toBe(
        'proved',
      );
    }
  }, 180_000);
});

describe('contraction and the eigenvariable condition in G0', () => {
  derived('FO-D-G0-01', 'ficha [D]: without RC the search finds no drinker proof (no proof of non-derivability)', () => {
    const noRC = reg.compileDoc({
      ...reg.logicDoc('fo-g0c'),
      switches: { ...reg.logicDoc('fo-g0c').switches, contraction_right: 'off' },
    });
    expect(noRC.calculus.rules.has('CR')).toBe(false);
    expect(runCalc(noRC, '⇒ ∃x (P(x) ⊃ ∀y P(y))', { maxDepth: 8 }).status).not.toBe('proved');
  });

  derived('FO-D-G0-02', 'NvP01 pp. 89 and 96: the variable of R∀ is not free in the conclusion', () => {
    const ax = step(G0C.calculus, 'id', 'P(u) ⇒ P(u)', []);
    const rl = G0C.calculus.rules.get('R_all');
    if (rl === undefined) throw new Error('no R_all');
    const goal = goalOf('fo-g0c', 'P(u) ⇒ ∀x P(x)');
    const candidates = [...ruleCandidates(G0C.calculus, rl, goal)];
    expect(candidates.length).toBeGreaterThan(0);
    for (const c of candidates) {
      const sb = { ...c.subst, f: new Map([...c.subst.f, ['y', varTerm('u')] as const]) };
      expect(() => infer(G0C.calculus, 'R_all', sb, [ax])).toThrow(/side condition/);
    }
  });
});

describe('first-order G0i (NvP01 §5.1, p. 89)', () => {
  derived('FO-D-G0-03', 'NvP01 p. 89: ∀x P(x) ⇒ ∃x P(x) in G0i', () => {
    const t = { t: fnTerm('a') };
    const ax = step(G0I.calculus, 'id', 'P(a) ⇒ P(a)', []);
    const l = step(G0I.calculus, 'L_all', '∀x P(x) ⇒ P(a)', [ax], t);
    const p = step(G0I.calculus, 'R_ex', '∀x P(x) ⇒ ∃x P(x)', [l], t);
    expectProofOf(p, 'fo-g0i', '∀x P(x) ⇒ ∃x P(x)');
  });

  derived('FO-D-G0-04', 'NvP01 Thm. 4.4.3, lectura [D]: ∃x P(x) ⇒ ∀x P(x) has a model of size 2', () => {
    const r = refuteFO(twoOf('fo-g0i', '∃x P(x) ⇒ ∀x P(x)'), {
      maxSize: 3,
      reading: readingOf('fo-g0i'),
    });
    expect(r).toMatchObject({ kind: 'counter', model: { size: 2 } });
  });

  derived('FO-D-G0-05', 'NvP01 p. 89: single succedent, no right weakening or contraction', () => {
    expect(G0I.calculus.format.maxRight).toBe(1);
    expect(G0I.calculus.rules.has('WR')).toBe(false);
    expect(G0I.calculus.rules.has('CR')).toBe(false);
    expect(G0I.calculus.rules.has('WL')).toBe(true);
    expect(G0I.calculus.rules.has('CL')).toBe(true);
  });
});

describe('FO-LPQ-01', () => {
  const sentences = [
    '∀x (P(x) ∨ ¬P(x))',
    '∃x (P(x) ⊃ ∀y P(y))',
    '∀x P(x) ⊃ ∃x P(x)',
    '¬∃x (P(x) ∧ ¬P(x))',
    '∃x P(x) ⊃ ∀x P(x)',
    '∀x (P(x) ⊃ Q(x))',
    '∀x ∃y (P(x) ⊃ P(y))',
  ];

  derived('FO-LPQ-01', 'Pri79 III.13, p. 230: logical truths as in classical logic (|D| ≤ 3)', () => {
    for (const t of sentences) {
      const s = twoOf('fo-lpq', `⇒ ${t}`);
      const classical = refuteFO(s, { maxSize: 3 }).kind;
      const lpq = refuteFO(s, { maxSize: 3, reading: readingOf('fo-lpq') }).kind;
      expect(lpq, t).toBe(classical);
    }
  });
});
