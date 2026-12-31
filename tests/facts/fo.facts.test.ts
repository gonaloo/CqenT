// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

/**
 * P6.1d-A: facts of docs/fichas/primer-orden.md §10.1 and §10.2 for `fo-g3c` and `fo-g3i`
 * (Negri and von Plato 2001, ch. 4). Negation is A ⊃ ⊥. Every proof is a kernel Proof; the
 * countermodels are classical finite ones, checked with `holdsInModel`.
 */
import { describe, expect } from 'vitest';
import { holdsInModel, refuteFO } from '../../core/semantics/fo';
import type { FOModel, FOSequent } from '../../core/semantics/fo';
import { fact, factTodo } from '../helpers/fact';
import { expectProved, run, seqOf } from '../helpers/registry';

const sides = (logic: string, text: string): FOSequent => {
  const s = seqOf(logic, text);
  if (s.fmt !== 'two') throw new Error('two-sided expected');
  return s;
};

/** `preds`: truth table of each predicate, row-major over the domain {0, …, size-1}. */
const model = (size: number, preds: Record<string, number[]>): FOModel => ({
  size,
  funs: new Map(),
  preds: new Map(Object.entries(preds)),
});

/** The sheet's countermodel falsifies it, the refuter finds one and the search proves nothing. */
function expectCounter(logic: string, text: string, m: FOModel): void {
  const s = sides(logic, text);
  expect(holdsInModel(m, s), 'countermodel of the sheet').toBe(false);
  expect(refuteFO(s, { maxSize: m.size }).kind).toBe('counter');
  expect(run(logic, text).status).not.toBe('proved');
}

describe('G3c first order (NvP01 ch. 4)', () => {
  fact('FO-G3C-01', 'NvP01 p. 67 [D]: ∀xP(x) ⇒ ∃xP(x) is derivable', () => {
    expectProved('fo-g3c', '∀x P(x) ⇒ ∃x P(x)');
  });

  fact('FO-G3C-02', 'NvP01 Cor. 4.3.4, p. 76 [D]: the drinker formula, with R∃ repeated', () => {
    expectProved('fo-g3c', '⇒ ∃x (P(x) ⊃ ∀y P(y))');
  });

  fact('FO-G3C-03', 'NvP01 Thm. 4.4.3 [D]: ∃xP(x) ⇒ ∀xP(x) is not derivable', () => {
    expectCounter('fo-g3c', '∃x P(x) ⇒ ∀x P(x)', model(2, { P: [1, 0] }));
  });

  fact('FO-G3C-04', 'NvP01 Thm. 4.4.3 [D]: ∀x∃yR(x,y) ⇒ ∃y∀xR(x,y) is invalid', () => {
    expectCounter('fo-g3c', '∀x ∃y R(x, y) ⇒ ∃y ∀x R(x, y)', model(2, { R: [0, 1, 1, 0] }));
  });

  fact('FO-G3C-05', 'NvP01 Thm. 4.4.3 [D]: ∀ does not distribute over ∨', () => {
    expectCounter(
      'fo-g3c',
      '∀x (P(x) ∨ Q(x)) ⇒ (∀x P(x)) ∨ (∀x Q(x))',
      model(2, { P: [1, 0], Q: [0, 1] }),
    );
  });

  fact('FO-G3C-07', 'NvP01 Cor. 4.3.3: ⇒ ⊥ is not derivable (consistency)', () => {
    expectCounter('fo-g3c', '⇒ ⊥', model(1, {}));
  });
});

describe('G3i first order (NvP01 ch. 4)', () => {
  fact('FO-G3I-01', 'NvP01 p. 67 [D]: ∃xP(x) ⇒ ¬∀x¬P(x)', () => {
    expectProved('fo-g3i', '∃x P(x) ⇒ (∀x (P(x) ⊃ ⊥)) ⊃ ⊥');
  });

  fact('FO-G3I-02', 'NvP01 p. 67 [D]: ∀x(P(x)⊃Q(x)), ∀xP(x) ⇒ ∀xQ(x)', () => {
    expectProved('fo-g3i', '∀x (P(x) ⊃ Q(x)), ∀x P(x) ⇒ ∀x Q(x)');
  });

  fact('FO-G3I-03', 'NvP01 Thm. 4.3.5, p. 76 [D]: ¬∀x¬P(x) ⊃ ∃xP(x), side derivable in G3c', () => {
    expectProved('fo-g3c', '⇒ ((∀x (P(x) ⊃ ⊥)) ⊃ ⊥) ⊃ ∃x P(x)');
  });

  fact('FO-G3I-04', 'NvP01 Thm. 4.3.6, p. 77: ¬¬∀x(P(x) ∨ ¬P(x)) is derivable in G3c', () => {
    expectProved('fo-g3c', '⇒ ((∀x (P(x) ∨ (P(x) ⊃ ⊥))) ⊃ ⊥) ⊃ ⊥');
  });

  factTodo(
    'FO-G3I-03 (G3i)',
    'NvP01 Thm. 4.3.5: underivable in G3i by a hand argument on an infinite search; no terminating search nor Kripke semantics',
  );
  factTodo(
    'FO-G3I-04 (G3i)',
    'NvP01 Thm. 4.3.6: underivable in G3i by a hand argument on an infinite search; no terminating search nor Kripke semantics',
  );
  factTodo(
    'FO-G3I-05',
    'NvP01 Thm. 4.3.7, pp. 78-80: three classically valid formulas underivable in G3i; a hand argument, no classical countermodel',
  );
});
