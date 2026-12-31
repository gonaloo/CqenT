// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Facts deduced by the reader ([D] in docs/fichas/gentzen-subestructurales-2.md, sections 6.9-6.15). If one
// fails, report it to the architect (do not edit it away).

import { describe } from 'vitest';
import { Proof } from '../../core/kernel';
import { equalSequent } from '../../core/sequents/equal';
import { derived } from '../helpers/fact';
import { derivable, expectDerivable, expectUnderivable, reg, seq, step } from '../helpers/gentzen2';
import { expect } from 'vitest';

describe('derived: Pao02 (LRM_ND, LPL_n, LC, FL, B⁰)', () => {
  derived('SUB2-LRM-02', 'reader (Pao02 p. 62): the mingle axiom ⇒ A → (A → A) is derivable in LRM_ND and not in LR_ND', () => {
    expectDerivable('lrm-nd', '⇒ p → (p → p)');
    expectDerivable('lrm-nd', '⇒ q → (q → q)');
    expectUnderivable('lrnd', '⇒ p → (p → p)', 'exhaustive');
  });

  derived('SUB2-LPL-03', 'reader: in LPL_2, A ⊗ A ⇒ A ⊗ A ⊗ A is derivable (L⊗, CL² backwards, R⊗)', () => {
    expectDerivable('lpl-2', 'p ⊗ p ⇒ p ⊗ p ⊗ p');
    expectDerivable('lpl-3', 'p ⊗ p ⊗ p ⇒ p ⊗ p ⊗ p ⊗ p');
  });

  derived('SUB2-LC-05', 'reader: the empty sequent and ⇒ ¬(A → A) are not derivable in LC (no empty axiom); ⇒ ¬(A → A) is derivable in LG', () => {
    expect(derivable('lc', '⇒')).toBe(false);
    expect(derivable('lc', '⇒ ¬(p → p)')).toBe(false);
    expectDerivable('lg', '⇒ ¬(p → p)');
    expectDerivable('lg', '⇒');
  });

  derived('DERIVED-LC-X2', 'P1.3b: the step towards Pao02 Prop. 2.18 (x) and 2.19 (vii) that the rules give by hand: ⇒ A∨¬A, A∨¬A is derivable in LC and LG (Id, ¬R, ∨R₁, ∨R₂, replayed by the kernel); the contraction to ⇒ A∨¬A is not found (SUB2-LC-03c, SUB2-LG-02c)', () => {
    for (const id of ['lc', 'lg']) {
      const calc = reg.logic(id).calculus;
      const a = step(calc, 'id', 'p ⇒ p', []);
      const n = step(calc, 'neg_R', '⇒ p, ¬p', [a]);
      const o1 = step(calc, 'or_R1', '⇒ ¬p, p ∨ ¬p', [n]);
      const o2 = step(calc, 'or_R2', '⇒ p ∨ ¬p, p ∨ ¬p', [o1]);
      expect(Proof.isProof(o2), id).toBe(true);
      expect(o2.hypotheses, id).toEqual([]);
      expect(equalSequent(o2.conclusion, seq(id, '⇒ p ∨ ¬p, p ∨ ¬p')), id).toBe(true);
    }
  });

  derived('SUB2-FL-07', 'reader: A•B ⇒ B•A is not derivable in FL (no exchange) and is in FL_e; A→B ⇒ (C→A)→(C→B) is derivable in FL', () => {
    expectUnderivable('fl', 'p • q ⇒ q • p');
    expectDerivable('fl-e', 'p • q ⇒ q • p');
    expectDerivable('fl', 'p → q ⇒ (r → p) → (r → q)');
    expectUnderivable('fl', 'p → (q → r) ⇒ q → (p → r)');
    expectDerivable('fl-e', 'p → (q → r) ⇒ q → (p → r)');
  });

  derived('SUB2-BL-04', 'reader: in B⁰ A⊗B ⇒ B⊗A, A ⇒ A∨B and A∧B ⇒ A are derivable; the distribution A∧(B∨C) ⇒ (A∧B)∨(A∧C) is not', () => {
    expectDerivable('basic-b0', 'p ⊗ q ⇒ q ⊗ p');
    expectDerivable('basic-b0', 'p ⇒ p ∨ q');
    expectDerivable('basic-b0', 'p ∧ q ⇒ p');
    expectUnderivable('basic-b0', 'p ∧ (q ∨ r) ⇒ (p ∧ q) ∨ (p ∧ r)');
  });
});

describe('derived: Tro92, TB25 and DR02', () => {
  derived('SUB2-CLM-06', 'reader (TB25 p. 185): in the calculus with two implications p → q ⇒ p ⊃ q, p ⊃ q ⇒ p → q and ⊥ ⇒ 0 are not derivable (the falsities do not collapse); 0 ⇒ ⊥ is (the sheet lists it among the non-derivable ones: an error of the sheet, 0 is the additive falsum)', () => {
    for (const t of ['p → q ⇒ p ⊃ q', 'p ⊃ q ⇒ p → q', '⊥ ⇒ 0']) expectUnderivable('cll-if', t);
    expectDerivable('cll-if', '0 ⇒ ⊥');
  });

  derived('SUB2-LRI-06', 'reader: theorems of LR→ and the two non-theorems A → (B → A) and the mingle A → (A → A)', () => {
    for (const t of [
      '⊢ p → p',
      '⊢ (p → q) → ((q → r) → (p → r))',
      '⊢ (p → (q → r)) → (q → (p → r))',
      '⊢ (p → (p → q)) → (p → q)',
      '⊢ p → ((p → q) → q)',
    ]) expectDerivable('lr-impl', t);
    expectUnderivable('lr-impl', '⊢ p → (q → p)', 'exhaustive');
    expectUnderivable('lr-impl', '⊢ p → (p → p)', 'exhaustive');
  });
});
