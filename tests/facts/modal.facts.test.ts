// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The modal calculi of Wan98 §1.2 (pp. 4-6; docs/fichas/modal.md), ids MOD-*. The section has no
// numbered statements, so every [F] cites the printed page (R6.2 D1). Each fact is a definition of
// a calculus: its rules are the ones the source lists, and the kernel accepts a derivation that
// uses them. Facts marked [D] in the sheet are in tests/derived/modal.derived.test.ts.

import { describe, expect } from 'vitest';
import { Proof } from '../../core/kernel';
import { fact } from '../helpers/fact';
import { reg, seqOf, step } from '../helpers/modal';

/** The modal rules (those of the ruleset `modal-rules-*`) of a logic. */
const modalRules = (id: string): string[] =>
  [...reg.logic(id).calculus.rules.keys()].filter((r) => /^(box|dia)/.test(r)).sort();

const concl = (p: Proof, id: string, text: string): boolean =>
  JSON.stringify(p.conclusion) === JSON.stringify(seqOf(id, text));

describe('modal calculi: rules of Wan98 §1.2', () => {
  fact('MOD-01', 'Wan98 p. 5: LS5 = LCPL + (⇒□)₀ + (□⇒)₀', () => {
    expect(modalRules('modal-s5')).toEqual(['boxL', 'boxS5']);
    // (⇒□)₀ with Δ = {p} and Γ = {q}: □p ⇒ □q, p / □p ⇒ □q, □p
    const a = step('modal-s5', 'id', 'p ⇒ p', [], []);
    const b = step('modal-s5', 'boxL', '□p ⇒ p', ['p ⇒ p'], [a]);
    const c = step('modal-s5', 'WR', '□p ⇒ □q, p', ['□p ⇒ p'], [b]);
    const d = step('modal-s5', 'boxS5', '□p ⇒ □q, □p', ['□p ⇒ □q, p'], [c]);
    expect(Proof.isProof(d)).toBe(true);
    expect(concl(d, 'modal-s5', '□p ⇒ □q, □p')).toBe(true);
    expect(reg.logic('modal-s5').kripke?.frame).toEqual(['reflexive', 'transitive', 'symmetric']);
  });

  fact('MOD-02', 'Wan98 p. 5: LS4 = LS5 with Γ empty in (⇒□)₀', () => {
    expect(modalRules('modal-s4')).toEqual(['boxL', 'boxS4']);
    const r = reg.logic('modal-s4').calculus.rules.get('boxS4');
    if (r?.conclusion.fmt !== 'two' || r.premises[0] === undefined) throw new Error('shape');
    const prem = r.premises[0];
    if (!('fmt' in prem) || prem.fmt !== 'two') throw new Error('premise shape');
    // the premise has exactly one succedent item: no □Γ
    expect(prem.right.map((i) => i.kind)).toEqual(['one']);
    expect(prem.left.map((i) => i.kind)).toEqual(['mapped']);
    const a = step('modal-s4', 'id', 'p ⇒ p', [], []);
    const b = step('modal-s4', 'boxL', '□p ⇒ p', ['p ⇒ p'], [a]);
    const c = step('modal-s4', 'boxS4', '□p ⇒ □p', ['□p ⇒ p'], [b]);
    expect(Proof.isProof(c)).toBe(true);
    expect(reg.logic('modal-s4').kripke?.frame).toEqual(['reflexive', 'transitive']);
  });

  fact('MOD-03', 'Wan98 p. 5: LK = LCPL + (⇒□)₁ is a calculus for K', () => {
    expect(modalRules('modal-k')).toEqual(['boxK']);
    const a = step('modal-k', 'id', 'p ⇒ p', [], []);
    const b = step('modal-k', 'boxK', '□p ⇒ □p', ['p ⇒ p'], [a]);
    expect(Proof.isProof(b)).toBe(true);
    expect(reg.logic('modal-k').kripke?.frame).toEqual([]);
  });

  fact('MOD-04', 'Wan98 p. 5: LK4 = LCPL + (⇒□)₂ is a calculus for K4', () => {
    expect(modalRules('modal-k4')).toEqual(['boxK4']);
    const a = step('modal-k4', 'id', 'p ⇒ p', [], []);
    const b = step('modal-k4', 'WL', 'p, □p ⇒ p', ['p ⇒ p'], [a]);
    const c = step('modal-k4', 'boxK4', '□p ⇒ □p', ['p, □p ⇒ p'], [b]);
    expect(Proof.isProof(c)).toBe(true);
    expect(reg.logic('modal-k4').kripke?.frame).toEqual(['transitive']);
  });

  fact('MOD-05', 'Wan98 p. 5: LKT uses (⇒□)₁ in place of (⇒□)₀ and keeps (□⇒)₀ (our reading, sheet doubt 2)', () => {
    expect(modalRules('modal-t')).toEqual(['boxK', 'boxL']);
    const a = step('modal-t', 'id', 'p ⇒ p', [], []);
    const b = step('modal-t', 'boxL', '□p ⇒ p', ['p ⇒ p'], [a]);
    const c = step('modal-t', 'boxK', '□□p ⇒ □p', ['□p ⇒ p'], [b]);
    expect(Proof.isProof(c)).toBe(true);
    expect(reg.logic('modal-t').kripke?.frame).toEqual(['reflexive']);
  });
});
