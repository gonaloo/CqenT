// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Display calculi of Wansing, chapter 11 (P5.3c, first half): facts deduced by the architect
// (docs/fichas/display.md, section 6), checked on samples. DL3 has an exact reading of structures
// in Lukasiewicz's three-valued matrix (Wan98 p. 175 and Thm. 11.6, p. 180): every sequent of a
// hand proof is valid in L3 (soundness of the rules used, Mix included), and a sequent the
// matrix refutes is not found by the search. DS5 and DLC have no attached semantics.

import { describe, expect } from 'vitest';
import { searchLogic } from '../../core/search/backward';
import { checkSequentSem } from '../../core/semantics/sequent-sem';
import { printSequent } from '../../core/sequents/print';
import { dl3Hand, dl3I4, dl3Mix, dl3Quoted, displayKit, proofNodes } from '../helpers/display';
import { derived } from '../helpers/fact';
import { reg } from '../helpers/registry';

describe('DL3: the reading in L3', () => {
  const l = reg.logic('dl3');
  const k = displayKit('dl3');
  const sem = l.seqSem;
  if (sem === undefined) throw new Error('no semantics');
  const valid = (text: string): boolean => checkSequentSem(sem, k.S(text), l.calculus.signature).valid;

  derived('DSP-40', 'Wan98 Thm. 11.6, p. 180 (soundness: every sequent of the hand proofs, with Mix and I4, is valid in L3)', () => {
    const hands = [...Object.values(dl3Hand(k)), dl3Mix(k), dl3Quoted(k), dl3I4(k)];
    for (const h of hands) {
      for (const node of proofNodes(h.proof)) {
        const s = node.conclusion;
        expect(
          checkSequentSem(sem, s, l.calculus.signature).valid,
          `${h.goal}: ${printSequent(s, l.calculus.signature, 'unicode')}`,
        ).toBe(true);
      }
    }
  });

  derived('DSP-40', 'Wan98 p. 179 (matrix L3: excluded middle is not valid and the contraction of ∘ᵢ is not sound)', () => {
    expect(valid('I ⇒ p ∨ ¬p')).toBe(false);
    expect(valid('I ⇒ (¬p ⊃ p) ⊃ p')).toBe(false);
    // the rule (C) is unsound for ∘ᵢ: the premise is valid, the conclusion is not (p = ½)
    expect(valid('(p ∧ ¬p) ∘ᵢ (p ∧ ¬p) ⇒ ⊥')).toBe(true);
    expect(valid('(p ∧ ¬p) ⇒ ⊥')).toBe(false);
    expect(valid('I ⇒ p ⊃ (q ⊃ p)')).toBe(true);
  });

  derived('DSP-40', 'Wan98 Thm. 11.6, p. 180 (what L3 refutes is not proved: search up to depth 6)', () => {
    for (const text of ['I ⇒ p ∨ ¬p', 'I ⇒ (¬p ⊃ p) ⊃ p', '(p ∧ ¬p) ⇒ ⊥']) {
      expect(valid(text)).toBe(false);
      expect(searchLogic(reg, 'dl3', k.S(text), { maxDepth: 6 }).status, text).not.toBe('proved');
    }
  });

  derived('DSP-40', 'Wan98 Thm. 11.6, p. 180 (what the search proves is valid in L3)', () => {
    for (const text of ['p ∧ q ⇒ p', 'p ⇒ p', 'p ⇒ p ∨ q', 'p ∧ q ⇒ q ∧ p']) {
      const r = searchLogic(reg, 'dl3', k.S(text), { maxDepth: 6 });
      if (r.status === 'proved') expect(valid(text), text).toBe(true);
    }
    expect(searchLogic(reg, 'dl3', k.S('p ∧ q ⇒ p'), { maxDepth: 6 }).status).toBe('proved');
  });
});
