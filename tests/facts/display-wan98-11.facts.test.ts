// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Display calculi of Wansing, chapter 11 (P5.3c, first half): DL3, DS5 and DLC. Results of
// docs/fichas/display.md, section 6 (DSP-40 to DSP-44). Every derivation is built by hand and
// checked by the kernel (`infer`); nothing is searched. The completeness theorems (DSP-40, 42, 43)
// are not proved here: the tests derive samples of the theorems and the rules the calculus adds.
// Source: [Wan98] H. Wansing, Displaying Modal Logic, Trends in Logic 3, Kluwer, 1998, ch. 11.

import { describe, expect } from 'vitest';
import { Proof } from '../../core/kernel';
import { searchLogic } from '../../core/search/backward';
import { equalSequent } from '../../core/sequents/equal';
import { dl3Hand, dl3I4, dl3Mix, dl3Quoted, displayKit, ds5Hand, dlcHand } from '../helpers/display';
import type { DisplayKit, Hand } from '../helpers/display';
import { fact, factTodo } from '../helpers/fact';
import { reg } from '../helpers/registry';

const closed = (k: DisplayKit, h: Hand): void => {
  expect(Proof.isProof(h.proof)).toBe(true);
  expect(equalSequent(h.proof.conclusion, k.S(h.goal))).toBe(true);
  expect(h.proof.hypotheses).toEqual([]);
};

describe('DL3 (Wan98 Def. 11.3, p. 179)', () => {
  const k = displayKit('dl3');

  fact('DSP-40', 'Wan98 Thm. 11.4 and Cor. 11.5, p. 180 (theorems of HL3 as I ⇒ A: samples I1, I2, contraposition, ∧ and ∨)', () => {
    for (const h of Object.values(dl3Hand(k))) closed(k, h);
  });

  fact('DSP-40', 'Wan98 Thm. 11.4, p. 180 (modus ponens as a derived rule, with the cut)', () => {
    const idq = k.by('id', 'q ⇒ q');
    const a = k.by('imp_L', 'p ⊃ q ⇒ *I ∘ᵢ q', k.hyp('I ⇒ p'), idq);
    const c = k.cut('I ⇒ *I ∘ᵢ q', 'p ⊃ q', k.hyp('I ⇒ p ⊃ q'), a);
    const mp = k.by('Im_lli', 'I ⇒ q', k.to(c, 'I ∘ᵢ I ⇒ q'));
    expect(equalSequent(mp.conclusion, k.S('I ⇒ q'))).toBe(true);
    expect(mp.hypotheses).toHaveLength(2);
  });

  fact('DSP-40', 'Wan98 p. 178 (an instance of Mix, with premises from the identity)', () => {
    closed(k, dl3Mix(k));
  });

  fact('DSP-41', 'Wan98 p. 180 (the sequent B ⇒ *I ∘c A ∘c (*A ∘i B), a premise shape of Mix)', () => {
    closed(k, dl3Quoted(k));
  });

  fact('DSP-40', 'Wan98 Def. 11.3, p. 179 (structure: contraction only for the combinatorial composition)', () => {
    expect(k.calc.rules.has('C_lc')).toBe(true);
    expect(k.calc.rules.has('C_li')).toBe(false);
    expect(k.calc.rules.has('C_ri')).toBe(false);
    expect(k.calc.rules.has('dp4:1>2')).toBe(false); // DL3 does not use the bullet
  });

  fact('DSP-41', 'Wan98 Thm. 11.4(i), p. 180 (I4: I ⇒ ((A⊃B)⊃B)⊃((B⊃A)⊃A), the 15 lines of display.md C3.3 with [D] justifications)', () => {
    closed(k, dl3I4(k));
  });

  fact('DSP-40', 'Wan98 p. 178 (the group (I) of DL3 is only (I±)ll and (I±)rl for each composition: no (I ex), (ex I), (I*))', () => {
    for (const id of ['Ip_lli', 'Ip_rli', 'Im_lli', 'Im_rli', 'Ip_llc', 'Ip_rlc', 'Im_llc', 'Im_rlc']) {
      expect(k.calc.rules.has(id), id).toBe(true);
    }
    for (const id of ['Iex', 'exI', 'Istar_l_p', 'Istar_r_m', 'Ip_lri', 'Ip_rri', 'Ip_lrc', 'Im_rrc']) {
      expect(k.calc.rules.has(id), id).toBe(false);
    }
    // structure of DL3: (Mᵢ) without (Cᵢ); (Cᶜ) and (Mᶜ)
    for (const id of ['M_lli', 'M_rri', 'C_lc', 'C_rc', 'M_llc', 'M_rrc']) expect(k.calc.rules.has(id), id).toBe(true);
    for (const id of ['C_li', 'C_ri']) expect(k.calc.rules.has(id), id).toBe(false);
  });
  factTodo('DSP-40', 'Wan98 Thm. 11.6, p. 180 (strong completeness for L3): a metatheorem; the semantic reading is in tests/derived');
});

describe('DS5 (Wan98 Def. 11.7, p. 181)', () => {
  const k = displayKit('ds5');

  fact('DSP-42', 'Wan98 Thm. 11.8, p. 181 (K, T for ◇ with (rT), 4 for ◇ with (r4): samples)', () => {
    for (const h of Object.values(ds5Hand(k))) closed(k, h);
  });

  fact('DSP-42', 'Wan98 Def. 11.7, p. 181 (the structural rules of S5 are in the calculus)', () => {
    for (const id of ['MN11', 'rT', 'r4', 'rB', 'box_R', 'dia_L']) expect(k.calc.rules.has(id)).toBe(true);
    expect(k.calc.rules.has('pbox_R')).toBe(false);
  });

  fact('DSP-42', 'Wan98 p. 178 and Table V, p. 61 (the rule (rB): *•*(X ∘ *•*Y) ⇒ Z gives Y ∘ *•*X ⇒ Z)', () => {
    const premise = k.hyp('*•*(p ∘ *•*q) ⇒ r');
    const out = k.by('rB', 'q ∘ *•*p ⇒ r', premise);
    expect(equalSequent(out.conclusion, k.S('q ∘ *•*p ⇒ r'))).toBe(true);
    expect(out.hypotheses).toHaveLength(1);
  });

  fact('DSP-42', 'Wan98 Thm. 11.8, p. 181 (B: p ⊃ □◇p with (rB) in one direction, without cut)', () => {
    closed(k, ds5B(k, 'p'));
  });

  fact('DSP-42', 'Wan98 Thm. 11.8, p. 181 (5: ◇p ⊃ □◇p from B on ◇p, 4 and a cut)', () => {
    closed(k, ds5Five(k));
  });

  fact('DSP-42', 'Wan98 Thm. 11.8, p. 181 (p ⇒ □p is not found by the bounded search of the logic; nothing more is claimed)', () => {
    expect(searchLogic(reg, 'ds5', k.S('p ⇒ □p')).status).not.toBe('proved');
  });

  factTodo('DSP-42', 'Wan98 Thm. 11.10, p. 183 (DS4.3 = DS5 without (rB), with (r.3)): a completeness theorem, proved in the source through Thm. 4.23 (Kracht); not rebuilt');
});

/** `A ⇒ A` for `p` and `◇p`, from the atomic identity. */
function identity(k: DisplayKit, a: 'p' | '◇p'): Proof {
  const atom = k.by('id', 'p ⇒ p');
  return a === 'p' ? atom : k.by('dia_L', '◇p ⇒ ◇p', k.by('dia_R', '*•*p ⇒ ◇p', atom));
}

/**
 * B for `A` in DS5: `A ⇒ □◇A`, with (rB) and no cut. Weakening `*•*A ⇒ ◇A` gives
 * `*◇A ∘ *•*A ⇒ I` (falsity), hence any consequent, also under the diamond; (rB) turns it around.
 */
function ds5B(k: DisplayKit, a: 'p' | '◇p'): Hand {
  const dA = `◇${a}`;
  const dia = k.by('dia_R', `*•*${a} ⇒ ${dA}`, identity(k, a));
  const weak = k.by('M_rr', `*•*${a} ⇒ ${dA} ∘ *I`, dia);
  const W = `*${dA} ∘ *•*${a}`;
  const empty = k.by('Istar_r_m', `${W} ⇒ I`, k.to(weak, `${W} ⇒ *I`));
  const any = k.by('exI', `${W} ⇒ *•*I`, empty);
  const turned = k.by('rB', `${a} ∘ *•**${dA} ⇒ I`, k.to(any, `*•*(${W}) ⇒ I`));
  const unit = k.by('Im_rl', `${a} ⇒ **•**${dA}`, k.to(turned, `${a} ⇒ I ∘ **•**${dA}`));
  return { goal: `${a} ⇒ □${dA}`, proof: k.by('box_R', `${a} ⇒ □${dA}`, k.to(unit, `•${a} ⇒ ${dA}`)) };
}

/** 5 in DS5: B on `◇p`, then `□◇◇p ⇒ □◇p` (from 4) and cuts (a rule of DS5, p. 181). */
function ds5Five(k: DisplayKit): Hand {
  const four = ds5Hand(k)['4'];
  if (four === undefined) throw new Error('no 4');
  const idDD = k.by('dia_L', '◇◇p ⇒ ◇◇p', k.by('dia_R', '*•*◇p ⇒ ◇◇p', identity(k, '◇p')));
  const s1 = k.to(k.by('box_L', '□◇◇p ⇒ •◇◇p', idDD), '•□◇◇p ⇒ ◇◇p');
  const s2 = k.by('box_R', '□◇◇p ⇒ □◇p', k.cut('•□◇◇p ⇒ ◇p', '◇◇p', s1, four.proof));
  return { goal: '◇p ⇒ □◇p', proof: k.cut('◇p ⇒ □◇p', '□◇◇p', ds5B(k, '◇p').proof, s2) };
}

describe('DS5 with 5′ (Wan98 p. 181, the alternative to (r4) and (rB))', () => {
  const k = displayKit('ds5-5');
  const five = (): Proof => k.by('r5p', '•*•*p ⇒ ◇p', k.by('dia_R', '*•*p ⇒ ◇p', identity(k, 'p')));

  fact('DSP-42', 'Wan98 p. 181 (the calculus has (rT) and 5′, not (r4) nor (rB))', () => {
    for (const id of ['MN11', 'rT', 'r5p']) expect(k.calc.rules.has(id), id).toBe(true);
    for (const id of ['r4', 'rB']) expect(k.calc.rules.has(id), id).toBe(false);
  });

  fact('DSP-42', 'Wan98 p. 181 (B: p ⊃ □◇p with 5′ and (rT), without cut)', () => {
    const turned = k.by('rT', 'p ⇒ •◇p', k.to(five(), '*•*p ⇒ •◇p'));
    closed(k, { goal: 'p ⇒ □◇p', proof: k.by('box_R', 'p ⇒ □◇p', k.to(turned, '•p ⇒ ◇p')) });
  });

  fact('DSP-42', 'Wan98 p. 181 (5: ◇p ⊃ □◇p with 5′, without cut)', () => {
    const left = k.by('dia_L', '◇p ⇒ •◇p', k.to(five(), '*•*p ⇒ •◇p'));
    closed(k, { goal: '◇p ⇒ □◇p', proof: k.by('box_R', '◇p ⇒ □◇p', k.to(left, '•◇p ⇒ ◇p')) });
  });

  fact('DSP-42', 'Wan98 p. 181 (p ⇒ □p is not found by the bounded search of the logic; nothing more is claimed)', () => {
    expect(searchLogic(reg, 'ds5-5', k.S('p ⇒ □p')).status).not.toBe('proved');
  });
});

describe('DLC (Wan98 Def. 11.12, p. 183)', () => {
  const k = displayKit('dlc');

  fact('DSP-43', 'Wan98 Thm. 11.14, p. 184 (identity and K for ⊃ₕ with (rP): samples)', () => {
    for (const h of Object.values(dlcHand(k))) closed(k, h);
  });

  fact('DSP-43', 'Wan98 Def. 11.12, p. 183 (the rules (MN), (rT), (r4), (rP) are in the calculus)', () => {
    for (const id of ['MN11', 'rT', 'r4', 'rP', 'himp_R', 'himp_L']) expect(k.calc.rules.has(id)).toBe(true);
  });

  fact('DSP-43', 'Wan98 Def. 11.9, p. 183, and Table V, p. 61 (the rule (r.3), three premises, read as the (.3) of Def. 11.12 [D])', () => {
    const rule = k.calc.rules.get('r3');
    expect(rule?.premises).toHaveLength(3);
    const out = k.by('r3', '•*•*p ⇒ q', k.hyp('p ⇒ q'), k.hyp('•p ⇒ q'), k.hyp('*•*p ⇒ q'));
    expect(equalSequent(out.conclusion, k.S('•*•*p ⇒ q'))).toBe(true);
    expect(out.hypotheses).toHaveLength(3);
  });

  fact('DSP-43', 'Wan98 Def. 11.12, p. 183 (the group (I) of DLC is only (I±)ll and (I±)rl for ∘ᵢ; no ∘ᶜ)', () => {
    for (const id of ['Ip_lli', 'Ip_rli', 'Im_lli', 'Im_rli']) expect(k.calc.rules.has(id), id).toBe(true);
    for (const id of ['Ip_lri', 'Ip_rri', 'Im_lri', 'Im_rri', 'Iex', 'exI', 'Ip_llc']) expect(k.calc.rules.has(id), id).toBe(false);
  });

  factTodo('DSP-43', 'Wan98 p. 182 ((A⊃ₕB) ∨ (B⊃ₕA)): not derived. With the additive ∨ rules of the sheet no derivation is found (bounded search, depth 11); the sheet does not give the ∨ rules of DLC with (r.3), and the presentation of Goré with communication is a different calculus (C3.1)');
});

describe('Translations of hypersequents (Wan98 Thms. 11.18, 11.20, 11.24)', () => {
  factTodo('DSP-44', 'Wan98 Thms. 11.18, 11.20, 11.24 (ρ, η, ζ of Defs. 11.15, 11.19, 11.21, from hypersequents to structures): the translations are in the sheet (C3.5), but the project has no translation from hypersequents to struct sequents (core/transform has formula maps and two-sided or one-sided targets only) and GL3 is not a logic of the library (only hyper-glc and hyper-gs5); writing them would be a special case');
});
