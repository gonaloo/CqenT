// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Display calculi, second part B (P5.3c): the modal family of Belnap (`dl-bm`, DSP-18) and LR of
// Paoli (`dl-lr`, DSP-50 to DSP-53), from docs/fichas/display.md, section 6. Every derivation is
// built by hand and checked by the kernel (`infer`); display steps are found by the helper `to`,
// which also goes through the kernel. Sources: [Bel82] N. D. Belnap, "Display Logic", J. Philos.
// Logic 11 (1982), 375-417; [Pao02] F. Paoli, Substructural Logics: A Primer, Kluwer, 2002.

import { describe, expect } from 'vitest';
import { Proof } from '../../core/kernel';
import { equalSequent } from '../../core/sequents/equal';
import { structKey } from '../../core/sequents/struct';
import { parseFormula } from '../../core/syntax/parse';
import { displayKit, genericIdentity } from '../helpers/display';
import type { DisplayKit } from '../helpers/display';
import { fact, factTodo } from '../helpers/fact';

const closed = (k: DisplayKit, p: Proof, goal: string): void => {
  expect(Proof.isProof(p)).toBe(true);
  expect(equalSequent(p.conclusion, k.S(goal))).toBe(true);
  expect(p.hypotheses).toEqual([]);
};

describe('Belnap, modal family (Bel82 sec. 5.6)', () => {
  const k = displayKit('dl-bm');

  fact('DSP-18', 'Bel82 p. 402 (Brouwer: A ⇒ □◇A with I−, CI/I, W, Brw), A an atom', () => {
    const a = k.by('dia_R', '(p* ∘ I*)* ⇒ ◇p', k.by('id', 'p ⇒ p'));
    const b = k.to(a, '(◇p)* ∘ p** ⇒ I*');
    const c = k.by('Brw', 'p** ∘ (◇p)* ⇒ I*', b);
    const d = k.to(c, 'p ∘ I ⇒ ◇p');
    closed(k, k.by('box_R', 'p ⇒ □◇p', d), 'p ⇒ □◇p');
  });

  fact('DSP-18', 'Bel82 p. 402 (A ⇒ □◇A for a compound A = p ∧ q, identity built from the rules)', () => {
    const A = '(p ∧ q)';
    const f = parseFormula('p ∧ q', k.calc.signature);
    const a = k.by('dia_R', `(${A}* ∘ I*)* ⇒ ◇${A}`, genericIdentity(k, f, (t) => `${t}*`));
    const b = k.to(a, `(◇${A})* ∘ ${A}** ⇒ I*`);
    const c = k.by('Brw', `${A}** ∘ (◇${A})* ⇒ I*`, b);
    const d = k.to(c, `${A} ∘ I ⇒ ◇${A}`);
    closed(k, k.by('box_R', `${A} ⇒ □◇${A}`, d), `${A} ⇒ □◇${A}`);
  });

  fact('DSP-18', 'Bel82 p. 402 (display alone does not reach p ∘ I ⇒ ◇p from the ◇R conclusion: Brw is needed)', () => {
    const a = k.by('dia_R', '(p* ∘ I*)* ⇒ ◇p', k.by('id', 'p ⇒ p'));
    expect(() => k.to(a, 'p ∘ I ⇒ ◇p', 8)).toThrow();
  });
});

describe('Paoli, LR (Pao02 sec. 4.1.4)', () => {
  const k = displayKit('dl-lr');
  const keyOf = (text: string, which: 'left' | 'right'): string => {
    const q = k.S(text);
    if (q.fmt !== 'struct') throw new Error('struct sequent expected');
    return structKey(q[which]);
  };

  fact('DSP-50', 'Pao02 Prop. 4.6, p. 134 (display: every antecedent and consequent part, samples)', () => {
    // antecedent parts of `p ; q ⇒ r`, of `*p ; q ⇒ r` and of `p , q ⇒ r` can be shown alone
    const parts: [string, string[]][] = [
      ['p ; q ⇒ r', ['p', 'q']],
      ['*p ; q ⇒ r', ['q']],
      ['p , q ⇒ r', ['p', 'q']],
    ];
    for (const [text, shown] of parts) {
      const eqs = k.equivalents(text, 5);
      for (const x of shown) {
        const key = keyOf(`${x} ⇒ ${x}`, 'left');
        const found = eqs.some((t) => t.fmt === 'struct' && structKey(t.left) === key);
        expect(found, `${text}: ${x} is not displayed as the antecedent`).toBe(true);
      }
    }
    // the consequent part `r` of `p ; q ⇒ r`
    const rKey = keyOf('r ⇒ r', 'right');
    expect(k.equivalents('p ; q ⇒ r', 5).some((t) => t.fmt === 'struct' && structKey(t.right) === rKey)).toBe(true);
    // row 4 (the residual): X , Y ⇒ Z and X ⇒ Y \ Z
    expect(k.displayEquivalent('p , q ⇒ r', 'p ⇒ q \\ r')).toBe(true);
    expect(k.displayEquivalent('p , q ⇒ r', 'q ⇒ p \\ r')).toBe(true);
  });

  fact('DSP-53', 'Pao02 p. 135 (LR proves ∅ ⇒ (A→(B→C)) → (B→(A→C)))', () => {
    const F = '(p → (q → r))';
    const s1 = k.by('imp_L', 'q → r ⇒ *q ; r', k.by('id', 'q ⇒ q'), k.by('id', 'r ⇒ r'));
    const s2 = k.by('imp_L', `${F} ⇒ *p ; (*q ; r)`, k.by('id', 'p ⇒ p'), s1);
    const s3 = k.to(s2, `(${F} ; p) ; q ⇒ r`);
    const s4 = k.by('E_semi', `(${F} ; q) ; p ⇒ r`, s3);
    const s5 = k.by('imp_R', `${F} ; q ⇒ p → r`, s4);
    const s6 = k.by('imp_R', `${F} ⇒ q → (p → r)`, s5);
    const s7 = k.by('empty_I', `∅ ; ${F} ⇒ q → (p → r)`, s6);
    const s8 = k.by('imp_R', `∅ ⇒ ${F} → (q → (p → r))`, s7);
    closed(k, s8, `∅ ⇒ ${F} → (q → (p → r))`);
  });

  fact('DSP-53', 'Pao02 p. 135 (support: ∅ ⇒ A→A and contraction ∅ ⇒ (A→(A→B)) → (A→B) with (C;))', () => {
    const i = k.by('imp_R', '∅ ⇒ p → p', k.by('empty_I', '∅ ; p ⇒ p', k.by('id', 'p ⇒ p')));
    closed(k, i, '∅ ⇒ p → p');
    const F = '(p → (p → q))';
    const s1 = k.by('imp_L', 'p → q ⇒ *p ; q', k.by('id', 'p ⇒ p'), k.by('id', 'q ⇒ q'));
    const s2 = k.by('imp_L', `${F} ⇒ *p ; (*p ; q)`, k.by('id', 'p ⇒ p'), s1);
    const s3 = k.by('C_semi', `${F} ; p ⇒ q`, k.to(s2, `(${F} ; p) ; p ⇒ q`));
    const s4 = k.by('imp_R', `${F} ⇒ p → q`, s3);
    const s5 = k.by('imp_R', `∅ ⇒ ${F} → (p → q)`, k.by('empty_I', `∅ ; ${F} ⇒ p → q`, s4));
    closed(k, s5, `∅ ⇒ ${F} → (p → q)`);
  });

  fact('DSP-53', 'Pao02 p. 135 (thinning only on the extensional comma: p , q ⇒ p, not p ; q ⇒ p)', () => {
    closed(k, k.by('W_comma', 'p , q ⇒ p', k.by('id', 'p ⇒ p')), 'p , q ⇒ p');
  });

  factTodo('DSP-53', 'Pao02 p. 135 (∅ ⇒ (A∧(B∨C)) → ((A∧B)∨(A∧C))): needs the distribution rule (D.), which the ficha does not transcribe');
  factTodo('DSP-51', 'Pao02 Prop. 4.7, pp. 134-135 (completeness of LR for R, Restall 1998): a metatheorem; the semantics of R is not in the engine');
  factTodo('DSP-52', 'Pao02 Prop. 4.8, p. 135 (Simcut is eliminable in LR): a metatheorem; the engine has no cut elimination for struct calculi');
});
