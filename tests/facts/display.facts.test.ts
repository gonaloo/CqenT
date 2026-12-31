// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Display calculi, first part (P5.3b): results of docs/fichas/display.md, section 6 (DSP-). Every
// derivation is built by hand and checked by the kernel (`infer`); the display steps are found by
// the helper `to`, which also goes through the kernel. Nothing is searched.
// Sources: [Bel82] N. D. Belnap, "Display Logic", J. Philos. Logic 11 (1982), 375-417;
// [Wan98] H. Wansing, Displaying Modal Logic, Trends in Logic 3, Kluwer, 1998.

import { describe, expect } from 'vitest';
import { Proof } from '../../core/kernel';
import { equalSequent } from '../../core/sequents/equal';
import { printSequent } from '../../core/sequents/print';
import { structKey } from '../../core/sequents/struct';
import type { Sequent } from '../../core/sequents/types';
import type { Formula } from '../../core/syntax/formula';
import { parseFormula } from '../../core/syntax/parse';
import { displayKit } from '../helpers/display';
import type { DisplayKit } from '../helpers/display';
import { fact, factTodo } from '../helpers/fact';

const closed = (k: DisplayKit, p: Proof, goal: string): void => {
  expect(Proof.isProof(p)).toBe(true);
  expect(equalSequent(p.conclusion, k.S(goal))).toBe(true);
  expect(p.hypotheses).toEqual([]);
};

describe('Belnap, display logic (Bel82)', () => {
  const b = displayKit('dl-b');
  const text = (s: Sequent): string => printSequent(s, b.calc.signature, 'unicode');
  const leftKey = (s: Sequent): string => (s.fmt === 'struct' ? structKey(s.left) : '');
  const rightKey = (s: Sequent): string => (s.fmt === 'struct' ? structKey(s.right) : '');
  const shortest = (xs: Sequent[]): Sequent | undefined =>
    [...xs].sort((x, y) => text(x).length - text(y).length)[0];

  fact('DSP-02', 'Bel82 p. 382 (display of the second X)', () => {
    // X=p, Y=q, Z=r, W=s: (X∘Y)*∘(Z*∘X*) ⇒ W∘Y shows its second X as the succedent
    const from = '(p ∘ q)* ∘ (r* ∘ p*) ⇒ s ∘ q';
    const to = 'r* ∘ ((p ∘ q)* ∘ (s ∘ q)*)** ⇒ p';
    const there = b.to(b.hyp(from), to);
    expect(equalSequent(there.conclusion, b.S(to))).toBe(true);
    expect(there.hypotheses).toHaveLength(1);
    // the postulates are equivalences: the way back also holds
    const back = b.to(b.hyp(to), from);
    expect(equalSequent(back.conclusion, b.S(from))).toBe(true);
  });

  fact('DSP-03', 'Bel82 Fact 3.5, p. 386 (reduction anywhere)', () => {
    // I∘p reduces to p (rules I+ and I-) inside an antecedent, at depth 1 and at depth 2.
    // Both sequents are displayed with the part as the whole antecedent; the rest is the same.
    const pKey = leftKey(b.S('p ⇒ p'));
    const ipKey = leftKey(b.S('I ∘ p ⇒ p'));
    for (const [withI, without] of [
      ['r ∘ (I ∘ p) ⇒ q', 'r ∘ p ⇒ q'],
      ['(r ∘ (I ∘ p)) ∘ s ⇒ q', '(r ∘ p) ∘ s ⇒ q'],
    ] as const) {
      const front = shortest(b.equivalents(without, 6).filter((s) => leftKey(s) === pKey));
      const frontI = shortest(b.equivalents(withI, 6).filter((s) => leftKey(s) === ipKey));
      if (front === undefined || frontI === undefined) throw new Error('part not displayed');
      expect(rightKey(front)).toBe(rightKey(frontI)); // the context is the same
      const up = b.to(b.by('Ip', text(frontI), b.to(b.hyp(without), text(front))), withI);
      expect(equalSequent(up.conclusion, b.S(withI))).toBe(true);
      const down = b.to(b.by('Im', text(front), b.to(b.hyp(withI), text(frontI))), without);
      expect(equalSequent(down.conclusion, b.S(without))).toBe(true);
    }
  });
});

describe('Belnap, relevant families (Bel82 sec. 5.2)', () => {
  fact('DSP-14', 'Bel82 p. 398 (DL{r} proves I ⇒ A→((A→B)→B))', () => {
    const k = displayKit('dl-r');
    const idp = k.by('id', 'p ⇒ p');
    const idq = k.by('id', 'q ⇒ q');
    const s1 = k.by('imp_L', 'p ⊃ q ⇒ p* ∘ q', idp, idq);
    const s2 = k.by('Ip', 'I ∘ (p ⊃ q) ⇒ p* ∘ q', s1);
    const s3 = k.to(s2, '(I ∘ (p ⊃ q)) ∘ p ⇒ q');
    const s4 = k.by('C', '(I ∘ p) ∘ (p ⊃ q) ⇒ q', s3);
    const s5 = k.by('imp_R', 'I ∘ p ⇒ (p ⊃ q) ⊃ q', s4);
    const s6 = k.by('imp_R', 'I ⇒ p ⊃ ((p ⊃ q) ⊃ q)', s5);
    closed(k, s6, 'I ⇒ p ⊃ ((p ⊃ q) ⊃ q)');
  });

  fact('DSP-15', 'Bel82 pp. 398-399 (DL{r,b} proves I ⇒ ((A→B)∧b(A→C)) → (A→(B∧bC)))', () => {
    // K_b and KI_b weaken the boolean pair; W is used in its derived form WI_b (X ∘b X ⇒ Y / X ⇒ Y)
    const k = displayKit('dl-rb');
    const P = '((p ⊃ q) ∧ᵦ (p ⊃ r))';
    const S = `((I ∘ ${P}) ∘ p)`;
    const idp = k.by('id', 'p ⇒ p');
    const side = (imp: Proof, rule: 'K_b' | 'KI_b', out: string): Proof => {
      const w = k.by(rule, `(p ⊃ q) ∘ᵦ (p ⊃ r) ⇒ p* ∘ ${out}`, imp);
      const l = k.by('and_L_b', `${P} ⇒ p* ∘ ${out}`, w);
      const i = k.by('Ip', `I ∘ ${P} ⇒ p* ∘ ${out}`, l);
      return k.to(i, `${S} ⇒ ${out}`);
    };
    const toQ = side(k.by('imp_L', 'p ⊃ q ⇒ p* ∘ q', idp, k.by('id', 'q ⇒ q')), 'K_b', 'q');
    const toR = side(k.by('imp_L', 'p ⊃ r ⇒ p* ∘ r', idp, k.by('id', 'r ⇒ r')), 'KI_b', 'r');
    const both = k.by('and_R_b', `${S} ∘ᵦ ${S} ⇒ q ∧ᵦ r`, toQ, toR);
    const one = k.by('WI_b', `${S} ⇒ q ∧ᵦ r`, both);
    const i1 = k.by('imp_R', `I ∘ ${P} ⇒ p ⊃ (q ∧ᵦ r)`, one);
    const i2 = k.by('imp_R', `I ⇒ ${P} ⊃ (p ⊃ (q ∧ᵦ r))`, i1);
    closed(k, i2, `I ⇒ ${P} ⊃ (p ⊃ (q ∧ᵦ r))`);
  });

  factTodo('DSP-13', 'Bel82 pp. 397-398 (I_b ⇒ A in DL{r,b} versus CR): the note added in proof corrects it (plan decision D2)');
  factTodo('DSP-12', 'Bel82 pp. 396-397 (DL is conservative over DL{b} and DL{r,b}): a metatheorem; documentation only');
  factTodo('DSP-16', 'Bel82 p. 397 (open problem: R without boolean negation): no test can be written');
});

// ------------------------------------------------------------------ Wansing, chapter 3

/** The cut-free proof of the K axiom for [F] (Wan98 p. 45), for DKt and DK. */
function kAxiom(k: DisplayKit): Proof {
  const idp = k.by('id', 'p ⇒ p');
  const idq = k.by('id', 'q ⇒ q');
  const PQ = '(□(p ⊃ q) ∘ □p)';
  const s2 = k.by('box_L', '□p ⇒ •p', idp);
  const s3 = k.by('M_ll', `${PQ} ⇒ •p`, s2);
  const s4 = k.to(s3, `•${PQ} ⇒ p`);
  const s5 = k.by('imp_L', `p ⊃ q ⇒ *•${PQ} ∘ q`, s4, idq);
  const s6 = k.by('box_L', `□(p ⊃ q) ⇒ •(*•${PQ} ∘ q)`, s5);
  const s7 = k.by('M_lr', `${PQ} ⇒ •(*•${PQ} ∘ q)`, s6);
  const s8 = k.to(s7, `•${PQ} ∘ •${PQ} ⇒ q`);
  const s9 = k.by('C_l', `•${PQ} ⇒ q`, s8);
  const s10 = k.by('box_R', `${PQ} ⇒ □q`, s9);
  const s11 = k.by('imp_R', '□(p ⊃ q) ⇒ □p ⊃ □q', s10);
  const s12 = k.by('Ip_ll', 'I ∘ □(p ⊃ q) ⇒ □p ⊃ □q', s11);
  return k.by('imp_R', 'I ⇒ □(p ⊃ q) ⊃ (□p ⊃ □q)', s12);
}

/** The three axioms of Lukasiewicz, cut-free (Wan98 p. 44), in a calculus with (A), (P), (C), (M). */
function lukasiewicz(k: DisplayKit): Proof[] {
  const idp = k.by('id', 'p ⇒ p');
  const idq = k.by('id', 'q ⇒ q');
  const idr = k.by('id', 'r ⇒ r');
  // (p ⊃ q) ⊃ ((q ⊃ r) ⊃ (p ⊃ r))
  const a1 = k.by('imp_L', 'q ⊃ r ⇒ *q ∘ r', idq, idr);
  const a2 = k.to(a1, 'q ⇒ r ∘ *(q ⊃ r)');
  const a3 = k.by('imp_L', 'p ⊃ q ⇒ *p ∘ (r ∘ *(q ⊃ r))', idp, a2);
  const a4 = k.to(a3, '(p ∘ (p ⊃ q)) ∘ (q ⊃ r) ⇒ r');
  const a5 = k.by('A_l_m', 'p ∘ ((p ⊃ q) ∘ (q ⊃ r)) ⇒ r', a4);
  const a6 = k.by('P_l', '((p ⊃ q) ∘ (q ⊃ r)) ∘ p ⇒ r', a5);
  const a7 = k.by('imp_R', '(p ⊃ q) ∘ (q ⊃ r) ⇒ p ⊃ r', a6);
  const a8 = k.by('imp_R', 'p ⊃ q ⇒ (q ⊃ r) ⊃ (p ⊃ r)', a7);
  const a9 = k.by('Ip_ll', 'I ∘ (p ⊃ q) ⇒ (q ⊃ r) ⊃ (p ⊃ r)', a8);
  const ax1 = k.by('imp_R', 'I ⇒ (p ⊃ q) ⊃ ((q ⊃ r) ⊃ (p ⊃ r))', a9);
  // (¬p ⊃ p) ⊃ p
  const sp = k.to(idp, '*p ⇒ *p');
  const n = k.by('neg_R', '*p ⇒ ¬p', sp);
  const b1 = k.by('imp_L', '¬p ⊃ p ⇒ **p ∘ p', n, idp);
  const b2 = k.to(b1, '*p ∘ (¬p ⊃ p) ⇒ p');
  const b3 = k.to(b2, '*p ∘ *p ⇒ *(¬p ⊃ p)');
  const b4 = k.by('C_l', '*p ⇒ *(¬p ⊃ p)', b3);
  const b5 = k.to(b4, '¬p ⊃ p ⇒ p');
  const b6 = k.by('Ip_ll', 'I ∘ (¬p ⊃ p) ⇒ p', b5);
  const ax2 = k.by('imp_R', 'I ⇒ (¬p ⊃ p) ⊃ p', b6);
  // p ⊃ (¬p ⊃ q)
  const c1 = k.by('M_rr', '*p ⇒ *p ∘ q', sp);
  const c2 = k.by('neg_L', '¬p ⇒ *p ∘ q', c1);
  const c3 = k.to(c2, 'p ∘ ¬p ⇒ q');
  const c4 = k.by('imp_R', 'p ⇒ ¬p ⊃ q', c3);
  const c5 = k.by('Ip_ll', 'I ∘ p ⇒ ¬p ⊃ q', c4);
  const ax3 = k.by('imp_R', 'I ⇒ p ⊃ (¬p ⊃ q)', c5);
  return [ax1, ax2, ax3];
}

/** Interdefinition of [F] and <F> (Wan98 p. 42): four cut-free derivations. */
function interdefinition(k: DisplayKit): Proof[] {
  const idp = k.by('id', 'p ⇒ p');
  const starp = k.to(idp, '*p ⇒ *p');
  // [F]p ⇒ ¬<F>¬p
  const a1 = k.by('neg_L', '¬p ⇒ *p', starp);
  const a2 = k.to(a1, 'p ⇒ *¬p');
  const a3 = k.by('box_L', '□p ⇒ •*¬p', a2);
  const a4 = k.to(a3, '*•*¬p ⇒ *□p');
  const a5 = k.by('dia_L', '◇¬p ⇒ *□p', a4);
  const a6 = k.to(a5, '□p ⇒ *◇¬p');
  const boxToDia = k.by('neg_R', '□p ⇒ ¬◇¬p', a6);
  // ¬<F>¬p ⇒ [F]p
  const b1 = k.by('neg_R', '*p ⇒ ¬p', starp);
  const b2 = k.by('dia_R', '*•**p ⇒ ◇¬p', b1);
  const b3 = k.to(b2, '*◇¬p ⇒ •p');
  const b4 = k.by('neg_L', '¬◇¬p ⇒ •p', b3);
  const b5 = k.to(b4, '•¬◇¬p ⇒ p');
  const diaToBox = k.by('box_R', '¬◇¬p ⇒ □p', b5);
  // <F>p ⇒ ¬[F]¬p
  const c1 = k.by('box_L', '□¬p ⇒ •*p', k.by('neg_L', '¬p ⇒ *p', starp));
  const c2 = k.to(c1, '*•*p ⇒ *□¬p');
  const c3 = k.by('dia_L', '◇p ⇒ *□¬p', c2);
  const diaToNegBox = k.by('neg_R', '◇p ⇒ ¬□¬p', c3);
  // ¬[F]¬p ⇒ <F>p
  const d1 = k.by('dia_R', '*•*p ⇒ ◇p', idp);
  const d2 = k.to(d1, '•*◇p ⇒ *p');
  const d3 = k.by('neg_R', '•*◇p ⇒ ¬p', d2);
  const d4 = k.by('box_R', '*◇p ⇒ □¬p', d3);
  const d5 = k.to(d4, '*□¬p ⇒ ◇p');
  const negBoxToDia = k.by('neg_L', '¬□¬p ⇒ ◇p', d5);
  return [boxToDia, diaToBox, diaToNegBox, negBoxToDia];
}

/** The dual of a formula without implication (Kracht): swap ∧/∨ and [F]/<F>. */
function dual(f: Formula): Formula {
  if (f.kind !== 'app') return f;
  const swap: Record<string, string> = { and: 'or', or: 'and', box: 'dia', dia: 'box' };
  return { ...f, op: swap[f.op] ?? f.op, args: f.args.map(dual) };
}

describe('Wansing, DKt, DK and DCPL (Wan98 ch. 3)', () => {
  const kt = displayKit('dkt');
  const dk = displayKit('dk');
  const cpl = displayKit('dcpl');

  fact('DSP-30', 'Wan98 Thm. 3.14, Cors. 3.15 and 3.19, pp. 43-46 (theorems as I ⇒ A, sample)', () => {
    // the sampled direction: the theorem A of Kt (K, CPL) gives a cut-free proof of I ⇒ A
    closed(kt, kAxiom(kt), 'I ⇒ □(p ⊃ q) ⊃ (□p ⊃ □q)');
    closed(dk, kAxiom(dk), 'I ⇒ □(p ⊃ q) ⊃ (□p ⊃ □q)');
    // tense interaction (Wan98 p. 45): p ⊃ [F]<P>p
    const idp = kt.by('id', 'p ⇒ p');
    const t1 = kt.by('box_R', 'p ⇒ □◆p', kt.by('pdia_R', '•p ⇒ ◆p', idp));
    const t2 = kt.by('imp_R', 'I ⇒ p ⊃ □◆p', kt.by('Ip_ll', 'I ∘ p ⇒ □◆p', t1));
    closed(kt, t2, 'I ⇒ p ⊃ □◆p');
    // CPL: excluded middle
    const sp = cpl.to(cpl.by('id', 'p ⇒ p'), '*p ⇒ *p');
    const e1 = cpl.by('Ip_lr', '*p ∘ I ⇒ ¬p', cpl.by('neg_R', '*p ⇒ ¬p', sp));
    closed(cpl, cpl.by('or_R', 'I ⇒ p ∨ ¬p', cpl.to(e1, 'I ⇒ p ∘ ¬p')), 'I ⇒ p ∨ ¬p');
    // the logics differ exactly as their definition says (Def. 3.10, p. 40)
    expect(dk.calc.rules.has('pbox_R')).toBe(false);
    expect(kt.calc.rules.has('pbox_R')).toBe(true);
    expect(cpl.calc.rules.has('box_R')).toBe(false);
  });

  fact('DSP-31', 'Wan98 Lemma 3.16, p. 45 (⊢ X ⇒ τ1(X) and ⊢ τ2(X) ⇒ X, samples)', () => {
    const idp = kt.by('id', 'p ⇒ p');
    const idq = kt.by('id', 'q ⇒ q');
    // X = •p ∘ q: τ1 = <P>p ∧ q, τ2 = [F]p ∨ q
    closed(kt, kt.by('and_R', '•p ∘ q ⇒ ◆p ∧ q', kt.by('pdia_R', '•p ⇒ ◆p', idp), idq), '•p ∘ q ⇒ ◆p ∧ q');
    closed(kt, kt.by('or_L', '□p ∨ q ⇒ •p ∘ q', kt.by('box_L', '□p ⇒ •p', idp), idq), '□p ∨ q ⇒ •p ∘ q');
    // X = •(p ∘ q): τ1 = <P>(p ∧ q), τ2 = [F](p ∨ q)
    const pq = kt.by('and_R', 'p ∘ q ⇒ p ∧ q', idp, idq);
    closed(kt, kt.by('pdia_R', '•(p ∘ q) ⇒ ◆(p ∧ q)', pq), '•(p ∘ q) ⇒ ◆(p ∧ q)');
    const pq2 = kt.by('or_L', 'p ∨ q ⇒ p ∘ q', idp, idq);
    closed(kt, kt.by('box_L', '□(p ∨ q) ⇒ •(p ∘ q)', pq2), '□(p ∨ q) ⇒ •(p ∘ q)');
    // X = *p: τ1 = ¬p, τ2 = ¬p
    const sp = kt.to(idp, '*p ⇒ *p');
    closed(kt, kt.by('neg_R', '*p ⇒ ¬p', sp), '*p ⇒ ¬p');
    closed(kt, kt.by('neg_L', '¬p ⇒ *p', sp), '¬p ⇒ *p');
  });
  fact('DSP-32', 'Wan98 Thm. 3.17, Cors. 3.18 and 3.19, p. 46 (X ⇒ Y versus I ⇒ τ1(X) ⊃ τ2(Y), samples)', () => {
    const idp = kt.by('id', 'p ⇒ p');
    const idq = kt.by('id', 'q ⇒ q');
    // p ∘ (p ⊃ q) ⇒ q, and the theorem I ⇒ (p ∧ (p ⊃ q)) ⊃ q
    const mp = kt.to(kt.by('imp_L', 'p ⊃ q ⇒ *p ∘ q', idp, idq), 'p ∘ (p ⊃ q) ⇒ q');
    closed(kt, mp, 'p ∘ (p ⊃ q) ⇒ q');
    const f1 = kt.by('and_L', 'p ∧ (p ⊃ q) ⇒ q', mp);
    closed(kt, kt.by('imp_R', 'I ⇒ (p ∧ (p ⊃ q)) ⊃ q', kt.by('Ip_ll', 'I ∘ (p ∧ (p ⊃ q)) ⇒ q', f1)), 'I ⇒ (p ∧ (p ⊃ q)) ⊃ q');
    // •[F]p ⇒ p (τ1 = <P>[F]p), and the theorem I ⇒ <P>[F]p ⊃ p
    const box = kt.to(kt.by('box_L', '□p ⇒ •p', idp), '•□p ⇒ p');
    closed(kt, box, '•□p ⇒ p');
    const pd = kt.by('pdia_L', '◆□p ⇒ p', kt.by('box_L', '□p ⇒ •p', idp));
    closed(kt, kt.by('imp_R', 'I ⇒ ◆□p ⊃ p', kt.by('Ip_ll', 'I ∘ ◆□p ⇒ p', pd)), 'I ⇒ ◆□p ⊃ p');
    // DCPL against CPL: the same structural consequence, with the classical reading
    const cmp = cpl.to(cpl.by('imp_L', 'p ⊃ q ⇒ *p ∘ q', cpl.by('id', 'p ⇒ p'), cpl.by('id', 'q ⇒ q')), 'p ∘ (p ⊃ q) ⇒ q');
    closed(cpl, cmp, 'p ∘ (p ⊃ q) ⇒ q');
  });

  factTodo('DSP-33', 'Wan98 Obs. 3.11, p. 40 (unicity of the modal and tense connectives): a metatheorem; it needs a second copy of each connective');

  fact('DSP-34', 'Wan98 Obs. 3.12 and Ex. 3.13, p. 41 (Kracht duality)', () => {
    // [F](A ∧ B) ⇒ [F]A ∧ [F]B and its dual <F>A ∨ <F>B ⇒ <F>(A ∨ B)
    const idp = kt.by('id', 'p ⇒ p');
    const idq = kt.by('id', 'q ⇒ q');
    const l1 = kt.by('box_L', '□(p ∧ q) ⇒ •p', kt.by('and_L', 'p ∧ q ⇒ p', kt.by('M_lr', 'p ∘ q ⇒ p', idp)));
    const l2 = kt.by('box_L', '□(p ∧ q) ⇒ •q', kt.by('and_L', 'p ∧ q ⇒ q', kt.by('M_ll', 'p ∘ q ⇒ q', idq)));
    const r1 = kt.by('box_R', '□(p ∧ q) ⇒ □p', kt.to(l1, '•□(p ∧ q) ⇒ p'));
    const r2 = kt.by('box_R', '□(p ∧ q) ⇒ □q', kt.to(l2, '•□(p ∧ q) ⇒ q'));
    const both = kt.by('and_R', '□(p ∧ q) ∘ □(p ∧ q) ⇒ □p ∧ □q', r1, r2);
    const original = kt.by('C_l', '□(p ∧ q) ⇒ □p ∧ □q', both);
    closed(kt, original, '□(p ∧ q) ⇒ □p ∧ □q');

    const orP = kt.by('or_R', 'p ⇒ p ∨ q', kt.by('M_rr', 'p ⇒ p ∘ q', idp));
    const orQ = kt.by('or_R', 'q ⇒ p ∨ q', kt.by('M_rl', 'q ⇒ p ∘ q', idq));
    const dP = kt.by('dia_L', '◇p ⇒ ◇(p ∨ q)', kt.by('dia_R', '*•*p ⇒ ◇(p ∨ q)', orP));
    const dQ = kt.by('dia_L', '◇q ⇒ ◇(p ∨ q)', kt.by('dia_R', '*•*q ⇒ ◇(p ∨ q)', orQ));
    const dualProof = kt.by(
      'C_r',
      '◇p ∨ ◇q ⇒ ◇(p ∨ q)',
      kt.by('or_L', '◇p ∨ ◇q ⇒ ◇(p ∨ q) ∘ ◇(p ∨ q)', dP, dQ),
    );
    closed(kt, dualProof, '◇p ∨ ◇q ⇒ ◇(p ∨ q)');
    // the second sequent is the dual of the first, with the sides exchanged (Y^Δ ⇒ X^Δ)
    const sig = kt.calc.signature;
    const f = (t: string): Formula => parseFormula(t, sig);
    expect(dual(f('□p ∧ □q'))).toEqual(f('◇p ∨ ◇q'));
    expect(dual(f('□(p ∧ q)'))).toEqual(f('◇(p ∨ q)'));
  });

  fact('DSP-35', 'Wan98 pp. 44-45 (cut-free proofs: K axiom, Lukasiewicz axioms, modus ponens)', () => {
    // K axiom for [F] (p. 45), in DKt and in DK
    closed(kt, kAxiom(kt), 'I ⇒ □(p ⊃ q) ⊃ (□p ⊃ □q)');
    closed(dk, kAxiom(dk), 'I ⇒ □(p ⊃ q) ⊃ (□p ⊃ □q)');
    // A ⊃ [F]<P>A (p. 45) is checked in DSP-30
    // the three axioms of Lukasiewicz (p. 44), in DKt, DK and DCPL
    const goals = [
      'I ⇒ (p ⊃ q) ⊃ ((q ⊃ r) ⊃ (p ⊃ r))',
      'I ⇒ (¬p ⊃ p) ⊃ p',
      'I ⇒ p ⊃ (¬p ⊃ q)',
    ];
    for (const k of [kt, dk, cpl]) {
      lukasiewicz(k).forEach((p, i) => closed(k, p, goals[i] as string));
    }
    // modus ponens as a derived rule: I ⇒ p ⊃ q, I ⇒ p give I ⇒ q (with the cut, admissible by Thm. 3.14)
    const h1 = kt.hyp('I ⇒ p ⊃ q');
    const h2 = kt.hyp('I ⇒ p');
    const a = kt.by('imp_L', 'p ⊃ q ⇒ *I ∘ q', h2, kt.by('id', 'q ⇒ q'));
    const c = kt.cut('I ⇒ *I ∘ q', 'p ⊃ q', h1, a);
    const mp = kt.by('Im_ll', 'I ⇒ q', kt.to(c, 'I ∘ I ⇒ q'));
    expect(equalSequent(mp.conclusion, kt.S('I ⇒ q'))).toBe(true);
    expect(mp.hypotheses).toHaveLength(2);
  });

  fact('DSP-36', 'Wan98 p. 42 ([F]A ⇒ ¬<F>¬A and the interdefinition of [F] and <F>)', () => {
    const goals = ['□p ⇒ ¬◇¬p', '¬◇¬p ⇒ □p', '◇p ⇒ ¬□¬p', '¬□¬p ⇒ ◇p'];
    for (const k of [kt, dk]) {
      interdefinition(k).forEach((p, i) => closed(k, p, goals[i] as string));
    }
  });
});
