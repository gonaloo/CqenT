// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// P2.2: the calculi and the semantics of the transparent truth predicate. Facts of docs/fichas/
// verdad-calculos.md (VER-Z11, VER-Z19, VER-R13, VER-R12, VER-DR21, VER-ROS21) and of
// docs/fichas/verdad-semantica.md; the deduced ones are in tests/derived/truth.derived.test.ts.
// `ikt-s` is complete (Zar11 Thm. 4.9): its «refuted» is a proof of non-derivability in IKT.

import { describe, expect } from 'vitest';
import { assume } from '../../core/kernel';
import { atom } from '../../core/syntax/formula';
import { fact, factTodo } from '../helpers/fact';
import { classicallyValid } from '../helpers/gentzen2';
import { sequentPool, textOf } from '../helpers/pool';
import { check } from '../../core/meta/validity';
import { ruleCandidates } from '../../core/rules/match';
import { two } from '../../core/sequents/construct';
import { evalFormula } from '../../core/semantics/evaluate';
import type { Formula } from '../../core/syntax/formula';
import { isVacuous, leaf, pairStd } from '../../core/semantics/standard';
import { formulaKey } from '../../core/syntax/formulas';
import { fm, holds, infOf, query, reg, saturate, sigWith, stepIn } from '../helpers/truth';
import type { Query } from '../helpers/truth';
import { sequentKey } from '../../core/sequents/equal';
import { parseFormula } from '../../core/syntax/parse';
import { signatureWithNames } from '../../core/definitions/names';
import type { Sequent } from '../../core/sequents/types';

const yes = (q: Query, ...ts: string[]): void => {
  for (const t of ts) expect(q.prove(t).status, t).toBe('proved');
};
const no = (q: Query, ...ts: string[]): void => {
  for (const t of ts) expect(q.prove(t).status, t).toBe('refuted');
};

const zS = query('ikt-s', 'liar'); // cut-free, complete (Zar11 Thm. 4.9)
const zK = query('ikt', 'liar'); // with S, K-L, K-R as rules
const zS0 = query('ikt-s');
const zK0 = query('ikt');
/** Derivable both in the cut-free system and in IKT (they derive the same, Thm. 4.9). */
const both = (...ts: string[]): void => {
  for (const t of ts) {
    yes(zS, t);
    yes(zK, t);
  }
};

describe('VER-Z11: IK and IKT [Zar11]', () => {
  fact('VER-Z11-01', 'Zar11 Thm. 3.3, p. 512: LEM and exhaustion, also with φ = T λ', () => {
    both('⇒ p ⅋ ¬p', '⇒ p, ¬p', '⇒ T λ ⅋ ¬T λ', '⇒ T λ, ¬T λ');
  });

  fact('VER-Z11-02', 'Zar11 Thm. 3.4, p. 512 and p. 513: LNC, explosion and ¬(φ ⊗ ¬φ)', () => {
    both('p ⊗ ¬p ⇒', 'p, ¬p ⇒', '⇒ ¬(p ⊗ ¬p)', 'T λ ⊗ ¬T λ ⇒', 'T λ, ¬T λ ⇒');
  });

  fact('VER-Z11-03', 'Zar11 Thm. 3.5, p. 513: WRA0 and WRA1 (instances); full reductio is not admissible', () => {
    // if Γ ⇒ φ then Γ, ¬φ ⇒ ; if Γ, φ ⇒ then Γ ⇒ ¬φ
    for (const [prem, concl] of [
      ['p ⇒ p', 'p, ¬p ⇒'],
      ['p ⊗ q ⇒ p', 'p ⊗ q, ¬p ⇒'],
      ['⇒ p ⅋ ¬p', '¬(p ⅋ ¬p) ⇒'],
    ] as const) {
      yes(zS0, prem);
      yes(zS0, concl);
    }
    for (const [prem, concl] of [
      ['p, ¬p ⇒', '¬p ⇒ ¬p'],
      ['p ⊗ ¬p ⇒', '⇒ ¬(p ⊗ ¬p)'],
    ] as const) {
      yes(zS0, prem);
      yes(zS0, concl);
    }
  });

  fact('VER-Z11-04', 'Zar11 Thm. 3.6, p. 514: SDM0-SDM3 and their inverses', () => {
    both(
      'p ⊗ q ⇒ ¬(¬p ⅋ ¬q)',
      '¬(¬p ⅋ ¬q) ⇒ p ⊗ q',
      'p ⅋ q ⇒ ¬(¬p ⊗ ¬q)',
      '¬(¬p ⊗ ¬q) ⇒ p ⅋ q',
      '¬(p ⊗ q) ⇒ ¬p ⅋ ¬q',
      '¬p ⅋ ¬q ⇒ ¬(p ⊗ q)',
      '¬(p ⅋ q) ⇒ ¬p ⊗ ¬q',
      '¬p ⊗ ¬q ⇒ ¬(p ⅋ q)',
    );
  });

  fact('VER-Z11-05', 'Zar11 Thm. 3.8, p. 514: DNI and DNE', () => {
    both('p ⇒ ¬¬p', '¬¬p ⇒ p', 'T λ ⇒ ¬¬T λ', '¬¬T λ ⇒ T λ');
  });

  fact('VER-Z11-06', 'Zar11 Thm. 3.9, p. 515: simplification and addition', () => {
    both('p ⊗ q ⇒ p', 'p ⊗ q ⇒ q', 'p ⇒ p ⅋ q', 'q ⇒ p ⅋ q');
  });

  fact('VER-Z11-07', 'Zar11 Thm. 3.11, p. 515: finite adjunction and abjunction', () => {
    both('p, q ⇒ p ⊗ q', 'p ⅋ q ⇒ p, q');
  });

  fact('VER-Z11-08', 'Zar11 Thms. 3.13-3.14, p. 516: WRC and ITDD (instances)', () => {
    // from Γ0, φ0 ⇒ Δ0, ψ0 and Γ1, φ1 ⇒ Δ1, ψ1: Γ0, Γ1, φ0 ⅋ φ1 ⇒ Δ0, Δ1, ψ0 ⅋ ψ1
    both('r, p ⇒ s, p', 'q ⇒ q', 'r, p ⅋ q ⇒ s, p ⅋ q');
    // from Γ0, φ0 ⇒ ∅ and Γ1, φ1 ⇒ ∅: Γ0, Γ1, φ0 ⅋ φ1 ⇒ ∅
    both('p, ¬p ⇒', 'q ⊗ ¬q ⇒', 'p ⅋ (q ⊗ ¬q), ¬p ⇒');
  });

  fact('VER-Z11-09', 'Zar11 Thm. 3.15, p. 516: modus ponens', () => {
    both('p, p → q ⇒ q', 'T λ, T λ → p ⇒ p');
  });

  fact('VER-Z11-10', 'Zar11 Thm. 3.16, p. 517: PS and NP', () => {
    both('p ⇒ q → p', '¬p ⇒ p → q');
  });

  fact('VER-Z11-11', 'Zar11 Thm. 3.17, p. 518: NC and FATC', () => {
    both(
      'p → q ⇒ ¬(p ⊗ ¬q)',
      '¬(p ⊗ ¬q) ⇒ p → q',
      'p → q ⇒ ¬p ⅋ q',
      '¬p ⅋ q ⇒ p → q',
    );
  });

  fact('VER-Z11-12', 'Zar11 Def. 3.18 and Thm. 3.19, p. 519: in IKW^X contraction on φ ∈ X is admissible', () => {
    const q = query('ikw-all');
    // the axioms of the definition are rules of the system
    yes(q, '⇒ p → p ⊗ p', '⇒ p ⅋ p → p');
    // contraction on p: from p, p ⇒ p ⊗ p (derivable in IK) to p ⇒ p ⊗ p, by SPSC and S
    yes(q, 'p, p ⇒ p ⊗ p');
    const ax = stepIn(q, 'spsc', '⇒ p → p ⊗ p', []);
    const i1 = stepIn(q, 'id', 'p ⇒ p', []);
    const i2 = stepIn(q, 'id', 'p ⊗ p ⇒ p ⊗ p', []);
    const mp = stepIn(q, 'imp_L', 'p → p ⊗ p, p ⇒ p ⊗ p', [i1, i2]);
    const c = stepIn(q, 'cut_split', 'p ⇒ p ⊗ p', [ax, mp], { A: fm(q, 'p → p ⊗ p') });
    expect(c.hypotheses).toEqual([]);
    // the dual one, on the right: p ⅋ p ⇒ p
    const bx = stepIn(q, 'sbsd', '⇒ p ⅋ p → p', []);
    const j1 = stepIn(q, 'id', 'p ⅋ p ⇒ p ⅋ p', []);
    const j2 = stepIn(q, 'id', 'p ⇒ p', []);
    const mq = stepIn(q, 'imp_L', 'p ⅋ p → p, p ⅋ p ⇒ p', [j1, j2]);
    stepIn(q, 'cut_split', 'p ⅋ p ⇒ p', [bx, mq], { A: fm(q, 'p ⅋ p → p') });
    // without the axioms the contraction is not admissible
    no(zS0, 'p ⇒ p ⊗ p', 'p ⅋ p ⇒ p');
  });

  factTodo('VER-Z11-13', 'Zar11 Cor. 3.20, p. 519: IKW^X with X = all formulas is classical logic (the comparison over a pool needs Cut in the search)');

  fact('VER-Z11-14', 'Zar11 Thm. 3.21, p. 519: IKT is naive (T-introduction and T-elimination)', () => {
    both('p ⇒ T⌜p⌝', 'T⌜p⌝ ⇒ p', 'p ⊗ q ⇒ T⌜p ⊗ q⌝', 'T⌜p ⊗ q⌝ ⇒ p ⊗ q', '¬p ⇒ T⌜¬p⌝');
  });

  fact('VER-Z11-15', 'Zar11 Thm. 3.22, p. 519: intersubstitutivity (T⌜T⌜p⌝⌝ for p)', () => {
    // Γ, φ0 ⇒ Δ iff Γ, φ1 ⇒ Δ with φ1 from φ0 changing p for T⌜p⌝ (here with φ0 = p ⊗ q)
    for (const [a, b] of [
      ['p ⊗ q ⇒ q', 'T⌜p⌝ ⊗ q ⇒ q'],
      ['p ⇒ p', 'T⌜T⌜p⌝⌝ ⇒ p'],
      ['⇒ p ⅋ ¬p', '⇒ T⌜p⌝ ⅋ ¬T⌜p⌝'],
    ] as const) {
      yes(zS0, a);
      yes(zS0, b);
    }
    no(zS0, 'p ⊗ q ⇒ r', 'T⌜p⌝ ⊗ q ⇒ r');
  });

  fact('VER-Z11-16', 'Zar11 Cors. 3.24-3.25, p. 520: conditional naivety', () => {
    both('⇒ p → T⌜p⌝', '⇒ T⌜p⌝ → p');
  });

  fact('VER-Z11-17', 'Zar11 Cor. 3.26, p. 520: bivalence', () => {
    both('⇒ T⌜p⌝ ⅋ T⌜¬p⌝');
  });

  fact('VER-Z11-18', 'Zar11 Cor. 3.27, p. 521: contravalence', () => {
    both('T⌜p⌝ ⊗ T⌜¬p⌝ ⇒', '⇒ ¬(T⌜p⌝ ⊗ T⌜¬p⌝)');
  });

  fact('VER-Z11-19', 'Zar11 Cor. 3.28, p. 521: the eight truth-functional laws', () => {
    both(
      '⇒ T⌜¬p⌝ → ¬T⌜p⌝',
      '⇒ ¬T⌜p⌝ → T⌜¬p⌝',
      '⇒ T⌜p ⊗ q⌝ → T⌜p⌝ ⊗ T⌜q⌝',
      '⇒ T⌜p⌝ ⊗ T⌜q⌝ → T⌜p ⊗ q⌝',
      '⇒ T⌜p ⅋ q⌝ → T⌜p⌝ ⅋ T⌜q⌝',
      '⇒ T⌜p⌝ ⅋ T⌜q⌝ → T⌜p ⅋ q⌝',
      '⇒ T⌜p → q⌝ → (T⌜p⌝ → T⌜q⌝)',
      '⇒ (T⌜p⌝ → T⌜q⌝) → T⌜p → q⌝',
    );
  });

  fact('VER-Z11-20', 'Zar11 p. 522: preservation of truth by modus ponens', () => {
    both('⇒ T⌜p⌝ ⊗ T⌜p → q⌝ → T⌜q⌝');
  });

  fact('VER-Z11-21', 'Zar11 Thm. 3.29, p. 524: finite form (minimal instance)', () => {
    both('⇒ T⌜p⌝ → T⌜p⌝', '⇒ T⌜p⌝ ⊗ T⌜q⌝ → T⌜q⌝ ⅋ T⌜r⌝ ⅋ T⌜p⌝');
  });

  fact('VER-Z11-22', 'Zar11 pp. 501-502, 526, 532: the liar uses T λ twice; T λ alone does not suffice', () => {
    both('T λ, T λ ⇒ T λ ⊗ ¬T λ', 'T λ, T λ ⇒');
    no(zS, 'T λ ⇒');
  });

  fact('VER-Z11-23', 'Zar11 p. 503 and p. 523: Curry needs T c twice; T c ⇒ Q is not derivable', () => {
    const c = query('ikt-s', 'curry', { B: atom('q') });
    const ck = query('ikt', 'curry', { B: atom('q') });
    yes(c, 'T c, T c ⇒ q');
    yes(ck, 'T c, T c ⇒ q');
    no(c, '⇒ q');
    // T c ⇒ q is not derivable: with it, →R, T-R and S would give ⇒ q (the argument of p. 523, checked by the kernel)
    const h = assume(ck.calc, ck.seq('T c ⇒ q'));
    const imp = stepIn(ck, 'imp_R', '⇒ T c → q', [h]);
    const tc = stepIn(ck, 'T_R', '⇒ T c', [imp]);
    const q0 = stepIn(ck, 'cut_split', '⇒ q', [tc, h], { A: fm(ck, 'T c') });
    expect(q0.hypotheses).toHaveLength(1);
    expect(q0.conclusion).toEqual(ck.seq('⇒ q'));
  });

  fact('VER-Z11-24', 'Zar11 Cor. 4.10, p. 532: ⇒ is not derivable (IKT is minimally consistent)', () => {
    no(zS, '⇒');
    expect(zK.prove('⇒').status).not.toBe('proved');
  });

  fact('VER-Z11-25', 'Zar11 Cor. 4.11, p. 532: nothing without ¬, → and T is derivable on its own', () => {
    no(zS, '⇒ p ⅋ q', 'p ⊗ q ⇒', '⇒ p', 'p ⇒');
  });

  fact('VER-Z11-26', 'Zar11 Cor. 4.12, p. 532: there are φ, ψ with φ ⇒ ψ not derivable', () => {
    no(zS, 'p ⇒ q');
  });

  fact('VER-Z11-27', 'Zar11 Cor. 4.13, p. 532: not both φ ⇒ and ¬φ ⇒, not both ⇒ φ and ⇒ ¬φ (T λ: neither)', () => {
    no(zS, 'p ⇒', '¬p ⇒', '⇒ p', '⇒ ¬p');
    no(zS, '⇒ T λ', 'T λ ⇒', '⇒ ¬T λ', '¬T λ ⇒');
  });

  fact('VER-Z11-28', 'Zar11 Cor. 4.14, p. 532: contraction is not admissible in IK or IKT', () => {
    yes(zS, 'T λ, T λ ⇒');
    no(zS, 'T λ ⇒');
    yes(zS, '⇒ T λ, T λ');
    no(zS, '⇒ T λ');
    // IK without T
    yes(zS0, 'p, p ⇒ p ⊗ p');
    no(zS0, 'p ⇒ p ⊗ p');
  });

  fact('VER-Z11-29', 'Zar11 Thm. 4.9, p. 526: S is eliminable: the cut-free system derives what IKT derives', () => {
    // IKT proves with S (a hand derivation) what ikt-s proves without: the cut of q from p ⇒ q ⊗ ¬q? no: of p ⇒ p
    const k = zK0;
    const i1 = stepIn(k, 'id', 'p ⇒ p', []);
    const i2 = stepIn(k, 'id', 'p ⇒ p', []);
    const ct = stepIn(k, 'cut_split', 'p ⇒ p', [i1, i2], { A: fm(k, 'p') });
    expect(ct.conclusion).toEqual(k.seq('p ⇒ p'));
    yes(zS0, 'p ⇒ p');
    expect(zK0.logic.equivalentTo[0]?.logic).toBe('ikt-s');
    expect(zS0.logic.search.complete).toBe(true);
    expect(zS0.logic.search.completeSource).toContain('Thm. 4.9');
  });
});

describe('VER-Z19: IKT with t and f [Zar19]', () => {
  const tf = query('ikt-tf');

  fact('VER-Z19-01', 'Zar19 pp. 183-184: ⇒ t and f ⇒ are axioms', () => {
    yes(tf, '⇒ t', 'f ⇒');
    expect(tf.calc.rules.get('one_R')?.premises).toEqual([]);
    expect(tf.calc.rules.get('bot_L')?.premises).toEqual([]);
  });

  fact('VER-Z19-03', 'Zar19 p. 184: the rules for t and f with empty contexts, and the rules of IKT', () => {
    yes(tf, '⇒ t ⅋ f', 't ⊗ f ⇒', 'T⌜p⌝ ⇒ p', 'p ⇒ t', 'f ⇒ p');
    expect([...tf.calc.rules.keys()]).toEqual(
      expect.arrayContaining(['one_L', 'one_R', 'bot_L', 'bot_R', 'T_L', 'T_R', 'cut_split']),
    );
  });
});

describe('VER-R13: ST with T of two sides [Rip13]', () => {
  const st = query('st-t', 'liar');
  const st0 = query('st-t');

  fact('VER-R13-01', 'Rip13 Fact 1, p. 8-9: without T, ST derives Γ ⇒ Δ iff CL does (pool over p, q)', () => {
    const pool = sequentPool(['p', '¬p', 'p ∧ q', 'p ∨ q', 'p ⊃ q'], 2);
    for (const s of pool) {
      const t = textOf(s);
      expect(st0.derivable(t), t).toBe(classicallyValid(st0.inf(t)));
    }
  });

  fact('VER-R13-02', 'Rip13 Fact 2, p. 9: classical inferences hold under every uniform substitution', () => {
    // A = T λ in: ⇒ A ∨ ¬A, A ∧ ¬A ⇒, A, A ⊃ B ⇒ B, A ⊃ (A ⊃ B) ⇒ A ⊃ B
    yes(st, '⇒ T λ ∨ ¬T λ', 'T λ ∧ ¬T λ ⇒', 'T λ, T λ ⊃ p ⇒ p', 'T λ ⊃ (T λ ⊃ p) ⇒ T λ ⊃ p');
    yes(st, '⇒ λ ∨ ¬λ', 'λ ∧ ¬λ ⇒', 'λ, λ ⊃ p ⇒ p', 'λ ⊃ (λ ⊃ p) ⇒ λ ⊃ p');
  });

  fact('VER-R13-03', 'Rip13 p. 9: reflexivity, monotonicity, deduction theorem and cases hold in ST (instances with T λ)', () => {
    const fs = ['T λ', '¬T λ', 'p'];
    // reflexivity and monotonicity: if Γ ∩ Δ ≠ ∅ then Γ ⇒ Δ; and it is kept when Γ and Δ grow
    yes(st, 'T λ, p ⇒ T λ', 'p ⇒ p, T λ', 'T λ, ¬T λ, p ⇒ ¬T λ, q');
    // the deduction theorem: Γ, A ⇒ B, Δ iff Γ ⇒ A ⊃ B, Δ
    for (const a of fs) {
      for (const b of fs) {
        for (const g of ['', 'p']) {
          const l = `${g === '' ? '' : `${g}, `}${a} ⇒ ${b}`;
          const r = `${g === '' ? '' : `${g} `}⇒ ${a} ⊃ ${b}`.replace(/^ /, '');
          expect(st.derivable(l), l).toBe(st.derivable(r));
        }
      }
    }
    // classical reduction: Γ, ¬A ⇒ A, Δ iff Γ ⇒ A, Δ
    for (const a of fs) expect(st.derivable(`¬${a} ⇒ ${a}`)).toBe(st.derivable(`⇒ ${a}`));
  });

  fact('VER-R13-04', 'Rip13 §2.3, p. 7: the liar: ⇒ λ and λ ⇒ are derivable in ST without Cut', () => {
    yes(st, '⇒ λ', 'λ ⇒');
    expect(st.calc.rules.has('cut_split')).toBe(false);
  });

  fact('VER-R13-05', 'Rip13 §3, p. 8: ⇒ is not derivable in ST; with Cut on λ it is', () => {
    no(st, '⇒');
    // ST plus a Cut: the empty sequent follows from ⇒ T λ and T λ ⇒ (derived by hand)
    const doc = reg.logicDoc('st-t');
    const cutRule = {
      id: 'cut',
      role: 'structural',
      structural: { kind: 'cut' },
      label: { unicode: 'Cut', latex: '\\mathrm{Cut}' },
      premises: ['Γ ⇒ Δ, A', 'A, Γ ⇒ Δ'],
      conclusion: 'Γ ⇒ Δ',
    };
    const withCut = reg.compileDoc({ ...doc, id: 'st-t-cut', rules: [...(doc.rules ?? []), cutRule] } as typeof doc);
    const sig = sigWith('st-t', 'liar');
    const q = {
      ...st,
      calc: { ...withCut.calculus, signature: sig },
      seq: (t: string) => st.seq(t),
    } as Query;
    const idp = stepIn(q, 'id', 'T λ ⇒ T λ', []);
    const l1 = stepIn(q, 'neg_R', '⇒ T λ, ¬T λ', [idp]);
    const right = stepIn(q, 'T_R', '⇒ T λ', [l1]);
    const r1 = stepIn(q, 'neg_L', '¬T λ, T λ ⇒', [idp]);
    const left = stepIn(q, 'T_L', 'T λ ⇒', [r1]);
    const empty = stepIn(q, 'cut', '⇒', [right, left], { A: fm(q, 'T λ') });
    expect(empty.hypotheses).toEqual([]);
    expect(empty.conclusion).toEqual(q.seq('⇒'));
  });

  fact('VER-R13-07', 'Rip13 Facts 4-5, p. 12: ST is sound and complete for the KK models (pool with λ)', () => {
    const fs = ['T λ', '¬T λ', 'p', '¬p', 'T λ ∧ p', 'T λ ∨ p'];
    for (const s of sequentPool(fs, 2)) {
      const t = textOf(s);
      expect(st.derivable(t), t).toBe(st.isValid(t));
    }
  });

  fact('VER-R13-08', 'Rip13 Fact 6 and Def. 3, pp. 12-13: K3T and LPT are sublogics of ST; limited cut II', () => {
    const [ss, st_, tt] = ['k3⁺', 'st⁺', 'lp⁺'].map((id) => {
      const s = reg.semLogic(`kleene-truth:${id}`);
      return { ...s, signature: signatureWithNames(s.signature, reg.namesDoc('liar')) };
    }) as [ReturnType<typeof reg.semLogic>, ReturnType<typeof reg.semLogic>, ReturnType<typeof reg.semLogic>];
    const fs = ['T λ', '¬T λ', 'p', '¬p'];
    for (const s of sequentPool(fs, 2)) {
      const t = textOf(s);
      if (holds(ss, t)) expect(holds(st_, t), t).toBe(true);
      if (holds(tt, t)) expect(holds(st_, t), t).toBe(true);
    }
    // Γ, A ⊨st Δ and Γ ⊨ss A, Δ give Γ ⊨st Δ; Γ ⊨st A, Δ and Γ, A ⊨tt Δ give Γ ⊨st Δ
    const sides = (['', 'p', 'T λ', '¬T λ'] as const).map((x) => x);
    for (const g of sides) {
      for (const d of sides) {
        for (const a of ['T λ', '¬T λ', 'p']) {
          const G = g === '' ? '' : `${g}, `;
          const D = d === '' ? '' : `, ${d}`;
          const base = `${g === '' ? '' : `${g} `}⇒${d === '' ? '' : ` ${d}`}`;
          if (holds(st_, `${G}${a} ⇒${D.slice(1)}`) && holds(ss, `${g} ⇒ ${a}${D}`.trim())) {
            expect(holds(st_, base), base).toBe(true);
          }
          if (holds(st_, `${g} ⇒ ${a}${D}`.trim()) && holds(tt, `${G}${a} ⇒${D.slice(1)}`)) {
            expect(holds(st_, base), base).toBe(true);
          }
        }
      }
    }
  });
});

describe('VER-R12: the two three-sided systems [R12] (CAL-H58, CAL-H59)', () => {
  const disj = query('st-3sk-t', 'liar');
  // the sequents of the liar with Ξ, Θ, Σ in {∅, Tλ, ¬Tλ}: a universe closed under the rules of T
  const universe = (q: Query): Sequent[] => {
    const subsets = (xs: string[]): string[][] => xs.reduce<string[][]>((acc, x) => [...acc, ...acc.map((s) => [...s, x])], [[]]);
    const fs = ['T λ', '¬T λ'];
    const out: Sequent[] = [];
    for (const a of subsets(fs)) for (const b of subsets(fs)) for (const c of subsets(fs)) {
      out.push(q.seq(`${a.join(', ')} | ${b.join(', ')} | ${c.join(', ')}`));
    }
    return out;
  };

  fact('CAL-H58', 'R12 Fact 4.2, pp. 367-368: ∅ | λ | ∅ is derivable with Cut and not without Cut (the disjunctive system with T)', () => {
    const goal = '| ¬T λ |';
    // without Cut: exhaustive saturation of the cut-free rules over the closed universe
    const derived = saturate(disj.calc, universe(disj), (id) => id.startsWith('cut'));
    expect(derived.has(sequentKey(disj.seq(goal)))).toBe(false);
    // every derivable sequent of the universe has Ξ or Σ non empty (the argument of the source)
    for (const s of universe(disj)) {
      if (s.fmt !== 'three' || !derived.has(sequentKey(s))) continue;
      expect(s.zero.length + s.one.length, JSON.stringify(s)).toBeGreaterThan(0);
    }
    // with Cut(0,1) on T λ (the two premises are cut-free derivable)
    const a = disj.prove('T λ | ¬T λ |');
    const b = disj.prove('| ¬T λ | T λ');
    expect(a.status).toBe('proved');
    expect(b.status).toBe('proved');
    if (a.status !== 'proved' || b.status !== 'proved') return;
    const concl = stepIn(disj, 'cut_01', goal, [a.proof, b.proof], { A: parseFormula('T λ', disj.calc.signature) });
    expect(concl.hypotheses).toEqual([]);
    expect(concl.conclusion).toEqual(disj.seq(goal));
  });

  fact('CAL-H59', 'R12 Fact 4.4, Thm. 5.5 and Cor. 5.6: Cut is admissible in the negated conjunctive system (over the liar universe)', () => {
    const nc = query('r12-nc', 'liar');
    const fs = ['T λ', '¬T λ'];
    const subsets = fs.reduce<string[][]>((acc, x) => [...acc, ...acc.map((s) => [...s, x])], [[]]);
    const text = (z: string[], h: string[], o: string[]): string => `${z.join(', ')} | ${h.join(', ')} | ${o.join(', ')}`;
    const triples = subsets.flatMap((z) => subsets.flatMap((h) => subsets.map((o) => [z, h, o] as const)));
    const free = saturate(nc.calc, triples.map(([z, h, o]) => nc.seq(text(z, h, o))), (id) => id === 'cut');
    const inFree = (z: string[], h: string[], o: string[]): boolean => free.has(sequentKey(nc.seq(text(z, h, o))));
    const add = (xs: string[], a: string): string[] => (xs.includes(a) ? xs : [...xs, a]);
    let cuts = 0;
    for (const a of fs) {
      for (const [z, h, o] of triples) {
        // Ξ, A | Θ | Σ ; Ξ | Θ, A | Σ ; Ξ | Θ | Σ, A  /  Ξ | Θ | Σ
        if (inFree(add(z, a), h, o) && inFree(z, add(h, a), o) && inFree(z, h, add(o, a))) {
          cuts++;
          expect(inFree(z, h, o), `Cut on ${a}: ${text(z, h, o)}`).toBe(true);
        }
      }
    }
    // the instance of Fact 4.2 is not derivable (and, with Cut admissible, it is not derivable with Cut either)
    expect(inFree([], ['¬T λ'], [])).toBe(false);
    expect(cuts).toBeGreaterThan(0);
  });
});

// ------------------------------------------------------------------ the four notions of R12 and Rip13 (semantics)

type Fam = 'st' | 'ts' | 'lp' | 'k3';
/** ST⁺, TS⁺, LP⁺, K3⁺ over strong Kleene with the table of names `names` (and ⊤, ⊥ when `consts`). */
function fam(x: Fam, names?: string, consts = false, args: Record<string, ReturnType<typeof atom>> = {}) {
  const s = reg.semLogic(`kleene-truth:${x}${consts ? '+⊤⊥' : ''}⁺`);
  return names === undefined ? s : { ...s, signature: signatureWithNames(s.signature, reg.namesDoc(names), args) };
}
const NOTION: Record<'ss' | 'st' | 'tt' | 'ts', Fam> = { ss: 'k3', st: 'st', tt: 'lp', ts: 'ts' };
/** Does the inference hold in each of the four notions? Order: ss, st, tt, ts. */
const four = (text: string, names = 'liar', consts = false): [boolean, boolean, boolean, boolean] =>
  (['ss', 'st', 'tt', 'ts'] as const).map((mn) => holds(fam(NOTION[mn], names, consts), text)) as [
    boolean,
    boolean,
    boolean,
    boolean,
  ];

describe('VER-R12: the KK models and the four notions [R12, Rip13]', () => {
  fact('VER-R12-01', 'R12 Cor. 3.7 and Thm. 3.9, pp. 359-360: without T every notion is the one of strong Kleene; ST is classical', () => {
    const pool = sequentPool(['p', '¬p', 'p ∧ q', 'p ∨ q'], 2);
    for (const x of ['st', 'ts', 'lp', 'k3'] as const) {
      const withT = fam(x);
      const plain = reg.semLogic(`kleene-basic:${x}`);
      for (const s of pool) {
        const text = textOf(s);
        expect(holds(withT, text), `${x} ${text}`).toBe(holds(plain, text));
      }
    }
    for (const s of pool) expect(holds(fam('st'), textOf(s))).toBe(classicallyValid(query('st-t').inf(textOf(s))));
  });

  fact('VER-R12-02', 'R12 Cor. 3.5, p. 359: T-transforms keep the validity in the four notions (T λ ⇒ λ and p ⇒ p)', () => {
    for (const [a, b] of [
      ['T⌜p⌝ ⇒ p', 'p ⇒ p'],
      ['T⌜p⌝ ⇒ T⌜p⌝', 'p ⇒ p'],
      ['T⌜p ∧ q⌝ ⇒ p', 'p ∧ q ⇒ p'],
      ['⇒ T⌜p⌝ ∨ ¬p', '⇒ p ∨ ¬p'],
    ] as const) {
      expect(four(a), `${a} / ${b}`).toEqual(four(b));
    }
  });

  fact('VER-R12-03', 'R12 Fact 3.8, p. 359: classical inferences hold with T-instances in ST: ⇒ λ ∨ ¬λ, λ ∧ ¬λ ⇒ ⊥', () => {
    const st = fam('st', 'liar', true);
    expect(holds(st, '⇒ λ ∨ ¬λ')).toBe(true);
    expect(holds(st, 'λ ∧ ¬λ ⇒ ⊥')).toBe(true);
    expect(holds(st, '⇒ T λ ∨ ¬T λ')).toBe(true);
    expect(holds(st, 'λ, λ ⊃ ⊥ ⇒ ⊥')).toBe(true);
  });

  fact('VER-R12-04', 'R12 Defs. 2.2-2.3, p. 356: the liar in the four notions, with counter-model T λ = ½ [deduced table]', () => {
    // order: ss, st, tt, ts
    expect(four('⇒ λ ∨ ¬λ')).toEqual([false, true, true, false]);
    expect(four('⇒ λ')).toEqual([false, true, true, false]);
    expect(four('λ ∧ ¬λ ⇒')).toEqual([true, true, false, false]);
    expect(four('λ ⇒')).toEqual([true, true, false, false]);
    expect(four('⇒ ⊤', 'liar', true)).toEqual([true, true, true, true]);
    expect(four('⊥ ⇒', 'liar', true)).toEqual([true, true, true, true]);
    const kTl = formulaKey(parseFormula('T λ', fam('st', 'liar').signature));
    const sem = fam('k3', 'liar');
    const v = check(sem, infOf(sem, '⇒ λ'));
    expect(!v.valid && v.counterexample.kind === 'valuation' ? v.counterexample.v.get(kTl) : undefined).toBe(1); // ½
  });

  fact('VER-R12-05', 'R12 Cor. 3.5, p. 359: T λ ⇒ λ and λ ⇒ T λ: valid in ss, st and tt, not in ts', () => {
    expect(four('T λ ⇒ λ')).toEqual([true, true, true, false]);
    expect(four('λ ⇒ T λ')).toEqual([true, true, true, false]);
  });

  fact('VER-R12-06', 'R12 Fact 3.15, p. 361: ⊤ ⊨st λ ∧ ¬λ, λ ∧ ¬λ ⊨st ⊥ and ⊤ ⊭st ⊥ (st is not transitive)', () => {
    const st = fam('st', 'liar', true);
    expect(holds(st, '⊤ ⇒ λ ∧ ¬λ')).toBe(true);
    expect(holds(st, 'λ ∧ ¬λ ⇒ ⊥')).toBe(true);
    expect(holds(st, '⊤ ⇒ ⊥')).toBe(false);
    // Rip13 pp. 7-8: ⇒ λ and λ ⇒ hold, the empty sequent holds in no notion
    expect(four('⇒').every((b) => !b)).toBe(true);
    expect(holds(st, '⇒ λ') && holds(st, 'λ ⇒')).toBe(true);
  });

  fact('VER-R12-07', 'R12 Facts 3.10-3.14, pp. 360-361: reflexivity, ¬ and ⊃ moves, fusion of premises (pool with T λ)', () => {
    const st = fam('st', 'liar');
    const fs = ['T λ', '¬T λ', 'p'];
    for (const s of sequentPool(fs, 2)) {
      const l = s.left;
      const r = s.right;
      if (l.length === 0 || r.length === 0) continue;
      const text = textOf(s);
      // Γ, A ⇒ B, Δ iff Γ ⇒ ¬A, B, Δ  (A the first of Γ, rest as is)
      const [a, ...gamma] = l as [string, ...string[]];
      const moved = `${gamma.join(', ')} ⇒ ¬${a}${r.length > 0 ? `, ${r.join(', ')}` : ''}`.trim();
      expect(holds(st, text), `${text} / ${moved}`).toBe(holds(st, moved));
      // reflexivity: a shared formula
      if (l.some((f) => r.includes(f))) expect(holds(st, text)).toBe(true);
      // fusion: Γ ⊨ Δ iff ⋀Γ ⊨ ⋁Δ
      const fused = `${l.join(' ∧ ')} ⇒ ${r.join(' ∨ ')}`;
      expect(holds(st, text), `${text} / ${fused}`).toBe(holds(st, fused));
    }
  });

  fact('VER-R12-08', 'R12 Fact 3.16, p. 362: limited transitivity (conditions (ii) and (iii)) over a pool with λ', () => {
    const st = fam('st', 'liar');
    const ss = fam('k3', 'liar');
    const tt = fam('lp', 'liar');
    const fs = ['', 'p', 'T λ', '¬T λ'];
    const cat = (a: string, b: string): string => [a, b].filter((x) => x !== '').join(', ');
    for (const g of fs) for (const g2 of fs) for (const d of fs) for (const d2 of fs) {
      for (const a of ['T λ', 'p', '¬T λ']) {
        // (ii) Γ ⊨st A, Δ and Γ', A ⊨tt Δ'  give  Γ, Γ' ⊨st Δ, Δ'
        if (holds(st, `${g} ⇒ ${cat(a, d)}`) && holds(tt, `${cat(g2, a)} ⇒ ${d2}`)) {
          expect(holds(st, `${cat(g, g2)} ⇒ ${cat(d, d2)}`), `(ii) ${g}|${g2}|${d}|${d2}|${a}`).toBe(true);
        }
        // (iii) Γ, A ⊨st Δ and Γ' ⊨ss A, Δ'  give  Γ, Γ' ⊨st Δ, Δ'
        if (holds(st, `${cat(g, a)} ⇒ ${d}`) && holds(ss, `${g2} ⇒ ${cat(a, d2)}`)) {
          expect(holds(st, `${cat(g, g2)} ⇒ ${cat(d, d2)}`), `(iii) ${g}|${g2}|${d}|${d2}|${a}`).toBe(true);
        }
      }
    }
  });

  fact('VER-R12-09', 'R12 Fact 3.17, p. 362: the transitivity fails exactly when 𝔐 ∩ 𝔐\' has A = ½ (instance: Γ = Γ\' = Δ = Δ\' = ∅, A = λ)', () => {
    const st = fam('st', 'liar');
    expect(holds(st, '⇒ λ')).toBe(true);
    expect(holds(st, 'λ ⇒')).toBe(true);
    expect(holds(st, '⇒')).toBe(false);
  });

  fact('VER-R12-10', 'R12 Defs. 4.1 and 4.3: ∅ | λ | ∅ is valid (disjunctive) and invalid (negated conjunctive); ∅ | ∅ | ∅ is invalid in both', () => {
    const d = query('st-3sk-t', 'liar');
    const c = query('r12-nc', 'liar');
    expect(d.validSeq('| ¬T λ |').valid).toBe(true);
    expect(c.validSeq('| ¬T λ |').valid).toBe(false);
    expect(d.validSeq('| |').valid).toBe(false);
    expect(c.validSeq('| |').valid).toBe(false);
  });

  fact('VER-R12-11', 'R12 Fact 4.5, p. 370: Γ ⊨mn Δ iff the sequent of the encoding is valid (disjunctive system)', () => {
    const fs = ['T λ', '¬T λ', 'p'];
    const pool = sequentPool(fs, 2);
    const dis = { ss: query('k3t', 'liar'), st: query('st-3sk-t', 'liar'), tt: query('lpt', 'liar') };
    for (const s of pool) {
      const text = textOf(s);
      for (const mn of ['ss', 'st', 'tt'] as const) {
        expect(dis[mn].isValid(text), `${mn} ${text}`).toBe(holds(fam(NOTION[mn], 'liar'), text));
      }
      // ts: Γ | ∅ | Δ
      const ts = `${s.left.join(', ')} | | ${s.right.join(', ')}`;
      expect(dis.st.validSeq(ts).valid, `ts ${text}`).toBe(holds(fam('ts', 'liar'), text));
    }
  });

  fact('VER-R12-12', 'R12 Fact 4.6, pp. 370-371: Γ ⊨mn Δ iff the sequents of the negated conjunctive system are valid', () => {
    const c = query('r12-nc', 'liar');
    const fs = ['T λ', '¬T λ', 'p'];
    const subsets = (xs: readonly string[]): string[][] => xs.reduce<string[][]>((acc, x) => [...acc, ...acc.map((s) => [...s, x])], [[]]);
    /** the pairs of sets (X1, X2) with X1 ∪ X2 = xs */
    const covers = (xs: readonly string[]): [string[], string[]][] =>
      subsets(xs).flatMap((a) => subsets(xs).filter((b) => xs.every((x) => a.includes(x) || b.includes(x))).map((b): [string[], string[]] => [a, b]));
    const sq = (z: readonly string[], h: readonly string[], o: readonly string[]): boolean =>
      c.validSeq(`${z.join(', ')} | ${h.join(', ')} | ${o.join(', ')}`).valid;
    for (const s of sequentPool(fs, 2)) {
      const text = textOf(s);
      const G = [...new Set(s.left)];
      const D = [...new Set(s.right)];
      // st: Δ | ∅ | Γ
      expect(sq(D, [], G), `st ${text}`).toBe(holds(fam('st', 'liar'), text));
      // ss: every Δ1 | Δ2 | Γ with Δ1 ∪ Δ2 = Δ
      expect(covers(D).every(([d1, d2]) => sq(d1, d2, G)), `ss ${text}`).toBe(holds(fam('k3', 'liar'), text));
      // tt: every Δ | Γ1 | Γ2 with Γ1 ∪ Γ2 = Γ
      expect(covers(G).every(([g1, g2]) => sq(D, g1, g2)), `tt ${text}`).toBe(holds(fam('lp', 'liar'), text));
      // ts: every Δ1 | Δ2, Γ1 | Γ2
      expect(
        covers(D).every(([d1, d2]) => covers(G).every(([g1, g2]) => sq(d1, [...new Set([...d2, ...g1])], g2))),
        `ts ${text}`,
      ).toBe(holds(fam('ts', 'liar'), text));
    }
    // the example of p. 371: p, p ⊃ q ⊨ss q, r
    expect(holds(fam('k3'), 'p, p ⊃ q ⇒ q, r')).toBe(true);
  });

  fact('VER-R12-14', 'R12 p. 359: with two classical values there is no valuation for the liar: every sequent is vacuous; the Curry keeps p = 1', () => {
    const cl2 = (names: string, args: Record<string, ReturnType<typeof atom>> = {}) => {
      const base = fam('st', names, false, args);
      const m = reg.matrix('cl2');
      return { ...base, std: pairStd(leaf(m, [1], 'c'), leaf(m, [1], 'c')) };
    };
    const liar = cl2('liar');
    for (const text of ['⇒', '⇒ p', 'p ⇒ q', '⇒ λ', 'λ ∧ ¬λ ⇒']) {
      const v = check(liar, infOf(liar, text));
      expect(v.valid, text).toBe(false);
      expect(isVacuous(v), text).toBe(true);
    }
    // Curry c := T c ⊃ p over two values: only the valuations with p = 1 survive, so ⇒ p holds there
    const curry = cl2('curry', { B: atom('p') });
    expect(holds(curry, '⇒ p')).toBe(true);
    expect(isVacuous(check(curry, infOf(curry, '⇒ p')))).toBe(false);
  });

  fact('VER-R12-16', 'R12 n. 3 p. 357 and CERvR20 n. 4: ts is empty without constants (also with T); with ⊤, ⇒ ⊤ is ts-valid', () => {
    for (const s of sequentPool(['p', 'T λ', '¬T λ', 'p ∧ T λ'], 2)) expect(holds(fam('ts', 'liar'), textOf(s)), textOf(s)).toBe(false);
    expect(holds(fam('ts', 'liar', true), '⇒ ⊤')).toBe(true);
    expect(holds(fam('ts', 'liar', true), '⊥ ⇒')).toBe(true);
  });

  fact('VER-R13-11', 'Rip13 pp. 14-15: Curry k := T k ⊃ p: T k ⇒ p and ⇒ T k are ST-valid, ⇒ p is not (p = 0, T k = ½)', () => {
    const k = query('st-t', 'curry', { B: atom('p') });
    yes(k, 'T c ⇒ p', '⇒ T c');
    no(k, '⇒ p');
    expect(k.isValid('T c ⇒ p') && k.isValid('⇒ T c')).toBe(true);
    const v = k.valid('⇒ p');
    expect(!v.valid && v.counterexample.kind === 'valuation' ? v.counterexample.v.get('p') : undefined).toBe(0);
  });

  fact('VER-R13-12', 'Rip13 pp. 14-15: ⇒ k and k ⇒ T k: ST-valid; ⇒ k fails in ss and ts and holds in tt', () => {
    const names = 'curry';
    const args = { B: atom('p') };
    const at = (mn: 'ss' | 'st' | 'tt' | 'ts', text: string): boolean => holds(fam(NOTION[mn], names, false, args), text);
    expect([at('ss', '⇒ c'), at('st', '⇒ c'), at('tt', '⇒ c'), at('ts', '⇒ c')]).toEqual([false, true, true, false]);
    expect(at('st', 'c ⇒ T c')).toBe(true);
  });
});

// ------------------------------------------------------------------ NC [Ros21], VNC^p [TB25] and CLNWTT [DaRe21]

/** Index of a value of a matrix by its name. */
const ix = (matrix: string, value: string): number => reg.matrix(matrix).domain.indexOf(value);

describe('VER-ROS21: NC with T and the dual semantics [Ros21]', () => {
  const nc = query('nc', 'liar');
  const nc0 = query('nc');
  const keyTl = formulaKey(parseFormula('T λ', nc.calc.signature));

  fact('VER-ROS21-01', 'Ros21 p. 2710: without T, NC derives exactly the classical consequence (pool over p, q)', () => {
    const pool = sequentPool(['p', '¬p', 'p ∧ q', 'p ∨ q'], 2);
    for (const s of pool) {
      const text = textOf(s);
      const classical = classicallyValid(nc0.inf(text));
      expect(nc0.isValid(text), text).toBe(classical);
      // the calculus is sound for the semantics (what the search proves is valid)
      if (nc0.derivable(text)) expect(classical, text).toBe(true);
    }
  });

  fact('VER-ROS21-02', 'Ros21 p. 2710: T λ, T λ ⇒ is derivable and T λ ⇒ is not (counter-model T λ = (½, ½))', () => {
    yes(nc, 'T λ, T λ ⇒');
    expect(nc.prove('T λ ⇒').status).not.toBe('proved');
    const v = nc.valid('T λ ⇒');
    expect(v.valid).toBe(false);
    expect(!v.valid && v.counterexample.kind === 'valuation' ? v.counterexample.v.get(keyTl) : undefined).toBe(ix('nc-dual', '(½,½)'));
    expect(nc.isValid('T λ, T λ ⇒')).toBe(true);
  });

  fact('VER-ROS21-03', 'Ros21 p. 2711: T λ ⇒ T λ ∧ ¬T λ and T λ ∧ ¬T λ ⇒ are derivable, T λ ⇒ is not: Cut is not admissible', () => {
    yes(nc, 'T λ ⇒ T λ ∧ ¬T λ', 'T λ ∧ ¬T λ ⇒');
    expect(nc.prove('T λ ⇒').status).not.toBe('proved');
    expect(nc.isValid('T λ ⇒')).toBe(false);
  });

  fact('VER-ROS21-04', 'Ros21 p. 2711 and n. 39: the iterated liar: ⇒ ι and ι ⇒ are derivable in NC, and ⇒ is not NC-valid', () => {
    const it = query('nc', 'iterated-liar');
    yes(it, '⇒ ι', 'ι ⇒');
    expect(it.isValid('⇒ ι') && it.isValid('ι ⇒')).toBe(true);
    expect(it.prove('⇒').status).not.toBe('proved');
    const v = it.valid('⇒');
    expect(v.valid).toBe(false);
    // the only valuation of the fixpoint space is T ι = (0, 1)
    const keyT = formulaKey(parseFormula('T ι', it.calc.signature));
    expect(!v.valid && v.counterexample.kind === 'valuation' ? v.counterexample.v.get(keyT) : undefined).toBe(ix('nc-dual', '(0,1)'));
  });

  fact('VER-ROS21-05', 'Ros21 p. 2710: the left contraction fails: v⁻(T λ ∧ T λ) = ½ ⊗ ½ = 0 while v⁻(T λ) = ½', () => {
    const m = reg.matrix('nc-dual');
    const v = new Map([[keyTl, ix('nc-dual', '(½,½)')]]);
    const both = evalFormula(m, parseFormula('T λ ∧ T λ', nc.calc.signature), v);
    const one = evalFormula(m, parseFormula('T λ', nc.calc.signature), v);
    expect(m.domain[both]).toBe('(0,½)');
    expect(m.domain[one]).toBe('(½,½)');
  });
});

describe('g3c-vncp: G3c with the dual models VNC^p [TB25 Defs. 5.3.2-5.3.3] (no T)', () => {
  const g = query('g3c-vncp');

  fact('VER-DUAL-g3c-vncp-1', 'TB25 Def. 5.3.3: classical sequents are derivable and VNC^p-valid', () => {
    yes(g, 'p ∧ ¬p ⇒', '⇒ p ∨ ¬p', 'p ∧ q ⇒ p', 'p ⇒ p ∨ q', '¬¬p ⇒ p');
    for (const t of ['p ∧ ¬p ⇒', '⇒ p ∨ ¬p', 'p ∧ q ⇒ p', 'p ⇒ p ∨ q', '¬¬p ⇒ p']) expect(g.isValid(t), t).toBe(true);
  });

  fact('VER-DUAL-g3c-vncp-2', 'TB25 Def. 5.3.3: p ⇒ q and ⇒ p are neither derivable nor VNC^p-valid (counter-model p = (½,½), q = (0,0))', () => {
    no(g, 'p ⇒ q', '⇒ p', '⇒');
    expect(g.isValid('p ⇒ q')).toBe(false);
    const v = g.valid('p ⇒ q');
    // the first valuation in the order of the matrix: p = (½, ½) (v⁻(p) ≠ 0) and q = (0, 0) (v⁺(q) = 0): Def. 3 (b) fails
    expect(!v.valid && v.counterexample.kind === 'valuation' ? [v.counterexample.v.get('p'), v.counterexample.v.get('q')] : undefined).toEqual([
      ix('vnc-p', '(½,½)'),
      ix('vnc-p', '(0,0)'),
    ]);
  });

  fact('VER-DUAL-g3c-vncp-3', 'NvP01 Thm. 3.2.3: Cut, weakening and contraction are admissible in G3c (instances)', () => {
    yes(g, 'p ⇒ p ∧ p', 'p, p ⇒ p', 'p, q ⇒ p', 'p ⇒ p, q');
    expect(g.logic.admissible.map((a) => a.rule)).toContain('cut_shared');
    expect(g.logic.search.complete).toBe(true);
  });
});

describe('VER-DR21: CLNWTT [DaRe21]', () => {
  const q = query('clnwtt', 'liar');
  const q0 = query('clnwtt');

  /** The sequents with at most two formulas of `fs`, and whether `withCut` closes them under Cut^A. */
  function closure(fs: readonly string[], withCut: boolean): { derived: Set<string>; key: (t: string) => string } {
    const forms = fs.map((f) => fm(q, f));
    const subsets: [number[], number[]][] = [[[], []]];
    for (let i = 0; i < forms.length; i++) {
      subsets.push([[i], []], [[], [i]]);
      for (let j = i; j < forms.length; j++) subsets.push([[i, j], []], [[], [i, j]], [[i], [j]], [[j], [i]]);
    }
    const universe = subsets.map(([l, r]) => two('multiset', l.map((i) => forms[i] as Formula), r.map((i) => forms[i] as Formula)));
    const rules = [...q.calc.rules.values()];
    const derived = new Set<string>();
    const has = (s: Sequent): boolean => derived.has(sequentKey(s));
    for (let changed = true; changed; ) {
      changed = false;
      for (const s of universe) {
        if (has(s) || s.fmt !== 'two') continue;
        let ok = rules.some((r) =>
          [...ruleCandidates(q.calc, r, s)].some((c) => c.unbound.length === 0 && c.premises.every(has)),
        );
        if (!ok && withCut) {
          // Cut^A with shared contexts: Γ ⇒ Δ, A ; A, Γ ⇒ Δ / Γ ⇒ Δ
          ok = forms.some((a) => has(two('multiset', s.left, [...s.right, a])) && has(two('multiset', [a, ...s.left], s.right)));
        }
        if (ok) {
          derived.add(sequentKey(s));
          changed = true;
        }
      }
    }
    return { derived, key: (t) => sequentKey(q.seq(t)) };
  }

  fact('VER-DR21-01', 'DaRe21 Rem. 2.4, pp. 372-373: CL plus LTr and RTr is trivial (the liar, Cut and contraction: ⇒, then everything)', () => {
    const doc = reg.logicDoc('lk');
    const cltt = reg.compileDoc({ ...doc, id: 'cltt', language: { ...doc.language, predicates: ['tr'] }, include: [...(doc.include ?? []), 'truth-2s'] } as typeof doc);
    const sig = sigWith('clnwtt', 'liar');
    const k = { ...q, calc: { ...cltt.calculus, signature: sig } } as Query;
    const idp = stepIn(k, 'id', 'T λ ⇒ T λ', []);
    const a1 = stepIn(k, 'neg_R', '⇒ T λ, ¬T λ', [idp]);
    const a2 = stepIn(k, 'T_R', '⇒ T λ, T λ', [a1]);
    const right = stepIn(k, 'CR', '⇒ T λ', [a2]);
    const b1 = stepIn(k, 'neg_L', '¬T λ, T λ ⇒', [idp]);
    const b2 = stepIn(k, 'T_L', 'T λ, T λ ⇒', [b1]);
    const left = stepIn(k, 'CL', 'T λ ⇒', [b2]);
    const empty = stepIn(k, 'cut_split', '⇒', [right, left], { A: fm(k, 'T λ') });
    // with weakening everything follows: ⇒ p
    const everything = stepIn(k, 'WR', '⇒ p', [empty]);
    expect(everything.hypotheses).toEqual([]);
    expect(everything.conclusion).toEqual(k.seq('⇒ p'));
  });

  fact('VER-DR21-02', 'DaRe21 p. 383: ⇒ is derivable in CLNWTT with Cut^A, the two contractions and the rules of T', () => {
    const idp = stepIn(q, 'id', 'T λ ⇒ T λ', []);
    const a1 = stepIn(q, 'neg_R', '⇒ T λ, ¬T λ', [idp]);
    const a2 = stepIn(q, 'T_R', '⇒ T λ, T λ', [a1]);
    const right = stepIn(q, 'CR', '⇒ T λ', [a2]);
    const b1 = stepIn(q, 'neg_L', '¬T λ, T λ ⇒', [idp]);
    const b2 = stepIn(q, 'T_L', 'T λ, T λ ⇒', [b1]);
    const left = stepIn(q, 'CL', 'T λ ⇒', [b2]);
    const empty = stepIn(q, 'cut_shared', '⇒', [right, left], { A: fm(q, 'T λ') });
    expect(empty.hypotheses).toEqual([]);
    expect(empty.conclusion).toEqual(q.seq('⇒'));
  });

  fact('VER-DR21-03', 'DaRe21 Rem. 4.2, p. 383: Cut^A is not eliminable: ⇒ is derivable with it and not without it', () => {
    // exhaustive over the sequents with at most two formulas (Prop. 4.3, which holds for every derivation)
    const free = closure(['T λ', '¬T λ'], false);
    const cut = closure(['T λ', '¬T λ'], true);
    expect(free.derived.has(free.key('⇒'))).toBe(false);
    expect(cut.derived.has(cut.key('⇒'))).toBe(true);
    expect(q.logic.admissible).toEqual([]);
  });

  fact('VER-DR21-04', 'DaRe21 Prop. 4.3, p. 383: every derivable sequent has at most two formulas (the induction step, over the sequents of up to four formulas of T λ, ¬T λ, p)', () => {
    const fs = ['T λ', '¬T λ', 'p'].map((f) => fm(q, f));
    const rules = [...q.calc.rules.values()].filter((r) => r.id !== 'cut_shared');
    const sizes = (s: Sequent): number => (s.fmt === 'two' ? s.left.length + s.right.length : -1);
    // a sequent with three or four formulas is the conclusion of no rule whose premises all have at most two
    const words = (n: number): number[][] => (n === 0 ? [[]] : words(n - 1).flatMap((w) => fs.map((_, i) => [...w, i])));
    let checked = 0;
    for (const n of [3, 4]) {
      for (const w of words(n)) {
        for (let cut = 0; cut <= n; cut++) {
          const s = two('multiset', w.slice(0, cut).map((i) => fs[i] as Formula), w.slice(cut).map((i) => fs[i] as Formula));
          for (const r of rules) {
            for (const c of ruleCandidates(q.calc, r, s)) {
              if (c.unbound.length > 0) continue;
              checked++;
              expect(c.premises.every((p) => sizes(p) <= 2), `${r.id} on ${sequentKey(s)}`).toBe(false);
            }
          }
        }
      }
    }
    expect(checked).toBeGreaterThan(0);
    // Cut^A: its premises add the cut formula to a sequent, so a conclusion of 3 or 4 formulas has premises of 4 or 5
  });

  fact('VER-DR21-05', 'DaRe21 Cor. 4.4, p. 384: CLNWTT is not trivial: q, r ⇒ p has three formulas, so it is not derivable (Prop. 4.3)', () => {
    const s = q0.seq('q, r ⇒ p');
    expect(s.fmt === 'two' ? s.left.length + s.right.length : 0).toBe(3);
    expect(q0.prove('q, r ⇒ p').status).not.toBe('proved');
  });

  fact('VER-DR21-08', 'DaRe21 p. 385: p ⇒ q is not derivable in CLNWTT, with or without Cut^A (exhaustive over two formulas)', () => {
    for (const withCut of [false, true]) {
      const c = closure(['p', 'q'], withCut);
      expect(c.derived.has(c.key('p ⇒ q')), `cut: ${withCut}`).toBe(false);
      expect(c.derived.has(c.key('p ⇒ p')), `cut: ${withCut}`).toBe(true);
    }
  });

  fact('VER-DR21-09', 'DaRe21 p. 383: from ⇒ to ⇒ φ is not derivable (weakening is missing): ⇒ p has no derivation', () => {
    const c = closure(['p'], true);
    expect(c.derived.has(c.key('⇒ p'))).toBe(false);
    expect(c.derived.has(c.key('⇒'))).toBe(false); // there is no T in this universe
  });

  factTodo('VER-DR21-06', 'DaRe21 Prop. 4.5, p. 384: the form of the sequents derivable without Cut^A (a test over a pool of derived sequents is derived work)');
  factTodo('VER-DR21-07', 'DaRe21 Cor. 4.6, p. 385: every ⇒ δ1, δ2 derivable is LPTT-valid (needs the LPTT semantics: Rem. 3.11 has no complete semantics for CLNW)');
});
