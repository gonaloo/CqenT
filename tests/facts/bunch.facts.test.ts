// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Results of Res99 (natural deduction on bunches, ch. 2) as tests: docs/fichas/bunches.md §9,
// ids BUN-*. Each derivation is written by hand and replayed rule by rule with the kernel.
// Res99 = Restall 1999 (ficha bunches.md; labels of TW+, T+ and E+ reconstructed, plan R6.2 D1).
// The invalid [D] facts and CI-dependent facts are in tests/derived/bunch.derived.test.ts
// (certified by ternary frames, plan Annex R10). Variants of the logics are defined here.

import { describe, expect } from 'vitest';
import { Proof } from '../../core/kernel';
import { equalSequent } from '../../core/sequents/equal';
import { searchLogic } from '../../core/search/backward';
import type { LogicDoc } from '../../core/definitions/types';
import { bunchSeq, d, dw, expectBunchProof, hyp, id as ID } from '../helpers/bunch-derive';
import { reg } from '../helpers/registry';
import { fact, factTodo } from '../helpers/fact';

const variant = (extendsId: string, newId: string, include: readonly string[]) =>
  reg.compileDoc({ cqent: 1, kind: 'logic', id: newId, extends: extendsId, include } as unknown as LogicDoc);

// (p → q) ; p ⇒ q, by →E
const mp = (): ReturnType<typeof d> =>
  d('imp_E', '(p → q) ; p ⇒ q', ID('p → q ⇒ p → q'), ID('p ⇒ p'));

describe('BUN-GEN: general results on bunches', () => {
  fact('BUN-GEN-01', 'Res99 Thm. 2.29, p. 31: 0 ⇒ A→B is derivable iff A ⇒ B is (0 left identity), in LI', () => {
    // (⇐) from the premise p ⇒ q
    expectBunchProof(
      'bn-li',
      d('imp_I', '0 ⇒ p → q', d('lPu', '0 ; p ⇒ q', hyp('p ⇒ q'))),
      ['p ⇒ q'],
    );
    // (⇒) from the premise 0 ⇒ p → q
    expectBunchProof(
      'bn-li',
      d('lPo', 'p ⇒ q', d('imp_E', '0 ; p ⇒ q', hyp('0 ⇒ p → q'), ID('p ⇒ p'))),
      ['0 ⇒ p → q'],
    );
  });

  fact('BUN-GEN-02', 'Res99 Lemma 2.22, p. 23 and Lemma 2.25, p. 28: a second connective with the rules of → (of ∘) is interderivable with it', () => {
    // ← is given the rules of → (the ids of the ruleset are replaced in the variant)
    const impLike = reg.compileDoc({
      cqent: 1,
      kind: 'logic',
      id: 'bn-bsub-imp2',
      extends: 'bn-bsub',
      rules: [
        { id: 'lpm_I', connective: 'bn_lpm', role: 'operational', label: { unicode: '←I', latex: '\\leftarrow I' },
          premises: ['X ; A ⇒ B'], conclusion: 'X ⇒ A ← B' },
        { id: 'lpm_E', connective: 'bn_lpm', role: 'operational', label: { unicode: '←E', latex: '\\leftarrow E' },
          premises: ['X ⇒ A ← B', 'Y ⇒ A'], conclusion: 'X ; Y ⇒ B' },
      ],
    } as unknown as LogicDoc);
    expectBunchProof(
      impLike,
      d('lpm_I', 'p → q ⇒ p ← q', d('imp_E', '(p → q) ; p ⇒ q', ID('p → q ⇒ p → q'), ID('p ⇒ p'))),
    );
    expectBunchProof(
      impLike,
      d('imp_I', 'p ← q ⇒ p → q', d('lpm_E', '(p ← q) ; p ⇒ q', ID('p ← q ⇒ p ← q'), ID('p ⇒ p'))),
    );
    // ← with the rules of ∘
    const fuseLike = reg.compileDoc({
      cqent: 1,
      kind: 'logic',
      id: 'bn-bsub-fuse2',
      extends: 'bn-bsub',
      rules: [
        { id: 'lpm_I', connective: 'bn_lpm', role: 'operational', label: { unicode: '←I', latex: '\\leftarrow I' },
          premises: ['X ⇒ A', 'Y ⇒ B'], conclusion: 'X ; Y ⇒ A ← B' },
        { id: 'lpm_E', connective: 'bn_lpm', role: 'operational', label: { unicode: '←E', latex: '\\leftarrow E' },
          premises: ['X ⇒ A ← B', 'W⟦A ; B⟧ ⇒ C'], conclusion: 'W⟦X⟧ ⇒ C' },
      ],
    } as unknown as LogicDoc);
    expectBunchProof(
      fuseLike,
      d('fuse_E', 'p ∘ q ⇒ p ← q', ID('p ∘ q ⇒ p ∘ q'), d('lpm_I', 'p ; q ⇒ p ← q', ID('p ⇒ p'), ID('q ⇒ q'))),
    );
    expectBunchProof(
      fuseLike,
      d('lpm_E', 'p ← q ⇒ p ∘ q', ID('p ← q ⇒ p ← q'), d('fuse_I', 'p ; q ⇒ p ∘ q', ID('p ⇒ p'), ID('q ⇒ q'))),
    );
  });

  factTodo('BUN-GEN-03', 'Res99 Thm. 2.38, p. 38: Cut admissibility; needs the transformation of the book on proofs of ND with bunches, not coded (plan P5.4b: todo)');

  fact('BUN-GEN-04', 'Res99 Lemma 2.32, pp. 32-33: with K and Left Pop, ⊤ ⇒ t and t ⇒ ⊤ (BCK + lPo, defined here)', () => {
    const bckLpo = variant('bn-bck', 'bn-bck-lpo', ['bunch-ops', 'bunch-s-B', 'bunch-s-C', 'bunch-s-K', 'bunch-s-lPo']);
    expectBunchProof(bckLpo, d('top_I', 't ⇒ ⊤'));
    expectBunchProof(bckLpo, d('lPo', '⊤ ⇒ t', d('K', '0 ; ⊤ ⇒ t', d('t_I', '0 ⇒ t'))));
  });
});

describe('BUN: the logics of Table 2.4 (Res99 p. 40)', () => {
  fact('BUN-BSUB-01', 'ficha [D]: (A→B);A ⇒ B in BSub, by →E with identities (Res99 p. 22)', () => {
    expectBunchProof('bn-bsub', mp());
  });

  fact('BUN-DBSUB-01', 'Res99 Fig. 2.2, p. 36 with `,`: A∧(B∨C) ⇒ (A∧B)∨(A∧C) in DBSub', () => {
    const phi = 'p ∧ (q ∨ r)';
    const goal = '(p ∧ q) ∨ (p ∧ r)';
    const branch = (x: string, inj: 'or_I1' | 'or_I2', conj: string) => {
      const y = `${phi} , ${x}`;
      return d(
        inj,
        `${y} ⇒ ${goal}`,
        d('and_I', `${y} ⇒ ${conj}`,
          d('eK', `${y} ⇒ p`, d('and_E1', `${phi} ⇒ p`, ID(`${phi} ⇒ ${phi}`))),
          d('eK', `${y} ⇒ ${x}`, ID(`${x} ⇒ ${x}`)),
        ),
      );
    };
    expectBunchProof(
      'bn-dbsub',
      dw('or_E', `${phi} ⇒ ${goal}`, { name: 'W', op: 'bn_comma', with: phi },
        branch('q', 'or_I1', 'p ∧ q'),
        branch('r', 'or_I2', 'p ∧ r'),
        d('and_E2', `${phi} ⇒ q ∨ r`, ID(`${phi} ⇒ ${phi}`)),
      ),
    );
  });

  fact('BUN-L-01', 'Res99 p. 29: A∘(B∘C) ⇒ (A∘B)∘C in L (with Bᶜ)', () => {
    expectBunchProof(
      'bn-l',
      d('fuse_E', 'p ∘ (q ∘ r) ⇒ (p ∘ q) ∘ r',
        ID('p ∘ (q ∘ r) ⇒ p ∘ (q ∘ r)'),
        d('fuse_E', 'p ; (q ∘ r) ⇒ (p ∘ q) ∘ r',
          ID('q ∘ r ⇒ q ∘ r'),
          d('Bc', 'p ; (q ; r) ⇒ (p ∘ q) ∘ r',
            d('fuse_I', '(p ; q) ; r ⇒ (p ∘ q) ∘ r',
              d('fuse_I', 'p ; q ⇒ p ∘ q', ID('p ⇒ p'), ID('q ⇒ q')),
              ID('r ⇒ r'),
            ),
          ),
        ),
      ),
    );
  });

  fact('BUN-LI-01', 'Res99 p. 32: with Right Pop t→A ⇒ A and with Right Push A ⇒ t→A, in LI', () => {
    expectBunchProof(
      'bn-li',
      d('rPo', 't → p ⇒ p',
        d('imp_E', '(t → p) ; 0 ⇒ p', ID('t → p ⇒ t → p'), d('t_I', '0 ⇒ t'))),
    );
    expectBunchProof(
      'bn-li',
      d('imp_I', 'p ⇒ t → p',
        d('t_E', 'p ; t ⇒ p', ID('t ⇒ t'), d('rPu', 'p ; 0 ⇒ p', ID('p ⇒ p')))),
    );
  });

  fact('BUN-TW-01', 'Res99 pp. 27, 40-41 (rótulo reconstruido, duda 1): A→B ⇒ (C→A)→(C→B) with B and A→B ⇒ (B→C)→(A→C) with B′, in TW+', () => {
    expectBunchProof('bn-tw', prefix());
    expectBunchProof('bn-tw', suffix());
  });

  fact('BUN-T-01', 'Res99 p. 28 (rótulo reconstruido): A→(A→B) ⇒ A→B with W, in T+', () => {
    expectBunchProof('bn-t', contract());
  });

  fact('BUN-E-02', 'Res99 p. 40 (rótulo reconstruido): prefixing and suffixing with B and B′, in E+', () => {
    expectBunchProof('bn-e', prefix());
    expectBunchProof('bn-e', suffix());
  });

  fact('BUN-E-01a', 'Res99 p. 32 (BUN-E-01 split, plan R10.2): A ⇒ t→A by Right Push (rPu) in E+', () => {
    expectBunchProof(
      'bn-e',
      d('imp_I', 'p ⇒ t → p',
        d('t_E', 'p ; t ⇒ p', ID('t ⇒ t'), d('rPu', 'p ; 0 ⇒ p', ID('p ⇒ p')))),
    );
  });

  fact('BUN-E-01c', 'Res99 pp. 31-32 (fact [F] of p. 32, plan R10.2): with Right Pop t→A ⇒ A, in K + lPo + rPo (defined here)', () => {
    const kpop = variant('bn-bsub', 'bn-k-pop', ['bunch-ops', 'bunch-s-K', 'bunch-s-lPo', 'bunch-s-rPo']);
    expectBunchProof(
      kpop,
      d('rPo', 't → p ⇒ p',
        d('imp_E', '(t → p) ; 0 ⇒ p', ID('t → p ⇒ t → p'), d('t_I', '0 ⇒ t'))),
    );
  });

  fact('BUN-R-01', 'Res99 pp. 27-28: A→(B→C) ⇒ B→(A→C) with C and A→(A→B) ⇒ A→B with W, in R+', () => {
    expectBunchProof('bn-r', swap());
    expectBunchProof('bn-r', contract());
  });

  fact('BUN-R-03-ci', 'Res99 p. 27 [D], plan R10.1: with CI (R+ + CI, defined here) A ⇒ (A→B)→B is derivable', () => {
    const rci = variant('bn-r', 'bn-r-ci', ['bunch-ops', 'bunch-s-B', 'bunch-s-C', 'bunch-s-W', 'bunch-s-eK', 'bunch-s-CI']);
    expectBunchProof(rci, ci());
    const jci = variant('bn-j', 'bn-j-ci', ['bunch-ops', 'bunch-s-B', 'bunch-s-C', 'bunch-s-W', 'bunch-s-K', 'bunch-s-CI']);
    expectBunchProof(jci, ci());
  });

  fact('BUN-RM-01', 'ficha [D]: A ⇒ A→A in RM+ (M gives A;A ⇒ A from A ⇒ A)', () => {
    expectBunchProof('bn-rm', d('imp_I', 'p ⇒ p → p', d('M', 'p ; p ⇒ p', ID('p ⇒ p'))));
  });

  fact('BUN-MALL-01', 'Res99 p. 27: A→(B→C) ⇒ B→(A→C) with C, in MALL+', () => {
    expectBunchProof('bn-mall', swap());
  });

  fact('BUN-BCK-01', 'Res99 p. 26: A ⇒ B→A with K, in BCK', () => {
    expectBunchProof('bn-bck', d('imp_I', 'p ⇒ q → p', d('K', 'p ; q ⇒ p', ID('p ⇒ p'))));
  });
});

// ------------------------------------------------------------------ shared derivations

function prefix(): ReturnType<typeof d> {
  // (p→q) ⇒ (r→p)→(r→q): B turns (p→q);((r→p);r) into ((p→q);(r→p));r
  return d('imp_I', 'p → q ⇒ (r → p) → (r → q)',
    d('imp_I', '(p → q) ; (r → p) ⇒ r → q',
      d('B', '((p → q) ; (r → p)) ; r ⇒ q',
        d('imp_E', '(p → q) ; ((r → p) ; r) ⇒ q',
          ID('p → q ⇒ p → q'),
          d('imp_E', '(r → p) ; r ⇒ p', ID('r → p ⇒ r → p'), ID('r ⇒ r'))))));
}

function suffix(): ReturnType<typeof d> {
  // (p→q) ⇒ (q→r)→(p→r): B′ turns (q→r);((p→q);p) into ((p→q);(q→r));p
  return d('imp_I', 'p → q ⇒ (q → r) → (p → r)',
    d('imp_I', '(p → q) ; (q → r) ⇒ p → r',
      d('Bp', '((p → q) ; (q → r)) ; p ⇒ r',
        d('imp_E', '(q → r) ; ((p → q) ; p) ⇒ r',
          ID('q → r ⇒ q → r'),
          d('imp_E', '(p → q) ; p ⇒ q', ID('p → q ⇒ p → q'), ID('p ⇒ p'))))));
}

function contract(): ReturnType<typeof d> {
  // p→(p→q) ⇒ p→q: W turns ((X;p);p) into (X;p)
  return d('imp_I', 'p → (p → q) ⇒ p → q',
    d('W', '(p → (p → q)) ; p ⇒ q',
      d('imp_E', '((p → (p → q)) ; p) ; p ⇒ q',
        d('imp_E', '(p → (p → q)) ; p ⇒ p → q', ID('p → (p → q) ⇒ p → (p → q)'), ID('p ⇒ p')),
        ID('p ⇒ p'))));
}

function swap(): ReturnType<typeof d> {
  // p→(q→r) ⇒ q→(p→r): C turns ((X;p);q) into ((X;q);p)
  return d('imp_I', 'p → (q → r) ⇒ q → (p → r)',
    d('imp_I', '(p → (q → r)) ; q ⇒ p → r',
      d('C', '((p → (q → r)) ; q) ; p ⇒ r',
        d('imp_E', '((p → (q → r)) ; p) ; q ⇒ r',
          d('imp_E', '(p → (q → r)) ; p ⇒ q → r', ID('p → (q → r) ⇒ p → (q → r)'), ID('p ⇒ p')),
          ID('q ⇒ q')))));
}

function ci(): ReturnType<typeof d> {
  // p ⇒ (p→q)→q: CI swaps (p→q);p into p;(p→q)
  return d('imp_I', 'p ⇒ (p → q) → q',
    d('CI', 'p ; (p → q) ⇒ q', mp()));
}

// ---- LR+ (DR02 sec. 4.9): the Gentzen calculus of R+, with a bounded backward search ---------------
// The antecedent is never empty: `t ⇒ A` stands for `⇒ A` (AB92 sec. 61; scope of lr-plus).

/** The bounded search proves `goal` in lr-plus; the proof is the one checked by the kernel. */
function expectLrProved(goal: string): void {
  const s = bunchSeq('lr-plus', goal);
  const r = searchLogic(reg, 'lr-plus', s, { maxNodes: 50_000 });
  expect(r.status, goal).toBe('proved');
  if (r.status === 'proved') {
    expect(Proof.isProof(r.proof)).toBe(true);
    expect(equalSequent(r.proof.conclusion, s)).toBe(true);
    expect(r.proof.hypotheses).toEqual([]);
  }
}

describe('BUN-LR: LR+ (DR02 sec. 4.9)', () => {
  fact('BUN-LR-01', 'DR02 p. 100 [F]: A∧(B∨C) ⇒ (A∧B)∨C and the distribution, with the usual extensional sequence only', () => {
    expectLrProved('p ∧ (q ∨ r) ⇒ (p ∧ q) ∨ r');
    expectLrProved('p ∧ (q ∨ r) ⇒ (p ∧ q) ∨ (p ∧ r)'); // the distribution the text means (ficha doubt 8)
  });

  fact('BUN-LR-02', 'DR02 p. 100 [F]: ⇒ (X→A)∧(X→B∨C) → [X→(A∧B)∨C] (t ⇒ … in place of ⇒ …)', () => {
    expectLrProved('t ⇒ ((x → p) ∧ (x → (q ∨ r))) → (x → ((p ∧ q) ∨ r))');
  });

  fact('BUN-LR-03a', 'DR02 p. 99 [F]: A,B ⇒ A is derivable (thinning on the extensional comma)', () => {
    expectLrProved('p , q ⇒ p');
  });

  fact('BUN-LR-S', 'DR02 p. 98 [F]: the rules of R+: B, C of the implication and the identity are derivable', () => {
    expectLrProved('t ⇒ (p → q) → ((q → r) → (p → r))');
    expectLrProved('t ⇒ p → p');
  });

  factTodo('BUN-LR-04', 'DR02 p. 100 [F]: LR+ ⊢ ⇒A iff A is a theorem of R (A without R negation); documentation only (plan P5.4c)');
  factTodo('BUN-LR-05', 'DR02 p. 101 [F]: the Cut of LR+ needs t; documentation only, lr-plus omits Cut (plan P5.4c)');
  factTodo('BUN-LR-06', 'DR02 p. 101 and n. 43 [F]: no Kripke lemma in LR+; documentation only (plan P5.4c)');
  factTodo('BUN-LR-07', 'AB92 sec. 61.5, p. 287 [F]: cut elimination for LR+□; documentation only (plan P5.4c)');
});
