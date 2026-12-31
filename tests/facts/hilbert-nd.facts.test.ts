// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Results of the literature on Hilbert systems and natural deduction (docs/fichas/hilbert-nd.md,
// sec. 10: HIL-*). Derivations are written by hand as lists of steps and replayed with `infer`
// (the kernel checks every step). Facts marked [D] in the sheet are in tests/derived/. If one
// fails, the bug is in the code, not in the test.

import { describe, expect } from 'vitest';
import { searchLogic } from '../../core/search/backward';
import { equalSequent } from '../../core/sequents/equal';
import { evalNeg } from '../helpers/dc74';
import { fact, factTodo } from '../helpers/fact';
import { expectDerivation, fml, reg, replay, seq } from '../helpers/hilbert';
import type { Step } from '../helpers/hilbert';

const axiomIds = (id: string): string[] =>
  [...reg.logic(id).calculus.rules.values()].filter((r) => r.premises.length === 0 && r.id !== 'hyp' && r.id !== 'ax').map((r) => r.id).sort();
const inferenceIds = (id: string): string[] =>
  [...reg.logic(id).calculus.rules.values()].filter((r) => r.premises.length > 0).map((r) => r.id).sort();
const ruleIds = (id: string): Set<string> => new Set(reg.logic(id).calculus.rules.keys());
const minus = (a: Set<string>, b: Set<string>): string[] => [...a].filter((x) => !b.has(x)).sort();

const CORE = ['and_E1', 'and_E2', 'and_I_imp', 'dist', 'dne', 'neg_contra', 'or_E', 'or_I1', 'or_I2'];

// ================================================================ DR02

describe('HIL-DR: the implicational fragments of R, E, T, TW', () => {
  fact('HIL-DR-01', 'DR02 sec. 1.3, p. 8: R→ proves A→A (axiom (1))', () => {
    expectDerivation('r-imp', [{ r: 'S1', f: { A: 'p' } }], '⊢ p → p');
    expectDerivation('r-imp', [{ r: 'S1', f: { A: '(p → q) → r' } }], '⊢ ((p → q) → r) → ((p → q) → r)');
  });

  fact('HIL-DR-AX', 'DR02 sec. 1.3, pp. 8-10: the axioms of R→, E→, T→, TW→ (Thms. 1-3)', () => {
    expect(axiomIds('r-imp')).toEqual(['S1', 'S2', 'S3', 'S4']);
    expect(axiomIds('e-imp')).toEqual(['S1', 'S2p', 'S3', 'S4pp']);
    expect(axiomIds('t-imp')).toEqual(['S1', 'S2', 'S2p', 'S3']);
    expect(axiomIds('tw-imp')).toEqual(['S1', 'S2', 'S2p']);
    for (const id of ['r-imp', 'e-imp', 't-imp', 'tw-imp']) expect(inferenceIds(id)).toEqual(['MP']);
  });

  fact('HIL-DR-ER', 'DR02 sec. 1.3, pp. 9-10: E→ has no Permutation or Demodaliser as axioms; T→ no Permutation; TW→ no Contraction', () => {
    expect(ruleIds('e-imp').has('S4')).toBe(false);
    expect(ruleIds('e-imp').has('S4b')).toBe(false);
    expect(ruleIds('tw-imp').has('S3')).toBe(false);
    expect(ruleIds('t-imp').has('S4')).toBe(false);
  });

  factTodo('HIL-DR-06', 'DR02 p. 9: E→ does not prove the Demodaliser A→((A→A)→A); the source gives no countermodel (AB vol. I is not in the folder)');
  factTodo('HIL-DR-09', 'Tro92 p. 22: A→(B→A) is not a theorem of R→; no countermodel in the source');
  factTodo('HIL-DR-10', 'DR02 note 2, p. 9: Prefixing is derivable in the variant {Suffixing, Contraction, 4a, 4b}; that variant is not registered');
  factTodo('HIL-DR-11', 'DR02 p. 9: (1) is a theorem of the variant {(2′), (3), (4a), (4b)}; that variant is not registered');
});

// ================================================================ AB92

describe('HIL-AB: T, E, R, EM, RM and R-box of Anderson and Belnap', () => {
  fact('HIL-AB-01', 'AB92 p. xxv: T = A1-A14, E = E1-E14, R = R1-R13 + ∘I, ∘E, tI, tE (and →E, &I)', () => {
    expect(axiomIds('ab-t')).toEqual([...CORE, 'A1', 'A2', 'A3', 'A4', 'A12'].sort());
    expect(axiomIds('ab-t')).toHaveLength(14);
    expect(axiomIds('ab-e')).toEqual([...CORE, 'E1', 'E2', 'E3', 'E7', 'E12'].sort());
    expect(axiomIds('ab-e')).toHaveLength(14);
    expect(axiomIds('ab-r')).toEqual([...CORE, 'R1', 'R2', 'R3', 'R4'].sort());
    expect(axiomIds('ab-r')).toHaveLength(13);
    expect(inferenceIds('ab-r')).toEqual(['MP', 'and_I', 'fuse_E', 'fuse_I', 't_E', 't_I'].sort());
    expect(inferenceIds('ab-t')).toEqual(['MP', 'and_I']);
    expect(inferenceIds('ab-e')).toEqual(['MP', 'and_I']);
  });

  fact('HIL-AB-01b', 'AB92 p. xxv: EM = E + EM0, RM = R1-R13 + RM0, R-box = R + □1-□4 + □I', () => {
    expect(minus(ruleIds('ab-em'), ruleIds('ab-e'))).toEqual(['EM0']);
    expect(minus(ruleIds('ab-e'), ruleIds('ab-em'))).toEqual([]);
    expect(minus(ruleIds('ab-rm'), ruleIds('ab-t'))).toEqual(['R1', 'R2', 'R3', 'R4', 'RM0']);
    expect(ruleIds('ab-rm').has('fuse_I')).toBe(false);
    expect(minus(ruleIds('ab-r-box'), ruleIds('ab-r'))).toEqual(['box1', 'box2', 'box3', 'box4', 'box_I']);
    expect(minus(ruleIds('ab-r'), ruleIds('ab-r-box'))).toEqual([]);
  });

  fact('HIL-AB-03', 'AB92 p. xxv: Mingle A→(A→A) is the axiom RM0 of RM', () => {
    expectDerivation('ab-rm', [{ r: 'RM0', f: { A: 'p' } }], '⊢ p → (p → p)');
    expectDerivation('ab-rm', [{ r: 'RM0', f: { A: 'p → q' } }], '⊢ (p → q) → ((p → q) → (p → q))');
  });

  fact('HIL-AB-05', 'AB92 p. xxv: R-box validates □A→A, □(A→B)→(□A→□B), (□A&□B)→□(A&B), □A→□□A and the rule □I', () => {
    expectDerivation('ab-r-box', [{ r: 'box1', f: { A: 'p' } }], '⊢ □p → p');
    expectDerivation('ab-r-box', [{ r: 'box2', f: { A: 'p', B: 'q' } }], '⊢ □(p → q) → (□p → □q)');
    expectDerivation('ab-r-box', [{ r: 'box3', f: { A: 'p', B: 'q' } }], '⊢ (□p & □q) → □(p & q)');
    expectDerivation('ab-r-box', [{ r: 'box4', f: { A: 'p' } }], '⊢ □p → □□p');
    expectDerivation(
      'ab-r-box',
      [{ r: 'R1', f: { A: 'p' } }, { r: 'box_I', f: { A: 'p → p' }, from: [0] }],
      '⊢ □(p → p)',
    );
  });

  fact('HIL-AB-RULES', 'AB92 p. xxv: ∘I and ∘E, tI and tE are rules on theorems; t is the unit of fusion', () => {
    expectDerivation(
      'ab-r',
      [
        { r: 'R1', f: { A: 'p ∘ q' } },
        { r: 'fuse_E', f: { A: 'p', B: 'q', C: 'p ∘ q' }, from: [0] },
        { r: 'fuse_I', f: { A: 'p', B: 'q', C: 'p ∘ q' }, from: [1] },
      ],
      '⊢ (p ∘ q) → (p ∘ q)',
    );
    expectDerivation(
      'ab-r',
      [{ r: 'R1', f: { A: 'p' } }, { r: 't_I', f: { A: 'p → p' }, from: [0] }, { r: 't_E', f: { A: 'p → p' }, from: [1] }],
      '⊢ p → p',
    );
  });

  factTodo('HIL-AB-03b', 'DR02 p. 14: Mingle and Expansion (A→B)→(A→(A→B)) are interderivable (no hand-written derivation yet)');
});

// ================================================================ Pao02

describe('HIL-PA: HL and its extensions (Pao02, with derivations from hypotheses)', () => {
  fact('HIL-PA-01', 'Pao02 Def. 2.25, p. 70: each system is HL (or its relatives) plus the listed postulates', () => {
    const r = ruleIds;
    expect(minus(r('hr-nd'), r('hl'))).toEqual(['F14']);
    expect(minus(r('hrw'), r('hl'))).toEqual(['F28p', 'F28pp']);
    expect(minus(r('hr'), r('hr-nd'))).toEqual(['F28p', 'F28pp']);
    expect(minus(r('hrm-nd'), r('hr-nd'))).toEqual(['F16']);
    expect(minus(r('hrm'), r('hr'))).toEqual(['F16']);
    expect(minus(r('ha'), r('hl'))).toEqual(['F15']);
    expect(minus(r('hk'), r('ha'))).toEqual(['F14']);
    expect(minus(r('hl-a'), r('hl'))).toEqual(['F23']);
    expect(minus(r('hc'), r('hl'))).toEqual(['F17', 'F19', 'F20', 'F24']);
    expect(minus(r('hg'), r('hc'))).toEqual(['F21']);
    expect(minus(r('hluk'), r('ha'))).toEqual(['F18']);
    expect(minus(r('hluk3'), r('hluk'))).toEqual(['F22']);
    expect(minus(r('hl-b'), r('hl'))).toEqual(['F25', 'F26p', 'F26pp']);
    expect(minus(r('hl-e'), r('hl-b'))).toEqual(['F29', 'F30', 'F31', 'F32', 'F33', 'F34p', 'F34pp', 'R5']);
    expect(minus(r('hpl2'), r('ha'))).toEqual(['F27']);
    expect(minus(r('hpl3'), r('ha'))).toEqual(['F27']);
    expect(r('hrw').has('F14')).toBe(false);
    // HL itself: F1-F13 (with the primed forms), R1 (MP) and R2 (adjunction) + the leaf rule hyp
    expect([...r('hl')].sort()).toEqual(
      ['F1', 'F2', 'F3', 'F4', 'F5', 'F6p', 'F6pp', 'F7', 'F8', 'F9', 'F10p', 'F10pp', 'F11p', 'F11pp', 'F12p', 'F12pp', 'F13p', 'F13pp', 'MP', 'adj', 'hyp'].sort(),
    );
  });

  fact('HIL-PA-09', 'Pao02 p. 70: HRMI is not an extension of HL (it lacks R2) and has R3, R4', () => {
    expect(ruleIds('hrmi').has('adj')).toBe(false);
    expect(ruleIds('hl').has('adj')).toBe(true);
    expect(minus(ruleIds('hrmi'), ruleIds('hl'))).toEqual(['F14', 'F16', 'R3', 'R4']);
    expect(minus(ruleIds('hl'), ruleIds('hrmi'))).toEqual(['adj']);
  });

  const F35: Step[] = [
    { r: 'F1', f: { A: 'p → q' } },
    { r: 'F3', f: { A: 'p → q', B: 'p', C: 'q' } },
    { mp: [0, 1] },
  ];

  fact('HIL-PA-02', 'Pao02 Prop. 2.25, p. 71: HL proves F35 A→((A→B)→B)', () => {
    expectDerivation('hl', F35, '⊢ p → ((p → q) → q)');
  });

  fact('HIL-PA-02b', 'Pao02 Prop. 2.25, p. 71: HL proves F36 ((A→A)→B)→B', () => {
    expectDerivation(
      'hl',
      [
        { r: 'F1', f: { A: '(p → p) → q' } },
        { r: 'F3', f: { A: '(p → p) → q', B: 'p → p', C: 'q' } },
        { mp: [0, 1] },
        { r: 'F1', f: { A: 'p' } },
        { mp: [3, 2] },
      ],
      '⊢ ((p → p) → q) → q',
    );
  });

  fact('HIL-PA-02c', 'Pao02 Prop. 2.25, p. 71: HL proves F37 (A→B)→((C→A)→(C→B))', () => {
    expectDerivation(
      'hl',
      [
        { r: 'F2', f: { A: 'p', B: 'q', C: 'r' } },
        { r: 'F3', f: { A: 'p → q', B: 'q → r', C: 'p → r' } },
        { mp: [0, 1] },
      ],
      '⊢ (q → r) → ((p → q) → (p → r))',
    );
  });

  fact('HIL-PA-02d', 'Pao02 Prop. 2.25, p. 71: HL proves F40 A→¬¬A (and every system with F4, F5)', () => {
    const steps: Step[] = [
      { r: 'F1', f: { A: '¬p' } },
      { r: 'F5', f: { A: '¬p', B: 'p' } },
      { mp: [0, 1] },
    ];
    for (const id of ['hl', 'hr', 'hk', 'hl-e']) expectDerivation(id, steps, '⊢ p → ¬¬p');
  });

  fact('HIL-PA-11', 'Pao02 Prop. 2.39, p. 76: Γ, A ⊢ B iff Γ ⊢ A→B (instances, with hypotheses)', () => {
    expectDerivation('hl', [...F35, { r: 'hyp', f: { A: 'p' } }, { mp: [3, 2] }], 'p ⊢ (p → q) → q');
    expectDerivation('hl', [{ r: 'hyp', f: { A: 'p' } }, { r: 'hyp', f: { A: 'p → q' } }, { mp: [0, 1] }], 'p, p → q ⊢ q');
  });

  fact('HIL-PA-11b', 'Pao02 Prop. 2.40(ii), p. 77: with F15, Γ ⊢ B implies Γ, A ⊢ B', () => {
    expectDerivation(
      'ha',
      [
        { r: 'hyp', f: { A: 'p' } },
        { r: 'F15', f: { A: 'p', B: 'q' } },
        { mp: [0, 1] },
        { r: 'hyp', f: { A: 'q' } },
        { mp: [3, 2] },
      ],
      'p, q ⊢ p',
    );
  });

  fact('HIL-PA-11c', 'Pao02 Prop. 2.40(i), p. 77: with F14, Γ, A, A ⊢ B implies Γ, A ⊢ B', () => {
    expectDerivation(
      'hr-nd',
      [
        { r: 'hyp', f: { A: 'p → (p → q)' } },
        { r: 'F14', f: { A: 'p', B: 'q' } },
        { mp: [0, 1] },
        { r: 'hyp', f: { A: 'p' } },
        { mp: [3, 2] },
      ],
      'p, p → (p → q) ⊢ q',
    );
  });

  fact('HIL-PA-REL', 'Pao02 Def. 2.31 and Rem. 2.4, p. 76: the multisets add up (two uses of an assumption give two occurrences)', () => {
    const proofs = replay('hl', [
      { r: 'hyp', f: { A: 'p' } },
      { r: 'hyp', f: { A: 'p → (p → q)' } },
      { mp: [0, 1] },
      { r: 'hyp', f: { A: 'p' } },
      { mp: [3, 2] },
    ]);
    const last = proofs[proofs.length - 1];
    expect(last !== undefined && equalSequent(last.conclusion, seq('hl', 'p, p, p → (p → q) ⊢ q'))).toBe(true);
    expect(last !== undefined && equalSequent(last.conclusion, seq('hl', 'p, p → (p → q) ⊢ q'))).toBe(false);
  });

  fact('HIL-PA-ADJ', 'Pao02 proof of Prop. 2.39, p. 77: ∧I keeps the same context in both premises', () => {
    expectDerivation(
      'hl',
      [{ r: 'hyp', f: { A: 'p' } }, { r: 'adj', f: { A: 'p', B: 'p' }, c: { Γ: ['p'] }, from: [0, 0] }],
      'p ⊢ p ∧ p',
    );
  });

  fact('HIL-PA-R5', 'Pao02 Def. 2.24, p. 70: R5 turns a theorem ⊢ A into ⊢ !A', () => {
    expectDerivation('hl-e', [{ r: 'F1', f: { A: 'p' } }, { r: 'R5', f: { A: 'p → p' }, from: [0] }], '⊢ !(p → p)');
  });

  fact('HIL-PA-AX', 'Pao02 Defs. 2.23-2.24, pp. 69-70: instances of the axioms of the units and the exponentials', () => {
    expectDerivation('hl', [{ r: 'F8' }], '⊢ 1');
    expectDerivation('hl', [{ r: 'F10p' }], '⊢ ⊥ → ¬1');
    expectDerivation('hl-b', [{ r: 'F26p' }], '⊢ 0 → ¬⊤');
    expectDerivation('hl-e', [{ r: 'F31', f: { A: 'p', B: 'q' } }], '⊢ !(p → q) → (!p → !q)');
    expectDerivation('hpl2', [{ r: 'F27', f: { A: 'p' } }], '⊢ (p ⅋ p ⅋ p) → (p ⅋ p)');
  });

  factTodo('HIL-PA-05', 'Pao02 Prop. 2.26, p. 71: HR^ND proves F77, F78, F85, F87 (no hand-written derivation yet; derived pool check only)');
  factTodo('HIL-PA-06', 'Pao02 Prop. 2.27, p. 71-72: HA proves F88 A→(¬A→B), F98; F1 is superfluous in HA');
  factTodo('HIL-PA-07', 'Pao02 Props. 2.28-2.29, p. 72: HC proves F99; HG proves F106, F110');
  factTodo('HIL-PA-08', 'Pao02 Props. 2.31-2.32, p. 72: HRM proves F114; HLuk proves F117');
  factTodo('HIL-PA-F38', 'Pao02 Props. 2.25-2.34: F38-F128 not transcribed whole from the image of pp. 71-73 (sheet, doubt 1)');
});

// ================================================================ Tro92

describe('HIL-TR: H-ILL, H-CLL, N-ILLe and N-CLL (Tro92)', () => {
  fact('HIL-TR-02', 'Tro92 Lemma 7.3, pp. 65-66: H-ILL proves (A*B ⊸ C) ⊸ (A ⊸ (B ⊸ C))', () => {
    expectDerivation(
      'h-ill',
      [
        { r: 'T2', f: { A: 'q', B: 'p ⊗ q', C: 'r' } },
        { r: 'T5', f: { A: 'p', B: 'q' } },
        { r: 'T2', f: { A: 'p', B: 'q ⊸ (p ⊗ q)', C: '((p ⊗ q) ⊸ r) ⊸ (q ⊸ r)' } },
        { mp: [1, 2] },
        { mp: [0, 3] },
        { r: 'T3', f: { A: 'p', B: '(p ⊗ q) ⊸ r', C: 'q ⊸ r' } },
        { mp: [4, 5] },
      ],
      '⊢ ((p ⊗ q) ⊸ r) ⊸ (p ⊸ (q ⊸ r))',
    );
  });

  fact('HIL-TR-AX', 'Tro92 Table 9, p. 67: axioms of H-ILL and H-CLL (the double negation (4) only in H-CLL)', () => {
    const base = ['T1', 'T2', 'T3', 'T5', 'T6', 'T7', 'T8', 'T9a', 'T9b', 'T10', 'T11a', 'T11b', 'T12', 'T13', 'T14', 'T17', 'T18', 'T19', 'T20', 'T21', 'hyp'];
    expect([...ruleIds('h-ill')].sort()).toEqual([...base, 'MP', 'adj', 'bang_R'].sort());
    expect(minus(ruleIds('h-cll'), ruleIds('h-ill'))).toEqual(['T4']);
    expect(minus(ruleIds('h-ill'), ruleIds('h-cll'))).toEqual([]);
  });

  fact('HIL-TR-AX2', "Tro92 Table 9, p. 67 and annex R1 point 7: Tro92's 0 is bot and its ⊥ is zero", () => {
    expectDerivation('h-cll', [{ r: 'T4', f: { A: 'p' } }], '⊢ ((p ⊸ ⊥) ⊸ ⊥) ⊸ p');
    expectDerivation('h-ill', [{ r: 'T14', f: { A: 'p' } }], '⊢ 0 ⊸ p');
    expectDerivation('h-ill', [{ r: 'T13', f: { A: 'p' } }], '⊢ p ⊸ ⊤');
  });

  fact('HIL-TR-DED', 'Tro92 Def. 7.4, p. 66: modus ponens adds the contexts, the !-rule acts only on theorems', () => {
    expectDerivation('h-ill', [{ r: 'hyp', f: { A: 'p' } }, { r: 'hyp', f: { A: 'p ⊸ q' } }, { mp: [0, 1] }], 'p, p ⊸ q ⊢ q');
    expectDerivation('h-ill', [{ r: 'T1', f: { A: 'p' } }, { r: 'bang_R', f: { A: 'p ⊸ p' }, from: [0] }], '⊢ !(p ⊸ p)');
  });

  fact('HIL-TR-04a', 'Tro92 Table 7, p. 57: N-ILLe proves ⊢ A ⊸ ((A ⊸ B) ⊸ B)', () => {
    expectDerivation(
      'n-ille',
      [
        { r: 'ax', f: { A: 'p' } },
        { r: 'ax', f: { A: 'p ⊸ q' } },
        { r: 'lolli_E', f: { A: 'p', B: 'q' }, c: { Γ: ['p ⊸ q'], Δ: ['p'] }, from: [1, 0] },
        { r: 'lolli_I', f: { A: 'p ⊸ q', B: 'q' }, c: { Γ: ['p'] }, from: [2] },
        { r: 'lolli_I', f: { A: 'p', B: '(p ⊸ q) ⊸ q' }, c: { Γ: [] }, from: [3] },
      ],
      '⊢ p ⊸ ((p ⊸ q) ⊸ q)',
    );
  });

  fact('HIL-TR-04b', 'Tro92 Table 7, p. 57: N-ILLe proves A*B ⊢ B*A', () => {
    expectDerivation(
      'n-ille',
      [
        { r: 'ax', f: { A: 'p ⊗ q' } },
        { r: 'ax', f: { A: 'q' } },
        { r: 'ax', f: { A: 'p' } },
        { r: 'tensor_I', f: { A: 'q', B: 'p' }, c: { Γ: ['q'], Δ: ['p'] }, from: [1, 2] },
        { r: 'tensor_E', f: { A: 'p', B: 'q', C: 'q ⊗ p' }, c: { Γ: ['p ⊗ q'], Δ: [] }, from: [0, 3] },
      ],
      'p ⊗ q ⊢ q ⊗ p',
    );
  });

  fact('HIL-TR-04c', 'Tro92 Table 7, p. 57: N-ILLe proves !A, !A ⊢ A*A (dereliction twice)', () => {
    expectDerivation(
      'n-ille',
      [
        { r: 'ax', f: { A: 'p' } },
        { r: 'ax', f: { A: 'p' } },
        { r: 'tensor_I', f: { A: 'p', B: 'p' }, c: { Γ: ['p'], Δ: ['p'] }, from: [0, 1] },
        { r: 'ax', f: { A: '!p' } },
        { r: 'bang_E', f: { B: 'p', A: 'p ⊗ p' }, c: { Γ: ['!p'], Δ: ['p'] }, from: [3, 2] },
        { r: 'bang_E', f: { B: 'p', A: 'p ⊗ p' }, c: { Γ: ['!p'], Δ: ['!p'] }, from: [3, 4] },
      ],
      '!p, !p ⊢ p ⊗ p',
    );
  });

  fact('HIL-TR-01', 'Tro92 Lemma 7.2, p. 65: axiom (4) is provable in CLL (N-CLL), via the 0-rule', () => {
    expectDerivation(
      'n-cll',
      [
        { r: 'ax', f: { A: '(p ⊸ ⊥) ⊸ ⊥' } },
        { r: 'ax', f: { A: 'p ⊸ ⊥' } },
        { r: 'lolli_E', f: { A: 'p ⊸ ⊥', B: '⊥' }, c: { Γ: ['(p ⊸ ⊥) ⊸ ⊥'], Δ: ['p ⊸ ⊥'] }, from: [0, 1] },
        { r: 'dn', f: { A: 'p' }, c: { Γ: ['(p ⊸ ⊥) ⊸ ⊥'] }, from: [2] },
        { r: 'lolli_I', f: { A: '(p ⊸ ⊥) ⊸ ⊥', B: 'p' }, c: { Γ: [] }, from: [3] },
      ],
      '⊢ ((p ⊸ ⊥) ⊸ ⊥) ⊸ p',
    );
    // the 0-rule is the only difference between N-CLL and N-ILLe
    expect(minus(ruleIds('n-cll'), ruleIds('n-ille'))).toEqual(['dn']);
    expect(minus(ruleIds('n-ille'), ruleIds('n-cll'))).toEqual([]);
  });

  factTodo('HIL-TR-05', 'Tro92 p. 64: K = A⊸(B⊸A) is not a theorem of H-ILL (BCI vs BCK); the source gives no countermodel');
  factTodo('HIL-TR-03', 'Tro92 Lemma 7.6, p. 66: deduction theorem for H-ILL/H-CLL (general statement; not a finite test)');
});

// ================================================================ dC74

describe('HIL-DC: the hierarchy C1, C2, C3, C_omega of da Costa', () => {
  fact('HIL-DC-STRUCT', 'dC74 pp. 498-501: C1 = (1)-(15); Cn replaces (12)-(15) by (12n)-(15n); C_omega = (1)-(11)', () => {
    const pos = ['P1', 'P2', 'P4', 'P5', 'P6', 'P7', 'P8', 'P9', 'P10', 'P11'];
    expect(axiomIds('c1')).toEqual([...pos, 'P12', 'P13', 'P14', 'P15'].sort());
    expect(axiomIds('c2')).toEqual([...pos, 'P12n', 'P13n', 'P14n', 'P15n'].sort());
    expect(axiomIds('c3')).toEqual([...pos, 'P12n', 'P13n', 'P14n', 'P15n'].sort());
    expect(axiomIds('c-omega')).toEqual([...pos].sort());
    for (const id of ['c1', 'c2', 'c3', 'c-omega']) expect(inferenceIds(id)).toEqual(['MP']);
  });

  fact('HIL-DC-CONS', 'dC74 p. 498: A° abbreviates ¬(A & ¬A) (the abbreviation expands when read)', () => {
    expect(fml('c1', '∘p')).toEqual(fml('c1', '¬(p ∧ ¬p)'));
    expect(fml('c1', '∘∘p')).toEqual(fml('c1', '¬(¬(p ∧ ¬p) ∧ ¬¬(p ∧ ¬p))'));
  });

  fact('HIL-DC-02', 'dC74 Thm. 2, p. 499: ¬A⊃(A⊃B), ..., A⊃¬¬A, ¬(A&¬A), ... are not theorems of C1 (3-valued matrix, designated 1 and 2)', () => {
    // schemas without ∼ and the (A,B) of the valuation that refutes each one (sheet, HIL-DC-02)
    const cases: [string, number, number][] = [
      ['¬p ⊃ (p ⊃ q)', 2, 3],
      ['¬p ⊃ (p ⊃ ¬q)', 2, 1],
      ['p ⊃ (¬p ⊃ q)', 2, 3],
      ['p ⊃ (¬p ⊃ ¬q)', 2, 1],
      ['(p ∧ ¬p) ⊃ q', 2, 3],
      ['(p ∧ ¬p) ⊃ ¬q', 2, 1],
      ['(p ⊃ q) ⊃ ((p ⊃ ¬q) ⊃ ¬p)', 1, 2],
      ['p ⊃ ¬¬p', 2, 1],
      ['¬(p ∧ ¬p)', 2, 1],
      ['((p ∨ q) ∧ ¬p) ⊃ q', 2, 3],
      ['(p ∨ q) ⊃ (¬p ⊃ q)', 2, 3],
      ['(p ⊃ q) ⊃ (¬q ⊃ ¬p)', 1, 2],
    ];
    for (const [text, a, b] of cases) {
      expect(evalNeg(fml('c1', text), { p: a, q: b }), text).toBe(3);
    }
  });

  factTodo('HIL-DC-02b', 'dC74 Thm. 2, p. 499: the three schemas with the equivalence ∼ ((A∼¬A)⊃B, (A∼¬A)⊃¬B, A∼¬¬A): ∼ is not defined in the pages read');
  factTodo('HIL-DC-06', 'dC74 Thm. 5, p. 500: A∨¬*A, ¬*(A&¬*A), ... are theorems of C1 (the source gives no derivation; uses ∼ in part)');
  factTodo('HIL-DC-07', 'dC74 Thm. 15, p. 501: Peirce is not valid in C_omega; the matrix of Thm. 2 validates it, no countermodel in the source');
  factTodo('HIL-DC-08', 'dC74 Thms. 7-8, pp. 500-501: A & ¬*A trivialises C1; C_omega is not finitely trivialisable (hypotheses, not in max_left: 0)');
  factTodo('HIL-MBC', 'AC18 p. 113: mbC is classical positive logic + A∨¬A + ∘A→(A→(¬A→B)); the review does not give the full axioms (missing_sources, V33)');
});

// ================================================================ Gen35

describe('HIL-GE: LHJ and LHK of Gentzen (propositional)', () => {
  fact('HIL-GE-STRUCT', 'Gen35 sec. V.2, pp. 419-420: LHK = LHJ + A ∨ ¬A', () => {
    expect(minus(ruleIds('lhk'), ruleIds('lhj'))).toEqual(['G_lem']);
    expect(minus(ruleIds('lhj'), ruleIds('lhk'))).toEqual([]);
    expect(axiomIds('lhj')).toHaveLength(13);
  });

  fact('HIL-GE-03', 'Gen35 sec. IV 1.3 pp. 407-408 and sec. V p. 428: A ∨ ¬A is an axiom of LHK and is not a theorem of LHJ', () => {
    expectDerivation('lhk', [{ r: 'G_lem', f: { A: 'p' } }], '⊢ p ∨ ¬p');
    const r = searchLogic(reg, 'lhj', seq('lhj', '⊢ p ∨ ¬p'));
    expect(r.status).toBe('refuted');
    if (r.status === 'refuted') expect(r.basis).toBe('equivalence');
  });
});

// ================================================================ NvP

describe('HIL-NV: NJ and NK in sequent style (NvP01)', () => {
  fact('HIL-NV-01', 'NvP01 Ex. 1, p. 10: ⊢ A⊃A (the assumption is discharged)', () => {
    expectDerivation(
      'nj',
      [{ r: 'ax', f: { A: 'p' } }, { r: 'imp_I', f: { A: 'p', B: 'p' }, c: { Γ: [] }, from: [0] }],
      '⊢ p ⊃ p',
    );
  });

  fact('HIL-NV-02', 'NvP01 Ex. 2, p. 11: ⊢ A⊃(B⊃A) (vacuous discharge)', () => {
    expectDerivation(
      'nj',
      [
        { r: 'ax', f: { A: 'p' } },
        { r: 'imp_I0', f: { A: 'q', B: 'p' }, c: { Γ: ['p'] }, from: [0] },
        { r: 'imp_I', f: { A: 'p', B: 'q ⊃ p' }, c: { Γ: [] }, from: [1] },
      ],
      '⊢ p ⊃ (q ⊃ p)',
    );
  });

  fact('HIL-NV-03', 'NvP01 Ex. 3, pp. 11-12: ⊢ (A⊃(A⊃B))⊃(A⊃B) (multiple discharge: sets)', () => {
    expectDerivation(
      'nj',
      [
        { r: 'ax', f: { A: 'p ⊃ (p ⊃ q)' } },
        { r: 'ax', f: { A: 'p' } },
        { r: 'imp_E', f: { A: 'p', B: 'p ⊃ q' }, c: { Γ: ['p ⊃ (p ⊃ q)'], Δ: ['p'] }, from: [0, 1] },
        { r: 'ax', f: { A: 'p' } },
        { r: 'imp_E', f: { A: 'p', B: 'q' }, c: { Γ: ['p ⊃ (p ⊃ q)', 'p'], Δ: ['p'] }, from: [2, 3] },
        { r: 'imp_I', f: { A: 'p', B: 'q' }, c: { Γ: ['p ⊃ (p ⊃ q)'] }, from: [4] },
        { r: 'imp_I', f: { A: 'p ⊃ (p ⊃ q)', B: 'p ⊃ q' }, c: { Γ: [] }, from: [5] },
      ],
      '⊢ (p ⊃ (p ⊃ q)) ⊃ (p ⊃ q)',
    );
  });

  fact('HIL-NV-04', 'NvP01 sec. 1.2, p. 12: NK = NJ + Em (with the vacuous variants); NJ has ⊥E', () => {
    expect(minus(ruleIds('nk'), ruleIds('nj'))).toEqual(['em', 'em_0l', 'em_0lr', 'em_0r']);
    expect(minus(ruleIds('nj'), ruleIds('nk'))).toEqual([]);
    expect(ruleIds('nj').has('bot_E')).toBe(true);
  });

  fact('HIL-NV-05', 'NvP01 p. 12: ⊢ A ∨ ¬A is derivable in NK (rule Em)', () => {
    expectDerivation(
      'nk',
      [
        { r: 'ax', f: { A: 'p' } },
        { r: 'or_I1', f: { A: 'p', B: '¬p' }, c: { Γ: ['p'] }, from: [0] },
        { r: 'ax', f: { A: '¬p' } },
        { r: 'or_I2', f: { A: 'p', B: '¬p' }, c: { Γ: ['¬p'] }, from: [2] },
        { r: 'em', f: { A: 'p', C: 'p ∨ ¬p' }, c: { Γ: [], Δ: [] }, from: [1, 3] },
      ],
      '⊢ p ∨ ¬p',
    );
  });

  factTodo('HIL-NV-05b', 'NvP01 p. 12 and Gen35 pp. 407-408: A ∨ ¬A is not derivable in NJ (nj has no equivalent_to: its contexts are sets; the refutation is checked on lhj, HIL-GE-03)');
});
