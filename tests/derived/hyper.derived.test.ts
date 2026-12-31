// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Facts deduced by the reader ([D] in docs/fichas/hipersecuentes.md, HYP-04 and HYP-05) and checks of
// the hypersequent semantics of LLuk3' against the matrix l3 (matrices/l3.yaml). If one fails, report it
// to the architect (do not edit it away). HYP-11 to 15 and 23 (GLC, GS5, HFLe) are added by P5.2b2.

import { describe, expect } from 'vitest';
import { Proof } from '../../core/kernel';
import { searchLogic } from '../../core/search/backward';
import { evalFormula } from '../../core/semantics/evaluate';
import { refuteKripke } from '../../core/semantics/kripke';
import { checkSequentSem, isSoundOnlySem, satisfiesHyper } from '../../core/semantics/sequent-sem';
import { equalSequent } from '../../core/sequents/equal';
import { parseFormula } from '../../core/syntax/parse';
import { derived } from '../helpers/fact';
import { hyperSeq, hyperStepper, reg } from '../helpers/hyper';
import { opValue } from '../helpers/matrices';
import { failsAt, frameProps, model } from '../helpers/modal';
import { seqOf } from '../helpers/registry';

const LLUK = 'hyper-lluk3';
const l = reg.logic(LLUK);
const sig = l.calculus.signature;
const l3 = reg.matrix('l3');

/** The value (by name) of a formula of the language of LLuk3' under a valuation given by names. */
function value(text: string, v: Record<string, string>): string {
  const val = new Map(Object.entries(v).map(([a, n]) => [a, l3.domain.indexOf(n)]));
  const x = evalFormula(l3, parseFormula(text, sig), val);
  return l3.domain[x] ?? '?';
}

const VALUES = ['0', '½', '1'];

describe('derived: hypersequents in L3 (Pao02 sec. 4.1.2)', () => {
  derived('HYP-04', 'reader: ((A → ¬A) → A) → A has value 1 in L3 for the three values of A', () => {
    const f = '((p → ¬p) → p) → p';
    for (const x of VALUES) expect(value(f, { p: x }), `p = ${x}`).toBe('1');
    // by hand, with the table of →: v=0: 1→0 = 0, 0→0 = 1; v=½: 1→½ = ½, ½→½ = 1; v=1: 0→1 = 1, 1→1 = 1
    expect(opValue('l3', 'imp', '1', '0')).toBe('0');
    expect(opValue('l3', 'imp', '0', '0')).toBe('1');
    expect(opValue('l3', 'imp', '1', '½')).toBe('½');
    expect(opValue('l3', 'imp', '½', '½')).toBe('1');
    expect(opValue('l3', 'imp', '0', '1')).toBe('1');
    expect(opValue('l3', 'imp', '1', '1')).toBe('1');
    // the exact semantics of the logic agrees, and the search finds the proof of HYP-03 only with Mx (not searched)
    const g = hyperSeq(LLUK, '⇒ ((p → ¬p) → p) → p');
    expect(checkSequentSem(l.seqSem!, g, sig).valid).toBe(true);
  });

  derived('HYP-05', 'reader: ⇒ (A → (A → B)) → (A → B) is not valid in L3 (A = ½, B = 0)', () => {
    const f = '(p → (p → q)) → (p → q)';
    const v = { p: '½', q: '0' };
    expect(value('p → q', v)).toBe('½');
    expect(value('p → (p → q)', v)).toBe('1');
    expect(value(f, v)).toBe('½');
    const g = hyperSeq(LLUK, `⇒ ${f}`);
    const verdict = checkSequentSem(l.seqSem!, g, sig);
    expect(verdict.valid).toBe(false);
    // the valuation of the source falsifies the hypersequent (its only component has value ½, not 1)
    if (l.seqSem === undefined) throw new Error('no semantics');
    const val = new Map([['p', l3.domain.indexOf('½')], ['q', l3.domain.indexOf('0')]]);
    expect(satisfiesHyper(l.seqSem as Parameters<typeof satisfiesHyper>[0], g, val)).toBe(false);
    // so the search does not prove it (contraction of A → (A → B) is not available)
    expect(searchLogic(reg, LLUK, g).status).not.toBe('proved');
  });

  derived('HYP-04b', 'reader: the search is sound for the exact semantics of LLuk3\' on a pool of hypersequents', () => {
    const atoms = ['p', 'q'];
    const fs = [...atoms, '¬p', 'p → q', 'p ⊗ q', 'p ⅋ q', 'p ∧ q', 'p ∨ q'];
    const sides = ['', ...fs, ...fs.map((f) => `p, ${f}`)];
    let proved = 0;
    for (const a of sides) {
      for (const b of sides) {
        const g = `${a} ⇒ ${b}`;
        for (const text of [g, `${g} ‖ q ⇒ q`]) {
          const s = hyperSeq(LLUK, text);
          if (searchLogic(reg, LLUK, s).status === 'proved') {
            proved++;
            expect(checkSequentSem(l.seqSem!, s, sig).valid, text).toBe(true);
          }
        }
      }
    }
    expect(proved).toBeGreaterThan(20);
  });
});

// ------------------------------------------------------------------ P5.2b2 (GLC, GS5, HFLe)
// Derivations of the reader [D] checked by the kernel, one rule at a time (hyperStepper).

describe('derived: hypersequent calculi of Wan98 sec. 11.1 and CGT08 (HYP-11 to 15, 23)', () => {
  derived('HYP-11', 'reader: ⇒ (A → B) ∨ (B → A) is derivable in GLC (communication rule)', () => {
    const id = 'hyper-glc';
    const st = hyperStepper(id);
    const a = st('id', 'p ⇒ p', [], []);
    const b = st('id', 'q ⇒ q', [], []);
    const comm = st('comm', 'p ⇒ q ‖ q ⇒ p', ['p ⇒ p', 'q ⇒ q'], [a, b]);
    const r1 = st('imp_R', '⇒ p → q ‖ q ⇒ p', ['p ⇒ q ‖ q ⇒ p'], [comm]);
    const r2 = st('imp_R', '⇒ p → q ‖ ⇒ q → p', ['⇒ p → q ‖ q ⇒ p'], [r1]);
    const phi = '(p → q) ∨ (q → p)';
    const o1 = st('or_R1', `⇒ ${phi} ‖ ⇒ q → p`, ['⇒ p → q ‖ ⇒ q → p'], [r2]);
    const o2 = st('or_R2', `⇒ ${phi} ‖ ⇒ ${phi}`, [`⇒ ${phi} ‖ ⇒ q → p`], [o1]);
    const ec = st('EC', `⇒ ${phi}`, [`⇒ ${phi} ‖ ⇒ ${phi}`], [o2]);
    expect(Proof.isProof(ec)).toBe(true);
    expect(ec.hypotheses).toEqual([]);
    expect(equalSequent(ec.conclusion, hyperSeq(id, `⇒ ${phi}`))).toBe(true);
    // consistent with the refuter: the three-valued Goedel chain validates it
    const l = reg.logic(id);
    expect(checkSequentSem(l.seqSem!, hyperSeq(id, `⇒ ${phi}`), l.calculus.signature).valid).toBe(true);
  });

  derived('HYP-12', 'reader: ⇒ (A → B) ∨ (B → A) is derivable in HFLe+(com), by (com) with Δ₁ = A, Δ₂ = B', () => {
    const id = 'hfle-com';
    const st = hyperStepper(id);
    const a = st('id', 'p ⇒ p', [], []);
    const b = st('id', 'q ⇒ q', [], []);
    const com = st('com', 'q ⇒ p ‖ p ⇒ q', ['p ⇒ p', 'q ⇒ q'], [a, b]);
    const r1 = st('under_R', '⇒ q \\ p ‖ p ⇒ q', ['q ⇒ p ‖ p ⇒ q'], [com]);
    const r2 = st('under_R', '⇒ q \\ p ‖ ⇒ p \\ q', ['⇒ q \\ p ‖ p ⇒ q'], [r1]);
    const phi = '(p \\ q) ∨ (q \\ p)';
    const o1 = st('or_R1', `⇒ ${phi} ‖ ⇒ q \\ p`, ['⇒ p \\ q ‖ ⇒ q \\ p'], [r2]);
    const o2 = st('or_R2', `⇒ ${phi} ‖ ⇒ ${phi}`, [`⇒ ${phi} ‖ ⇒ q \\ p`], [o1]);
    const ec = st('EC', `⇒ ${phi}`, [`⇒ ${phi} ‖ ⇒ ${phi}`], [o2]);
    expect(Proof.isProof(ec)).toBe(true);
    expect(ec.hypotheses).toEqual([]);
    // (com) is not a rule of HFLe, and it is the only difference
    expect(reg.logic('hfle').calculus.rules.has('com')).toBe(false);
    const extra = [...reg.logic('hfle-com').calculus.rules.keys()].filter((k) => !reg.logic('hfle').calculus.rules.has(k));
    expect(extra).toEqual(['com']);
  });

  derived('HYP-13', 'reader: ⇒ A ∨ ¬A is not derivable in GLC (refuted by the three-valued Goedel matrix, sound only)', () => {
    const id = 'hyper-glc';
    const l = reg.logic(id);
    const sem = l.seqSem!;
    expect(isSoundOnlySem(sem)).toBe(true);
    const g = hyperSeq(id, '⇒ p ∨ ¬p');
    const v = checkSequentSem(sem, g, l.calculus.signature);
    expect(v.valid).toBe(false);
    // by hand, with A = ½ (the second world of a two-element chain): ¬A = 0 and A ∨ ¬A = ½ ≠ 1
    expect(opValue('godel3', 'neg', '½')).toBe('0');
    expect(opValue('godel3', 'or', '½', '0')).toBe('½');
    if (v.valid === false && v.counterexample.kind === 'valuation') {
      expect(satisfiesHyper(sem as Parameters<typeof satisfiesHyper>[0], g, v.counterexample.v)).toBe(false);
    }
    // the search does not prove it, and the matrix does not refute what GLC proves
    expect(searchLogic(reg, id, g).status).not.toBe('proved');
    expect(checkSequentSem(sem, hyperSeq(id, '⇒ ¬(p ∧ ¬p)'), l.calculus.signature).valid).toBe(true);
  });

  derived('HYP-14', 'reader: ⇒ □A ∨ □¬□A is derivable in GS5 (modalized partition and (⇒□) with Δ empty)', () => {
    const id = 'hyper-gs5';
    const st = hyperStepper(id);
    const a = st('id', '□p ⇒ □p', [], []);
    const nr = st('neg_R', '⇒ □p, ¬□p', ['□p ⇒ □p'], [a]);
    const sp = st('splitBox', '⇒ □p ‖ ⇒ ¬□p', ['⇒ □p, ¬□p'], [nr]);
    const bx = st('boxR', '⇒ □p ‖ ⇒ □¬□p', ['⇒ □p ‖ ⇒ ¬□p'], [sp]);
    const phi = '□p ∨ □¬□p';
    const o1 = st('or_R1', `⇒ ${phi} ‖ ⇒ □¬□p`, ['⇒ □p ‖ ⇒ □¬□p'], [bx]);
    const o2 = st('or_R2', `⇒ ${phi} ‖ ⇒ ${phi}`, [`⇒ ${phi} ‖ ⇒ □¬□p`], [o1]);
    const ec = st('EC', `⇒ ${phi}`, [`⇒ ${phi} ‖ ⇒ ${phi}`], [o2]);
    expect(Proof.isProof(ec)).toBe(true);
    expect(ec.hypotheses).toEqual([]);
    expect(equalSequent(ec.conclusion, hyperSeq(id, `⇒ ${phi}`))).toBe(true);
  });

  derived('HYP-15', 'reader: ⇒ □A ∨ □¬□A is not valid in S4 (frame {w, v}); S5 has no countermodel', () => {
    const id = 'modal-s4';
    const l = reg.logic(id);
    if (l.kripke === undefined) throw new Error('no kripke');
    const text = '⇒ □p ∨ □¬□p';
    const s = seqOf(id, text);
    const r = refuteKripke(l.kripke, s, l.calculus.signature);
    expect(r).not.toBeNull();
    if (r !== null) expect(failsAt(r.model, s, r.world)).toBe(true);
    // the model of the sheet: R = {(w,w), (w,v), (v,v)}, A true only at v
    const m = model(2, [[0, 0], [0, 1], [1, 1]], { p: [1] });
    expect(failsAt(m, s, 0)).toBe(true);
    expect(frameProps(m)).toMatchObject({ reflexive: true, transitive: true, symmetric: false });
    const l5 = reg.logic('modal-s5');
    if (l5.kripke === undefined) throw new Error('no kripke');
    expect(refuteKripke(l5.kripke, seqOf('modal-s5', text), l5.calculus.signature)).toBeNull();
  });

  derived('HYP-23', 'reader: ((α→β)→β)→((β→α)→α) fails in the Goedel matrix G3 (α = ½, β = 0)', () => {
    const imp = (x: string, y: string): string => opValue('godel3', 'imp', x, y);
    expect(imp('½', '0')).toBe('0');
    expect(imp('0', '0')).toBe('1');
    expect(imp('0', '½')).toBe('1');
    expect(imp('1', '½')).toBe('½');
    const first = imp(imp('½', '0'), '0');
    const second = imp(imp('0', '½'), '½');
    expect(first).toBe('1');
    expect(second).toBe('½');
    expect(imp(first, second)).toBe('½');
    // the same through the evaluator of the project
    const g3 = reg.matrix('godel3');
    const gsig = reg.logic('hyper-glc').calculus.signature;
    const val = new Map([['p', g3.domain.indexOf('½')], ['q', g3.domain.indexOf('0')]]);
    const x = evalFormula(g3, parseFormula('((p → q) → q) → ((q → p) → p)', gsig), val);
    expect(g3.domain[x]).toBe('½');
  });
});
