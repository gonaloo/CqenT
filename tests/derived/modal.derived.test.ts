// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Facts [D] of docs/fichas/modal.md (ids MOD-*), worked out by hand by the reader from the rules of
// Wan98 §1.2 and the standard Kripke semantics (which is NOT in the available sources: R6.2 D6).
// Derivations are checked by the kernel; invalid sequents are refuted by the Kripke refuter, an
// uncertified aid ("no certificado"): not finding a model would prove nothing, and the calculi are
// declared `complete: false` (D5), so "not derivable" is only ever a countermodel or "unknown".

import { describe, expect } from 'vitest';
import { Proof, infer } from '../../core/kernel';
import { refuteKripke } from '../../core/semantics/kripke';
import { equalSequent } from '../../core/sequents/equal';
import { searchLogic } from '../../core/search/backward';
import { app, atom } from '../../core/syntax/formula';
import { semanticView } from '../../ui/lib/describe';
import { derived } from '../helpers/fact';
import { failsAt, frameProps, model, reg, seqOf, step } from '../helpers/modal';

const run = (id: string, text: string) => searchLogic(reg, id, seqOf(id, text));

function expectProved(id: string, text: string): void {
  const r = run(id, text);
  expect(r.status, `${id}: ${text}`).toBe('proved');
  if (r.status === 'proved') {
    expect(Proof.isProof(r.proof)).toBe(true);
    expect(equalSequent(r.proof.conclusion, seqOf(id, text))).toBe(true);
  }
}

/** The Kripke refuter's verdict: the model it finds, or null. */
function refute(id: string, text: string) {
  const l = reg.logic(id);
  if (l.kripke === undefined) throw new Error('no kripke');
  return refuteKripke(l.kripke, seqOf(id, text), l.calculus.signature);
}

/** Refuted by Kripke, not derivable by search (unknown, never "refuted"), and labelled uncertified. */
function expectRefutedByKripke(id: string, text: string): void {
  const r = refute(id, text);
  expect(r, `${id}: ${text}`).not.toBeNull();
  if (r === null) return;
  const l = reg.logic(id);
  expect(r.model.worlds).toBeLessThanOrEqual(3);
  const p = frameProps(r.model);
  for (const c of l.kripke?.frame ?? []) if (c !== 'serial' && c !== 'euclidean') expect(p[c]).toBe(true);
  // the model really refutes the sequent (checked with an evaluator apart from the core one)
  expect(failsAt(r.model, seqOf(id, text), r.world)).toBe(true);
  expect(run(id, text).status).toBe('unknown');
  // the interface says it, and says it is not certified
  const v = semanticView(l, seqOf(id, text));
  expect(v).toMatchObject({ kind: 'invalid', refuteOnly: true, model: { kind: 'kripke' } });
}

describe('modal calculi: derivable sequents (kernel-checked)', () => {
  derived('MOD-06', 'docs/fichas/modal.md [D]: □(A ⊃ B), □A ⇒ □B in LK, from A ⊃ B, A ⇒ B by (⇒□)₁', () => {
    expectProved('modal-k', '□(p ⊃ q), □p ⇒ □q');
    // by hand, with Δ = {p ⊃ q, p}
    const a = step('modal-k', 'id', 'p ⇒ p', [], []);
    const b = step('modal-k', 'id', 'q ⇒ q', [], []);
    const c = step('modal-k', 'imp_L', 'p ⊃ q, p ⇒ q', ['p ⇒ p', 'q ⇒ q'], [a, b]);
    const d = step('modal-k', 'boxK', '□(p ⊃ q), □p ⇒ □q', ['p ⊃ q, p ⇒ q'], [c]);
    expect(Proof.isProof(d)).toBe(true);
  });

  derived('MOD-07', 'docs/fichas/modal.md [D]: □A ⇒ A in LKT, LS4 and LS5, from A ⇒ A by (□⇒)₀', () => {
    for (const id of ['modal-t', 'modal-s4', 'modal-s5']) {
      expectProved(id, '□p ⇒ p');
      const a = step(id, 'id', 'p ⇒ p', [], []);
      expect(Proof.isProof(step(id, 'boxL', '□p ⇒ p', ['p ⇒ p'], [a]))).toBe(true);
    }
  });

  derived('MOD-08', 'docs/fichas/modal.md [D]: □A ⇒ □□A in LK4, from A, □A ⇒ □A by (⇒□)₂', () => {
    expectProved('modal-k4', '□p ⇒ □□p');
    const a = step('modal-k4', 'id', '□p ⇒ □p', [], []);
    const b = step('modal-k4', 'WL', 'p, □p ⇒ □p', ['□p ⇒ □p'], [a]);
    const c = step('modal-k4', 'boxK4', '□p ⇒ □□p', ['p, □p ⇒ □p'], [b]);
    expect(Proof.isProof(c)).toBe(true);
  });

  derived('MOD-09', 'docs/fichas/modal.md [D]: □A ⇒ □□A in LS4, from □A ⇒ □A by (⇒□)₀ with Γ empty', () => {
    expectProved('modal-s4', '□p ⇒ □□p');
    const a = step('modal-s4', 'id', '□p ⇒ □p', [], []);
    const b = step('modal-s4', 'boxS4', '□p ⇒ □□p', ['□p ⇒ □p'], [a]);
    expect(Proof.isProof(b)).toBe(true);
  });

  derived('MOD-11', 'docs/fichas/modal.md [D]: ¬□A ⇒ □¬□A (axiom 5) in LS5, by (⇒□)₀ with Δ empty, Γ = {A}', () => {
    expectProved('modal-s5', '¬□p ⇒ □¬□p');
    const a = step('modal-s5', 'id', '□p ⇒ □p', [], []);
    const b = step('modal-s5', 'neg_R', '⇒ □p, ¬□p', ['□p ⇒ □p'], [a]);
    const c = step('modal-s5', 'boxS5', '⇒ □p, □¬□p', ['⇒ □p, ¬□p'], [b]);
    const d = step('modal-s5', 'neg_L', '¬□p ⇒ □¬□p', ['⇒ □p, □¬□p'], [c]);
    expect(Proof.isProof(d)).toBe(true);
  });
});

describe('modal calculi: invalid sequents (Kripke refuter, not certified)', () => {
  derived('MOD-12', 'docs/fichas/modal.md [D]: □A ⇒ A is not derivable in LK or LK4 (a model with w R v only)', () => {
    for (const id of ['modal-k', 'modal-k4']) expectRefutedByKripke(id, '□p ⇒ p');
    // the model of the sheet: {w, v}, w R v, no w R w; A false at w and true at v
    const m = model(2, [[0, 1]], { p: [1] });
    expect(failsAt(m, seqOf('modal-k', '□p ⇒ p'), 0)).toBe(true);
    // it is no model for the reflexive logics: there the sequent is derivable and not refuted
    for (const id of ['modal-t', 'modal-s4', 'modal-s5']) expect(refute(id, '□p ⇒ p')).toBeNull();
  });

  derived('MOD-13', 'docs/fichas/modal.md [D]: □A ⇒ □□A is not derivable in LK or LKT', () => {
    for (const id of ['modal-k', 'modal-t']) expectRefutedByKripke(id, '□p ⇒ □□p');
    // K: w R v, v R u, no w R u; A true at v, false at u
    const mk = model(3, [[0, 1], [1, 2]], { p: [1] });
    expect(failsAt(mk, seqOf('modal-k', '□p ⇒ □□p'), 0)).toBe(true);
    // KT: the same with the loops; A true at w and v, false at u
    const mt = model(3, [[0, 0], [1, 1], [2, 2], [0, 1], [1, 2]], { p: [0, 1] });
    expect(failsAt(mt, seqOf('modal-t', '□p ⇒ □□p'), 0)).toBe(true);
    expect(frameProps(mt).reflexive).toBe(true);
    // transitive frames validate it
    for (const id of ['modal-k4', 'modal-s4', 'modal-s5']) expect(refute(id, '□p ⇒ □□p')).toBeNull();
  });

  derived('MOD-14', 'docs/fichas/modal.md [D]: ¬□A ⇒ □¬□A is not valid in S4, and it is in S5', () => {
    expectRefutedByKripke('modal-s4', '¬□p ⇒ □¬□p');
    // {w, v}, R = {(w,w), (w,v), (v,v)}; A true only at v
    const m = model(2, [[0, 0], [0, 1], [1, 1]], { p: [1] });
    expect(failsAt(m, seqOf('modal-s4', '¬□p ⇒ □¬□p'), 0)).toBe(true);
    expect(frameProps(m)).toMatchObject({ reflexive: true, transitive: true, symmetric: false });
    expect(refute('modal-s5', '¬□p ⇒ □¬□p')).toBeNull();
  });

  derived('MOD-17', 'docs/fichas/modal.md [D]: with empty lateral contexts (⇒□)₁ and (⇒□)₂ have only □Δ ⇒ □A as conclusion', () => {
    const p = atom('p');
    const q = atom('q');
    const s = (id: string, rule: string, delta: readonly (typeof p)[], a: typeof p, prem: string) => {
      const l = reg.logic(id);
      const sub = {
        f: new Map([['A', a]]),
        c: new Map([
          ['Δ', delta],
          ['Σ', []],
          ['Θ', []],
        ]),
        l: new Map(),
      };
      const ax = step(id, 'id', prem.includes('□') ? '□p ⇒ □p' : 'p ⇒ p', [], []);
      return infer(l.calculus, rule, sub, [ax]);
    };
    // K: Δ = {p}, A = p, premise p ⇒ p; conclusion exactly □p ⇒ □p
    expect(equalSequent(s('modal-k', 'boxK', [p], p, 'p ⇒ p').conclusion, seqOf('modal-k', '□p ⇒ □p'))).toBe(true);
    // K4: premise p, □p ⇒ □p ... uses A = □p; conclusion □p ⇒ □□p
    const l4 = reg.logic('modal-k4');
    const bp = app('box', p);
    const ax = step('modal-k4', 'id', '□p ⇒ □p', [], []);
    const wl = step('modal-k4', 'WL', 'p, □p ⇒ □p', ['□p ⇒ □p'], [ax]);
    const c4 = infer(
      l4.calculus,
      'boxK4',
      { f: new Map([['A', bp]]), c: new Map([['Δ', [p]], ['Σ', []], ['Θ', []]]), l: new Map() },
      [wl],
    );
    expect(equalSequent(c4.conclusion, seqOf('modal-k4', '□p ⇒ □□p'))).toBe(true);
    // with lateral contexts the rule is the printed one plus weakening: same premises, same conclusion
    const base = s('modal-k', 'boxK', [p], p, 'p ⇒ p');
    const wl2 = step('modal-k', 'WL', 'q, □p ⇒ □p', ['□p ⇒ □p'], [base]);
    const wr2 = step('modal-k', 'WR', 'q, □p ⇒ □p, q', ['q, □p ⇒ □p'], [wl2]);
    const direct = infer(
      reg.logic('modal-k').calculus,
      'boxK',
      { f: new Map([['A', p]]), c: new Map([['Δ', [p]], ['Σ', [q]], ['Θ', [q]]]), l: new Map() },
      [step('modal-k', 'id', 'p ⇒ p', [], [])],
    );
    expect(equalSequent(direct.conclusion, wr2.conclusion)).toBe(true);
  });
});

describe('modal calculi: S5 with primitive ◇ (Wan98 p. 5)', () => {
  derived('MOD-S5D', 'derived: (⇒◇)₀ and (◇⇒)₀ prove p ⇒ ◇p, ◇p ⇒ □◇p; ◇□p ⇒ □p', () => {
    for (const t of ['p ⇒ ◇p', '◇p ⇒ □◇p', '◇□p ⇒ □p', '□p ⇒ p']) expectProved('modal-s5d', t);
    // □ is the abbreviation ¬◇¬ here: the refuter reads it as such
    expect(refute('modal-s5d', '◇p ⇒ □p')).not.toBeNull();
  });
});
