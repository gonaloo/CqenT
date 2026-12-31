// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// P2.3: metasequents (derivability from hypotheses) and the validity predicate Val. Facts of
// docs/fichas/verdad-calculos.md §6.4 (VER-FR16, VER-BM13, VER-TB25, VER-MP14) and of
// docs/fichas/verdad-semantica.md §6.4-6.5 (VER-CERVR20, VER-G23) and docs/fichas/golan.md (MET-GOL).
// The facts that the sources state in prose and that the project reproduces by a derivation built by hand
// are checked by the kernel (`stepIn` goes through `infer`). The deduced ones are in
// tests/derived/truth-meta.derived.test.ts.
//
// VER-FR16-09 (the conjecture of Fre16 p. 121) and VER-FR16-10 (Bew, nested metasequents) have no test: the
// first is left open by its author and the second is outside the proposition al fragment.

import { describe, expect } from 'vitest';
import { assume } from '../../core/kernel';
import { check } from '../../core/meta/validity';
import { anti, meta } from '../../core/sequents/construct';
import type { Sequent } from '../../core/sequents/types';
import { checkSchema } from '../../core/meta/schemas';
import { cst } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { formulaKey } from '../../core/syntax/formulas';
import { parseFormula } from '../../core/syntax/parse';
import { parseSequent } from '../../core/sequents/parse';
import { fact, factTodo } from '../helpers/fact';
import { signatureWithNames } from '../../core/definitions/names';
import { evalFormula } from '../../core/semantics/evaluate';
import { spaceValuations } from '../../core/semantics/space';
import type { SemLogic } from '../../core/semantics/standard';
import { satisfiedBy, val as v3 } from '../helpers/meta';
import { query, reg, stepIn } from '../helpers/truth';
import type { Query } from '../helpers/truth';
import {
  hypQuery,
  kleenePlus,
  lkrId,
  lkrValId,
  sttvCut,
  tsModelViolation,
  variant,
} from '../helpers/truth-meta';
import type { Three } from '../helpers/truth-meta';

const bot = cst('bot');

/** The identity as a derivation leaf: the rule `id` if the calculus has it, a hypothesis otherwise. */
function idLeaf(q: Query, text: string) {
  return q.calc.rules.has('id') ? stepIn(q, 'id', text, []) : assumeLeaf(q, text);
}
const assumeLeaf = (q: Query, text: string) => assume(q.calc, q.seq(text));

// ------------------------------------------------------------------ the paradoxes by hand

/** The liar [Fre16 p. 115]: Id, ¬R, T R, contraction, ¬L, T L, contraction and Cut give the empty sequent. */
function liar(q: Query) {
  const a1 = idLeaf(q, 'T λ ⇒ T λ');
  const a2 = stepIn(q, 'neg_R', '⇒ T λ, ¬T λ', [a1]);
  const a3 = stepIn(q, 'T_R', '⇒ T λ, T λ', [a2]);
  const a4 = stepIn(q, 'CR', '⇒ T λ', [a3]);
  const b1 = idLeaf(q, 'T λ ⇒ T λ');
  const b2 = stepIn(q, 'neg_L', '¬T λ, T λ ⇒', [b1]);
  const b3 = stepIn(q, 'T_L', 'T λ, T λ ⇒', [b2]);
  const b4 = stepIn(q, 'CL', 'T λ ⇒', [b3]);
  return stepIn(q, 'cut_split', '⇒', [a4, b4], { A: parseFormula('T λ', q.calc.signature) });
}

/** The Curry sentence `c := T c → B` derives B [BM13 §1; Zar11 p. 522; TB25 p. 201]. */
function curry(q: Query, b: string) {
  const i1 = idLeaf(q, 'T c ⇒ T c');
  const i2 = idLeaf(q, `${b} ⇒ ${b}`);
  const s2 = stepIn(q, 'imp_L', `c, T c ⇒ ${b}`, [i1, i2]);
  const s3 = stepIn(q, 'T_L', `T c, T c ⇒ ${b}`, [s2]);
  const s4 = stepIn(q, 'CL', `T c ⇒ ${b}`, [s3]);
  const s5 = stepIn(q, 'imp_R', '⇒ c', [s4]);
  const s6 = stepIn(q, 'T_R', '⇒ T c', [s5]);
  return stepIn(q, 'cut_split', `⇒ ${b}`, [s6, s4], { A: parseFormula('T c', q.calc.signature) });
}

/** The v-Curry `v := Val(v, ⌜B⌝)` with VD, VP, contraction and Cut [BM13 pp. 10-11; TB25 p. 202]. */
function vCurryTB25(q: Query, name: string, b: string) {
  const s1 = stepIn(q, 'VD', `${name}, ${name} ⇒ ${b}`, []);
  const s2 = stepIn(q, 'CL', `${name} ⇒ ${b}`, [s1]);
  const s3 = stepIn(q, 'VP', `⇒ ${name}`, [s2]);
  return stepIn(q, 'cut_split', `⇒ ${b}`, [s3, s2], { A: parseFormula(name, q.calc.signature) });
}

/** The v-Curry with the rules VL and VR of Fre16 [p. 116]: Id, VL, contraction, VR and Cut. */
function vCurryFre16(q: Query, name: string, b: string) {
  const i1 = idLeaf(q, `${name} ⇒ ${name}`);
  const i2 = idLeaf(q, `${b} ⇒ ${b}`);
  const s1 = stepIn(q, 'V_L', `${name}, ${name} ⇒ ${b}`, [i1, i2]);
  const s2 = stepIn(q, 'CL', `${name} ⇒ ${b}`, [s1]);
  const s3 = stepIn(q, 'V_R', `⇒ ${name}`, [s2]);
  return stepIn(q, 'cut_split', `⇒ ${b}`, [s3, s2], { A: parseFormula(name, q.calc.signature) });
}

const noContraction = (id: string, newId: string, extra: Record<string, string> = {}) =>
  variant(id, newId, {
    switches: { contraction_left: 'off', contraction_right: 'off', ...extra } as never,
  });

// ------------------------------------------------------------------ Fre16: LKR and LKR+

describe('VER-FR16: LKR and LKR+ [Fre16]', () => {
  const lkr = hypQuery('lkr');
  const plus = hypQuery('lkr-plus');

  fact(
    'VER-FR16-01',
    'Fre16 §4, p. 120: LKR has no axioms, so it derives no sequent by itself',
    () => {
      for (const id of ['lkr', 'lkr-plus', 'lkr-val']) {
        const rules = [...reg.logic(id).calculus.rules.values()];
        // every rule has a premise: a derivation tree without hypotheses would be infinite
        expect(
          rules.filter((r) => r.premises.length === 0).map((r) => r.id),
          id,
        ).toEqual([]);
      }
      expect(lkr.calc.rules.has('id')).toBe(false);
      // and a search without hypotheses finds nothing
      for (const g of ['p ⇒ p', '⇒ p → p', 'p, q ⇒ p']) {
        expect(lkr.fromHyps([], g).status, g).not.toBe('proved');
      }
    },
  );

  fact(
    'VER-FR16-02',
    'Fre16 p. 115: the liar is derived with Id, contraction and Cut; without Id it is blocked',
    () => {
      const withId = query(lkrId(), 'liar');
      const proof = liar(withId);
      expect(proof.conclusion).toEqual(withId.seq('⇒'));
      expect(proof.hypotheses).toEqual([]);
      // without Id the same steps stand on a hypothesis (the empty sequent is not derived)
      const without = query('lkr', 'liar');
      expect(() => stepIn(without, 'id', 'T λ ⇒ T λ', [])).toThrow();
      const blocked = liar(without);
      expect(blocked.hypotheses.map((h) => h)).toEqual([without.seq('T λ ⇒ T λ')]);
      // without Cut, or without contraction, the steps are rejected by the kernel
      const noCut = query(
        variant('lkr', 'lkr-id-nc', { switches: { identity: 'on', cut: 'off' } }),
        'liar',
      );
      expect(() => liar(noCut)).toThrow();
      const noC = query(noContraction('lkr', 'lkr-id-nw', { identity: 'on' }), 'liar');
      expect(() => liar(noC)).toThrow();
    },
  );

  fact(
    'VER-FR16-03',
    'Fre16 p. 116: the v-Curry is derived with Id, VL, contraction, VR and Cut; without Id or contraction it is blocked',
    () => {
      const q = query(lkrValId(), 'v-curry', { B: bot });
      const proof = vCurryFre16(q, 'v', '⊥');
      expect(proof.conclusion).toEqual(q.seq('⇒ ⊥'));
      expect(proof.hypotheses).toEqual([]);
      // without Id: the leaves are hypotheses
      const noId = query('lkr-val', 'v-curry', { B: bot });
      const blocked = vCurryFre16(noId, 'v', '⊥');
      expect(blocked.hypotheses.length).toBeGreaterThan(0);
      // without contraction the kernel has no CL
      const noC = query(noContraction('lkr-val', 'lkr-val-nw', { identity: 'on' }), 'v-curry', {
        B: bot,
      });
      expect(() => vCurryFre16(noC, 'v', '⊥')).toThrow();
    },
  );

  fact(
    'VER-FR16-04',
    'Fre16 p. 121: {p ≻ p, q ≻ q} ⇒ p, q ≻ p ∧ q is valid in LKR (and p, q ≻ p ∧ q is not derivable)',
    () => {
      const r = lkr.fromHyps(['p ⇒ p', 'q ⇒ q'], 'p, q ⇒ p ∧ q');
      expect(r.status).toBe('proved');
      if (r.status === 'proved') {
        expect(r.proof.hypotheses.map((h) => h.fmt)).toEqual(['two', 'two']);
      }
      expect(lkr.fromHyps([], 'p, q ⇒ p ∧ q').status).not.toBe('proved');
    },
  );

  fact('VER-FR16-05', 'Fre16 p. 121: {p ≻ p, q ≻ q} ⇒ p, p → q ≻ q is valid in LKR', () => {
    expect(lkr.fromHyps(['p ⇒ p', 'q ⇒ q'], 'p, p → q ⇒ q').status).toBe('proved');
  });

  // (a) and (b) are the elimination metarules: no derivation from the hypotheses (method [D], see below)
  fact(
    'VER-FR16-06',
    'Fre16 p. 121: the elimination metasequents are not valid in LKR (a read p ≻ r, see errata D20; b with T)',
    () => {
      const q = query('lkr', 'liar'); // any table: the formulas below do not use names
      const a = lkr.fromHyps(['p ⇒ q', 'p ⇒ q → r'], 'p ⇒ r');
      const b = lkr.fromHyps(['p ⇒ T ⌜q⌝'], 'p ⇒ q');
      expect(a.status).not.toBe('proved');
      expect(b.status).not.toBe('proved');
      // the Nmatrix reading: p = ½, q = 1, r = ½, q → r = 1 (T⌜q⌝ is free in LKR: it has no inverse rule)
      const f = (t: string): Formula => parseFormula(t, q.calc.signature);
      const universe = ['p', 'q', 'r', 'q → r'].map(f);
      const model = new Map<string, Three>([
        [formulaKey(f('p')), 1],
        [formulaKey(f('q')), 2],
        [formulaKey(f('r')), 1],
        [formulaKey(f('q → r')), 2],
      ]);
      expect(tsModelViolation(q.calc, universe, model)).toBeNull();
      const modelB = new Map<string, Three>([
        [formulaKey(f('p')), 1],
        [formulaKey(f('q')), 1],
        [formulaKey(f('T ⌜q⌝')), 2],
      ]);
      expect(tsModelViolation(q.calc, ['p', 'q', 'T ⌜q⌝'].map(f), modelB)).toBeNull();
    },
  );

  fact(
    'VER-FR16-08',
    'Fre16 p. 121: {≻ p, p ≻ q} ⇒ ≻ q is valid in LKR and LKR+ (one Cut); ⇒ p ≻ p is not valid in LKR+',
    () => {
      expect(lkr.fromHyps(['⇒ p', 'p ⇒ q'], '⇒ q').status).toBe('proved');
      expect(plus.fromHyps(['⇒ p', 'p ⇒ q'], '⇒ q').status).toBe('proved');
      expect(plus.fromHyps([], 'p ⇒ p').status).not.toBe('proved');
      // the inverses have premises: still no axiom
      const rules = [...plus.calc.rules.values()];
      expect(rules.filter((r) => r.premises.length === 0)).toEqual([]);
    },
  );
});

// ------------------------------------------------------------------ BM13

describe('VER-BM13: Curry and v-Curry [BM13]', () => {
  fact(
    'VER-BM13-01',
    'BM13 §1, pp. 3-4: the Curry sentence derives any B with contraction; without it the derivation is blocked',
    () => {
      const q = query(lkrId(), 'curry', {
        B: parseFormula('p', reg.logic('lkr').calculus.signature),
      });
      const proof = curry(q, 'p');
      expect(proof.conclusion).toEqual(q.seq('⇒ p'));
      expect(proof.hypotheses).toEqual([]);
      const noC = query(noContraction('lkr', 'lkr-id-nw', { identity: 'on' }), 'curry', {
        B: parseFormula('p', reg.logic('lkr').calculus.signature),
      });
      expect(() => curry(noC, 'p')).toThrow();
    },
  );

  fact(
    'VER-BM13-03',
    'BM13 §4, pp. 10-11: the v-Curry derives ⊥ with VP, VD, Cut and contraction; without Cut or contraction it is blocked',
    () => {
      const q = query(sttvCut(), 'v-curry', { B: bot });
      const proof = vCurryTB25(q, 'v', '⊥');
      expect(proof.conclusion).toEqual(q.seq('⇒ ⊥'));
      expect(proof.hypotheses).toEqual([]);
      const noC = query(noContraction('sttv', 'sttv-cut-nw', { cut: 'split' }), 'v-curry', {
        B: bot,
      });
      expect(() => vCurryTB25(noC, 'v', '⊥')).toThrow();
      const noCut = query('sttv', 'v-curry', { B: bot });
      expect(() => vCurryTB25(noCut, 'v', '⊥')).toThrow();
    },
  );

  fact('VER-BM13-04', 'BM13 p. 10; MP14 p. 8: the v-Curry with any parameter B derives B', () => {
    const p = parseFormula('p', reg.logic('sttv').calculus.signature);
    const q = query(sttvCut(), 'v-curry', { B: p });
    const proof = vCurryTB25(q, 'v', 'p');
    expect(proof.conclusion).toEqual(q.seq('⇒ p'));
    expect(proof.hypotheses).toEqual([]);
  });

  factTodo(
    'VER-BM13-02',
    'BM13 §2, p. 5: the pseudo modus ponens version is a natural-deduction derivation (no sequent calculus of this stage has the axiom)',
  );
  factTodo(
    'VER-BM13-05',
    "BM13 p. 13: the v-liar is a conditional statement of the paper (it needs Priest's Val-I and Val-E, exhaustion): no test",
  );
});

// ------------------------------------------------------------------ TB25 §6.2

describe('VER-TB25: STTV [TB25 §6.2]', () => {
  const sttv = hypQuery('sttv');
  const cutq = hypQuery(sttvCut());

  fact('VER-TB25-01', 'TB25 p. 206: STTV proves VTP: ⇒ Val(⌜φ⌝, ⌜ψ⌝) → (T⌜φ⌝ → T⌜ψ⌝)', () => {
    const q = query('sttv');
    const s1 = stepIn(q, 'VD', 'p, Val(⌜p⌝, ⌜q⌝) ⇒ q', []);
    const s2 = stepIn(q, 'T_L', 'T ⌜p⌝, Val(⌜p⌝, ⌜q⌝) ⇒ q', [s1]);
    const s3 = stepIn(q, 'T_R', 'T ⌜p⌝, Val(⌜p⌝, ⌜q⌝) ⇒ T ⌜q⌝', [s2]);
    const s4 = stepIn(q, 'imp_R', 'Val(⌜p⌝, ⌜q⌝) ⇒ T ⌜p⌝ → T ⌜q⌝', [s3]);
    const s5 = stepIn(q, 'imp_R', '⇒ Val(⌜p⌝, ⌜q⌝) → (T ⌜p⌝ → T ⌜q⌝)', [s4]);
    expect(s5.hypotheses).toEqual([]);
    // the cut-free search finds it too
    expect(q.prove('⇒ Val(⌜p⌝, ⌜q⌝) → (T ⌜p⌝ → T ⌜q⌝)').status).toBe('proved');
  });

  fact(
    'VER-TB25-02',
    "TB25 Ex. 106, p. 200: VD' (from ⇒ φ and ⇒ Val(⌜φ⌝, ⌜ψ⌝) to ⇒ ψ) is derived with VD and Cut",
    () => {
      const hyps = ['⇒ p', '⇒ Val(⌜p⌝, ⌜q⌝)'];
      const withCut = cutq.fromHyps(hyps, '⇒ q');
      expect(withCut.status).toBe('proved');
      if (withCut.status === 'proved') expect(withCut.proof.hypotheses.length).toBe(2);
      // without Cut it is not
      expect(sttv.fromHyps(hyps, '⇒ q').status).not.toBe('proved');
    },
  );

  fact('VER-TB25-03', 'TB25 p. 206: the meta modus ponens needs Cut (two of them)', () => {
    const hyps = ['⇒ p', '⇒ p → q'];
    expect(cutq.fromHyps(hyps, '⇒ q').status).toBe('proved');
    expect(sttv.fromHyps(hyps, '⇒ q').status).not.toBe('proved');
  });

  fact(
    'VER-TB25-04',
    'TB25 p. 201: the Curry sentence κ := T κ → ⊥ derives ⇒ ⊥ with Cut and contraction',
    () => {
      const q = query(sttvCut(), 'tb25-var-star');
      const i1 = stepIn(q, 'id', 'T κ ⇒ T κ', []);
      const s2 = stepIn(q, 'imp_L', 'κ, T κ ⇒ ⊥', [i1, stepIn(q, 'bot_L', '⊥ ⇒ ⊥', [])]);
      const s3 = stepIn(q, 'T_L', 'T κ, T κ ⇒ ⊥', [s2]);
      const s4 = stepIn(q, 'CL', 'T κ ⇒ ⊥', [s3]);
      const s5 = stepIn(q, 'imp_R', '⇒ κ', [s4]);
      const s6 = stepIn(q, 'T_R', '⇒ T κ', [s5]);
      const s7 = stepIn(q, 'cut_split', '⇒ ⊥', [s6, s4], {
        A: parseFormula('T κ', q.calc.signature),
      });
      expect(s7.hypotheses).toEqual([]);
    },
  );

  fact(
    'VER-TB25-05',
    'TB25 p. 202: the v-Curry π := Val(π, ⌜⊥⌝) derives ⇒ ⊥ with Cut, VD, VP and contraction, no operational rule',
    () => {
      const q = query(sttvCut(), 'tb25-var-star');
      const proof = vCurryTB25(q, 'π', '⊥');
      expect(proof.hypotheses).toEqual([]);
      const used = new Set<string>();
      const walk = (p: typeof proof): void => {
        if (p.rule !== null) used.add(p.rule);
        p.premises.forEach(walk);
      };
      walk(proof);
      expect([...used].sort()).toEqual(['CL', 'VD', 'VP', 'cut_split']);
    },
  );

  fact(
    'VER-TB25-06',
    'TB25 pp. 205-206: STTV blocks the Curry and the v-Curry (no Cut); no derivation of ⇒ ⊥ is found',
    () => {
      for (const names of ['tb25-var-star', 'curry', 'v-curry']) {
        const args = names === 'tb25-var-star' ? {} : { B: bot };
        const q = hypQuery('sttv', names, args);
        expect(q.prove('⇒ ⊥').status, names).not.toBe('proved');
        expect(q.calc.rules.has('cut_split'), names).toBe(false);
      }
      // the kernel itself refuses the Cut
      expect(() => vCurryTB25(query('sttv', 'tb25-var-star'), 'π', '⊥')).toThrow();
    },
  );

  factTodo(
    'VER-TB25-07',
    'TB25 p. 210: LPC (predicate C) is the optional logic of the end of P2.3: not registered, no test',
  );
  factTodo(
    'VER-TB25-08',
    'TB25 p. 210: the conditional of ⇒ C(⌜⊤⌝, ⌜φ⌝) → φ is not among the connectives of Def. 6.2.1 (ficha §7)',
  );
});

// ------------------------------------------------------------------ MP14

describe('VER-MP14: LL and Val [MP14, preprint]', () => {
  fact('VER-MP14-01', 'MP14 pp. 8, 23: contraction fails in the internal consequence of LL', () => {
    const q = query('ll');
    expect(q.prove('p → (p → q) ⇒ p → q').status).toBe('refuted');
    expect(q.prove('p → q, p ⇒ q').status).toBe('proved');
  });

  fact('VER-MP14-02', 'MP14 p. 20: in LL the meet is idempotent and the fusion is not', () => {
    const q = query('ll');
    expect(q.prove('p ∧ p ⇒ p').status).toBe('proved');
    expect(q.prove('p ⇒ p ∧ p').status).toBe('proved');
    expect(q.prove('p ⇒ p ⊗ p').status).toBe('refuted');
    expect(q.prove('p ⊗ p ⇒ p').status).toBe('refuted');
  });

  fact(
    'VER-MP14-03',
    'MP14 fn. 15, p. 21: A ⇒ B := (A ∧ t) → (B ∨ u) does not satisfy modus ponens (integers, recalculated)',
    () => {
      // the residuated lattice of the integers: meet = min, join = max, fusion = +, a → b = b - a, designated: ≥ 0
      const [a, b, t, u] = [1, -1, 0, 0];
      const imp = (x: number, y: number): number => y - x;
      const arrowAB = imp(Math.min(a, t), Math.max(b, u));
      expect(arrowAB).toBe(0);
      const premises = a + arrowAB; // the fusion of the premises A and A ⇒ B
      expect(premises).toBeGreaterThanOrEqual(0);
      expect(b).toBeLessThan(0);
    },
  );

  fact(
    'VER-MP14-04',
    'MP14 p. 21: LL distributes the fusion over the join, not the meet over the join',
    () => {
      const q = query('ll');
      expect(q.prove('p ⊗ (q ∨ r) ⇒ (p ⊗ q) ∨ (p ⊗ r)').status).toBe('proved');
      expect(q.prove('p ∧ (q ∨ r) ⇒ (p ∧ q) ∨ (p ∧ r)').status).toBe('refuted');
    },
  );

  fact('VER-MP14-05', 'MP14 §3.3, pp. 13-14: without weakening A, B ⊢ᴱ A but not A, B ⊢ᴵ A', () => {
    const q = hypQuery('ll');
    // internal: A, B ⇒ A is not derivable
    expect(q.prove('p, q ⇒ p').status).toBe('refuted');
    // external: add ⇒ B for every B of Γ (and use Cut)
    expect(q.fromHyps(['⇒ p', '⇒ q'], '⇒ p').status).toBe('proved');
    // and modus ponens holds externally: A, A → B ⊢ᴱ B
    expect(q.fromHyps(['⇒ p', '⇒ p → q'], '⇒ q').status).toBe('proved');
  });
});

// ------------------------------------------------------------------ CERvR20 (ST⁺, global-substitutional)

describe('VER-CERVR20: ST⁺ and the global-substitutional validity [CERvR20]', () => {
  const st = kleenePlus('st');
  const lp = kleenePlus('lp');
  const pool = [cst('top'), cst('half'), cst('bot')];
  const global = { kind: 'global' } as const;

  fact(
    'VER-CERVR20-03',
    'CERvR20 Ex. 1, pp. 1065-1066: p ⊢ q ∧ ¬q ⟹ p ⊢ r fails, with p := ⊤, q := λ, r := ⊥',
    () => {
      const verdict = checkSchema(st, '[A ⇒ B ∧ ¬B] ⇒₁ [A ⇒ C]', { notion: global, pool });
      expect(verdict.valid).toBe(false);
      expect(verdict.exact).toBe(true);
      // the instance of the source is a counterexample
      const inst = parseSequent('[⇒ ½ ∧ ¬½] ⇒₁ [⇒ ⊥]', st.signature, 'set');
      expect(check(st, inst, global).valid).toBe(false);
      // the ⊤, λ, ⊥ instance: ⊤ ⊨ λ ∧ ¬λ and ⊤ ⊭ ⊥ in ST⁺
      expect(check(st, parseSequent('⊤ ⇒ ½ ∧ ¬½', st.signature, 'set')).valid).toBe(true);
      expect(check(st, parseSequent('⊤ ⇒ ⊥', st.signature, 'set')).valid).toBe(false);
    },
  );

  fact(
    'VER-CERVR20-02',
    "CERvR20 Thm. 1, p. 1065: Γ ⊢ Δ ⟹ Γ' ⊢ Δ' is ST⁺-valid iff ⋀Γ ⊃ ⋁Δ ⊨ ⋀Γ' ⊃ ⋁Δ' in LP⁺",
    () => {
      const cases: [string, string, string][] = [
        // [metainference in ST⁺, the inference in LP⁺ with the letters in lower case]
        ['[A ⇒ B] ⇒₁ [¬B ⇒ ¬A]', '(a ⊃ b) ⇒ (¬b ⊃ ¬a)', 'contraposition'],
        ['[A ⇒ B ∧ ¬B] ⇒₁ [A ⇒ C]', '(a ⊃ (b ∧ ¬b)) ⇒ (a ⊃ c)', 'explosion'],
        ['[A ⇒ B] ⇒₁ [A ∧ C ⇒ B]', '(a ⊃ b) ⇒ ((a ∧ c) ⊃ b)', 'weakening'],
        ['[A ⇒ B ; B ⇒ C] ⇒₁ [A ⇒ C]', '((a ⊃ b) ∧ (b ⊃ c)) ⇒ (a ⊃ c)', 'transitivity'],
        ['[A ⇒ B] ⇒₁ [B ⇒ A]', '(a ⊃ b) ⇒ (b ⊃ a)', 'converse'],
      ];
      for (const [schema, lpText, label] of cases) {
        const lhs = checkSchema(st, schema, { notion: global, pool }).valid;
        const rhs = check(lp, parseSequent(lpText, lp.signature, 'set')).valid;
        expect(lhs, label).toBe(rhs);
      }
    },
  );

  fact(
    'VER-CERVR20-06',
    'CERvR20 p. 1059: TS ⊆ K3, LP ⊆ ST; without constants or T, TS is empty and ST = CL',
    () => {
      const sk = (x: string) => kleenePlus(x);
      const cl = reg.semLogic('cl');
      const fs = ['p', 'q', '¬p', 'p ∧ q', 'p ∨ ¬p'];
      const texts: string[] = [];
      for (const l of [[], ['p'], ['p', 'q'], ['p ∧ q']])
        for (const r of [[], ['p'], ['q'], ['p', 'q'], ['p ∨ ¬p'], ['p ∧ ¬p']]) {
          texts.push(`${l.join(', ')} ⇒ ${r.join(', ')}`);
        }
      for (const t of texts) {
        const at = (x: string): boolean =>
          check(sk(x), parseSequent(t, sk(x).signature, 'set')).valid;
        const classic = check(cl, parseSequent(t, cl.signature, 'set')).valid;
        expect(at('ts'), `ts: ${t}`).toBe(false);
        expect(at('st'), `st = CL: ${t}`).toBe(classic);
        if (at('ts')) expect(at('k3')).toBe(true);
        if (at('k3')) expect(at('st')).toBe(true);
        if (at('lp')) expect(at('st')).toBe(true);
      }
      // K3: Γ ⊨ ∅ iff Γ ⊨ CL ∅, and ∅ ⊭ Δ; LP: Γ ⊭ ∅, and ∅ ⊨ Δ iff ∅ ⊨ CL Δ
      const k3 = sk('k3');
      const lpl = sk('lp');
      for (const l of [['p'], ['p', '¬p'], ['p ∧ ¬p']]) {
        const t = `${l.join(', ')} ⇒`;
        expect(check(k3, parseSequent(t, k3.signature, 'set')).valid, t).toBe(
          check(cl, parseSequent(t, cl.signature, 'set')).valid,
        );
        expect(check(lpl, parseSequent(t, lpl.signature, 'set')).valid, t).toBe(false);
      }
      for (const r of [['p'], ['p ∨ ¬p'], ['p ∧ ¬p']]) {
        const t = `⇒ ${r.join(', ')}`;
        expect(check(k3, parseSequent(t, k3.signature, 'set')).valid, t).toBe(false);
        expect(check(lpl, parseSequent(t, lpl.signature, 'set')).valid, t).toBe(
          check(cl, parseSequent(t, cl.signature, 'set')).valid,
        );
      }
      void fs;
    },
  );

  fact(
    'VER-CERVR20-01',
    'CERvR20 Lemma, p. 1064: I(A ⊃ B) > 0 iff f_I(A) ⊨ST⁺ f_I(B) (fixation of the letters by ⊤, λ, ⊥)',
    () => {
      const sk = reg.matrix('sk');
      const forms = ['p', 'q', '¬p', 'p ∧ q', 'p ∨ q', '¬(p ∧ ¬q)', 'p ∨ ¬p', 'p ∧ ¬p'];
      const constant = ['⊥', '½', '⊤'];
      for (let ip = 0; ip < 3; ip++) {
        for (let iq = 0; iq < 3; iq++) {
          const I = new Map([
            ['p', ip],
            ['q', iq],
          ]);
          const fix = (t: string): string =>
            [...t]
              .map((c) =>
                c === 'p' ? (constant[ip] ?? '⊥') : c === 'q' ? (constant[iq] ?? '⊥') : c,
              )
              .join('');
          for (const a of forms) {
            for (const b of forms) {
              const arrow = parseFormula(`${a} → ${b}`, st.signature);
              const positive = evalFormula(sk, arrow, I) > 0;
              const entails = check(
                st,
                parseSequent(`${fix(a)} ⇒ ${fix(b)}`, st.signature, 'set'),
              ).valid;
              expect(positive, `${a} → ${b} under p=${ip}, q=${iq}`).toBe(entails);
            }
          }
        }
      }
    },
  );

  // anti-inferences nested in a metainference (V21: v satisfies Γ ⇏ Δ iff it does not satisfy Γ ⇒ Δ)
  const antiOf = (text: string, sig: SemLogic['signature']): Sequent => {
    const s = parseSequent(text, sig, 'set');
    if (s.fmt !== 'two') throw new Error('expected an inference');
    return anti('set', s.left, s.right);
  };

  fact(
    'VER-CERVR20-04',
    'CERvR20 Ex. 2, p. 1067: p ⊬ r ⟹ p ⊬ q ∧ ¬q fails, with p := ⊤, q := λ, r := ⊥; K3⁺ counter-model I(p)=1, I(q)=½, I(r)=0',
    () => {
      const sig = st.signature;
      const inst = meta(1, false, [antiOf('⊤ ⇒ ⊥', sig)], [antiOf('⊤ ⇒ ½ ∧ ¬½', sig)]);
      // the premise ⊤ ⊬ ⊥ holds and the conclusion ⊤ ⊬ λ ∧ ¬λ does not (⊤ ⊨ λ ∧ ¬λ in ST⁺)
      expect(check(st, antiOf('⊤ ⇒ ⊥', sig)).valid).toBe(true);
      expect(check(st, antiOf('⊤ ⇒ ½ ∧ ¬½', sig)).valid).toBe(false);
      expect(check(st, inst, global).valid).toBe(false);
      // the Corollary of Thm. 1: the metainference holds iff p ∧ ¬r ⊨K3⁺ p ∧ ¬(q ∧ ¬q), and the model refutes it
      const k3 = kleenePlus('k3');
      const entail = parseSequent('p ∧ ¬r ⇒ p ∧ ¬(q ∧ ¬q)', k3.signature, 'set');
      expect(check(k3, entail).valid).toBe(false);
      expect(satisfiedBy(k3, 'p ∧ ¬r ⇒ p ∧ ¬(q ∧ ¬q)', v3({ p: '1', q: '½', r: '0' }))).toBe(false);
    },
  );
  fact(
    'VER-CERVR20-05',
    'CERvR20 Ex. 3, pp. 1068-1069: p ⊢ r,q ; p ⊬ q ⟹ r,p ⊬ q fails with p = ⊤, q = ⊥, r = λ',
    () => {
      const sig = st.signature;
      const inst = meta(
        1,
        false,
        [parseSequent('⊤ ⇒ ½, ⊥', sig, 'set'), antiOf('⊤ ⇒ ⊥', sig)],
        [antiOf('½, ⊤ ⇒ ⊥', sig)],
      );
      expect(check(st, parseSequent('⊤ ⇒ ½, ⊥', sig, 'set')).valid).toBe(true);
      expect(check(st, antiOf('⊤ ⇒ ⊥', sig)).valid).toBe(true);
      // λ, ⊤ ⊨ ⊥ in ST⁺, so the anti-inference of the conclusion is not valid
      expect(check(st, parseSequent('½, ⊤ ⇒ ⊥', sig, 'set')).valid).toBe(true);
      expect(check(st, antiOf('½, ⊤ ⇒ ⊥', sig)).valid).toBe(false);
      expect(check(st, inst, global).valid).toBe(false);
    },
  );
});

// ------------------------------------------------------------------ G23 (the hierarchy with T)

// Indices: G23 L_{n+1} is ST_n of PD23 (plan R4, item 3): L₁ = ST = ST₀, L₂ = TS/ST = ST₁, L₃ = ST₂.
// The logics of the tests are the `st-hierarchy` of the registry over the fixpoint space of T with the
// table `liar`; they share the models (G23 §2-§3).
describe('VER-G23 and MET-GOL: the hierarchy with the transparent truth predicate [G23]', () => {
  const sig = signatureWithNames(reg.logic('st-t').calculus.signature, reg.namesDoc('liar'));
  const withT = (id: string): SemLogic => ({
    ...reg.semLogic(id),
    signature: sig,
    space: { base: 'atoms', fixpoint: 'tr' },
  });
  const obj = (text: string) => parseSequent(text, sig, 'set');
  const valid = (id: string, text: string): boolean =>
    check(withT(id), obj(text), { kind: 'local' }).valid;
  const CUT_ON_LIAR = '[λ ⇒ ; ⇒ λ] ⇒₁ [⇒]';
  // derivation (9) of G23, p. 17: Cut on λ is an axiom of level 2 and the empty sequent does not follow
  const DERIVATION_9 = '[[] ⇒₁ [λ ⇒] ; [] ⇒₁ [⇒ λ] ; [λ ⇒ ; ⇒ λ] ⇒₁ [⇒]] ⇒₂ [[] ⇒₁ [⇒]]';

  fact(
    'VER-G23-07',
    'G23 §2-§3, PDF pp. 6-8: with T every valuation gives λ the value ½, and ST_n and CM share the models',
    () => {
      const sk = reg.matrix('sk');
      const lambda = parseFormula('λ', sig);
      const spaces = [
        'st-hierarchy:0',
        'st-hierarchy:1',
        'st-hierarchy:2',
        'st-hierarchy:omega',
      ].map((id) => {
        const l = withT(id);
        return [...spaceValuations(l.space, sk, [lambda], undefined, sig)];
      });
      for (const vs of spaces) {
        expect(vs.length).toBe(1);
        for (const v of vs) expect(evalFormula(sk, lambda, v)).toBe(1); // index 1 is ½
      }
    },
  );

  fact(
    'VER-G23-08',
    'G23 PDF p. 6: Cut fails locally in ST with T, for A = λ and Γ = Δ = ∅',
    () => {
      expect(valid('st-hierarchy:0', CUT_ON_LIAR)).toBe(false);
      const ce = check(withT('st-hierarchy:0'), obj(CUT_ON_LIAR), { kind: 'local' });
      expect(ce.valid).toBe(false);
    },
  );

  fact(
    'VER-G23-09',
    'G23 n. 24, PDF p. 17; PD23 p. 109: ⇒ λ and λ ⇒ are ST-valid and not TS-valid; the Cut instance is valid in TS/ST',
    () => {
      const st = withT('st-hierarchy:0');
      const ts = { ...withT('ts-hierarchy:0') };
      for (const t of ['⇒ λ', 'λ ⇒']) {
        expect(check(st, obj(t)).valid, `ST ${t}`).toBe(true);
        expect(check(ts, obj(t)).valid, `TS ${t}`).toBe(false);
      }
      expect(valid('st-hierarchy:1', CUT_ON_LIAR)).toBe(true);
    },
  );

  const inferences = ['p ⇒ q', 'q ⇒ p', 'p ⇒ p', '⇒ p', 'p ⇒', '⇒', 'p ∧ q ⇒ p', 'p ⇒ p ∨ q'];

  fact(
    'VER-G23-10',
    'G23 Thm. 4, PDF p. 8: L₂ = ST₁ and L₃ = ST₂ coincide with CL in level 1 and 2 (no T; PD23 Thms. 4.1.2, 4.1.7)',
    () => {
      const cl = reg.semLogic('cl');
      for (const a of inferences) {
        for (const b of inferences) {
          const t1 = `[${a}] ⇒₁ [${b}]`;
          const o1 = parseSequent(t1, cl.signature, 'set');
          expect(check(reg.semLogic('st-hierarchy:1'), o1).valid, t1).toBe(check(cl, o1).valid);
        }
      }
      const level1 = ['p ⇒ q', '⇒ p', 'p ⇒ p'].flatMap((a) =>
        ['p ⇒ q', '⇒ p', 'p ⇒ p'].map((b) => `[${a}] ⇒₁ [${b}]`),
      );
      for (const m1 of level1) {
        for (const m2 of level1) {
          const t2 = `[${m1}] ⇒₂ [${m2}]`;
          const o2 = parseSequent(t2, cl.signature, 'set');
          expect(check(reg.semLogic('st-hierarchy:2'), o2).valid, t2).toBe(check(cl, o2).valid);
        }
      }
    },
  );

  fact(
    'VER-G23-11',
    'G23 PDF p. 8: CM (the union of the L_m) is CL in every level: a metainference is CM-valid iff it is L_m-valid for some m',
    () => {
      const cl = reg.semLogic('cl');
      const level1 = inferences
        .slice(0, 4)
        .flatMap((a) => inferences.slice(0, 4).map((b) => `[${a}] ⇒₁ [${b}]`));
      for (const t of level1) {
        const o = parseSequent(t, cl.signature, 'set');
        const some = [0, 1, 2, 3].some((m) => check(reg.semLogic(`st-hierarchy:${m}`), o).valid);
        const omega = check(reg.semLogic('st-hierarchy:omega'), o).valid;
        expect(omega, t).toBe(check(cl, o).valid);
        expect(some, t).toBe(omega);
      }
    },
  );

  fact(
    'MET-GOL-04',
    'G23 example (4), p. 13: the transitivity instance fails in TS/ST at the valuation of the source and is valid in ST and CL',
    () => {
      // A, B, C, D, E, F = p, q, r, s, x, y with v = 1, 1, 1, ½, 1, 0
      const v = v3({ p: '1', q: '1', r: '1', s: '½', x: '1', y: '0' });
      const ts = reg.semLogic('kleene-basic:ts');
      const st = reg.semLogic('kleene-basic:st');
      expect(satisfiedBy(ts, 'p ⇒ q', v)).toBe(true);
      expect(satisfiedBy(ts, 'r ⇒ s', v)).toBe(false);
      expect(satisfiedBy(st, 'r ⇒ s', v)).toBe(true);
      expect(satisfiedBy(st, 'x ⇒ y', v)).toBe(false);
      const trans = '[[p ⇒ q] ⇒₁ [r ⇒ s] ; [r ⇒ s] ⇒₁ [x ⇒ y]] ⇒₂ [[p ⇒ q] ⇒₁ [x ⇒ y]]';
      const tsst = reg.semLogic('kleene-mixed:ts/st');
      expect(satisfiedBy(tsst, trans, v)).toBe(false);
      expect(
        check(reg.semLogic('kleene-basic:st'), parseSequent(trans, st.signature, 'set')).valid,
      ).toBe(true);
      expect(check(reg.semLogic('cl'), parseSequent(trans, st.signature, 'set')).valid).toBe(true);
      expect(check(tsst, parseSequent(trans, st.signature, 'set')).valid).toBe(false);
    },
  );

  fact(
    'MET-GOL-05',
    'G23 derivation (9), p. 17: Cut on λ is not TS/ST-derivable at level 2 (λ = ½: premises satisfied, ⇒₁ (⇒) not); ST, ST₂ and CM validate it',
    () => {
      expect(valid('st-hierarchy:1', DERIVATION_9)).toBe(false);
      for (const id of ['st-hierarchy:0', 'st-hierarchy:2', 'st-hierarchy:omega']) {
        expect(valid(id, DERIVATION_9), id).toBe(true);
      }
    },
  );

  factTodo(
    'MET-GOL-11',
    'G23 pp. 17, 19-20: CM blocks the liar because Cut is only an axiom of level 2: the derivation needs Tran as an axiom (V34: Golan CM stays in docs)',
  );
  factTodo(
    'MET-GOL-12',
    'G23 p. 11, derivation (3): Meta-Cut in CL^∞ needs Tran₁ᶜ (V34, docs only)',
  );
});
