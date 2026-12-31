// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

/**
 * P6.2c: facts of docs/fichas/klm.md on the compiled logics klm-c, klm-cl, klm-p, klm-cm and klm-m.
 * Source: S. Kraus, D. Lehmann and M. Magidor 1990 (KLM90; arXiv cs/0202021, arXiv page numbers).
 * Positive facts are derivations checked by the kernel, with the knowledge base K as hypotheses;
 * negative ones are countermodels of the classes declared by the logic (a failed search proves
 * nothing). Documentation only, not testable here: KLM-P-10 (Shoham's model, an exercise of p. 28),
 * KLM-P-11 (Horn assertions, Thm. 4, p. 35), KLM-X-01 and the completeness proofs (Thms. 1-6).
 */
import { describe, expect } from 'vitest';
import { assume } from '../../core/kernel';
import type { Proof } from '../../core/kernel';
import type { Calculus } from '../../core/rules/types';
import { deriveFromHypotheses } from '../../core/search/hyp';
import {
  checkModel,
  monotoneConsequence,
  refuteKLM,
  satisfiesAssertion,
} from '../../core/semantics/preferential';
import type { Assertion, PrefKind, PrefModel } from '../../core/semantics/preferential';
import type { Formula } from '../../core/syntax/formula';
import { fact, factTodo } from '../helpers/fact';
import {
  F,
  and,
  base,
  calcOf,
  expectDerives,
  imp,
  kit,
  not,
  or,
  sides,
  sq,
} from '../helpers/klm-derive';
import { classOk, modelSatisfies } from '../helpers/klm-eval';
import { mkRule } from '../helpers/calc';
import { reg } from '../helpers/registry';

const C = calcOf('klm-c');
const CL = calcOf('klm-cl');
const P = calcOf('klm-p');
const CM = calcOf('klm-cm');
const M = calcOf('klm-m');

/** A calculus with the rules `ids` of `from` plus `extra` in-memory rules. */
function variant(from: Calculus, ids: readonly string[], ...extra: ReturnType<typeof mkRule>[]) {
  const picked = ids.map((i) => {
    const r = from.rules.get(i);
    if (r === undefined) throw new Error(`no rule ${i}`);
    return r;
  });
  return { ...from, rules: new Map([...picked, ...extra].map((r) => [r.id, r])) };
}
const rule = (id: string, premises: string[], conclusion: string, when: string[] = []) =>
  mkRule(C.signature, { id, premises, conclusion, when });

const [a, b, c, d] = [F('p'), F('q'), F('r'), F('s')] as const;

describe('KLM: the compiled logics', () => {
  fact('KLM-X-00', 'KLM90 Defs. 1, 14, 15, 19, 21 (reglas primitivas de cada sistema)', () => {
    const ids = (x: Calculus): string[] => [...x.rules.keys()];
    const core = ['ref', 'lle', 'rw', 'cut', 'cm'];
    expect(ids(C)).toEqual(core);
    expect(ids(CL)).toEqual([...core, 'loop2', 'loop3']);
    expect(ids(P)).toEqual([...core, 'or']);
    expect(ids(CM)).toEqual([...core, 'mono']);
    expect(ids(M)).toEqual([...core, 'contrap']);
  });
});

describe('KLM C: derived rules (Lemma 2, p. 14)', () => {
  fact('KLM-C-01', 'KLM90 Lema 2, p. 14: And es derivable en C (CM, Cut, Cut)', () => {
    const k = base(C, 'p |∼ q', 'p |∼ r');
    const x = kit(C);
    const p = x.conj(k.leaves[0]!, k.leaves[1]!);
    expectDerives(p, k.seqs, sq('p |∼ q ∧ r'));
    expect(p.hypotheses).toHaveLength(2);
  });

  fact('KLM-C-02', 'KLM90 Lema 2, p. 14: MPC, Equivalence (6) y (9) derivables en C', () => {
    const x = kit(C);
    const mp = base(C, 'p |∼ q → r', 'p |∼ q');
    expectDerives(x.mpc(mp.leaves[0]!, mp.leaves[1]!), mp.seqs, sq('p |∼ r'));
    const eq = base(C, 'p |∼ q', 'q |∼ p', 'p |∼ r');
    expectDerives(x.equivalence(eq.leaves[0]!, eq.leaves[1]!, eq.leaves[2]!), eq.seqs, sq('q |∼ r'));
    const n = base(C, 'p ∨ q |∼ p', 'p |∼ r');
    expectDerives(x.nine(n.leaves[0]!, n.leaves[1]!), n.seqs, sq('p ∨ q |∼ r'));
  });
});

// ------------------------------------------------------------------ CL

/** Loop of length k on the cycle f0, ..., fk (the rules `loop2`, `loop3`). */
function loop(calc: Calculus, links: Proof[]): Proof {
  const f: Record<string, Formula> = {};
  links.forEach((l, i) => (f[`A${i}`] = sides(l)[0]));
  return kit(calc).step(`loop${links.length - 1}`, f, links);
}

/** Lemma 13 (rule (15)): from the loop A0 |~ A1, ..., Ak |~ A0 every Ai |~ Aj. */
function allPairs(calc: Calculus, links: Proof[]): Map<string, Proof> {
  const x = kit(calc);
  const n = links.length;
  const out = new Map<string, Proof>();
  const rotated = (i: number): Proof[] => links.map((_, j) => links[(i + j) % n]!);
  for (let i = 0; i < n; i++) {
    out.set(`${i},${i}`, x.ref(sides(links[i]!)[0]));
    out.set(`${i},${(i + 1) % n}`, links[i]!);
    out.set(`${i},${(i + n - 1) % n}`, loop(calc, rotated(i)));
  }
  // the remaining pair (only for n = 4, j = i + 2) by Equivalence through A_{i+1}
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      if (out.has(`${i},${j}`)) continue;
      const m = (i + 1) % n;
      out.set(
        `${i},${j}`,
        x.equivalence(out.get(`${m},${i}`)!, out.get(`${i},${m}`)!, out.get(`${m},${j}`)!),
      );
    }
  }
  return out;
}

describe('KLM CL: Loop (Def. 14, Lemma 13, p. 22)', () => {
  const cycles = [
    ['p |∼ q', 'q |∼ r', 'r |∼ p'],
    ['p |∼ q', 'q |∼ r', 'r |∼ s', 's |∼ p'],
  ];

  fact('KLM-CL-01', 'KLM90 Def. 14, p. 22: Loop con k = 2 (y 3) es valida en CL', () => {
    for (const texts of cycles) {
      const k = base(CL, ...texts);
      const last = texts.length === 3 ? 'p |∼ r' : 'p |∼ s';
      expectDerives(loop(CL, k.leaves), k.seqs, sq(last));
    }
  });

  fact('KLM-CL-02', 'KLM90 Lema 13, p. 22: regla (15), todo A_i |∼ A_j, k = 2 y 3', () => {
    for (const texts of cycles) {
      const k = base(CL, ...texts);
      const pairs = allPairs(CL, k.leaves);
      const atoms = ['p', 'q', 'r', 's'].slice(0, texts.length);
      expect(pairs.size).toBe(texts.length ** 2);
      atoms.forEach((u, i) =>
        atoms.forEach((v, j) => expectDerives(pairs.get(`${i},${j}`)!, k.seqs, sq(`${u} |∼ ${v}`))),
      );
    }
  });
});

// ------------------------------------------------------------------ P

describe('KLM P: derived rules (Lemmas 19-22, pp. 25-27)', () => {
  const x = kit(P);

  fact('KLM-P-01', 'KLM90 Def. 15 p. 25: Or; And, S (17), D (18) y (19)-(22) en P', () => {
    const k = base(P, 'p |∼ r', 'q |∼ r');
    expectDerives(x.or(k.leaves[0]!, k.leaves[1]!), k.seqs, sq('p ∨ q |∼ r'));
    const found = deriveFromHypotheses(P, k.seqs, sq('p ∨ q |∼ r'));
    expect(found.status).toBe('proved');

    const andK = base(P, 'p |∼ q', 'p |∼ r');
    expectDerives(x.conj(andK.leaves[0]!, andK.leaves[1]!), andK.seqs, sq('p |∼ q ∧ r'));
  });

  fact('KLM-P-01-S', 'KLM90 Lema 19, pp. 25-26: regla S (17)', () => {
    const k = base(P, 'p ∧ q |∼ r');
    expectDerives(x.s(k.leaves[0]!), k.seqs, sq('p |∼ q → r'));
  });

  fact('KLM-P-01-D', 'KLM90 p. 26 y Lema 21: regla D (18), casos', () => {
    const k = base(P, 'p ∧ ¬q |∼ r', 'p ∧ q |∼ r');
    expectDerives(x.lle(a, x.or(k.leaves[0]!, k.leaves[1]!)), k.seqs, sq('p |∼ r'));
  });

  fact('KLM-P-01-19', 'KLM90 Lema 22, p. 26: regla (19)', () => {
    const k = base(P, 'p |∼ r', 'q |∼ s');
    const cd = or(c, d);
    expectDerives(x.or(x.rw(k.leaves[0]!, cd), x.rw(k.leaves[1]!, cd)), k.seqs, sq('p ∨ q |∼ r ∨ s'));
  });

  fact('KLM-P-01-20', 'KLM90 Lema 22, p. 26: regla (20)', () => {
    const k = base(P, 'p ∨ r |∼ r', 'p |∼ q');
    const goal = imp(a, b);
    const left = x.rw(k.leaves[1]!, goal);
    const right = x.entails(and(or(a, c), not(a)), goal);
    const whole = x.lle(or(a, c), x.or(left, right)); // p∨r |~ p → q
    const last = x.lle(c, x.cm(k.leaves[0]!, whole));
    expectDerives(last, k.seqs, sq('r |∼ p → q'));
  });

  /** From `a∨b |~ a` and `b∨c |~ b`: `D |~ a` with D = (a∨b)∨c. */
  function toD(ab: Proof, bc: Proof): Proof {
    const D = or(or(a, b), c);
    const dAB = x.lle(D, x.or(x.entails(a, or(a, b)), x.rw(bc, or(a, b))));
    // D ∧ (a∨b) is equivalent to a∨b
    const fromAB = x.lle(and(D, or(a, b)), ab);
    return x.cut(fromAB, dAB);
  }

  fact('KLM-P-01-21', 'KLM90 Lema 22, p. 27: regla (21)', () => {
    const k = base(P, 'p ∨ q |∼ p', 'q ∨ r |∼ q');
    const da = toD(k.leaves[0]!, k.leaves[1]!);
    const ac = or(a, c);
    const last = x.lle(ac, x.cm(x.rw(da, ac), da));
    expectDerives(last, k.seqs, sq('p ∨ r |∼ p'));
  });

  fact('KLM-P-01-22', 'KLM90 Lema 22, p. 27: regla (22)', () => {
    const k = base(P, 'p ∨ q |∼ p', 'q ∨ r |∼ q');
    const da = toD(k.leaves[0]!, k.leaves[1]!);
    const D = or(or(a, b), c);
    const goal = imp(c, b);
    const rest = and(a, not(or(b, c)));
    const dCB = x.lle(D, x.or(x.rw(k.leaves[1]!, goal), x.entails(rest, goal)));
    const last = x.lle(a, x.cm(da, dCB));
    expectDerives(last, k.seqs, sq('p |∼ r → q'));
  });

  fact('KLM-P-03', 'KLM90 Lema 20, p. 26: Cut sale de S, And y RW (axiomatizacion con And)', () => {
    // Reflexivity, LLE, RW, And, Or, CM: no Cut at all
    const noCut = variant(P, ['ref', 'lle', 'rw', 'cm', 'or'], rule('and', ['A ⇒ B', 'A ⇒ C'], 'A ⇒ B ∧ C'));
    const y = kit(noCut);
    const k = base(noCut, 'p ∧ q |∼ r', 'p |∼ q');
    const both = y.step('and', { A: a, B: imp(b, c), C: b }, [y.s(k.leaves[0]!), k.leaves[1]!]);
    const p = y.rw(both, c);
    expectDerives(p, k.seqs, sq('p |∼ r'));
  });

  fact('KLM-P-09-CM', 'KLM90 §5.5, p. 34: p ∧ b |∼ ¬f en P (por CM), pinguinos', () => {
    const k = base(P, 'p |∼ b', 'p |∼ ¬f', 'b |∼ f');
    expectDerives(x.cm(k.leaves[0]!, k.leaves[1]!), k.seqs, sq('p ∧ b |∼ ¬f'));
    const found = deriveFromHypotheses(P, k.seqs, sq('p ∧ b |∼ ¬f'));
    expect(found.status).toBe('proved');
  });
});

// ------------------------------------------------------------------ CM

describe('KLM CM: EHD, transitivity and monotonicity (Lemma 3, p. 15)', () => {
  const EHD = rule('ehd', ['A ⇒ B → C'], 'A ∧ B ⇒ C');
  const TRANS = rule('trans', ['A ⇒ B', 'B ⇒ C'], 'A ⇒ C');
  const CORE = ['ref', 'lle', 'rw', 'cut', 'cm'];
  const mono = (calc: Calculus, p: Proof, to: Formula): Proof => {
    const [bb, cc] = sides(p);
    return kit(calc).step('mono', { A: to, B: bb, C: cc }, [p]);
  };
  /** Transitivity in CM: monotonicity and Cut. */
  const trans = (calc: Calculus, ab: Proof, bc: Proof): Proof => {
    const [aa, bb] = sides(ab);
    return kit(calc).cut(mono(calc, bc, and(aa, bb)), ab);
  };

  fact('KLM-CM-01', 'KLM90 Lema 3, p. 15 y Def. 19: EHD y Transitividad en CM', () => {
    const x = kit(CM);
    const e = base(CM, 'p |∼ q → r');
    const both = x.conj(mono(CM, e.leaves[0]!, and(a, b)), x.entails(and(a, b), b));
    expectDerives(x.rw(both, c), e.seqs, sq('p ∧ q |∼ r'));
    const t = base(CM, 'p |∼ q', 'q |∼ r');
    expectDerives(trans(CM, t.leaves[0]!, t.leaves[1]!), t.seqs, sq('p |∼ r'));
  });

  fact('KLM-CM-01-EQ', 'KLM90 Lema 3, p. 15: con C, Monotonia, EHD y Transitividad equivalen', () => {
    // Monotonicity from Transitivity: A |~ B when A ⊨ B, then transitivity with B |~ C
    const withTrans = variant(C, CORE, TRANS);
    const y = kit(withTrans);
    const k1 = base(withTrans, 'q |∼ r');
    const m1 = y.step('trans', { A: and(a, b), B: b, C: c }, [y.entails(and(a, b), b), k1.leaves[0]!]);
    expectDerives(m1, k1.seqs, sq('p ∧ q |∼ r'));
    // Monotonicity from EHD: from q |~ r, RW q |~ p → r, then EHD and LLE
    const withEhd = variant(C, CORE, EHD);
    const z = kit(withEhd);
    const k2 = base(withEhd, 'q |∼ r');
    const lifted = z.rw(k2.leaves[0]!, imp(a, c));
    const conj = z.step('ehd', { A: b, B: a, C: c }, [lifted]);
    expectDerives(z.lle(and(a, b), conj), k2.seqs, sq('p ∧ q |∼ r'));
    // and both follow from Monotonicity: that is KLM-CM-01
  });

  fact('KLM-CM-02', 'KLM90 p. 36: Loop es derivable en CM (por Transitividad)', () => {
    const k = base(CM, 'p |∼ q', 'q |∼ r', 'r |∼ p');
    const p = trans(CM, k.leaves[0]!, k.leaves[1]!);
    expectDerives(p, k.seqs, sq('p |∼ r'));
    const k3 = base(CM, 'p |∼ q', 'q |∼ r', 'r |∼ s', 's |∼ p');
    const p3 = trans(CM, trans(CM, k3.leaves[0]!, k3.leaves[1]!), k3.leaves[2]!);
    expectDerives(p3, k3.seqs, sq('p |∼ s'));
  });
});

// ------------------------------------------------------------------ M

describe('KLM M: contraposition (Def. 21, Lemmas 4, 34, 35)', () => {
  const contrap = (p: Proof): Proof => {
    const [aa, bb] = sides(p);
    return kit(M).step('contrap', { A: aa, B: bb }, [p]);
  };
  /** Monotonicity (10) from contraposition, LLE and RW (Lemma 4, p. 15): from B |~ C with A ⊨ B, A |~ C. */
  const monoM = (bc: Proof, to: Formula): Proof => {
    const x = kit(M);
    const [, cc] = sides(bc);
    const flipped = x.rw(contrap(bc), not(to)); // ¬C |~ ¬A, since ¬B ⊨ ¬A
    return x.rw(x.lle(to, contrap(flipped)), cc);
  };

  fact('KLM-M-01', 'KLM90 Lema 34, p. 37: Or es derivable en M', () => {
    const x = kit(M);
    const k = base(M, 'p |∼ r', 'q |∼ r');
    const both = x.conj(contrap(k.leaves[0]!), contrap(k.leaves[1]!)); // ¬r |~ ¬p ∧ ¬q
    const back = contrap(both); // ¬(¬p∧¬q) |~ ¬¬r
    expectDerives(x.rw(x.lle(or(a, b), back), c), k.seqs, sq('p ∨ q |∼ r'));
  });

  fact('KLM-M-02', 'KLM90 Def. 21 y Lema 4: Contraposicion es regla de M e implica Monotonia', () => {
    const k = base(M, 'p |∼ q');
    expectDerives(contrap(k.leaves[0]!), k.seqs, sq('¬q |∼ ¬p'));
    const m = base(M, 'q |∼ r');
    expectDerives(monoM(m.leaves[0]!, and(a, b)), m.seqs, sq('p ∧ q |∼ r'));
  });

  fact('KLM-M-03', 'KLM90 Lema 35, pp. 37-38: M = Ref + RW + Mono + And + Or', () => {
    // M derives Mono, And (from C) and Or: KLM-M-01, KLM-M-02. Conversely:
    const L35 = variant(
      C,
      ['ref', 'rw'],
      CM.rules.get('mono')!,
      rule('and', ['A ⇒ B', 'A ⇒ C'], 'A ⇒ B ∧ C'),
      P.rules.get('or')!,
    );
    const x = kit(L35);
    const conj = (p: Proof, q: Proof): Proof => {
      const [aa, bb] = sides(p);
      return x.step('and', { A: aa, B: bb, C: sides(q)[1] }, [p, q]);
    };
    const mono = (p: Proof, to: Formula): Proof => {
      const [bb, cc] = sides(p);
      return x.step('mono', { A: to, B: bb, C: cc }, [p]);
    };
    // contraposition: from p |~ q, ¬q |~ ¬p
    const k = base(L35, 'p |∼ q');
    const pnq = and(a, not(b));
    const npnq = and(not(a), not(b));
    const q = mono(k.leaves[0]!, pnq);
    const nq = mono(x.ref(not(b)), pnq);
    const one = x.rw(conj(q, nq), not(a));
    const two = x.entails(npnq, not(a));
    expectDerives(mono(x.or(one, two), not(b)), k.seqs, sq('¬q |∼ ¬p'));
    // CM is an instance of Mono
    const cmK = base(L35, 'p |∼ r');
    expectDerives(mono(cmK.leaves[0]!, and(a, b)), cmK.seqs, sq('p ∧ q |∼ r'));
    // Cut: S (with Mono for LLE) then And and RW
    const cutK = base(L35, 'p ∧ q |∼ r', 'p |∼ q');
    const bc = imp(b, c);
    const s = mono(x.or(x.rw(cutK.leaves[0]!, bc), x.entails(and(a, not(b)), bc)), a);
    expectDerives(x.rw(conj(s, cutK.leaves[1]!), c), cutK.seqs, sq('p |∼ r'));
  });

  fact('KLM-M-05', 'KLM90 Cor. 4, p. 39: K implica A |∼ B sii Δ ⊨ A → B (decision exacta)', () => {
    expect(reg.logic('klm-m').klmMonotone?.semanticSource.ref).toBe('KLM90');
    const k: Assertion[] = [{ ante: a, cons: b }];
    const leaf = assume(M, sq('p |∼ q'));
    // the two positive ones have a derivation from K in M
    expectDerives(monoM(leaf, and(a, c)), [sq('p |∼ q')], sq('p ∧ r |∼ q'));
    expectDerives(contrap(leaf), [sq('p |∼ q')], sq('¬q |∼ ¬p'));
    expect(monotoneConsequence(k, and(a, c), b, M.signature)).toBe(true);
    expect(monotoneConsequence(k, not(b), not(a), M.signature)).toBe(true);
    expect(monotoneConsequence(k, c, b, M.signature)).toBe(false);
  });

  fact('KLM-M-04', 'KLM90 Cor. 4, p. 39: con K vacia M no deriva p |∼ q', () => {
    expect(monotoneConsequence([], a, b, M.signature)).toBe(false);
    expect(monotoneConsequence([], and(a, b), a, M.signature)).toBe(true);
  });
});

// ------------------------------------------------------------------ refutations

const A = (ante: string, cons: string): Assertion => ({ ante: F(ante), cons: F(cons) });

/** The refuter of the compiled logic `id` finds a countermodel of one of its declared classes. */
function expectRefutedIn(id: string, k: readonly Assertion[], goal: Assertion): PrefKind {
  const spec = reg.logic(id).preferential;
  if (spec === undefined) throw new Error(`${id} has no preferential semantics`);
  for (const kind of spec.modelKinds) {
    const r = refuteKLM(
      { kind, maxStates: spec.maxStates, maxAtoms: spec.maxAtoms },
      k,
      goal,
      reg.logic(id).calculus.signature,
    );
    if (r === null) continue;
    const m = r.model;
    expect(checkModel(kind, m).ok, 'class conditions').toBe(true);
    expect(classOk(kind, m), 'class conditions (independent)').toBe(true);
    for (const h of k) expect(modelSatisfies(m, h.ante, h.cons), 'base holds').toBe(true);
    expect(modelSatisfies(m, goal.ante, goal.cons), 'goal fails').toBe(false);
    return kind;
  }
  throw new Error(`${id}: no countermodel found`);
}

describe('KLM: countermodels of the compiled logics', () => {
  // Lemma 15, pp. 22-23 (modulo-3 reading [D], ficha 8A-3): 4 states, atoms p0 p1 p2.
  const lemma15: PrefModel = {
    atoms: ['p0', 'p1', 'p2'],
    worlds: 8,
    states: [[3, 7], [6, 7], [5, 7], [3, 5, 6, 7]].map((worlds) => ({ worlds })),
    prec: [
      [3, 0],
      [3, 1],
      [3, 2],
      [1, 0],
      [2, 1],
      [0, 2],
    ],
  };

  fact('KLM-C-03', 'KLM90 Lema 15, pp. 22-23: Loop no se deriva en C', () => {
    // the four-state model is a model of C (cumulative) and not of CL
    expect(checkModel('cumulative', lemma15).ok).toBe(true);
    for (const [x, y] of [['p0', 'p1'], ['p1', 'p2'], ['p2', 'p0']] as const) {
      expect(satisfiesAssertion(lemma15, F(x), F(y))).toBe(true);
    }
    expect(satisfiesAssertion(lemma15, F('p0'), F('p2'))).toBe(false);
    const seqs = ['p0 |∼ p1', 'p1 |∼ p2', 'p2 |∼ p0'].map((t) => sq(t));
    expect(deriveFromHypotheses(C, seqs, sq('p0 |∼ p2'), { maxCuts: 1 }).status).toBe('unknown');
    // the same hypotheses do give it in CL
    const k = base(CL, 'p0 |∼ p1', 'p1 |∼ p2', 'p2 |∼ p0');
    expectDerives(loop(CL, k.leaves), k.seqs, sq('p0 |∼ p2'));
  });

  fact('KLM-C-04', 'KLM90 p. 14: Monotonia no es derivable en C', () => {
    expectRefutedIn('klm-c', [A('b', 'f')], A('b ∧ p', 'f'));
  });

  fact('KLM-P-04b', 'KLM90 p. 14: Monotonia tampoco es derivable en CL ni en P', () => {
    for (const id of ['klm-cl', 'klm-p']) expectRefutedIn(id, [A('b', 'f')], A('b ∧ p', 'f'));
  });

  fact('KLM-CM-03', 'KLM90 p. 36: Or no es derivable en CM', () => {
    expectRefutedIn('klm-cm', [A('p', 'r'), A('q', 'r')], A('p ∨ q', 'r'));
  });

  fact('KLM-CM-04', 'KLM90 p. 36: Contraposicion no es derivable en CM', () => {
    expectRefutedIn('klm-cm', [A('p', 'r')], A('¬r', '¬p'));
  });

  const NIXON = [A('t', 'p'), A('t', 's'), A('p', 'e'), A('s', '¬e')];
  const PENGUINS = [A('p', 'b'), A('p', '¬f'), A('b', 'f')];
  for (const [id, goal] of [
    ['KLM-P-08a', A('t', 'e')],
    ['KLM-P-08b', A('t', '¬e')],
    ['KLM-P-08c', A('s', '¬p')],
    ['KLM-P-08d', A('p', '¬s')],
  ] as const) {
    fact(id, 'KLM90 §5.5, pp. 33-34: en el diamante de Nixon P no lo implica', () => {
      expectRefutedIn('klm-p', NIXON, goal);
    });
  }

  fact('KLM-P-09', 'KLM90 §5.5, p. 34: en los pinguinos P no implica p |∼ f', () => {
    expectRefutedIn('klm-p', PENGUINS, A('p', 'f'));
  });

  factTodo('KLM-P-02', 'KLM90 p. 25: derivacion sintactica de Loop en P (la fuente la deja al lector)');
  factTodo('KLM-P-08-pos', 'KLM90 §5.5: derivaciones de las consecuencias positivas de Nixon');
  factTodo('KLM-P-09-pos', 'KLM90 §5.5: derivaciones de f |∼ ¬p, b |∼ ¬p, b∨p |∼ f y b∨p |∼ ¬p');
});
