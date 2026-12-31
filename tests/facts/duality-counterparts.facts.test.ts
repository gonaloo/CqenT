// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Non-transitive (L^nt) and non-reflexive (L^nr) counterparts by infectious extension of a matrix
// (docs/fichas/contrapartes.md, ids MET-04-* and MET-05-*; source [TB25] §3.5 and §4.4) and the
// remaining fact of docs/fichas/dualidad.md (MET-07-26). The matrices `b-inf`, `sk-inf` and `l3-inf`
// are written with `infect` (V30); the logics `lnt-*` and `lnr-*` are p-matrices and q-matrices over them.
// A fact marked [D] was deduced by the reader or by us, not stated in the source.
//
// Not tested: MET-04-08 (Wojcicki's theorems, about infinite classes of matrices), MET-04-09 (wST differs from ST:
// the source gives no separating metainference, sheet D6), MET-04-10 and MET-04-12 (corrections and numbering
// of Szm24, equal to MET-04-04 and MET-04-07), MET-05-02 and MET-05-03 for classes of matrices (the project
// has finite matrices only, sheet D1), MET-05-05 (Fact 4.3.6, it is MET-07-01 of duality.facts.test.ts).

import { describe, expect } from 'vitest';
import { atLevel } from '../../core/meta/levels';
import { check } from '../../core/meta/validity';
import { satisfies } from '../../core/meta/satisfy';
import { anti, meta, two } from '../../core/sequents/construct';
import type { Sequent } from '../../core/sequents/types';
import { evalFormula } from '../../core/semantics/evaluate';
import { tableIndex } from '../../core/semantics/matrix';
import { leaf, pairStd } from '../../core/semantics/standard';
import type { SemLogic, Valuation } from '../../core/semantics/standard';
import { negationDual } from '../../core/transform/dual';
import type { Formula } from '../../core/syntax/formula';
import { app } from '../../core/syntax/formula';
import { atoms } from '../../core/syntax/formulas';
import { parseFormula } from '../../core/syntax/parse';
import { derived, fact } from '../helpers/fact';
import { basic, reg } from '../helpers/meta';
import { matrixOf } from '../helpers/nmatrix';
import { formulaPool, multisetsUpTo } from '../helpers/matrices';

// ------------------------------------------------------------------ the logics and their base matrices

type Kind = 'cl' | 'k3' | 'lp' | 'l3';
const KINDS: readonly Kind[] = ['cl', 'k3', 'lp', 'l3'];
const BASE: Readonly<Record<Kind, { matrix: string; designated: readonly string[]; infectious: string }>> = {
  cl: { matrix: 'cl2', designated: ['1'], infectious: '½' },
  k3: { matrix: 'sk', designated: ['1'], infectious: 'e' },
  lp: { matrix: 'sk', designated: ['1', '½'], infectious: 'e' },
  l3: { matrix: 'l3', designated: ['1'], infectious: 'e' },
};
const nt = (k: Kind): SemLogic => reg.semLogic(`lnt-${k}`);
const nr = (k: Kind): SemLogic => reg.semLogic(`lnr-${k}`);

/** The matrix logic ⟨M, D⟩ of the base of `k`, with the signature of its counterparts. */
function baseLogic(k: Kind): SemLogic {
  const b = BASE[k];
  const m = reg.matrix(b.matrix);
  const d = leaf(
    m,
    b.designated.map((n) => m.domain.indexOf(n)),
    `base-${k}`,
  );
  return { ...nt(k), id: `base-${k}`, std: pairStd(d, d) };
}

const sigOf = nt('cl').signature;
const f = (text: string): Formula => parseFormula(text, sigOf);

/** Value of the formula `text` under an assignment by value name. */
function value(matrixId: string, text: string, assign: Readonly<Record<string, string>>): string {
  const m = reg.matrix(matrixId);
  const v: Valuation = new Map(Object.entries(assign).map(([a, n]) => [a, m.domain.indexOf(n)]));
  return m.domain[evalFormula(m, f(text), v)] ?? '?';
}

const FORMS = formulaPool(['p', 'q'], [(a) => `¬${a}`], [(a, b) => `(${a} ∧ ${b})`, (a, b) => `(${a} ∨ ${b})`], 1);
// a smaller pool for the pools of sequents with two formulas on each side
const SMALL = ['p', 'q', '¬p', 'p ∧ ¬p', 'p ∨ ¬p', 'p ∧ q', 'p ∨ q'];
const sides = multisetsUpTo(SMALL, 2);
const seq = (l: readonly string[], r: readonly string[]): Sequent => two('set', l.map(f), r.map(f));
const antiSeq = (l: readonly string[], r: readonly string[]): Sequent => anti('set', l.map(f), r.map(f));

/** Cut with premises `⇒ A` and `A ⇒ B` and conclusion `⇒ B` (TB25 Cor. 3.5.11). */
const cutInstance = (a: string, b: string): Sequent => meta(1, false, [seq([], [a]), seq([a], [b])], [seq([], [b])]);
const isValid = (l: SemLogic, o: Sequent): boolean => check(l, o, { kind: 'local' }).valid;

// ------------------------------------------------------------------ L^nt (TB25 §3.5)

describe('Non-transitive counterparts by infectious extension (TB25 §3.5, V30)', () => {
  fact('MET-04-01', 'TB25 Def. 3.5.9 and Fig. 3.3, pp. 101-102: WK is B[½], the boolean matrix with ½ infectious', () => {
    const wk = reg.matrix('b-inf');
    expect(wk.domain).toEqual(['0', '1', '½']);
    const ix = (n: string): number => wk.domain.indexOf(n);
    const at = (op: string, ...args: string[]): string => {
      const t = wk.ops.get(op);
      if (t === undefined || t.kind !== 'det') throw new Error(op);
      return wk.domain[t.out[tableIndex(args.map(ix), wk.domain.length)] as number] as string;
    };
    // Fig. 3.3 (rows: first argument; columns 1, ½, 0)
    const cols = ['1', '½', '0'];
    const tables: Record<string, Record<string, string[]>> = {
      and: { '1': ['1', '½', '0'], '½': ['½', '½', '½'], '0': ['0', '½', '0'] },
      or: { '1': ['1', '½', '1'], '½': ['½', '½', '½'], '0': ['1', '½', '0'] },
      imp: { '1': ['1', '½', '0'], '½': ['½', '½', '½'], '0': ['1', '½', '1'] },
    };
    for (const [op, rows] of Object.entries(tables)) {
      for (const [a, row] of Object.entries(rows)) {
        cols.forEach((b, j) => expect(at(op, a, b), `${a} ${op} ${b}`).toBe(row[j]));
      }
    }
    expect([at('neg', '1'), at('neg', '½'), at('neg', '0')]).toEqual(['0', '½', '1']);
    // the registered weak Kleene matrix of PD23 has the same tables (by value names)
    const pd = reg.matrix('wk');
    for (const op of ['and', 'or', 'imp']) {
      for (const a of cols) {
        for (const b of cols) {
          const t = pd.ops.get(op);
          if (t === undefined || t.kind !== 'det') throw new Error(op);
          const got = pd.domain[t.out[tableIndex([pd.domain.indexOf(a), pd.domain.indexOf(b)], 3)] as number];
          expect(at(op, a, b), `${a} ${op} ${b}`).toBe(got);
        }
      }
    }
  });

  fact('MET-04-02', 'TB25 Ex. 52, p. 102: an inference is valid in wST iff it is valid in CL (pool of two atoms)', () => {
    const wst = nt('cl');
    const cl = baseLogic('cl');
    let n = 0;
    for (const l of sides) {
      for (const r of sides) {
        const o = seq(l, r);
        expect(isValid(wst, o), `${l} ⇒ ${r}`).toBe(isValid(cl, o));
        n++;
      }
    }
    expect(n).toBe(sides.length ** 2);
  });

  fact('MET-04-03', 'TB25 Fact 3.5.8, p. 101: an atom with the infectious value makes the formula infectious', () => {
    for (const k of KINDS) {
      const mid = BASE[k].matrix === 'cl2' ? 'b-inf' : BASE[k].matrix === 'sk' ? 'sk-inf' : 'l3-inf';
      const e = BASE[k].infectious;
      const dom = reg.matrix(mid).domain;
      for (const text of FORMS) {
        const names = [...atoms(f(text))].sort();
        for (const a of names) {
          // every assignment of the other atoms
          const others = names.filter((x) => x !== a);
          let combos: Record<string, string>[] = [{ [a]: e }];
          for (const o of others) combos = combos.flatMap((c) => dom.map((d) => ({ ...c, [o]: d })));
          for (const c of combos) expect(value(mid, text, c), `${k} ${text} ${JSON.stringify(c)}`).toBe(e);
        }
      }
    }
  });

  fact('MET-04-04', 'TB25 Thm. 3.5.10, p. 102: M ⊨ Γ ⇒ φ iff M[e] ⊨ Γ ⇒ φ (B, K3, LP, Ł3; single conclusion)', () => {
    for (const k of KINDS) {
      const base = baseLogic(k);
      const ext = nt(k);
      let valid = 0;
      for (const l of sides) {
        for (const r of FORMS) {
          const o = seq(l, [r]);
          const inBase = isValid(base, o);
          expect(isValid(ext, o), `${k}: ${l} ⇒ ${r}`).toBe(inBase);
          if (inBase) valid++;
        }
      }
      expect(valid, k).toBeGreaterThan(0);
    }
  });

  fact('MET-04-05', 'TB25 Cor. 3.5.11, p. 103: Cut {⇒ q ; q ⇒ r} ⇒ (⇒ r) is locally invalid in M[e]; WK: q = ½, r = 0', () => {
    const o = cutInstance('q', 'r');
    for (const k of KINDS) {
      const l = nt(k);
      const verdict = check(l, o, { kind: 'local' });
      expect(verdict.valid, k).toBe(false);
      // the valuation of the source: v(q) = e and v(r) a non-designated value of M
      const dom = matrixOf(l).domain;
      const e = dom.indexOf(BASE[k].infectious);
      const alpha = dom.indexOf('0');
      const v: Valuation = new Map([
        ['q', e],
        ['r', alpha],
      ]);
      const std = atLevel(l.std, 0);
      expect(satisfies(v, o, atLevel(l.std, 1)), k).toBe(false);
      expect(satisfies(v, seq([], ['q']), std), k).toBe(true);
      expect(satisfies(v, seq(['q'], ['r']), std), k).toBe(true);
      expect(satisfies(v, seq([], ['r']), std), k).toBe(false);
    }
  });

  fact('MET-04-06', 'TB25 Thm. 3.5.12, p. 103: the counterpart has the inferences of L and not Cut (the four finite matrices)', () => {
    for (const k of KINDS) {
      const base = baseLogic(k);
      const ext = nt(k);
      for (const l of multisetsUpTo(SMALL, 1)) {
        for (const r of multisetsUpTo(SMALL, 1)) {
          expect(isValid(ext, seq(l, r)), `${k}: ${l} ⇒ ${r}`).toBe(isValid(base, seq(l, r)));
        }
      }
      expect(isValid(ext, cutInstance('p', 'q')), k).toBe(false);
    }
  });

  fact('MET-04-07', 'TB25 p. 103: with a trivial matrix (D = A) M[e] does not invalidate Cut', () => {
    const m = reg.matrix('b-inf');
    const all = m.domain.map((_, i) => i);
    const trivial: SemLogic = {
      ...nt('cl'),
      id: 'trivial-nt',
      std: pairStd(leaf(m, [0, 1], 'p'), leaf(m, all, 'c')),
    };
    expect(isValid(trivial, cutInstance('q', 'r'))).toBe(true);
    for (const l of sides.slice(0, 12)) expect(isValid(trivial, seq(l, ['p']))).toBe(true);
  });

  derived('MET-04-11', 'Szm24 Cor. 7, p. 9 [D]: the witness p ⇒ r, r ⇒ q, p ⇒ q with v(p) ∈ D, v(r) = e, v(q) ∉ D ∪ {e}', () => {
    const o = meta(1, false, [seq(['p'], ['r']), seq(['r'], ['q'])], [seq(['p'], ['q'])]);
    for (const k of KINDS) {
      const l = nt(k);
      expect(isValid(l, o), k).toBe(false);
      const dom = matrixOf(l).domain;
      const v: Valuation = new Map([
        ['p', dom.indexOf('1')],
        ['r', dom.indexOf(BASE[k].infectious)],
        ['q', dom.indexOf('0')],
      ]);
      const std = atLevel(l.std, 0);
      expect(satisfies(v, seq(['p'], ['r']), std), k).toBe(true);
      expect(satisfies(v, seq(['r'], ['q']), std), k).toBe(true);
      expect(satisfies(v, seq(['p'], ['q']), std), k).toBe(false);
    }
  });
});

// ------------------------------------------------------------------ L^nr (TB25 §4.4)

describe('Non-reflexive counterparts by infectious extension (TB25 §4.4, V30, V21)', () => {
  fact('MET-05-01', 'TB25 Thm. 4.4.2, pp. 139-140: M and M[e] (q-matrix) have the same valid anti-inferences (B, K3, LP, Ł3)', () => {
    for (const k of KINDS) {
      const base = baseLogic(k);
      const ext = nr(k);
      let valid = 0;
      for (const l of sides) {
        for (const r of sides) {
          const o = antiSeq(l, r);
          const inBase = isValid(base, o);
          expect(isValid(ext, o), `${k}: ${l} ⇏ ${r}`).toBe(inBase);
          if (inBase) valid++;
        }
      }
      expect(valid, k).toBeGreaterThan(0);
    }
  });

  fact('MET-05-03', 'TB25 Thm. 4.4.4, p. 140: Identity is invalid in L^nr, with v(φ) = e', () => {
    for (const k of KINDS) {
      const l = nr(k);
      const o = seq(['p'], ['p']);
      const verdict = check(l, o, { kind: 'local' });
      expect(verdict.valid, k).toBe(false);
      if (!verdict.valid && verdict.counterexample.kind === 'valuation') {
        expect(matrixOf(l).domain[verdict.counterexample.v.get('p') ?? -1], k).toBe(BASE[k].infectious);
      }
      // a compound formula too: the atom q makes q ∧ ¬q infectious
      expect(isValid(l, seq(['p ∧ ¬p'], ['p ∧ ¬p'])), k).toBe(false);
    }
  });

  fact('MET-05-04', 'TB25 p. 140: wTS = ⟨WK, {1, ½}, {1}⟩ has the valid anti-inferences of CL and is not reflexive (p = ½)', () => {
    const wts = nr('cl');
    expect(isValid(wts, antiSeq(['p ∨ ¬p'], ['p ∧ ¬p']))).toBe(true);
    expect(isValid(wts, antiSeq(['p'], ['q']))).toBe(false);
    const v: Valuation = new Map([['p', reg.matrix('b-inf').domain.indexOf('½')]]);
    const std = atLevel(wts.std, 0);
    expect(satisfies(v, seq(['p'], ['p']), std)).toBe(false);
    // the anti-inference p ⇏ p is satisfied by that valuation and refuted by p = 1
    expect(satisfies(v, antiSeq(['p'], ['p']), std)).toBe(true);
  });

  derived('MET-05-06', 'TB25 p. 139 [D]: q-matrices are transitive, so Cut {⇒ q ; q ⇒ r} ⇒ (⇒ r) is valid in L^nr', () => {
    for (const k of KINDS) {
      expect(isValid(nr(k), cutInstance('q', 'r')), k).toBe(true);
      expect(isValid(nr(k), cutInstance('p ∧ ¬p', 'q')), k).toBe(true);
    }
  });

  derived('MET-05-07', 'TB25 pp. 125, 140 [D]: ⇒ (p ⇒ p) is invalid in TS and in wTS, with p = ½; TS has no valid inference', () => {
    const ts = basic('ts');
    const wts = nr('cl');
    const refl = meta(1, false, [], [two('set', [f('p')], [f('p')])]);
    expect(check(ts, refl, { kind: 'local' }).valid).toBe(false);
    expect(check(wts, refl, { kind: 'local' }).valid).toBe(false);
    // without constants, TS has no valid inference (Fact 4.3.2)
    for (const l of sides) for (const r of sides) expect(isValid(ts, seq(l, r)), `${l} ⇒ ${r}`).toBe(false);
  });
});

// ------------------------------------------------------------------ the fact left of the duality sheet

describe('Negation duality of metainferences (DARMD p. 10)', () => {
  derived('MET-07-26', 'DARMD p. 10 [D]: the negation dual of a Cut instance is a Cut instance, so Cut is self-dual by negation', () => {
    // Cut: Γ ⇒ A, Δ ; A, Γ' ⇒ Δ'  /  Γ, Γ' ⇒ Δ, Δ'. Its dual (each inference by ¬Δ ⇒ ¬Γ) has premises ¬Δ, ¬A ⇒ ¬Γ and
    // ¬Δ' ⇒ ¬A, ¬Γ' and conclusion ¬Δ, ¬Δ' ⇒ ¬Γ, ¬Γ': a Cut on ¬A with the premises exchanged.
    const neg = (x: Formula): Formula => app('neg', x);
    const cases: [string[], string, string[], string[], string[]][] = [
      [[], 'p', [], ['q'], []],
      [['p'], 'q', ['r'], [], ['p ∨ q']],
      [['p ∧ q'], '¬p', [], ['r'], ['q']],
    ];
    for (const [g, a, d, g2, d2] of cases) {
      const A = f(a);
      const dual = (x: Sequent): Sequent => {
        if (x.fmt !== 'two') throw new Error('two-sided expected');
        const r = negationDual(x.left, x.right);
        return two('set', r.left, r.right);
      };
      const p1 = two('set', g.map(f), [...d.map(f), A]);
      const p2 = two('set', [A, ...g2.map(f)], d2.map(f));
      const concl = two('set', [...g, ...g2].map(f), [...d, ...d2].map(f));
      // the dual premises are the premises of a Cut on ¬A whose first premise is dual(p2)
      const q1 = dual(p2);
      const q2 = dual(p1);
      const expected = meta(1, false, [q1, q2], [dual(concl)]);
      if (q1.fmt !== 'two' || q2.fmt !== 'two' || expected.fmt !== 'meta') throw new Error('shape');
      const first = expected.premises.find((s) => s.fmt === 'two' && s.right.some((x) => JSON.stringify(x) === JSON.stringify(neg(A))));
      const second = expected.premises.find((s) => s.fmt === 'two' && s.left.some((x) => JSON.stringify(x) === JSON.stringify(neg(A))));
      expect(first, a).toBeDefined();
      expect(second, a).toBeDefined();
      // the conclusion has the contexts of both premises
      const c = expected.conclusions[0];
      if (c === undefined || c.fmt !== 'two' || first?.fmt !== 'two' || second?.fmt !== 'two') throw new Error('shape');
      const ctxLeft = [...first.left, ...second.left.filter((x) => JSON.stringify(x) !== JSON.stringify(neg(A)))];
      const ctxRight = [...first.right.filter((x) => JSON.stringify(x) !== JSON.stringify(neg(A))), ...second.right];
      expect(two('set', ctxLeft, ctxRight)).toEqual(c);
    }
  });
});
