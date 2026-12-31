// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Results of the literature on Nmatrices and on the valuations of the Schütte tables
// (docs/fichas/nmatrices.md and docs/fichas/schutte-eliminacion.md, section 6). Ids NM-* follow [AL05]
// (Avron and Lev 2005); ids MET-02-* and MET-03-* follow [TB25] (Teijeiro and Barrio 2025, pages
// printed). Only the [F] marked facts of the sheets live here; the deductions of the readers are in
// tests/derived/nmatrix.derived.test.ts. The facts about the calculi LK^-c, LK^-i and their elimination
// extensions (derivability, ranges) are in tests/facts/elimination.facts.test.ts (P1.3b); those that need the
// canonical calculi of [AL05] are registered as `todo`.

import fc from 'fast-check';
import { describe, expect } from 'vitest';
import { checkSchema } from '../../core/meta/schemas';
import { check } from '../../core/meta/validity';
import { two } from '../../core/sequents/construct';
import { leaf, pairStd } from '../../core/semantics/standard';
import type { SemLogic } from '../../core/semantics/standard';
import { legalValuations } from '../../core/semantics/nmatrix';
import type { Matrix, OpTable } from '../../core/semantics/matrix';
import { app, atom } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { parseFormula } from '../../core/syntax/parse';
import { fact, factTodo } from '../helpers/fact';
import { CL, FC, inferenceArb, isValid, obj } from '../helpers/meta';
import { constantValuation, expectRefutedBy, isLegalFor, matrixOf, refutesObj, reg, sameSides, semOf, valuationOf } from '../helpers/nmatrix';

// ------------------------------------------------------------------ fixtures

const CLUN = sameSides('clun', ['t']);
const CMIN = sameSides('cmin', ['t', '⊤']);
const MR = (n: number): SemLogic => sameSides(`lrn-r${n}`, ['0']);
const ML = (n: number): SemLogic =>
  sameSides(`lrn-l${n}`, Array.from({ length: n - 1 }, (_, i) => String(i + 1)));

const ST_SK = reg.semLogic('st-lk'); // ST over V^SK
const ST_SCH = reg.semLogic('st-sch');
const ST_U = reg.semLogic('st-sch-u');
// ts over the three spaces (TS_SK, TS_Sch, TS_SSch are not registered: V2, annex R1)
const TS = (matrix: string, base: 'atoms' | 'legal'): SemLogic =>
  semOf({ matrix, prem: ['½', '1'], conc: ['1'], base, id: `test-ts-${matrix}` });
const TS_SK = TS('sk', 'atoms');
const TS_SCH = TS('schutte', 'legal');
const TS_SSCH = TS('schutte-strong', 'legal');
// tt over V^Sch
const TT_SCH = semOf({ matrix: 'schutte', prem: ['½', '1'], conc: ['½', '1'], base: 'legal' });

/** `¬ᵏ p` for k = 0..max, as formulas. */
const negChain = (max: number): Formula[] => {
  const out: Formula[] = [atom('p')];
  for (let k = 1; k <= max; k++) out.push(app('neg', out[k - 1] as Formula));
  return out;
};

// ------------------------------------------------------------------ [AL05]

describe('NM: Nmatrices of Avron and Lev (2005)', () => {
  fact('NM-01', 'AL05 note after Def. 3.1, p. 245: a deterministic matrix seen as an Nmatrix has the same consequence', () => {
    const sk = reg.matrix('sk');
    const unit = new Map<string, OpTable>(
      [...sk.ops].map(([name, t]) => [
        name,
        t.kind === 'det'
          ? { kind: 'nondet', arity: t.arity, out: t.out.map((x) => [x]) }
          : t,
      ]),
    );
    const skN: Matrix = { ...sk, id: 'sk-as-nmatrix', ops: unit };
    const nST: SemLogic = {
      ...ST_SK,
      std: pairStd(leaf(skN, [2], 'S'), leaf(skN, [1, 2], 'T')),
      space: { base: 'legal' },
    };
    for (const t of [
      'p ⇒ p',
      '⇒ p ∨ ¬p',
      'p, ¬p ⇒ q',
      'p ∧ q ⇒ p',
      'p ⊃ q, p ⇒ q',
      '¬¬p ⇒ p',
      'p ⇒ q ∨ ¬q',
      '[⇒ p ; p ⇒] ⇒₁ [⇒]',
      '[⇒ p ∧ q] ⇒₁ [⇒ p]',
    ]) {
      expect(check(nST, obj(nST, t)).valid, t).toBe(check(ST_SK, obj(ST_SK, t)).valid);
    }
  });

  fact('NM-03', 'AL05 p. 246 and Prop. 3.6, p. 247: excluded middle is valid in CLuN', () => {
    expect(isValid(CLUN, '⇒ p ∨ ¬p')).toBe(true);
  });

  fact('NM-06', 'AL05 Thm. 3.4 and note after Prop. 3.6, pp. 245-247: CLuN has a properly non-deterministic cell', () => {
    const neg = reg.matrix('clun').ops.get('neg');
    expect(neg).toEqual({ kind: 'nondet', arity: 1, out: [[1], [0, 1]] });
    // the rest of CLuN is deterministic (classical)
    for (const op of ['and', 'or', 'imp']) {
      const t = reg.matrix('clun').ops.get(op);
      expect(t?.kind === 'nondet' && t.out.every((c) => c.length === 1), op).toBe(true);
    }
  });

  fact('NM-07', 'AL05 Def. 3.7 and Thm. 3.8, p. 248: double negation elimination is valid in C_min', () => {
    expect(isValid(CMIN, '¬¬p ⇒ p')).toBe(true);
  });

  fact('NM-11', 'AL05 note 10 and Def. 3.12, p. 250: M_r^2 is CLuN with 0 = t and 1 = f, cell by cell', () => {
    const clun = reg.matrix('clun');
    const r2 = reg.matrix('lrn-r2');
    const toClun = [1, 0]; // M_r^2 value -> CLuN value (0 = t, 1 = f)
    const sorted = (xs: readonly number[]): number[] => [...xs].sort((a, b) => a - b);
    for (const op of ['neg', 'and', 'or', 'imp']) {
      const a = r2.ops.get(op);
      const b = clun.ops.get(op);
      expect(a?.kind).toBe('nondet');
      expect(b?.kind).toBe('nondet');
      if (a?.kind !== 'nondet' || b?.kind !== 'nondet') continue;
      expect(a.arity).toBe(b.arity);
      const args = a.arity === 1 ? [[0], [1]] : [[0, 0], [0, 1], [1, 0], [1, 1]];
      for (const xs of args) {
        const ia = xs.reduce((acc, x) => acc * 2 + x, 0);
        const ib = xs.map((x) => toClun[x] as number).reduce((acc, x) => acc * 2 + x, 0);
        expect(sorted((a.out[ia] ?? []).map((x) => toClun[x] as number)), `${op} ${xs.join(',')}`).toEqual(
          sorted(b.out[ib] ?? []),
        );
      }
    }
  });

  for (const n of [2, 3, 4]) {
    fact(`NM-12(n=${n})`, `AL05 Def. 3.12 and Prop. 3.13, p. 250: M_r^${n} validates ⇒ ψ, ¬ψ, …, ¬^${n - 1}ψ`, () => {
      expect(check(MR(n), two('set', [], negChain(n - 1))).valid).toBe(true);
    });
    fact(`NM-14(n=${n})`, `AL05 Def. 3.12 and Prop. 3.13, p. 250: M_l^${n} validates ψ, ¬ψ, …, ¬^${n - 1}ψ ⇒`, () => {
      expect(check(ML(n), two('set', negChain(n - 1), [])).valid).toBe(true);
    });
  }

  for (const t of ['neg', 'and', 'or', 'imp'] as const) {
    fact(`NM-def-3.12(${t})`, 'AL05 Def. 3.12, p. 250: the neg and the classical cells of M_r^n and M_l^n', () => {
      for (const n of [2, 3, 4]) {
        for (const side of ['r', 'l']) {
          const m = reg.matrix(`lrn-${side}${n}`);
          const tt = side === 'r' ? [0] : Array.from({ length: n - 1 }, (_, i) => i + 1);
          const ff = side === 'r' ? Array.from({ length: n - 1 }, (_, i) => i + 1) : [0];
          const op = m.ops.get(t);
          expect(op?.kind).toBe('nondet');
          if (op?.kind !== 'nondet') continue;
          const out = (...xs: number[]): readonly number[] =>
            op.out[xs.reduce((acc, x) => acc * n + x, 0)] ?? [];
          if (t === 'neg') {
            for (let x = 0; x < n; x++) {
              expect(out(x), `neg ${x} in M_${side}^${n}`).toEqual(x > 0 ? [x - 1] : Array.from({ length: n }, (_, i) => i));
            }
            continue;
          }
          for (let x = 0; x < n; x++) {
            for (let y = 0; y < n; y++) {
              const a = tt.includes(x);
              const b = tt.includes(y);
              const g = t === 'and' ? a && b : t === 'or' ? a || b : !a || b;
              expect(out(x, y), `${t} ${x},${y} in M_${side}^${n}`).toEqual(g ? tt : ff);
            }
          }
        }
      }
    });
  }

  // not decidable by running code (non-existence theorems) or outside P1.1
  factTodo('NM-10', 'AL05 Props. 3.9-3.10, p. 249: C_min has no finite weakly characteristic matrix (non-existence theorem)');
  factTodo('NM-16', 'AL05 Prop. 3.14, p. 251: a characteristic Nmatrix of L_r^n / L_l^n has at least n values (needs the calculi G_r^n, G_l^n: annex R1, item 8)');
  factTodo('NM-18', 'AL05 Prop. 3.11, p. 249: Ł3 has no bivalued weakly characteristic Nmatrix (non-existence theorem)');
  factTodo('NM-19', 'AL05 Thm. 3.15, p. 251: the consequence of a finite Nmatrix is finitary (compactness; not a finite check)');
  factTodo('NM-20', 'AL05 Exs. 4.3 and 4.6, p. 253: the canonical rules of ∧ are coherent (canonical calculi are not part of P1.1)');
  factTodo('NM-21', 'AL05 §4.2, p. 259: tonk is incoherent (canonical calculi are not part of P1.1)');
  factTodo('NM-23', 'AL05 Thm. 4.7, p. 254: equivalence of cut elimination, consistency, coherence and 2-Nmatrix (canonical calculi)');
});

// ------------------------------------------------------------------ [TB25] st

describe('MET-02: ST over the valuations of the Schütte tables (TB25)', () => {

  fact('MET-02-01', 'TB25 Fact 3.2.13, p. 68: tt over V^Sch is paraconsistent and has no antitautologies', () => {
    // v(p) = v(¬p) = ½ t-satisfies p and ¬p and not q (½ is in every cell of the Schütte tables)
    expectRefutedBy(TT_SCH, 'p, ¬p ⇒ q', [['p', '½'], ['¬p', '½'], ['q', '0']]);
    // no antitautologies: the valuation with ½ everywhere (legal) t-satisfies each formula
    for (const t of ['p', '¬p', 'p ∧ ¬p', '¬(p ∨ ¬p)', 'p ∧ q', '(p ⊃ q) ∧ ¬(p ⊃ q)']) {
      const o = obj(TT_SCH, `${t} ⇒`);
      expect(check(TT_SCH, o).valid, t).toBe(false);
      const allHalf = constantValuation(TT_SCH, o, '½');
      expect(isLegalFor(TT_SCH, o, allHalf), t).toBe(true);
      expect(refutesObj(TT_SCH, o, allHalf), t).toBe(true);
    }
  });

  fact('MET-02-02', 'TB25 Fact 3.2.15, p. 69: Γ ⇒ Δ is st-valid in V^Sch iff it is in V^SK (= CL)', () => {
    for (const t of ['p ⇒ p', '⇒ p ∨ ¬p', 'p, ¬p ⇒ q', 'p ∧ q ⇒ p', 'p ⊃ q, p ⇒ q', '¬¬p ⇒ p', 'p ⇒ q ∨ ¬q', '⇒', 'p ⇒']) {
      expect(check(ST_SCH, obj(ST_SCH, t)).valid, t).toBe(check(CL, obj(CL, t)).valid);
    }
    fc.assert(
      fc.property(inferenceArb(), (s) => {
        expect(check(ST_SCH, s).valid).toBe(check(CL, s).valid);
      }),
      { ...FC, numRuns: 30 },
    );
  });

  fact('MET-02-03', 'TB25 Fact 3.2.17, p. 69: the same for the uniform valuations V_u^Sch', () => {
    for (const t of ['p ⇒ p', '⇒ p ∨ ¬p', 'p, ¬p ⇒ q', 'p ∧ q ⇒ p', 'p ⊃ q, p ⇒ q', '¬¬p ⇒ p', '⇒', 'p ⇒']) {
      expect(check(ST_U, obj(ST_U, t)).valid, t).toBe(check(CL, obj(CL, t)).valid);
    }
    fc.assert(
      fc.property(inferenceArb(), (s) => {
        expect(check(ST_U, s).valid).toBe(check(CL, s).valid);
      }),
      { ...FC, numRuns: 30 },
    );
  });

  const CUT = '[⇒ p ; p ⇒] ⇒₁ [⇒]';
  const NEG_E = '[⇒ p ∧ q] ⇒₁ [⇒ p]';
  const UNI = '[p ∧ q ⇒] ⇒₁ [r ∧ s, p, q, r, s ⇒]';

  fact('MET-02-04', 'TB25 Fact 3.3.7, p. 74 (link 1): Cut is in CL and not in ST^SK, ST_u^Sch, ST^Sch', () => {
    expect(isValid(CL, CUT)).toBe(true);
    for (const l of [ST_SK, ST_U, ST_SCH]) {
      expectRefutedBy(l, CUT, [['p', '½']]);
    }
  });

  fact('MET-02-05', 'TB25 Fact 3.3.7, p. 74 (link 2): ⇒ p∧q / ⇒ p is in ST^SK and not in ST_u^Sch nor ST^Sch', () => {
    expect(isValid(ST_SK, NEG_E)).toBe(true);
    for (const l of [ST_U, ST_SCH]) {
      expectRefutedBy(l, NEG_E, [['p', '0'], ['q', '1'], ['p ∧ q', '½']]);
    }
  });

  fact('MET-02-06', 'TB25 Fact 3.3.7, p. 74 (link 3): p∧q ⇒ / r∧s, p, q, r, s ⇒ is in ST_u^Sch and not in ST^Sch', () => {
    expect(isValid(ST_SK, UNI)).toBe(true);
    expect(isValid(ST_U, UNI)).toBe(true);
    // not uniform: p = q = r = s = 1 with v(p∧q) = ½ and v(r∧s) = 1 (∧̃(1,1) = {1, ½})
    expectRefutedBy(ST_SCH, UNI, [['p', '1'], ['q', '1'], ['r', '1'], ['s', '1'], ['p ∧ q', '½'], ['r ∧ s', '1']]);
  });

  fact('MET-02-07', 'TB25 Fact 3.3.7, p. 74: CL ⊋ ST^SK ⊋ ST_u^Sch ⊋ ST^Sch (inclusions on a pool, strictness by the three links)', () => {
    const pool = [CUT, NEG_E, UNI, '[⇒ p] ⇒₁ [⇒ p]', '[p ⇒ q] ⇒₁ [p ⇒ q]', '[⇒ p ; ⇒ q] ⇒₁ [⇒ p ∧ q]', '[⇒ ¬p] ⇒₁ [p ⇒]'];
    for (const t of pool) {
      const [cl, sk, u, sch] = [CL, ST_SK, ST_U, ST_SCH].map((l) => isValid(l, t));
      if (sch) expect(u, `Sch implies uniform: ${t}`).toBe(true);
      if (u) expect(sk, `uniform implies SK: ${t}`).toBe(true);
      if (sk) expect(cl, `SK implies CL: ${t}`).toBe(true);
    }
    expect([CL, ST_SK, ST_U, ST_SCH].map((l) => isValid(l, CUT))).toEqual([true, false, false, false]);
    expect([CL, ST_SK, ST_U, ST_SCH].map((l) => isValid(l, NEG_E))).toEqual([true, true, false, false]);
    expect([CL, ST_SK, ST_U, ST_SCH].map((l) => isValid(l, UNI))).toEqual([true, true, true, false]);
  });

  fact('MET-02-08', 'TB25 Fact 3.3.8, p. 74: if V has a valuation outside V^B, Cut is not locally st-valid', () => {
    // the valuations with v(p) = ½ are in V^SK, V_u^Sch and V^Sch: see MET-02-04
    for (const l of [ST_SK, ST_U, ST_SCH]) expect(isValid(l, CUT), l.id).toBe(false);
  });

  fact('MET-02-13', 'TB25 Ex. 34(a) with Thm. 3.3.29, pp. 73 and 84: φ ⇒ ¬φ / ⇒ ¬φ is locally st-valid in V^Sch', () => {
    expect(isValid(ST_SCH, '[p ⇒ ¬p] ⇒₁ [⇒ ¬p]')).toBe(true);
    expect(isValid(ST_SCH, '[p ∧ q ⇒ ¬(p ∧ q)] ⇒₁ [⇒ ¬(p ∧ q)]')).toBe(true);
    const v = checkSchema(ST_SCH, '[A ⇒ ¬A] ⇒₁ [⇒ ¬A]', { randomInstances: 40 });
    expect(v.valid).toBe(true);
  });

  fact('MET-02-14', 'TB25 Ex. 34(b) with Facts 3.3.10-3.3.11, pp. 73-77: ¬φ ⇒ φ / ⇒ φ is valid in V^SK and not in V^Sch', () => {
    const t = '[¬p ⇒ p] ⇒₁ [⇒ p]';
    expect(isValid(ST_SK, t)).toBe(true);
    expectRefutedBy(ST_SCH, t, [['p', '0'], ['¬p', '½']]);
  });

  fact('MET-02-15', 'TB25 Ex. 34(c), p. 73: MMP ⇒ φ⊃ψ ; ⇒ φ / ⇒ ψ is invalid in V^SK and in V^Sch', () => {
    const t = '[⇒ p ⊃ q ; ⇒ p] ⇒₁ [⇒ q]';
    expectRefutedBy(ST_SK, t, [['p', '½'], ['q', '0'], ['p ⊃ q', '½']]);
    expectRefutedBy(ST_SCH, t, [['p', '½'], ['q', '0'], ['p ⊃ q', '½']]);
  });

});

// ------------------------------------------------------------------ [TB25] ts

describe('MET-03: the ts side over V^SK, V^Sch and V^SSch (TB25)', () => {
  const SPACES: readonly (readonly [string, SemLogic])[] = [
    ['V^SK', TS_SK],
    ['V^Sch', TS_SCH],
    ['V^SSch', TS_SSCH],
  ];

  fact('MET-03-02', 'TB25 Fact 4.1.4, p. 108: φ ⇒ φ is not ts-valid if some valuation gives φ the value ½', () => {
    for (const [, l] of SPACES) expectRefutedBy(l, 'p ⇒ p', [['p', '½']]);
  });

  fact('MET-03-03', 'TB25 Facts 4.1.5 and 4.1.6, pp. 108-109: there are no ts-valid inferences in V^SK, V^SSch or V^Sch', () => {
    const pool = ['p ⇒ p', '⇒ p ∨ ¬p', 'p, ¬p ⇒ q', 'p ∧ q ⇒ p', '¬¬p ⇒ p', '⇒', 'p ⇒', '⇒ q'];
    for (const [name, l] of SPACES) {
      for (const t of pool) {
        const o = obj(l, t);
        expect(check(l, o).valid, `${name}: ${t}`).toBe(false);
        // the valuation with ½ in every subformula is in the space (½ is in every cell it consults)
        const allHalf = constantValuation(TT_SCH, o, '½');
        expect(refutesObj(l, o, allHalf), `${name}: ${t}`).toBe(true);
      }
      fc.assert(
        fc.property(inferenceArb(), (s) => {
          expect(check(l, s).valid).toBe(false);
        }),
        { ...FC, numRuns: 25 },
      );
    }
  });

  fact('MET-03-06', 'TB25 Exs. 55 and 57, pp. 108-109: no tautologies and no antitautologies for ts in these spaces', () => {
    for (const [name, l] of SPACES) {
      for (const t of ['p', '¬p', 'p ∨ ¬p', 'p ∧ ¬p', '¬(p ∧ ¬p)']) {
        expect(check(l, obj(l, `⇒ ${t}`)).valid, `${name}: ⇒ ${t}`).toBe(false);
        expect(check(l, obj(l, `${t} ⇒`)).valid, `${name}: ${t} ⇒`).toBe(false);
      }
    }
  });

  fact('MET-03-07', 'TB25 Fact 4.2.4, p. 112: with premises, globally ts-valid (the premises are never valid); without premises, globally invalid', () => {
    for (const [name, l] of SPACES) {
      const g = { kind: 'global' } as const;
      expect(check(l, obj(l, '[p ⇒ q] ⇒₁ [r ⇒ s]'), g).valid, name).toBe(true);
      expect(check(l, obj(l, '[⇒ p] ⇒₁ [⇒ p]'), g).valid, name).toBe(true);
      expect(check(l, obj(l, '[] ⇒₁ [p ⇒ p]'), g).valid, name).toBe(false);
      expect(check(l, obj(l, '[] ⇒₁ [⇒ p ∨ ¬p]'), g).valid, name).toBe(false);
    }
  });

  fact('MET-03-08', 'TB25 text before Fact 4.2.7, p. 113: p ⇒ p / q ⇒ q is globally ts-valid but not locally', () => {
    const t = '[p ⇒ p] ⇒₁ [q ⇒ q]';
    expect(check(TS_SK, obj(TS_SK, t), { kind: 'global' }).valid).toBe(true);
    expectRefutedBy(TS_SK, t, [['p', '1'], ['q', '½']]);
  });

  fact('MET-03-12', 'TB25 p. 115 (¬R-E): ⇒ ¬φ / φ ⇒ is locally ts-valid in V^SK and V^Sch, not in V^SSch', () => {
    const t = '[⇒ ¬p] ⇒₁ [p ⇒]';
    expect(isValid(TS_SK, t)).toBe(true);
    expect(isValid(TS_SCH, t)).toBe(true);
    expectRefutedBy(TS_SSCH, t, [['p', '½'], ['¬p', '1']]);
  });

  fact('MET-03-13', 'TB25 Ex. 63(ii), p. 116 (¬L): ⇒ φ / ¬φ ⇒ is locally ts-valid in V^SK and V^SSch, not in V^Sch', () => {
    const t = '[⇒ p] ⇒₁ [¬p ⇒]';
    expect(isValid(TS_SK, t)).toBe(true);
    expect(isValid(TS_SSCH, t)).toBe(true);
    expectRefutedBy(TS_SCH, t, [['p', '1'], ['¬p', '½']]);
  });

  fact('MET-03-14', 'TB25 Ex. 63(i), p. 116 and Fact 4.2.14, p. 117 (¬L-E): ¬φ ⇒ / ⇒ φ is locally ts-valid in V^SK and V^Sch, not in V^SSch', () => {
    const t = '[¬p ⇒] ⇒₁ [⇒ p]';
    expect(isValid(TS_SK, t)).toBe(true);
    expect(isValid(TS_SCH, t)).toBe(true);
    // the premise ¬φ ⇒ is ts-satisfied only when v(¬φ) = 0; ¬̃(½) = {0, ½, 1} allows it and ⇒ φ fails at ½
    // (the sheet writes v(¬φ) = 1 for this row: with 1 the premise already fails, see ESTADO.md)
    expectRefutedBy(TS_SSCH, t, [['p', '½'], ['¬p', '0']]);
  });

  fact('MET-03-15', 'TB25 Fact 4.2.14, p. 117: the witnesses v1(p)=½, v1(¬p)=1 (SSch only) and v2(p)=0, v2(¬p)=½ (Sch only)', () => {
    const o = obj(TS_SCH, '⇒ p, ¬p');
    const v1 = valuationOf(TS_SCH, [['p', '½'], ['¬p', '1']]);
    const v2 = valuationOf(TS_SCH, [['p', '0'], ['¬p', '½']]);
    expect(isLegalFor(TS_SSCH, o, v1)).toBe(true);
    expect(isLegalFor(TS_SCH, o, v1)).toBe(false);
    expect(isLegalFor(TS_SCH, o, v2)).toBe(true);
    expect(isLegalFor(TS_SSCH, o, v2)).toBe(false);
  });

  fact('MET-03-V^SK', 'TB25 p. 115: V^SK = V^SSch ∩ V^Sch (on the subformulas of a pool of formulas)', () => {
    const sch = matrixOf(TS_SCH);
    const ssch = matrixOf(TS_SSCH);
    const sk = matrixOf(TS_SK);
    const key = (v: ReadonlyMap<string, number>): string =>
      JSON.stringify([...v].sort(([x], [y]) => (x < y ? -1 : 1)));
    for (const text of ['¬p', 'p ∧ q', '¬(p ∨ q)', 'p ⊃ ¬p', '¬¬p ∧ q']) {
      const fs = [parseFormula(text, TS_SCH.signature)];
      const inSsch = new Set([...legalValuations(ssch, fs)].map(key));
      const meet = [...legalValuations(sch, fs)].map(key).filter((k) => inSsch.has(k)).sort();
      // the Strong Kleene valuations, with the value of every subformula (deterministic cells)
      const strongKleene = [...legalValuations(sk, fs)].map(key).sort();
      expect(meet, text).toEqual(strongKleene);
    }
  });

});
