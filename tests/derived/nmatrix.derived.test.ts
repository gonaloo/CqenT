// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Deductions of the readers and of the architect about spaces of valuations and Nmatrices
// (sheets nmatrices.md and schutte-eliminacion.md, marks [D]; decisions V16 and V17 of
// docs/plan-v1.1.md). If one fails, it goes back to the architect.

import fc from 'fast-check';
import { describe, expect } from 'vitest';
import { objectFormulas } from '../../core/meta/satisfy';
import { checkSchema } from '../../core/meta/schemas';
import { check } from '../../core/meta/validity';
import { two } from '../../core/sequents/construct';
import type { Matrix } from '../../core/semantics/matrix';
import { legalValuations, valuationKey } from '../../core/semantics/nmatrix';
import { spaceValuations } from '../../core/semantics/space';
import type { SemLogic } from '../../core/semantics/standard';
import { app, atom } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { parseFormula } from '../../core/syntax/parse';
import { derived } from '../helpers/fact';
import { CL, FC, inferenceArb, isValid, obj, objectArb } from '../helpers/meta';
import { expectRefutedBy, matrixOf, reg, sameSides } from '../helpers/nmatrix';

const CLUN = sameSides('clun', ['t']);
const CMIN = sameSides('cmin', ['t', '⊤']);
const MR = (n: number): SemLogic => sameSides(`lrn-r${n}`, ['0']);
const ML = (n: number): SemLogic =>
  sameSides(`lrn-l${n}`, Array.from({ length: n - 1 }, (_, i) => String(i + 1)));
const ST_SK = reg.semLogic('st-lk');
const withSpace = (l: SemLogic, base: 'atoms' | 'legal' | 'uniform'): SemLogic => ({
  ...l,
  space: { base },
});

const negChain = (max: number): Formula[] => {
  const out: Formula[] = [atom('p')];
  for (let k = 1; k <= max; k++) out.push(app('neg', out[k - 1] as Formula));
  return out;
};

const key = (v: ReadonlyMap<string, number>): string =>
  JSON.stringify([...v].sort(([a], [b]) => (a < b ? -1 : 1)));

// ------------------------------------------------------------------ AL05, by enumeration

describe('derived: Nmatrices of Avron and Lev (readers, sheet nmatrices.md)', () => {
  derived('NM-02', 'reader: CLuN does not validate explosion (¬̃ t = {t, f})', () => {
    expectRefutedBy(CLUN, 'p, ¬p ⇒ q', [['p', 't'], ['¬p', 't'], ['q', 'f']]);
  });

  derived('NM-04', 'reader: CLuN does not validate double negation elimination', () => {
    expectRefutedBy(CLUN, '¬¬p ⇒ p', [['p', 'f'], ['¬p', 't'], ['¬¬p', 't']]);
  });

  derived('NM-05', 'reader: CLuN validates the positive classical fragment', () => {
    expect(isValid(CLUN, 'p ∧ q ⇒ p')).toBe(true);
    expect(isValid(CLUN, 'p ⇒ p ∨ q')).toBe(true);
    expect(isValid(CLUN, 'p ⊃ q, p ⇒ q')).toBe(true);
  });

  derived('NM-08', 'reader: C_min does not validate explosion (p = ⊤, ¬p = t or ⊤, q = f)', () => {
    expectRefutedBy(CMIN, 'p, ¬p ⇒ q', [['p', '⊤'], ['¬p', 't'], ['q', 'f']]);
    expectRefutedBy(CMIN, 'p, ¬p ⇒ q', [['p', '⊤'], ['¬p', '⊤'], ['q', 'f']]);
  });

  derived('NM-09', 'reader: C_min validates excluded middle and the first positive axiom', () => {
    expect(isValid(CMIN, '⇒ p ∨ ¬p')).toBe(true);
    expect(isValid(CMIN, '⇒ p ⊃ (q ⊃ p)')).toBe(true);
  });

  for (const n of [2, 3, 4]) {
    derived(`NM-13(n=${n})`, `reader: M_r^${n} does not validate ⇒ ψ, …, ¬^${n - 2}ψ (n-1 formulas); ψ = ${n - 1}`, () => {
      const shorter = negChain(n - 2);
      expect(check(MR(n), two('set', [], shorter)).valid).toBe(false);
      // the witness gives ¬ᵏψ the value n-1-k: none of them is 0
      const o = two('set', [], shorter);
      const dom = matrixOf(MR(n)).domain;
      const v = new Map<string, number>([['p', dom.indexOf(String(n - 1))]]);
      shorter.forEach((g, k) => {
        if (k > 0) v.set(valuationKey(g), dom.indexOf(String(n - 1 - k)));
      });
      expect(shorter.length).toBe(n - 1);
      expect(objectFormulas(o).length).toBe(n - 1);
      expect(spaceHas(MR(n), o, v)).toBe(true);
    });
    derived(`NM-15(n=${n})`, `reader: M_l^${n} does not validate ψ, …, ¬^${n - 2}ψ ⇒ (n-1 formulas); ψ = ${n - 1}`, () => {
      expect(check(ML(n), two('set', negChain(n - 2), [])).valid).toBe(false);
    });
    derived(`NM-17(n=${n})`, `reader: M_r^${n} does not validate explosion (p = 0, ¬p = 0, q = 1)`, () => {
      expectRefutedBy(MR(n), 'p, ¬p ⇒ q', [['p', '0'], ['¬p', '0'], ['q', '1']]);
    });
  }

  derived('NM-17-D4', 'reader D4: explosion is valid in M_l^2 and invalid in M_l^3 (p = 2, ¬p = 1, q = 0)', () => {
    expect(isValid(ML(2), 'p, ¬p ⇒ q')).toBe(true);
    expectRefutedBy(ML(3), 'p, ¬p ⇒ q', [['p', '2'], ['¬p', '1'], ['q', '0']]);
  });

  derived('NM-25', 'reader: a legal valuation over a set closed under subformulas extends to a bigger one', () => {
    const small = ['¬p'];
    const big = ['¬p ∧ q', '¬¬p', '¬q ∨ ¬p'];
    for (const id of ['clun', 'cmin', 'schutte', 'schutte-strong', 'lrn-r3', 'lrn-l3']) {
      const m = reg.matrix(id);
      const sig = CLUN.signature;
      const f1 = small.map((t) => parseFormula(t, sig));
      const f2 = [...f1, ...big.map((t) => parseFormula(t, sig))];
      const extended = [...legalValuations(m, f2)];
      for (const v1 of legalValuations(m, f1)) {
        const ok = extended.some((w) => [...v1].every(([k, x]) => w.get(k) === x));
        expect(ok, `${id}: ${key(v1)}`).toBe(true);
      }
    }
  });
});

function spaceHas(l: SemLogic, o: ReturnType<typeof two>, v: ReadonlyMap<string, number>): boolean {
  const m = matrixOf(l);
  for (const w of legalValuations(m, objectFormulas(o))) {
    if ([...v].every(([k, x]) => w.get(k) === x)) return true;
  }
  return false;
}

// ------------------------------------------------------------------ spaces of valuations

describe('derived: spaces of valuations (V16, V17)', () => {
  derived('SPACE-det', 'architect, V16: with a deterministic matrix, legal and uniform coincide with atoms (inferences)', () => {
    const logics = [ST_SK, CL, reg.semLogic('kleene-basic:ts'), reg.semLogic('kleene-basic:lp')];
    for (const l of logics) {
      const legal = withSpace(l, 'legal');
      const uniform = withSpace(l, 'uniform');
      fc.assert(
        fc.property(inferenceArb(), (s) => {
          const a = check(l, s).valid;
          expect(check(legal, s).valid).toBe(a);
          expect(check(uniform, s).valid).toBe(a);
        }),
        { ...FC, numRuns: 40 },
      );
    }
  });

  derived('SPACE-det-meta', 'architect, V16: the same for metainferences of level 1 under every notion', () => {
    const l = ST_SK;
    fc.assert(
      fc.property(objectArb(1), (s) => {
        for (const notion of [{ kind: 'local' }, { kind: 'global' }, { kind: 'global2' }] as const) {
          expect(check(withSpace(l, 'legal'), s, notion).valid).toBe(check(l, s, notion).valid);
        }
      }),
      { ...FC, numRuns: 30 },
    );
  });

  derived('SPACE-det-sets', 'architect, V16: the legal valuations of a deterministic matrix are the atom valuations, one each', () => {
    const sk = reg.matrix('sk');
    const fs = [parseFormula('¬p ∨ (q ∧ p)', ST_SK.signature)];
    const legal = [...spaceValuations({ base: 'legal' }, sk, fs)];
    const atoms = [...spaceValuations({ base: 'atoms' }, sk, fs)];
    expect(legal).toHaveLength(atoms.length);
    expect(legal).toHaveLength(9);
  });

  derived('SPACE-incl', 'architect with TB25 p. 69: V^SK ⊆ V_u^Sch ⊆ V^Sch on the subformulas of a pool', () => {
    const sch = reg.matrix('schutte');
    const sk = reg.matrix('sk');
    const sig = ST_SK.signature;
    for (const text of ['¬p', 'p ∧ q', '(p ∧ q) ∨ (r ∧ s)', '¬(p ∧ q) ⊃ ¬(r ∧ s)', '(p ∧ q) ∧ (p ∧ q)']) {
      const fs = [parseFormula(text, sig)];
      const all = new Set([...legalValuations(sch, fs)].map(key));
      const uni = new Set([...legalValuations(sch, fs, { uniform: true })].map(key));
      const kleene = [...legalValuations(sk, fs)].map(key);
      for (const k of uni) expect(all.has(k), `uniform ⊆ legal: ${text}`).toBe(true);
      for (const k of kleene) expect(uni.has(k), `SK ⊆ uniform: ${text}`).toBe(true);
      expect(uni.size).toBeLessThanOrEqual(all.size);
    }
    // strictness on a formula that repeats a connective on equal arguments
    const rep = [parseFormula('(p ∧ q) ∨ (r ∧ s)', sig)];
    expect([...legalValuations(sch, rep, { uniform: true })].length).toBeLessThan([...legalValuations(sch, rep)].length);
  });

  derived('SPACE-uniform', 'architect, V16 and TB25 Def. 3.2.16: in a uniform valuation equal arguments give equal values', () => {
    const sch = reg.matrix('schutte');
    const sig = ST_SK.signature;
    const fs = ['(p ∧ q) ∨ (r ∧ s)', '¬(p ∧ q) ⊃ ¬(r ∧ s)', '(p ∧ q) ∧ (r ∧ s)'].map((t) => parseFormula(t, sig));
    const tuples = (f: Formula): Formula[] => (f.kind === 'app' ? [f, ...f.args.flatMap(tuples)] : []);
    for (const f of fs) {
      for (const v of legalValuations(sch, [f], { uniform: true })) {
        const seen = new Map<string, number>();
        for (const g of tuples(f)) {
          if (g.kind !== 'app') continue;
          const args = g.args.map((a) => v.get(valuationKey(a)) ?? -1);
          const k = `${g.op}:${args.join(',')}`;
          const val = v.get(valuationKey(g));
          expect(val).toBeDefined();
          if (seen.has(k)) expect(seen.get(k)).toBe(val);
          else seen.set(k, val as number);
        }
      }
    }
  });

  derived('SPACE-v17', 'architect, V17: a non-atoms space needs a standard with a single matrix', () => {
    const hybrid = reg.semLogic('kleene-mixed:tsw/st');
    expect(() => check(withSpace(hybrid, 'legal'), obj(hybrid, '[p ⇒ p] ⇒₁ [p ⇒ p]'))).toThrow();
  });

  derived('SPACE-schema', 'architect, V16: schemas over a legal space are never claimed exact', () => {
    const l = reg.semLogic('st-sch');
    const v = checkSchema(l, '[A ⇒ B] ⇒₁ [A ⇒ B]', { randomInstances: 10 });
    expect(v.valid).toBe(true);
    expect(v.exact).toBe(false);
  });

  derived('SPACE-absglobal', 'architect: absolute global validity over a legal space uses Fact 2.2.15 (no powerset of legal valuations)', () => {
    const l = reg.semLogic('st-sch');
    const r = check(l, obj(l, '[p ⇒ p] ⇒₁ [p ⇒ p]'), { kind: 'absGlobal', family: 'powerset' });
    expect(r.valid).toBe(true);
    const bad = check(l, obj(l, '[⇒ p ; p ⇒] ⇒₁ [⇒]'), { kind: 'absGlobal', family: 'powerset' });
    expect(bad.valid).toBe(false);
  });

  derived('SPACE-matrix', 'architect: the matrix of every Nmatrix document is non-deterministic with non-empty sorted cells', () => {
    for (const id of ['schutte', 'schutte-strong', 'clun', 'cmin', 'lrn-r2', 'lrn-r3', 'lrn-r4', 'lrn-l2', 'lrn-l3', 'lrn-l4']) {
      const m: Matrix = reg.matrix(id);
      for (const [name, t] of m.ops) {
        expect(t.kind, `${id}.${name}`).toBe('nondet');
        if (t.kind !== 'nondet') continue;
        expect(t.out.length).toBe(m.domain.length ** t.arity);
        for (const cell of t.out) {
          expect(cell.length).toBeGreaterThan(0);
          expect([...cell]).toEqual([...new Set(cell)].sort((a, b) => a - b));
        }
      }
    }
  });
});
