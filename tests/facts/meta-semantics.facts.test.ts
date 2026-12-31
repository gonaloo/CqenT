// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Results of the literature on the semantics of metainferential logics
// (docs/fichas/metainferencial-semantica.md, section 6 and annex T0). IDs: SEM-H-*. Source [PD23].
// Instances marked "annex" were verified against the printed book in T0. Where a fact is stated
// by the book for non-degenerate objects, the generators exclude the empty inference `⇒` and
// the empty metainference `[] ⇒ₖ []`, which no valuation satisfies (see tests/helpers/meta.ts).

import fc from 'fast-check';
import { describe, expect } from 'vitest';
import { atLevel, objectLevel } from '../../core/meta/levels';
import { objectAtoms, satisfies } from '../../core/meta/satisfy';
import { checkSchema } from '../../core/meta/schemas';
import { antivalid, check } from '../../core/meta/validity';
import type { Sequent } from '../../core/sequents/types';
import type { SemLogic, Valuation } from '../../core/semantics/standard';
import { fact } from '../helpers/fact';
import {
  CL,
  FC,
  basic,
  formulaArb,
  hier,
  inferenceArb,
  isValid,
  mixed,
  obj,
  objectArb,
  reg,
  satisfiedBy,
  val,
} from '../helpers/meta';
import { two } from '../../core/sequents/construct';

const allHalf = (o: Sequent): Valuation => new Map(objectAtoms(o).map((a) => [a, 1]));
const level = (l: SemLogic, o: Sequent) => atLevel(l.std, objectLevel(o));
const sameAsCL = (l: SemLogic, o: Sequent): boolean => check(l, o).valid === check(CL, o).valid;

// ---------------------------------------------------------------- level 0

describe('SEM: inferences (level 0)', () => {
  fact('SEM-H-01', 'PD23 Hecho 3.1.7, p. 32: TS has no valid inference (no value constants)', () => {
    const ts = basic('ts');
    for (const t of ['p ⇒ p', '⇒ p ∨ ¬p', 'p, ¬p ⇒ q', 'p ∧ q ⇒ p', '⇒', 'p ⇒']) {
      expect(isValid(ts, t), t).toBe(false);
    }
    fc.assert(
      fc.property(inferenceArb(), (s) => {
        expect(check(ts, s).valid).toBe(false);
        if (s.fmt === 'two') expect(satisfies(allHalf(s), s, level(ts, s))).toBe(false);
      }),
      FC,
    );
  });

  fact('SEM-H-02', 'PD23 Hecho 3.1.5, p. 32: TS is not reflexive (v(p) = ½)', () => {
    const r = check(basic('ts'), obj(basic('ts'), 'p ⇒ p'));
    expect(r.valid).toBe(false);
    if (!r.valid && r.counterexample.kind === 'valuation') {
      expect(r.counterexample.v).toEqual(val({ p: '½' }));
    }
  });

  fact('SEM-H-04', 'PD23 p. 31: ST is reflexive', () => {
    const st = basic('st');
    expect(isValid(st, 'p ⇒ p')).toBe(true);
    fc.assert(
      fc.property(formulaArb(2), (f) => check(st, two('set', [f], [f])).valid),
      FC,
    );
  });

  fact('SEM-H-03', 'PD23 Hecho 3.1.8, p. 32 (p. 33, p. 80 n. 2): ST and CL validate the same inferences', () => {
    const st = basic('st');
    fc.assert(
      fc.property(inferenceArb(), (s) => check(st, s).valid === check(CL, s).valid),
      FC,
    );
    // ⊤ and ⊥ do not change this (only a constant for ½ does, p. 33)
    const stc = basic('st', '+⊤⊥');
    fc.assert(
      fc.property(inferenceArb(false, true), (s) => check(stc, s).valid === check(CL, s).valid),
      FC,
    );
  });

  fact('SEM-H-06', 'PD23 pp. 64-65 (Ferguson-Szmuc 2021): the weak level-0 logics', () => {
    const stw = basic('st', 'w');
    const tsw = basic('ts', 'w');
    const k3w = basic('k3', 'w');
    const lpw = basic('lp', 'w');
    // STw validates every CL-valid inference
    fc.assert(
      fc.property(inferenceArb(), (s) => !check(CL, s).valid || check(stw, s).valid),
      FC,
    );
    // TSw: no valid inference and not reflexive
    fc.assert(fc.property(inferenceArb(), (s) => !check(tsw, s).valid), FC);
    expect(isValid(tsw, 'p ⇒ p')).toBe(false);
    // K3w: no valid sentence (without constants)
    fc.assert(
      fc.property(formulaArb(2), (f) => !check(k3w, two('set', [], [f])).valid),
      FC,
    );
    // LPw: every CL-valid sentence, but no Explosion and no Modus Ponens
    fc.assert(
      fc.property(formulaArb(2), (f) => {
        const s = two('set', [], [f]);
        return !check(CL, s).valid || check(lpw, s).valid;
      }),
      FC,
    );
    expect(isValid(lpw, 'p, ¬p ⇒ q')).toBe(false);
    expect(isValid(lpw, 'p, p ⊃ q ⇒ q')).toBe(false);
  });
});

// ---------------------------------------------------------------- level 1: instances

describe('SEM: instances of Cut and the structural schemas (annex T0, A.3)', () => {
  // `v` is a counter-model of the object iff it does not satisfy it
  const counter = (l: SemLogic, text: string, v: Valuation): boolean => !satisfiedBy(l, text, v);

  fact('SEM-H-09', 'PD23 Hecho 3.2.10, p. 39 (annex A.3): Cut is invalid in LP/K3, v(q) = ½', () => {
    const t = '[⇒ q, ¬q ; q ⇒ q] ⇒₁ [⇒ q, ¬q]';
    const l = mixed('lp', 'k3');
    expect(isValid(l, t)).toBe(false);
    expect(counter(l, t, val({ q: '½' }))).toBe(true);
    // the premises are LP-satisfied and the conclusion is not K3-satisfied
    expect(checkSchema(l, reg.schemas().find((s) => s.id === 'cut')?.pattern ?? '').valid).toBe(false);
  });

  fact('CAL-H35', 'PD23 Hecho 3.2.10, p. 39: the same instance (calculi sheet H35)', () => {
    expect(isValid(mixed('lp', 'k3'), '[⇒ q, ¬q ; q ⇒ q] ⇒₁ [⇒ q, ¬q]')).toBe(false);
  });

  fact('SEM-H-10', 'PD23 Hecho 3.2.13, p. 41: Cut is invalid in K3/LP', () => {
    const t = '[a ⇒ q ; q ⇒ b] ⇒₁ [a ⇒ b]';
    const l = mixed('k3', 'lp');
    expect(counter(l, t, val({ a: '½', q: '½', b: '0' }))).toBe(true);
    expect(isValid(l, t)).toBe(false);
  });

  fact('SEM-H-11', 'PD23 Hecho 3.2.16, p. 41: Cut is invalid in ST/LP', () => {
    const t = '[a ⇒ q ; q ⇒ b] ⇒₁ [a ⇒ b]';
    const l = mixed('st', 'lp');
    expect(counter(l, t, val({ a: '1', q: '½', b: '0' }))).toBe(true);
    expect(isValid(l, t)).toBe(false);
  });

  fact('SEM-H-12', 'PD23 n. 4, p. 31: Cut is locally invalid in ST/ST', () => {
    const t = '[a ⇒ q ; q ⇒ b] ⇒₁ [a ⇒ b]';
    const st = basic('st'); // ST at level 0, raised to ST/ST
    expect(counter(st, t, val({ a: '1', q: '½', b: '0' }))).toBe(true);
    expect(isValid(st, t)).toBe(false);
  });

  fact('SEM-H-13', 'PD23 Figs. 3.2-3.3, Hecho 3.2.19, pp. 42-43: Cut is invalid in K3/TS, LP/TS, ST/TS, ST/K3', () => {
    const t = '[a ⇒ q ; q ⇒ b] ⇒₁ [a ⇒ b]';
    for (const x of ['k3', 'lp', 'st']) {
      expect(counter(mixed(x, 'ts'), t, val({ a: '½', q: '½', b: '½' })), `${x}/ts`).toBe(true);
    }
    expect(counter(mixed('st', 'k3'), t, val({ a: '1', q: '½', b: '0' }))).toBe(true);
  });

  fact('SEM-H-14', 'PD23 Hecho 3.2.11, pp. 39-40 (annex A.3): the structural rules fail in LP/K3', () => {
    const l = mixed('lp', 'k3');
    const rw = '[⇒ p, ¬p] ⇒₁ [⇒ p, ¬p, p ∨ ¬p]';
    const metaId = '[⇒ p, ¬p] ⇒₁ [⇒ p, ¬p]';
    const lc = '[p ⇒ q, ¬q] ⇒₁ [p ⇒ q, ¬q]'; // LC; contexts are sets, so the premise repeats the conclusion
    const le = '[p, q ⇒ r, ¬r] ⇒₁ [q, p ⇒ r, ¬r]';
    expect(counter(l, rw, val({ p: '½' }))).toBe(true);
    expect(counter(l, metaId, val({ p: '½' }))).toBe(true);
    expect(counter(l, lc, val({ p: '1', q: '½' }))).toBe(true);
    expect(counter(l, le, val({ p: '1', q: '1', r: '½' }))).toBe(true);
    for (const t of [rw, metaId, lc, le]) expect(isValid(l, t), t).toBe(false);
  });

  fact('SEM-H-15', 'PD23 Hecho 3.2.14, p. 41: Meta-Identity fails in K3/LP, v(p) = ½, v(q) = 0', () => {
    const t = '[p ⇒ q] ⇒₁ [p ⇒ q]';
    expect(counter(mixed('k3', 'lp'), t, val({ p: '½', q: '0' }))).toBe(true);
    expect(isValid(mixed('k3', 'lp'), t)).toBe(false);
  });

  fact('SEM-H-16', 'PD23 Hecho 3.2.17, p. 42: Meta-Identity fails in ST/LP, v(p) = ½, v(q) = 0', () => {
    const t = '[p ⇒ q] ⇒₁ [p ⇒ q]';
    expect(counter(mixed('st', 'lp'), t, val({ p: '½', q: '0' }))).toBe(true);
    expect(isValid(mixed('st', 'lp'), t)).toBe(false);
  });

  fact('SEM-H-17', 'PD23 notes 19-20, p. 41; Hecho 3.2.19, p. 42: Identity (⇒₁ φ ⇒ φ)', () => {
    const t = '[] ⇒₁ [p ⇒ p]';
    for (const [x, y] of [['k3', 'lp'], ['lp', 'k3'], ['st', 'lp'], ['st', 'k3']] as const) {
      expect(isValid(mixed(x, y), t), `${x}/${y}`).toBe(true);
    }
    for (const x of ['st', 'lp', 'k3']) {
      const l = mixed(x, 'ts');
      expect(isValid(l, t), `${x}/ts`).toBe(false);
      expect(counter(l, t, val({ p: '½' }))).toBe(true);
    }
  });

  fact('SEM-H-19', 'PD23 pp. 44-45 (annex A.4): metainferences CL-valid and invalid in TS/LP, TS/K3, LP/ST, K3/ST', () => {
    const cases: [SemLogic, string, Valuation][] = [
      [mixed('ts', 'lp'), '[] ⇒₁ [p, p ⊃ q ⇒ q]', val({ p: '½', q: '0' })],
      [mixed('ts', 'k3'), '[] ⇒₁ [⇒ p ⊃ p]', val({ p: '½' })],
      [mixed('lp', 'st'), '[⇒ p ∧ ¬p] ⇒₁ [q ⇒ r]', val({ p: '½', q: '1', r: '0' })],
      [mixed('k3', 'st'), '[¬(p ∧ ¬p) ⇒] ⇒₁ [q ⇒ r]', val({ p: '½', q: '1', r: '0' })],
    ];
    for (const [l, t, v] of cases) {
      expect(check(CL, obj(CL, t)).valid, `CL: ${t}`).toBe(true);
      expect(isValid(l, t), `${l.id}: ${t}`).toBe(false);
      expect(counter(l, t, v), `${l.id}: ${t}`).toBe(true);
    }
  });

  fact('SEM-H-38', 'PD23 Hecho 10.4.4, p. 124 (annex A.4): Meta-Simplification is invalid in LPw/LP', () => {
    const t = '[⇒ p ∧ q] ⇒₁ [⇒ p]';
    const l = mixed('lpw', 'lp');
    expect(isValid(l, t)).toBe(false);
    expect(counter(l, t, val({ p: '0', q: '½' }))).toBe(true);
  });
});

// ---------------------------------------------------------------- level 1: tables and collapse

// order of the columns of PD23 Figs. 3.2-3.3: TS/ST ST/TS K3/LP LP/K3 LP/ST LP/TS K3/ST K3/TS ST/LP ST/K3 TS/LP TS/K3
const COLUMNS = ['ts/st', 'st/ts', 'k3/lp', 'lp/k3', 'lp/st', 'lp/ts', 'k3/st', 'k3/ts', 'st/lp', 'st/k3', 'ts/lp', 'ts/k3'] as const;
const Y = true;
const N = false;
const TABLE: Readonly<Record<string, readonly boolean[]>> = {
  cut: [Y, N, N, N, Y, N, Y, N, N, N, Y, Y],
  identity: [Y, N, Y, Y, Y, N, Y, N, Y, Y, Y, Y],
  'meta-identity': [Y, N, N, N, Y, N, Y, N, N, N, Y, Y],
  weakening: [Y, N, N, N, Y, N, Y, N, N, N, Y, Y],
  contraction: [Y, N, N, N, Y, N, Y, N, N, N, Y, Y],
  exchange: [Y, N, N, N, Y, N, Y, N, N, N, Y, Y],
};

function schemaValid(l: SemLogic, group: string, scope: 'all' | 'atomic' = 'all'): boolean {
  const entries = reg.schemas().filter((s) => s.group === group);
  expect(entries.length, group).toBeGreaterThan(0);
  return entries.every((e) => checkSchema(l, e.pattern, { scope }).valid);
}

describe('SEM: structural table of the twelve impure logics', () => {
  for (const [group, row] of Object.entries(TABLE)) {
    COLUMNS.forEach((col, i) => {
      const [x, y] = col.split('/') as [string, string];
      fact(`SEM-H-18 ${group} ${col}`, 'PD23 Figs. 3.2-3.3, pp. 42-43; Hecho 3.2.20', () => {
        expect(schemaValid(mixed(x, y), group)).toBe(row[i]);
      });
    });
  }

  fact('SEM-H-20', 'PD23 Hechos 10.4.1-10.4.3, p. 124: TS/LP is fully structural; ST/LP only has Identity; Cut fails in K3/LP', () => {
    for (const g of Object.keys(TABLE)) expect(schemaValid(mixed('ts', 'lp'), g), g).toBe(true);
    for (const g of Object.keys(TABLE)) expect(schemaValid(mixed('st', 'lp'), g), g).toBe(g === 'identity');
    expect(schemaValid(mixed('k3', 'lp'), 'cut')).toBe(false);
  });

  fact('SEM-H-33', 'PD23 Hecho 5.2.3, Figs. 5.2-5.3, pp. 66-67: the weak table equals the strong one', () => {
    for (const [group, row] of Object.entries(TABLE)) {
      COLUMNS.forEach((col, i) => {
        const [x, y] = col.split('/') as [string, string];
        expect(schemaValid(mixed(`${x}w`, `${y}w`), group), `${col}w ${group}`).toBe(row[i]);
      });
    }
  });

  // Facts 6.4-6.5 hold over instances made of propositional letters (atomic reading); with logical
  // vocabulary the hybrids differ (own counter-example in tests/derived, SEM-H-36-vocabulary).
  fact('SEM-H-36', 'PD23 Hechos 6.4-6.5, lectura atómica, ficha D16: Xw/Y and X/Yw have the structural properties of X/Y (X != Y)', () => {
    for (const [group, row] of Object.entries(TABLE)) {
      COLUMNS.forEach((col, i) => {
        const [x, y] = col.split('/') as [string, string];
        if (x === y) return;
        expect(schemaValid(mixed(`${x}w`, y), group, 'atomic'), `${x}w/${y} ${group}`).toBe(row[i]);
        expect(schemaValid(mixed(x, `${y}w`), group, 'atomic'), `${x}/${y}w ${group}`).toBe(row[i]);
      });
    }
  });
});

describe('SEM: collapse onto CL and vacuity at level 1', () => {
  fact('SEM-H-07', 'PD23 Teor. 3.2.6, p. 37: CL and TS/ST validate the same metainferences of level 1', () => {
    const l = mixed('ts', 'st');
    fc.assert(fc.property(objectArb(1), (o) => sameAsCL(l, o)), FC);
  });

  fact('SEM-H-08', 'PD23 Hecho 3.2.8, p. 38: ST/TS validates no metainference of level 1 (v = ½)', () => {
    const l = mixed('st', 'ts');
    fc.assert(
      fc.property(objectArb(1, true), (o) => {
        expect(check(l, o).valid).toBe(false);
        expect(satisfies(allHalf(o), o, level(l, o))).toBe(false);
      }),
      FC,
    );
  });

  fact('SEM-H-31', 'PD23 Hecho 5.2.1, p. 65: TSw/STw and CL validate the same metainferences of level 1', () => {
    const l = mixed('tsw', 'stw');
    fc.assert(fc.property(objectArb(1), (o) => sameAsCL(l, o)), FC);
  });

  fact('SEM-H-32', 'PD23 Hecho 5.2.2, p. 66: STw/TSw validates no metainference of level 1', () => {
    const l = mixed('stw', 'tsw');
    fc.assert(fc.property(objectArb(1, true), (o) => !check(l, o).valid), FC);
  });

  fact('SEM-H-35', 'PD23 Teors. 6.2-6.3, pp. 72-73: TS/STw and TSw/ST collapse onto CL at level 1', () => {
    for (const l of [mixed('ts', 'stw'), mixed('tsw', 'st')]) {
      fc.assert(fc.property(objectArb(1), (o) => sameAsCL(l, o)), FC);
    }
  });
});

// ---------------------------------------------------------------- hierarchies

/** Meta-Cut_n of the annex (level n+1) with every context empty: `[Pn1 ; Pn2] ⇒_{n+1} [Cn]`. */
export function metaCut(n: number): string {
  let p1 = 'a ⇒ q';
  let p2 = 'q ⇒ b';
  let c = 'a ⇒ b';
  for (let i = 1; i <= n; i++) {
    p1 = `[] ⇒${sub(i)} [${p1}]`;
    p2 = `[] ⇒${sub(i)} [${p2}]`;
    c = `[] ⇒${sub(i)} [${c}]`;
  }
  return `[${p1} ; ${p2}] ⇒${sub(n + 1)} [${c}]`;
}
const sub = (n: number): string => [...String(n)].map((d) => '₀₁₂₃₄₅₆₇₈₉'.charAt(Number(d))).join('');
const CUT_CM = val({ a: '1', q: '½', b: '0' });

describe('SEM: ST and TS hierarchies', () => {
  fact('SEM-H-21', 'PD23 Teor. 4.1.2, p. 49: CL and ST_2 validate the same metainferences of level 2', () => {
    fc.assert(fc.property(objectArb(2), (o) => sameAsCL(hier('st', 2), o)), { ...FC, numRuns: 60 });
  });

  fact('SEM-H-22', 'PD23 Teor. 4.1.7, p. 52: CL and ST_n validate the same metainferences of level n (n = 1-3)', () => {
    for (const n of [1, 2, 3]) {
      fc.assert(fc.property(objectArb(n), (o) => sameAsCL(hier('st', n), o)), { ...FC, numRuns: 40 });
    }
  });

  fact('SEM-H-23', 'PD23 p. 48 (annex A.2): Meta-Cut is invalid in TS/ST (level 2), v = (1, ½, 0)', () => {
    const l = mixed('ts', 'st');
    const t = metaCut(1);
    expect(isValid(l, t)).toBe(false);
    expect(satisfiedBy(l, t, CUT_CM)).toBe(false);
  });

  fact('SEM-H-24', 'PD23 p. 51: Meta-Meta-Cut is invalid in ST_2 (level 3)', () => {
    const l = hier('st', 2);
    const t = metaCut(2);
    expect(isValid(l, t)).toBe(false);
    expect(satisfiedBy(l, t, CUT_CM)).toBe(false);
  });

  fact('SEM-H-25', 'PD23 Teor. 4.1.8, p. 53: ST_n invalidates Meta-Cut_n (level n+1), n = 1-3', () => {
    for (const n of [1, 2, 3]) {
      const l = hier('st', n);
      const t = metaCut(n);
      expect(objectLevel(obj(l, t)), `level of Meta-Cut_${n}`).toBe(n + 1);
      expect(isValid(l, t), `ST_${n}`).toBe(false);
      expect(satisfiedBy(l, t, CUT_CM), `ST_${n} counter-model`).toBe(false);
    }
  });

  fact('SEM-H-26', 'PD23 Teor. 4.1.10, p. 54: ST_ω recovers every CL-valid metainference (levels 1-3)', () => {
    const w = hier('st', 'omega');
    for (const n of [1, 2, 3]) {
      fc.assert(fc.property(objectArb(n), (o) => sameAsCL(w, o)), { ...FC, numRuns: 40 });
    }
  });

  fact('SEM-H-27', 'PD23 Hechos 4.2.2-4.2.3, pp. 55-56: TS_n validates no metainference of level n; v = ½ refutes them and satisfies them in ST_n (n = 1-3)', () => {
    for (const n of [1, 2, 3]) {
      const ts = hier('ts', n);
      const st = hier('st', n);
      fc.assert(
        fc.property(objectArb(n, true), (o) => {
          expect(check(ts, o).valid).toBe(false);
          expect(satisfies(allHalf(o), o, level(ts, o))).toBe(false);
          expect(satisfies(allHalf(o), o, level(st, o))).toBe(true);
        }),
        { ...FC, numRuns: 40 },
      );
    }
  });

  fact('SEM-H-28', 'PD23 p. 56: TS_n validates Meta-Identity of level n+1 but is not trivial there (n = 1, 2)', () => {
    for (const n of [1, 2]) {
      const l = hier('ts', n);
      const wrap = (inner: string): string => {
        let s = inner;
        for (let i = 1; i <= n; i++) s = `[] ⇒${sub(i)} [${s}]`;
        return s;
      };
      const s1 = wrap('p ⇒ p');
      const s2 = wrap('q ⇒ q');
      expect(isValid(l, `[${s1}] ⇒${sub(n + 1)} [${s1}]`), `TS_${n} Meta-Id`).toBe(true);
      const t = `[${s1}] ⇒${sub(n + 1)} [${s2}]`;
      expect(isValid(l, t), `TS_${n}`).toBe(false);
      expect(satisfiedBy(l, t, val({ p: '1', q: '½' })), `TS_${n} counter-model`).toBe(false);
    }
  });

  fact('SEM-H-29', 'PD23 Hecho 4.2.5, p. 56: TS_ω is empty at every level (levels 1-3)', () => {
    const w = hier('ts', 'omega');
    for (const n of [1, 2, 3]) {
      fc.assert(fc.property(objectArb(n, true), (o) => !check(w, o).valid), { ...FC, numRuns: 40 });
    }
  });
});

describe('SEM: weak and hybrid hierarchies', () => {
  fact('SEM-H-34', 'PD23 Teors. 5.2.5, 5.2.6, 5.2.8, pp. 68-69: STw_n collapses onto CL, invalidates Meta-Cut_n; STw_ω recovers (n = 1-2)', () => {
    for (const n of [1, 2]) {
      const l = hier('stw', n);
      fc.assert(fc.property(objectArb(n), (o) => sameAsCL(l, o)), { ...FC, numRuns: 40 });
      expect(isValid(l, metaCut(n)), `STw_${n} Meta-Cut`).toBe(false);
      fc.assert(fc.property(objectArb(n), (o) => sameAsCL(hier('stw', 'omega'), o)), { ...FC, numRuns: 40 });
    }
  });

  fact('SEM-H-37', 'PD23 Teors. 6.9, 6.10, 6.12, pp. 76-77: ST^ws_n collapses onto CL, invalidates Meta-Cut_n; ST^ws_ω recovers (n = 1-2)', () => {
    for (const n of [1, 2]) {
      const l = hier('stws', n);
      fc.assert(fc.property(objectArb(n), (o) => sameAsCL(l, o)), { ...FC, numRuns: 40 });
      expect(isValid(l, metaCut(n)), `ST^ws_${n} Meta-Cut`).toBe(false);
      fc.assert(fc.property(objectArb(n), (o) => sameAsCL(hier('stws', 'omega'), o)), { ...FC, numRuns: 40 });
    }
  });
});

// ---------------------------------------------------------------- notions of validity

describe('SEM: local, global, global2 and absolutely global validity', () => {
  fact('SEM-H-39', 'PD23 Teors. 2.2.10-2.2.11, p. 19: local validity implies global validity', () => {
    for (const [x, y] of [['ts', 'st'], ['st', 'ts'], ['lp', 'k3'], ['k3', 'lp'], ['lp', 'st']] as const) {
      const l = mixed(x, y);
      for (const n of [1, 2]) {
        fc.assert(
          fc.property(objectArb(n), (o) => {
            if (check(l, o).valid) expect(check(l, o, { kind: 'global' }).valid).toBe(true);
          }),
          { ...FC, numRuns: 40 },
        );
      }
    }
  });

  fact('SEM-H-41', 'PD23 p. 80: [] ⇒₁ [⇒ p ; p ⇒] is globally valid in ST but not global2 valid', () => {
    const st = basic('st');
    const t = '[] ⇒₁ [⇒ p ; p ⇒]';
    expect(isValid(st, t, { kind: 'global' })).toBe(true);
    expect(isValid(st, t, { kind: 'global2' })).toBe(false);
    // (an extra assertion of mine, not of the book: each valuation satisfies one of the two, so it
    // is also locally valid, consistent with Teor. 2.2.10)
    expect(isValid(st, t)).toBe(true);
  });

  fact('SEM-H-42', 'PD23 Hecho 7.1.1, pp. 80-81: ST and CL coincide in global2 validity, at every level (1-2)', () => {
    for (const n of [1, 2]) {
      fc.assert(
        fc.property(objectArb(n), (o) => {
          const g2 = { kind: 'global2' } as const;
          return check(basic('st'), o, g2).valid === check(CL, o, g2).valid;
        }),
        { ...FC, numRuns: 60 },
      );
    }
  });

  fact('SEM-H-44', 'PD23 p. 81: without constants TS/ST is global2-trivial on metainferences with premises', () => {
    const l = mixed('ts', 'st');
    expect(isValid(l, '[p ⇒ p] ⇒₁ [q ⇒ r]', { kind: 'global2' })).toBe(true);
    fc.assert(
      fc.property(
        objectArb(1).filter((o) => o.fmt === 'meta' && o.premises.length > 0),
        (o) => check(l, o, { kind: 'global2' }).valid,
      ),
      FC,
    );
  });

  fact('SEM-H-45', 'PD23 p. 83 (annex A.4): global2 collapse fails above level 1 (TS/ST, LP/ST, K3/ST)', () => {
    const cases: [SemLogic, string][] = [
      [mixed('ts', 'st'), '[[p ⇒ p] ⇒₁ []] ⇒₂ []'],
      [mixed('lp', 'st'), '[[p, p ⊃ q ⇒ q] ⇒₁ []] ⇒₂ []'],
      [mixed('k3', 'st'), '[[⇒ p ∨ ¬p] ⇒₁ []] ⇒₂ []'],
    ];
    const g2 = { kind: 'global2' } as const;
    for (const [l, t] of cases) {
      expect(check(CL, obj(CL, t), g2).valid, `CL: ${t}`).toBe(true);
      expect(check(l, obj(l, t), g2).valid, `${l.id}: ${t}`).toBe(false);
    }
  });

  fact('SEM-H-46', 'PD23 Def. 7.2.1, Hecho 7.2.2, p. 84; Hecho 2.2.15: absolutely global validity of CL and ST_n coincide (k <= 2)', () => {
    const abs = { kind: 'absGlobal', family: 'powerset' } as const;
    for (const n of [1, 2]) {
      fc.assert(
        fc.property(
          objectArb(n).filter((o) => objectAtoms(o).length <= 2),
          (o) => check(CL, o, abs).valid === check(hier('st', n), o, abs).valid,
        ),
        { ...FC, numRuns: 30 },
      );
    }
  });
});

describe('SEM: antivalidity', () => {
  fact('SEM-H-30b', 'PD23 p. 57: an inference can be invalid without being antivalid', () => {
    // p ⇒ q is CL-invalid, yet some valuation satisfies it; ⇒ p, ¬p ... is satisfied by all
    const st = basic('st');
    expect(isValid(st, 'p ⇒ q')).toBe(false);
    expect(antivalid(st, obj(st, 'p ⇒ q')).antivalid).toBe(false);
    expect(antivalid(st, obj(st, '⇒')).antivalid).toBe(true);
  });
});
