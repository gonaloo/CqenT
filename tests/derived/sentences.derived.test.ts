// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Properties of finite systems of sentences (sheet docs/fichas/sistemas-de-oraciones.md, section
// 6.3, VER-SENT-D01..D11, plus VER-RRM13-07 and VER-RRM13-10). Marks [D]: deduced by the reader,
// checked here on random systems of 2 and 3 names. If one fails, it goes back to the architect.

import fc from 'fast-check';
import { describe, expect } from 'vitest';
import {
  acceptableAssignments,
  dualSystem,
  fixedPoints,
  greatestIntrinsic,
  hasReachableCycle,
  intrinsicFixedPoints,
  isAcyclic,
  leastFixedPoint,
  leq,
  maximalFixedPoints,
  mkSystem,
  reflexiveHypotheses,
  revisionAnalysis,
  sAnd,
  sNot,
  sT,
  showValuation,
  validInRevision,
} from '../../core/semantics/sentences';
import type { JumpScheme, SentenceSystem, Valuation } from '../../core/semantics/sentences';
import { derived } from '../helpers/fact';
import { negCycle, systemArb, vset } from '../helpers/sentences';

const RUNS = { numRuns: 120 };
const SCHEMES: JumpScheme[] = ['sk', 'wk', 'sv'];

describe('Sentence systems: derived properties', () => {
  derived('VER-SENT-D01', 'Kri75 p. 705; GB93 2C.12: lfp bajo todo punto fijo', () => {
    fc.assert(
      fc.property(systemArb(3), (sys) => {
        for (const sch of SCHEMES) {
          const l = leastFixedPoint(sys, sch).valuation;
          for (const fp of fixedPoints(sys, sch)) expect(leq(l, fp)).toBe(true);
        }
      }),
      RUNS,
    );
  });

  derived('VER-SENT-D02', 'GB93 2B.10(i), p. 60: puntos fijos bivaluados = aceptables', () => {
    fc.assert(
      fc.property(systemArb(3), (sys) => {
        const acc = vset(acceptableAssignments(sys));
        for (const sch of SCHEMES) {
          const biv = fixedPoints(sys, sch).filter((v) => v.every((x) => x !== 0.5));
          expect(vset(biv)).toEqual(acc);
        }
      }),
      RUNS,
    );
  });

  derived('VER-SENT-D03 / VER-RRM13-07', 'RRM13 Teors. 27-28, Lema 26 [D]: ciclos de negaciones', () => {
    for (let n = 1; n <= 6; n++) {
      const acc = acceptableAssignments(negCycle(n));
      expect(acc).toHaveLength(n % 2 === 1 ? 0 : 2);
      for (const v of acc) expect(v.every((x, i) => x !== v[(i + 1) % n])).toBe(true);
    }
  });

  derived('VER-SENT-D04', 'GB93 2A.6, 2B.10: Kleene debil bajo el fuerte; lfp_wk <= lfp_sk <= lfp_sv', () => {
    fc.assert(
      fc.property(systemArb(3), (sys) => {
        const sk = fixedPoints(sys, 'sk');
        for (const w of fixedPoints(sys, 'wk')) expect(sk.some((s) => leq(w, s))).toBe(true);
        const lw = leastFixedPoint(sys, 'wk').valuation;
        const ls = leastFixedPoint(sys, 'sk').valuation;
        const lv = leastFixedPoint(sys, 'sv').valuation;
        expect(leq(lw, ls)).toBe(true);
        expect(leq(ls, lv)).toBe(true);
      }),
      RUNS,
    );
  });

  derived('VER-SENT-D05', 'GB93 2C.12(ii): mayor intrinseco = infimo de los maximos', () => {
    fc.assert(
      fc.property(systemArb(3), (sys) => {
        for (const sch of ['sk', 'wk'] as const) {
          const all = fixedPoints(sys, sch);
          const g = greatestIntrinsic(all);
          const ints = intrinsicFixedPoints(all);
          expect(ints.map(showValuation)).toContain(showValuation(g));
          for (const i of ints) expect(leq(i, g)).toBe(true);
          for (const m of maximalFixedPoints(all)) expect(leq(g, m)).toBe(true);
        }
      }),
      RUNS,
    );
  });

  derived('VER-SENT-D06', '[D]: lfp_wk(n) definido sii no hay ciclo alcanzable desde n', () => {
    fc.assert(
      fc.property(systemArb(3), (sys) => {
        const l = leastFixedPoint(sys, 'wk').valuation;
        sys.names.forEach((n, i) => {
          expect(l[i] !== 0.5).toBe(!hasReachableCycle(sys, n));
        });
      }),
      RUNS,
    );
  });

  derived('VER-SENT-D07', 'RRM13 Lema 9, p. 18: grafo aciclico, una unica aceptable', () => {
    fc.assert(
      fc.property(systemArb(3), (sys) => {
        fc.pre(isAcyclic(sys));
        expect(acceptableAssignments(sys)).toHaveLength(1);
      }),
      { numRuns: 400, maxSkipsPerRun: 5000 },
    );
  });

  const predicates = (sys: SentenceSystem) =>
    sys.names.flatMap((_, i) =>
      ([0, 1] as const).map((x) => (h: Valuation) => h[i] === x),
    );

  derived('VER-SENT-D08', 'GB93 5D.22: Per dentro de Rec_Gamma; Valid(S*) dentro de Valid(S#)', () => {
    fc.assert(
      fc.property(systemArb(3), (sys) => {
        const an = revisionAnalysis(sys);
        const rec = new Set(an.recurrentApprox.map(showValuation));
        for (const p of an.periodic) expect(rec.has(showValuation(p))).toBe(true);
        for (const pred of predicates(sys))
          if (validInRevision(sys, 'S*', pred).valid)
            expect(validInRevision(sys, 'S#', pred).valid).toBe(true);
      }),
      RUNS,
    );
  });

  derived('VER-SENT-D09', 'GB93 6C.1(iii), p. 219: lfp definido implica constante en Rec_Gamma', () => {
    fc.assert(
      fc.property(systemArb(3), (sys) => {
        const l = leastFixedPoint(sys, 'sk').valuation;
        const rec = revisionAnalysis(sys).recurrentApprox;
        l.forEach((x, i) => {
          if (x !== 0.5) expect(rec.every((h) => h[i] === x)).toBe(true);
        });
      }),
      RUNS,
    );
  });

  derived('VER-SENT-D10', 'GB93 n. 4 p. 147, 5D.4: R_1 = aceptables; S_0 = S# = interseccion de S_n', () => {
    fc.assert(
      fc.property(systemArb(3), (sys) => {
        expect(vset(reflexiveHypotheses(sys, 1))).toEqual(vset(acceptableAssignments(sys)));
        const bound = 1 << sys.names.length;
        for (const pred of predicates(sys)) {
          const sharp = validInRevision(sys, 'S#', pred).valid;
          expect(validInRevision(sys, { kind: 'Sn', n: 0 }, pred).valid).toBe(sharp);
          const all = Array.from({ length: bound }, (_, j) => j + 1).every(
            (n) => validInRevision(sys, { kind: 'Sn', n }, pred).valid,
          );
          expect(sharp).toBe(all);
        }
      }),
      RUNS,
    );
  });

  derived('VER-SENT-D11', 'RRM13 Defs. 5-6, p. 7: v aceptable para den sii 1 - v para el dual', () => {
    fc.assert(
      fc.property(systemArb(3), (sys) => {
        const flipped = acceptableAssignments(dualSystem(sys)).map((v) =>
          v.map((x) => (1 - x) as 0 | 1),
        );
        expect(vset(flipped)).toEqual(vset(acceptableAssignments(sys)));
      }),
      RUNS,
    );
  });

  derived('VER-RRM13-10', 'RRM13 Lema 26, pp. 28-29: #aceptables(F_G) = #nucleos(G)', () => {
    const graphArb = fc.integer({ min: 2, max: 4 }).chain((n) =>
      fc
        .array(fc.array(fc.boolean(), { minLength: n, maxLength: n }), { minLength: n, maxLength: n })
        .map((m) => ({ n, m })),
    );
    fc.assert(
      fc.property(graphArb, ({ n, m }) => {
        const succ = (x: number) => Array.from({ length: n }, (_, y) => y).filter((y) => m[x]?.[y]);
        fc.pre(Array.from({ length: n }, (_, x) => x).every((x) => succ(x).length > 0));
        const sys = mkSystem(
          Array.from({ length: n }, (_, x) => {
            const ys = succ(x);
            const first = ys[0] ?? 0;
            const f = ys.slice(1).reduce((acc, y) => sAnd(acc, sNot(sT(`v${y}`))), sNot(sT(`v${first}`)));
            return [`v${x}`, f] as const;
          }),
        );
        let kernels = 0;
        for (let mask = 0; mask < 1 << n; mask++) {
          const inK = (x: number) => ((mask >> x) & 1) === 1;
          const independent = Array.from({ length: n }, (_, x) => x).every(
            (x) => !inK(x) || succ(x).every((y) => !inK(y)),
          );
          const absorbing = Array.from({ length: n }, (_, x) => x).every(
            (x) => inK(x) || succ(x).some(inK),
          );
          if (independent && absorbing) kernels++;
        }
        expect(acceptableAssignments(sys)).toHaveLength(kernels);
      }),
      { numRuns: 200, maxSkipsPerRun: 5000 },
    );
  });
});
