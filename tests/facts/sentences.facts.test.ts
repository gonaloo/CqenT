// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Finite systems of sentences: facts of Kri75, RRM13, LZ11 and GB93 (sheet
// docs/fichas/sistemas-de-oraciones.md, sections 6.1 and 6.2). Valuations are written with
// '0', 'h' (1/2) and '1', one character per name in the order of the system.
// GB93 is cited as "GB93 (OCR)": the only copy available is a text file with OCR errors, and the
// values computed but not read are marked [D] in the sheet.

import { describe, expect, it } from 'vitest';
import { analyseSentences } from '../../core/definitions/sentences';
import type { SentenceValues } from '../../core/definitions/sentences';
import { Registry } from '../../core/definitions/registry';
import { readDefinitionTexts } from '../../loader/fs';
import { DefinitionError } from '../../core/definitions/types';
import type { TruthSchemeDoc } from '../../core/definitions/types';
import { LoadError, parseDefinitions, registryFromTexts } from '../../loader/load';
import {
  acceptableAssignments,
  acceptableKind,
  classifyNames,
  dualSystem,
  fixedPoints,
  greatestIntrinsic,
  intrinsicFixedPoints,
  jump,
  leastFixedPoint,
  leq,
  maximalFixedPoints,
  mkSystem,
  parseValuation,
  sBot,
  sNot,
  sOr,
  sT,
  sTop,
  revisionAnalysis,
  revisionClassification,
  showValuation,
  validInRevision,
} from '../../core/semantics/sentences';
import type { JumpScheme, SentenceSystem } from '../../core/semantics/sentences';
import { derived, fact, factTodo } from '../helpers/fact';
import * as S from '../helpers/sentences';
import { reg } from '../helpers/registry';
import { expected, vset } from '../helpers/sentences';

const fps = (sys: SentenceSystem, scheme: JumpScheme) => vset(fixedPoints(sys, scheme));
const lfp = (sys: SentenceSystem, scheme: JumpScheme) =>
  showValuation(leastFixedPoint(sys, scheme).valuation);
const maxs = (sys: SentenceSystem, scheme: JumpScheme) =>
  vset(maximalFixedPoints(fixedPoints(sys, scheme)));
const ints = (sys: SentenceSystem, scheme: JumpScheme) =>
  vset(intrinsicFixedPoints(fixedPoints(sys, scheme)));
const acc = (sys: SentenceSystem) => vset(acceptableAssignments(sys));
const val = parseValuation;

describe('Kri75: Kleene fuerte, puntos fijos y supervaluacion', () => {
  fact('VER-KRI75-01', 'Kri75 pp. 707-708: mentiroso, unico punto fijo, paradojica, no fundada', () => {
    expect(fps(S.mentiroso, 'sk')).toEqual(expected('h'));
    const l = classifyNames(S.mentiroso).names.get('l');
    expect(l?.paradoxical).toBe(true);
    expect(l?.grounded).toBe(false);
  });

  fact('VER-KRI75-02', 'Kri75 pp. 708-709: veraz, minimo h, maximos {0,1}, intrinseco h', () => {
    expect(fps(S.veraz, 'sk')).toEqual(expected('h', '0', '1'));
    expect(lfp(S.veraz, 'sk')).toBe('h');
    expect(maxs(S.veraz, 'sk')).toEqual(expected('0', '1'));
    expect(ints(S.veraz, 'sk')).toEqual(expected('h'));
    expect(showValuation(greatestIntrinsic(fixedPoints(S.veraz, 'sk')))).toBe('h');
  });

  fact('VER-KRI75-03', 'Kri75 pp. 703-706: el minimo se obtiene iterando y esta bajo todo punto fijo', () => {
    for (const sys of [S.veraz, S.noNo, S.gb5d16, S.gb2d1, S.kripke12(false), S.yabloTrunc3]) {
      const l = leastFixedPoint(sys, 'sk');
      expect(sys.names.length).toBeGreaterThan(0);
      for (const fp of fixedPoints(sys, 'sk')) expect(leq(l.valuation, fp)).toBe(true);
    }
  });

  fact('VER-KRI75-04', 'Kri75 p. 709 n. 26, p. 711: l v not l verdadera solo con supervaluacion', () => {
    expect(lfp(S.mentirosoTE, 'sk')).toBe('hh');
    expect(lfp(S.mentirosoTE, 'sv')).toBe('h1');
  });

  fact('VER-KRI75-05', 'Kri75 p. 708: todo punto fijo se extiende a uno maximo', () => {
    for (const sys of [S.veraz, S.noNo, S.parDeVeraces, S.verazTE, S.gb5d16, S.gb2d8, S.curryLibre]) {
      const all = fixedPoints(sys, 'sk');
      const mx = maximalFixedPoints(all);
      for (const fp of all) expect(mx.some((m) => leq(fp, m))).toBe(true);
    }
  });

  fact('VER-KRI75-06', 'Kri75 pp. 691-692: Nixon-Jones paradojico', () => {
    expect(acc(S.nixonJones)).toEqual([]);
    expect(fps(S.nixonJones, 'sk')).toEqual(expected('hh'));
  });

  fact('VER-KRI75-07', 'Kri75 p. 693: par de veraces infundado pero no paradojico', () => {
    expect(fps(S.parDeVeraces, 'sk')).toEqual(expected('hh', '00', '11'));
    const a = classifyNames(S.parDeVeraces).names.get('a');
    expect(a?.grounded).toBe(false);
    expect(a?.paradoxical).toBe(false);
  });

  fact('VER-KRI75-08', 'Kri75 p. 709: (12) infundada, con valor intrinseco', () => {
    const sys = S.kripke12(false);
    expect(fps(sys, 'sk')).toEqual(expected('hh', '10'));
    expect(lfp(sys, 'sk')).toBe('hh');
    expect(maxs(sys, 'sk')).toEqual(expected('10'));
    expect(ints(sys, 'sk')).toEqual(expected('hh', '10'));
    expect(showValuation(greatestIntrinsic(fixedPoints(sys, 'sk')))).toBe('10');
  });

  fact('VER-KRI75-09', 'Kri75 p. 709 y n. 26: P v not P con P infundada y no paradojica', () => {
    expect(fps(S.verazTE, 'sk')).toEqual(expected('hh', '01', '11'));
    expect(maxs(S.verazTE, 'sk')).toEqual(expected('01', '11'));
    expect(ints(S.verazTE, 'sk')).toEqual(expected('hh'));
    expect(showValuation(greatestIntrinsic(fixedPoints(S.verazTE, 'sk')))).toBe('hh');
    expect(fps(S.verazTE, 'sv')).toEqual(expected('h1', '01', '11'));
    expect(lfp(S.verazTE, 'sv')).toBe('h1');
  });

  fact('VER-KRI75-10', 'Kri75 p. 709: las fundadas tienen el mismo valor en todo punto fijo', () => {
    for (const sys of [S.verazTE, S.gb5d16, S.curryLibre, S.mentirosoTE, S.gb2d1, S.gb2d8]) {
      const l = leastFixedPoint(sys, 'sk').valuation;
      for (const fp of fixedPoints(sys, 'sk'))
        l.forEach((x, i) => {
          if (x !== 0.5) expect(fp[i]).toBe(x);
        });
    }
  });

  fact('VER-KRI75-11', 'Kri75 pp. 709-710; GB93 2C.12, p. 70: mayor intrinseco = infimo de los maximos', () => {
    for (const sys of [S.veraz, S.noNo, S.kripke12(false), S.verazTE, S.gb5d16, S.gb2d1]) {
      const all = fixedPoints(sys, 'sk');
      const g = greatestIntrinsic(all);
      expect(intrinsicFixedPoints(all).map(showValuation)).toContain(showValuation(g));
      for (const i of intrinsicFixedPoints(all)) expect(leq(i, g)).toBe(true);
    }
  });

  derived('VER-KRI75-12', 'Kri75 p. 706 (niveles) [D]: yablo truncado', () => {
    expect(leastFixedPoint(S.yabloTrunc3, 'sk').levels).toEqual([2, 2, 1]);
    expect(leastFixedPoint(S.yabloTrunc3, 'wk').levels[0]).toBe(3);
  });

  derived('VER-KRI75-13', 'Kri75 pp. 707-708 [D]: liar de Godel segun el predicado P', () => {
    // P satisfied only by the liar itself: the liar.
    expect(fps(S.mentiroso, 'sk')).toEqual(expected('h'));
    // P satisfied only by a grounded sentence g := top: n := not T g is grounded and false.
    const sys = mkSystem([
      ['n', sNot(sT('g'))],
      ['g', sTop],
    ]);
    const l = leastFixedPoint(sys, 'sk');
    expect(showValuation(l.valuation)).toBe('01');
    expect(l.levels[0]).toBe(2);
  });

  derived('VER-KRI75-14', 'Kri75 p. 711 [D]: variantes (a), (b), (c) sobre (12)', () => {
    const sys = S.kripke12(true);
    expect(lfp(sys, 'sv')).toBe('hh');
    expect(lfp(sys, 'sv-b')).toBe('hh');
    expect(lfp(sys, 'sv-c')).toBe('10');
  });
});

describe('RRM13: asignaciones aceptables', () => {
  fact('VER-RRM13-01', 'RRM13 Def. 2 y ej., p. 6: el mentiroso es paradojico', () => {
    expect(acc(S.mentiroso)).toEqual([]);
    expect(acceptableKind(S.mentiroso)).toBe('paradoxical');
  });

  fact('VER-RRM13-02', 'RRM13 p. 7: el veraz es hipodoxico (dos aceptables)', () => {
    expect(acc(S.veraz)).toEqual(expected('0', '1'));
    expect(acceptableKind(S.veraz)).toBe('hypodoxical');
  });

  factTodo('VER-RRM13-03', 'RRM13 pp. 6-7: Yablo sobre omega nombres (infinito)');
  derived('VER-RRM13-03 (truncado)', 'RRM13 pp. 6-7 [D]: Yablo truncado tiene una unica aceptable 001', () => {
    expect(acc(S.yabloTrunc3)).toEqual(expected('001'));
  });

  fact('VER-RRM13-04', 'RRM13 p. 8: Jourdain y su dual son paradojicos', () => {
    expect(acceptableKind(S.jourdain)).toBe('paradoxical');
    expect(acceptableKind(dualSystem(S.jourdain))).toBe('paradoxical');
  });

  fact('VER-RRM13-05', 'RRM13 p. 11: Curry A := not A v B con B := bottom es paradojico', () => {
    const sys = S.curry(0);
    expect(acceptableKind(sys)).toBe('paradoxical');
    const asNames = mkSystem([
      ['A', sOr(sNot(sT('A')), sT('B'))],
      ['B', sBot],
    ]);
    expect(acceptableKind(asNames)).toBe('paradoxical');
  });

  derived('VER-RRM13-06', 'RRM13 Teor. 28 con C2; LZ11 p. 473 [D]: no-no tiene 01 y 10', () => {
    expect(acc(S.noNo)).toEqual(expected('01', '10'));
    expect(acceptableKind(S.noNo)).toBe('hypodoxical');
  });

  derived('VER-RRM13-07', 'RRM13 Lema 26, Teors. 27-28, pp. 28-29 [D]: ciclos de negaciones', () => {
    for (const n of [1, 2, 3, 4, 5, 6]) {
      const found = acc(S.negCycle(n));
      if (n % 2 === 1) expect(found).toEqual([]);
      else {
        const alt = Array.from({ length: n }, (_, i) => String(i % 2)).join('');
        const alt2 = Array.from({ length: n }, (_, i) => String((i + 1) % 2)).join('');
        expect(found).toEqual(expected(alt, alt2));
      }
    }
  });

  derived('VER-RRM13-11', 'RRM13 Lema 10, p. 19 [D]: un ciclo no fuerza paradoja (Curry con B = 1)', () => {
    expect(acceptableKind(S.curry(1))).toBe('determined');
    expect(acc(S.curry(1))).toEqual(expected('1'));
  });
});

describe('LZ11: no-no y Curry', () => {
  fact('VER-LZ11-01', 'LZ11 p. 473: no-no tiene exactamente (1,0) y (0,1)', () => {
    expect(acc(S.noNo)).toEqual(expected('10', '01'));
    expect(acceptableKind(S.noNo)).toBe('hypodoxical');
  });

  fact('VER-LZ11-02', 'LZ11 n. 1, p. 472: Curry con B libre tiene solo c = 1, b = 1', () => {
    expect(acc(S.curryLibre)).toEqual(expected('11'));
    expect(acc(S.curry(0))).toEqual([]);
    expect(acc(S.curry(1))).toEqual(expected('1'));
  });

  fact('VER-LZ11-03', 'LZ11 n. 1, pp. 472-473: el veraz tiene dos asignaciones', () => {
    expect(acc(S.veraz)).toHaveLength(2);
  });

  factTodo('VER-LZ11-04', 'LZ11 pp. 473-474: par (1), (2) con corta/larga (tratamiento informal)');

  derived('VER-LZ11-05', 'LZ11 p. 475 [D]: fichas (A) y (B)', () => {
    const sys = mkSystem([
      ['A', sNot(sT('A'))],
      ['B', sNot(sT('A'))],
    ]);
    expect(acc(sys)).toEqual([]);
    expect(fps(sys, 'sk')).toEqual(expected('hh'));
  });
});

describe('Tabla 6.1: puntos fijos de Kleene fuerte, debil y supervaluacion', () => {
  const rows: [string, SentenceSystem, string[], string[], string[]][] = [
    ['par-de-mentirosos', S.jourdain, [], expected('hh'), expected('hh')],
    ['no-no', S.noNo, expected('01', '10'), expected('hh', '01', '10'), expected('hh', '01', '10')],
    ['par-de-veraces', S.parDeVeraces, expected('00', '11'), expected('hh', '00', '11'), expected('hh', '00', '11')],
    ['ciclo-3', S.negCycle(3), [], expected('hhh'), expected('hhh')],
    ['ciclo-4', S.negCycle(4), expected('0101', '1010'), expected('hhhh', '0101', '1010'), expected('hhhh', '0101', '1010')],
    ['curry(B=1)', S.curry(1), expected('1'), expected('1'), expected('1')],
    ['curry(p=0)', S.curryContingente(0), expected('0'), expected('0'), expected('0')],
    ['curry(p=1)', S.curryContingente(1), [], expected('h'), expected('h')],
    ['mentiroso-iterado', S.mentirosoIterado, [], expected('h'), expected('h')],
    ['gb-5d16', S.gb5d16, [], expected('0hh0', 'hhh0', '1h10'), expected('0hh0', 'hhh0', '1h10')],
    ['gb-5a3(Fb=0)', S.gb5a3(0), expected('10'), expected('10'), expected('10')],
    ['gb-5a3(Fb=1)', S.gb5a3(1), [], expected('1h'), expected('1h')],
    ['gb-2d1', S.gb2d1, [], expected('hh', 'h0'), expected('hh', 'h0')],
    ['gb-2d8', S.gb2d8, [], expected('hh', 'h0', 'h1'), expected('hh', 'h0', 'h1')],
    ['gb-2d7(p=2)', S.gb2d7, [], expected('hhh', 'h1h', 'h11'), expected('h11')],
    ['yablo-trunc-3', S.yabloTrunc3, expected('001'), expected('001'), expected('001')],
  ];
  for (const [name, sys, a, sk, sv] of rows)
    fact(`VER-GB93-18 / tabla 6.1: ${name}`, 'GB93 (OCR), Kri75, RRM13', () => {
      expect(acc(sys)).toEqual(a);
      expect(fps(sys, 'sk')).toEqual(sk);
      expect(fps(sys, 'sv')).toEqual(sv);
    });

  fact('VER-GB93-09 / tabla 6.1: Kleene debil', 'GB93 (OCR) 2A.6, 2B.10, pp. 46, 60', () => {
    expect(fps(S.curry(1), 'wk')).toEqual(expected('h', '1'));
    expect(fps(S.curryContingente(0), 'wk')).toEqual(expected('h', '0'));
    expect(fps(S.curryLibre, 'wk')).toEqual(expected('h0', 'hh', 'h1', '11'));
    expect(fps(S.gb5d16, 'wk')).toEqual(expected('0hh0', 'hhh0', '1hh0', '1h10'));
    expect(fps(S.gb5a3(0), 'wk')).toEqual(expected('10', '1h'));
    expect(fps(S.gb2d1, 'wk')).toEqual(expected('hh'));
    expect(lfp(S.curry(1), 'wk')).toBe('h');
    expect(lfp(S.curry(1), 'sv')).toBe('1');
  });

  fact('VER-KRI75 / tabla 6.1: curry libre, 2d1, 2d8', 'GB93 (OCR) 2D.1, 2D.8, pp. 73-79', () => {
    expect(fps(S.curryLibre, 'sk')).toEqual(expected('h0', 'hh', '11'));
    expect(maxs(S.curryLibre, 'sk')).toEqual(expected('h0', '11'));
    expect(ints(S.curryLibre, 'sk')).toEqual(expected('hh'));
    expect(maxs(S.gb2d1, 'sk')).toEqual(expected('h0'));
    expect(ints(S.gb2d1, 'sk')).toEqual(expected('hh', 'h0'));
    expect(maxs(S.gb2d8, 'sk')).toEqual(expected('h0', 'h1'));
    expect(ints(S.gb2d8, 'sk')).toEqual(expected('hh'));
  });

  fact('VER-KRI75 / tabla 6.1: verazTE y mentirosoTE', 'Kri75 p. 709 n. 26, p. 711', () => {
    expect(fps(S.mentirosoTE, 'sk')).toEqual(expected('hh'));
    expect(lfp(S.mentirosoTE, 'sv')).toBe('h1');
    expect(fps(S.kripke12(false), 'sv')).toEqual(expected('hh', '10'));
  });
});

describe('GB93 (OCR): revision y esquemas', () => {
  fact('VER-GB93-01', 'GB93 (OCR) 5A.3, pp. 147-148: S_n, S# y S* sobre el ejemplo', () => {
    const fb0 = S.gb5a3(0);
    const fb1 = S.gb5a3(1);
    const ga = (h: readonly number[]) => h[0] === 1;
    const notGb = (h: readonly number[]) => h[1] === 0;
    const theories = [
      { kind: 'Sn', n: 0 },
      { kind: 'Sn', n: 1 },
      { kind: 'Sn', n: 2 },
      { kind: 'Sn', n: 3 },
      'S#',
      'S*',
    ] as const;
    for (const t of theories) {
      expect(validInRevision(fb0, t, ga).valid).toBe(true);
      expect(validInRevision(fb1, t, ga).valid).toBe(true);
      // Fb = 0: not Gb valid everywhere (Gb is false by definition)
      expect(validInRevision(fb0, t, notGb).valid).toBe(true);
    }
    // a != b -> not Gb with Fb = 1: valid for odd n (R_n empty), not for even n, S_0, S#, S*.
    expect(validInRevision(fb1, { kind: 'Sn', n: 1 }, notGb).valid).toBe(true);
    expect(validInRevision(fb1, { kind: 'Sn', n: 3 }, notGb).valid).toBe(true);
    expect(validInRevision(fb1, { kind: 'Sn', n: 2 }, notGb).valid).toBe(false);
    expect(validInRevision(fb1, { kind: 'Sn', n: 4 }, notGb).valid).toBe(false);
    expect(validInRevision(fb1, { kind: 'Sn', n: 0 }, notGb).valid).toBe(false);
    expect(validInRevision(fb1, 'S#', notGb).valid).toBe(false);
    expect(validInRevision(fb1, 'S*', notGb).valid).toBe(false);
  });

  fact('VER-GB93-02', 'GB93 (OCR) 5D.16, p. 189: clasificacion de a, b, c, d', () => {
    for (const th of ['S#', 'S*'] as const) {
      const c = revisionClassification(S.gb5d16, th);
      expect(c.get('ga')?.kind).toBe('truth-teller');
      expect(c.get('gb')?.kind).toBe('paradoxical');
      expect(c.get('gc')?.kind).toBe('mixed');
      expect(c.get('gd')).toMatchObject({ kind: 'categorical', value: 0 });
    }
    // not Gd valid in S* (5D.21); S# and S* agree on these sentences
    const notGd = (h: readonly number[]) => h[3] === 0;
    expect(validInRevision(S.gb5d16, 'S*', notGd).valid).toBe(true);
    for (let i = 0; i < 4; i++)
      for (const x of [0, 1]) {
        const p = (h: readonly number[]) => h[i] === x;
        expect(validInRevision(S.gb5d16, 'S*', p).valid).toBe(
          validInRevision(S.gb5d16, 'S#', p).valid,
        );
      }
  });

  fact('VER-GB93-03', 'GB93 (OCR) 5A.8-5A.10, pp. 149-150: referencia acilica, todo coincide', () => {
    const sys = S.yabloTrunc3;
    const a = acceptableAssignments(sys);
    expect(a).toHaveLength(1);
    const an = revisionAnalysis(sys);
    expect(vset(an.periodic)).toEqual(vset(a));
    expect(vset(an.recurrentApprox)).toEqual(vset(a));
  });

  fact('VER-GB93-04', 'GB93 (OCR) cap. 4, pp. 135-137: mentiroso oscila, veraz se asienta', () => {
    const l = revisionAnalysis(S.mentiroso);
    expect(l.cycles).toHaveLength(1);
    expect(l.cycles[0]).toHaveLength(2);
    const t = revisionAnalysis(S.veraz);
    expect(t.cycles).toHaveLength(2);
    expect(t.cycles.every((c) => c.length === 1)).toBe(true);
  });

  fact('VER-GB93-05', 'GB93 (OCR) 2B.12, p. 61: el esquema clasico no tiene punto fijo para el mentiroso', () => {
    expect(acc(S.mentiroso)).toEqual([]);
  });

  fact('VER-GB93-06', 'GB93 (OCR) 2D.1, pp. 73-74: tabla del salto fuerte', () => {
    expect(fps(S.gb2d1, 'sk')).toEqual(expected('hh', 'h0'));
    const table: [string, string][] = [
      ['hh', 'hh'], ['h1', 'hh'], ['h0', 'h0'], ['1h', '00'], ['11', '00'],
      ['10', '00'], ['0h', '1h'], ['01', '11'], ['00', '10'],
    ];
    for (const [from, to] of table)
      expect(showValuation(jump(S.gb2d1, val(from), 'sk'))).toBe(to);
  });

  fact('VER-GB93-07', 'GB93 (OCR) 2D.7, p. 77: p + 1 puntos fijos linealmente ordenados', () => {
    const all = fixedPoints(S.gb2d7, 'sk');
    expect(all).toHaveLength(3);
    const [x, y, z] = [...all].sort((p, q) => p.filter((v) => v !== 0.5).length - q.filter((v) => v !== 0.5).length);
    expect(x && y && leq(x, y)).toBe(true);
    expect(y && z && leq(y, z)).toBe(true);
  });

  fact('VER-GB93-08', 'GB93 (OCR) 2D.8, pp. 78-79: tres puntos fijos, un solo intrinseco', () => {
    expect(fps(S.gb2d8, 'sk')).toEqual(expected('hh', 'h1', 'h0'));
    expect(ints(S.gb2d8, 'sk')).toEqual(expected('hh'));
  });

  fact('VER-GB93-10', 'GB93 (OCR) 5D.4, p. 184: S# = interseccion de los S_n', () => {
    for (const sys of [S.gb5d16, S.noNo, S.gb15, S.negCycle(3)]) {
      const per = revisionAnalysis(sys).periodic;
      for (let i = 0; i < sys.names.length; i++)
        for (const x of [0, 1]) {
          const p = (h: readonly number[]) => h[i] === x;
          const inSharp = validInRevision(sys, 'S#', p).valid;
          const inAll = Array.from({ length: 1 << sys.names.length }, (_, j) => j + 1).every(
            (n) => validInRevision(sys, { kind: 'Sn', n }, p).valid,
          );
          expect(inSharp).toBe(inAll);
          expect(inSharp).toBe(per.every(p));
        }
    }
  });

  fact('VER-GB93-11', 'GB93 (OCR) 5D.22, pp. 191-192: Valid(S*) en Valid(S#) en Valid(S_n)', () => {
    for (const sys of [S.gb5d16, S.noNo, S.gb15, S.kripke12(false), S.mentirosoTE, S.gb2d7]) {
      for (let i = 0; i < sys.names.length; i++)
        for (const x of [0, 1]) {
          const p = (h: readonly number[]) => h[i] === x;
          const star = validInRevision(sys, 'S*', p).valid;
          const sharp = validInRevision(sys, 'S#', p).valid;
          if (star) expect(sharp).toBe(true);
          if (sharp) for (const n of [1, 2, 3]) expect(validInRevision(sys, { kind: 'Sn', n }, p).valid).toBe(true);
        }
    }
  });

  fact('VER-GB93-12', 'GB93 (OCR) 5D.11, p. 187: Rec no vacio', () => {
    for (const sys of [S.mentiroso, S.gb5d16, S.noNo, S.gb15])
      expect(revisionAnalysis(sys).recurrentApprox.length).toBeGreaterThan(0);
  });

  fact('VER-GB93-13', 'GB93 (OCR) 6C.1(iii), p. 219: fundada en Kripke implica categorica', () => {
    for (const sys of [S.mentirosoTE, S.verazTE, S.gb5d16, S.curry(1), S.gb2d1, S.yabloTrunc3]) {
      const l = leastFixedPoint(sys, 'sk').valuation;
      const rec = revisionAnalysis(sys).recurrentApprox;
      l.forEach((x, i) => {
        if (x !== 0.5) expect(rec.every((h) => h[i] === x)).toBe(true);
      });
    }
  });

  fact('VER-GB93-14', 'GB93 (OCR) n. 4, p. 147: R_1 son las aceptables; R_n vacio valida todo', () => {
    const sys = S.mentiroso;
    expect(validInRevision(sys, { kind: 'Sn', n: 1 }, () => false).valid).toBe(true);
    expect(validInRevision(sys, { kind: 'Sn', n: 3 }, () => false).valid).toBe(true);
    expect(validInRevision(sys, { kind: 'Sn', n: 2 }, () => false).valid).toBe(false);
  });

  derived('VER-GB93-15', 'GB93 (OCR) 5C.3(ii), 5C.13, 5D.20 [D]: S* estrictamente dentro de S#', () => {
    const iff = (h: readonly number[]) => h[1] === 1 - (h[0] ?? 0); // T b <-> not T l
    expect(validInRevision(S.gb15, 'S#', iff).valid).toBe(true);
    expect(validInRevision(S.gb15, { kind: 'Sn', n: 2 }, iff).valid).toBe(true);
    const star = validInRevision(S.gb15, 'S*', iff);
    expect(star).toEqual({ valid: false, exact: true });
    const an = revisionAnalysis(S.gb15);
    expect(vset(an.recurrentApprox)).toContain('00');
    expect(an.approxEqualsPeriodic).toBe(false);
  });

  fact('VER-GB93-16', 'GB93 (OCR) n. 38, p. 100: tipo veraz bajo kappa', () => {
    const tt = (sys: SentenceSystem, n: string) => classifyNames(sys).names.get(n)?.truthTeller;
    expect(tt(S.veraz, 't')).toBe(true);
    expect(tt(S.noNo, 'a')).toBe(true);
    expect(tt(S.parDeVeraces, 'a')).toBe(true);
    expect(tt(S.negCycle(4), 'v0')).toBe(true);
    expect(tt(S.gb2d8, 'b')).toBe(true);
    expect(tt(S.gb5d16, 'ga')).toBe(true);
    expect(tt(S.gb5d16, 'gc')).toBe(false);
    expect(tt(S.kripke12(false), 'n')).toBe(false);
    expect(tt(S.gb2d1, 'b')).toBe(false);
  });

  fact('VER-GB93-17', 'GB93 (OCR) ec. (9), pp. 116-117: veraz, mentiroso o determinado', () => {
    expect(classifyNames(S.gbDef9(1, 0)).names.get('g')?.truthTeller).toBe(true);
    expect(classifyNames(S.gbDef9(0, 1)).names.get('g')?.paradoxical).toBe(true);
    expect(acc(S.gbDef9(1, 1))).toEqual(expected('1'));
    expect(acc(S.gbDef9(0, 0))).toEqual(expected('0'));
    expect(acc(S.gbDef9(1, 0))).toEqual(expected('0', '1'));
    expect(acc(S.gbDef9(0, 1))).toEqual([]);
  });

  fact('VER-GB93-18', 'GB93 (OCR) 5D.15, Tabla 5.1 [D]: columna Rev por nombre', () => {
    type K = 'paradoxical' | 'truth-teller' | 'mixed' | 'categorical';
    const cases: [string, SentenceSystem, [string, K, (0 | 1)?][]][] = [
      ['mentiroso', S.mentiroso, [['l', 'paradoxical']]],
      ['veraz', S.veraz, [['t', 'truth-teller']]],
      ['jourdain', S.jourdain, [['m', 'paradoxical'], ['n', 'paradoxical']]],
      ['nixon-jones', S.nixonJones, [['n1', 'paradoxical'], ['j', 'paradoxical']]],
      ['no-no', S.noNo, [['a', 'mixed'], ['b', 'mixed']]],
      ['par-de-veraces', S.parDeVeraces, [['a', 'mixed'], ['b', 'mixed']]],
      ['ciclo-3', S.negCycle(3), [['v0', 'paradoxical'], ['v1', 'paradoxical'], ['v2', 'paradoxical']]],
      ['ciclo-4', S.negCycle(4), [['v0', 'mixed'], ['v3', 'mixed']]],
      ['curry(1)', S.curry(1), [['c', 'categorical', 1]]],
      ['curry(0)', S.curry(0), [['c', 'paradoxical']]],
      ['curry-cont(1)', S.curryContingente(1), [['n', 'paradoxical']]],
      ['curry-cont(0)', S.curryContingente(0), [['n', 'categorical', 0]]],
      ['mentiroso-iterado', S.mentirosoIterado, [['i', 'paradoxical']]],
      ['kripke-12', S.kripke12(false), [['n', 'categorical', 1]]],
      ['mentiroso-TE', S.mentirosoTE, [['l', 'paradoxical'], ['s', 'categorical', 1]]],
      ['veraz-TE', S.verazTE, [['p', 'truth-teller'], ['q', 'categorical', 1]]],
      ['gb-5d16', S.gb5d16, [['ga', 'truth-teller'], ['gb', 'paradoxical'], ['gc', 'mixed'], ['gd', 'categorical', 0]]],
      ['gb-5a3(0)', S.gb5a3(0), [['ga', 'categorical', 1], ['gb', 'categorical', 0]]],
      ['gb-5a3(1)', S.gb5a3(1), [['ga', 'categorical', 1], ['gb', 'paradoxical']]],
      ['def9(1,1)', S.gbDef9(1, 1), [['g', 'categorical', 1]]],
      ['def9(0,0)', S.gbDef9(0, 0), [['g', 'categorical', 0]]],
      ['def9(1,0)', S.gbDef9(1, 0), [['g', 'truth-teller']]],
      ['def9(0,1)', S.gbDef9(0, 1), [['g', 'paradoxical']]],
      ['gb-2d1', S.gb2d1, [['a', 'paradoxical'], ['b', 'categorical', 0]]],
      ['gb-2d8', S.gb2d8, [['a', 'paradoxical'], ['b', 'truth-teller']]],
      ['gb-2d7', S.gb2d7, [['a', 'paradoxical'], ['b1', 'categorical', 1], ['b2', 'categorical', 1]]],
      ['yablo-trunc-3', S.yabloTrunc3, [['y1', 'categorical', 0], ['y2', 'categorical', 0], ['y3', 'categorical', 1]]],
    ];
    for (const [, sys, expectations] of cases) {
      expect(revisionAnalysis(sys).approxEqualsPeriodic).toBe(true);
      for (const th of ['S#', 'S*'] as const) {
        const cl = revisionClassification(sys, th);
        for (const [name, kind, value] of expectations) {
          const got = cl.get(name);
          expect(got?.kind, `${th} ${name}`).toBe(kind);
          if (value !== undefined) expect(got).toMatchObject({ value });
        }
      }
    }
  });
});

describe('Yab85 (parte finita)', () => {
  fact('VER-YAB85-01', 'Yab85 Props. 1-2, pp. 303-304: el salto monotono se estabiliza en <= |U| pasos', () => {
    for (const sys of [S.gb5d16, S.yabloTrunc3, S.verazTE]) {
      const l = leastFixedPoint(sys, 'sk');
      for (const lv of l.levels) expect(lv === null || lv <= sys.names.length).toBe(true);
    }
  });

  fact('VER-YAB85-03', 'Yab85 p. 315: L v not L y (12) son establemente verdaderas', () => {
    const c = revisionClassification(S.mentirosoTE, 'S*');
    expect(c.get('s')).toMatchObject({ kind: 'categorical', value: 1 });
    expect(revisionClassification(S.kripke12(false), 'S*').get('n')).toMatchObject({
      kind: 'categorical',
      value: 1,
    });
  });

  factTodo('VER-YAB85-04', 'Yab85 pp. 340-341: suposicion soportable (indice infinito)');
});

// ---------------------------------------------------------------------------------------------
// P3.1b: the same systems as data. Each table of logics/names/ is read by Registry.sentenceSystem
// and each kind: truth-scheme by analyseSentences; the facts above must hold on the compiled
// documents, with the same values as the systems built in memory.
// ---------------------------------------------------------------------------------------------

const DOC = (id: string): TruthSchemeDoc => reg.truthScheme(id);
const sysOf = (id: string, values: SentenceValues = {}): SentenceSystem => reg.sentenceSystem(id, values);

/** Everything the analysis computes over a system, in a name-independent form. */
function battery(sys: SentenceSystem) {
  const kinds = (th: 'S#' | 'S*') =>
    sys.names.map((n) => {
      const l = revisionClassification(sys, th).get(n);
      return l === undefined ? null : l.kind === 'categorical' ? `c${String(l.value)}` : l.kind;
    });
  return {
    acc: acc(sys),
    kind: acceptableKind(sys),
    sk: fps(sys, 'sk'),
    wk: fps(sys, 'wk'),
    sv: fps(sys, 'sv'),
    lfp: (['sk', 'wk', 'sv'] as const).map((k) => lfp(sys, k)),
    maxs: maxs(sys, 'sk'),
    ints: ints(sys, 'sk'),
    labels: [...classifyNames(sys).names.values()].map((l) => [
      l.grounded,
      l.level,
      l.paradoxical,
      l.truthTeller,
    ]),
    sharp: kinds('S#'),
    star: kinds('S*'),
    periodic: vset(revisionAnalysis(sys).periodic),
    rec: vset(revisionAnalysis(sys).recurrentApprox),
  };
}

describe('P3.1b: los sistemas de la ficha como documentos kind: names', () => {
  const pairs: [string, SentenceSystem, string, SentenceValues?][] = [
    ['mentiroso', S.mentiroso, 'liar'],
    ['veraz', S.veraz, 'truth-teller'],
    ['par-de-mentirosos', S.jourdain, 'liar-pair'],
    ['nixon-jones', S.nixonJones, 'nixon-jones'],
    ['no-no', S.noNo, 'no-no'],
    ['par-de-veraces', S.parDeVeraces, 'truth-teller-pair'],
    ['ciclo-3', S.negCycle(3), 'cycle-3'],
    ['ciclo-4', S.negCycle(4), 'cycle-4'],
    ['curry(B=0)', S.curry(0), 'curry', { B: 0 }],
    ['curry(B=1)', S.curry(1), 'curry', { B: 1 }],
    ['curry-libre', S.curryLibre, 'curry-free'],
    ['curry-contingente(p=0)', S.curryContingente(0), 'curry-contingent', { p: 0 }],
    ['curry-contingente(p=1)', S.curryContingente(1), 'curry-contingent', { p: 1 }],
    ['mentiroso-iterado', S.mentirosoIterado, 'iterated-liar'],
    ['kripke-12', S.kripke12(true), 'kripke-12'],
    ['mentiroso-y-tercero-excluido', S.mentirosoTE, 'liar-excluded-middle'],
    ['veraz-y-tercero-excluido', S.verazTE, 'truth-teller-excluded-middle'],
    ['gb-5d16', S.gb5d16, 'gb-5d16'],
    ['gb-5a3(Fb=0)', S.gb5a3(0), 'gb-5a3', { P: 0 }],
    ['gb-5a3(Fb=1)', S.gb5a3(1), 'gb-5a3', { P: 1 }],
    ['gb-def9(1,1)', S.gbDef9(1, 1), 'gb-def9', { P: 1, Q: 1 }],
    ['gb-def9(0,0)', S.gbDef9(0, 0), 'gb-def9', { P: 0, Q: 0 }],
    ['gb-def9(1,0)', S.gbDef9(1, 0), 'gb-def9', { P: 1, Q: 0 }],
    ['gb-def9(0,1)', S.gbDef9(0, 1), 'gb-def9', { P: 0, Q: 1 }],
    ['gb-2d1', S.gb2d1, 'gb-2d1'],
    ['gb-2d8', S.gb2d8, 'gb-2d8'],
    ['gb-2d7', S.gb2d7, 'gb-2d7'],
    ['yablo-trunc-3', S.yabloTrunc3, 'yablo-3'],
    ['gb-15', S.gb15, 'gb-star-gap'],
  ];
  for (const [label, mem, id, values] of pairs)
    fact(`P3.1b / tabla 6.1 sobre el documento: ${label}`, `names '${id}' = sistema en memoria`, () => {
      const sys = sysOf(id, values);
      expect(sys.names.length).toBe(mem.names.length);
      expect(battery(sys)).toEqual(battery(mem));
    });

  fact('P3.1b / VER-KRI75-01', 'Kri75 pp. 707-708 sobre el documento: el mentiroso es paradojico, no fundado', () => {
    const l = sysOf('liar');
    const r = analyseSentences(l, DOC('kripke-all-sk'));
    expect(r.method === 'kripke-all' && vset(r.fixedPoints)).toEqual(expected('h'));
    expect(classifyNames(l).names.get('λ')).toMatchObject({ paradoxical: true, grounded: false });
  });

  fact('P3.1b / VER-KRI75-02', 'Kri75 pp. 708-709 sobre el documento: veraz, minimo h, maximos {0,1}, intrinseco h', () => {
    const t = sysOf('truth-teller');
    const all = analyseSentences(t, DOC('kripke-all-sk'));
    const least = analyseSentences(t, DOC('kripke-least-sk'));
    const max = analyseSentences(t, DOC('kripke-maximal-sk'));
    const int = analyseSentences(t, DOC('kripke-intrinsic-sk'));
    expect(all.method === 'kripke-all' && vset(all.fixedPoints)).toEqual(expected('h', '0', '1'));
    expect(least.method === 'kripke-least' && showValuation(least.valuation)).toBe('h');
    expect(max.method === 'kripke-maximal' && vset(max.maximal)).toEqual(expected('0', '1'));
    expect(int.method === 'kripke-intrinsic' && showValuation(int.greatest)).toBe('h');
  });

  fact('P3.1b / VER-KRI75-04', 'Kri75 p. 709 n. 26, p. 711 sobre el documento: l v not l solo con supervaluacion', () => {
    const sys = sysOf('liar-excluded-middle');
    const sk = analyseSentences(sys, DOC('kripke-least-sk'));
    const sv = analyseSentences(sys, DOC('supervaluation-a'));
    expect(sk.method === 'kripke-least' && showValuation(sk.valuation)).toBe('hh');
    expect(sv.method === 'supervaluation' && showValuation(sv.least)).toBe('h1');
    expect(sv.method === 'supervaluation' && sv.exact).toBe(true);
  });

  derived('P3.1b / VER-KRI75-14', 'Kri75 p. 711 [D] sobre el documento: (a), (b), (c) con neg_of', () => {
    const sys = sysOf('kripke-12');
    expect(sys.negOf).toEqual([['n', 'm']]);
    const least = (id: string) => {
      const r = analyseSentences(sys, DOC(id));
      return r.method === 'supervaluation' ? showValuation(r.least) : null;
    };
    expect(least('supervaluation-a')).toBe('hh');
    expect(least('supervaluation-b')).toBe('hh');
    expect(least('supervaluation-c')).toBe('10');
    const c = analyseSentences(sys, DOC('supervaluation-c'));
    expect(c.method === 'supervaluation' && c.exact).toBe(false);
  });

  fact('P3.1b / VER-KRI75-12', 'Kri75 p. 706 [D] sobre el documento: niveles de yablo-3, fuerte y debil', () => {
    const y = sysOf('yablo-3');
    const sk = analyseSentences(y, DOC('kripke-least-sk'));
    const wk = analyseSentences(y, DOC('kripke-least-wk'));
    expect(sk.method === 'kripke-least' && sk.levels).toEqual([2, 2, 1]);
    expect(wk.method === 'kripke-least' && wk.levels[0]).toBe(3);
  });

  fact('P3.1b / VER-RRM13-01..07', 'RRM13 Defs. 2-4, Teors. 27-28 sobre los documentos', () => {
    const verdict = (id: string, values?: SentenceValues) => {
      const r = analyseSentences(sysOf(id, values), DOC('acceptable'));
      return r.method === 'acceptable' ? [r.verdict, vset(r.assignments)] : null;
    };
    expect(verdict('liar')).toEqual(['paradoxical', []]);
    expect(verdict('truth-teller')).toEqual(['hypodoxical', expected('0', '1')]);
    expect(verdict('liar-pair')).toEqual(['paradoxical', []]);
    expect(verdict('curry', { B: 0 })).toEqual(['paradoxical', []]);
    expect(verdict('curry-rrm13')).toEqual(['paradoxical', []]);
    expect(verdict('curry', { B: 1 })).toEqual(['determined', expected('1')]);
    expect(verdict('no-no')).toEqual(['hypodoxical', expected('01', '10')]);
    expect(verdict('cycle-3')).toEqual(['paradoxical', []]);
    expect(verdict('cycle-4')).toEqual(['hypodoxical', expected('0101', '1010')]);
    expect(verdict('yablo-3')).toEqual(['determined', expected('001')]);
  });

  fact('P3.1b / VER-LZ11-01..03', 'LZ11 p. 473 y n. 1, p. 472 sobre los documentos', () => {
    const a = (id: string) => {
      const r = analyseSentences(sysOf(id), DOC('acceptable'));
      return r.method === 'acceptable' ? vset(r.assignments) : null;
    };
    expect(a('no-no')).toEqual(expected('01', '10'));
    expect(a('curry-free')).toEqual(expected('11'));
    expect(a('truth-teller')).toEqual(expected('0', '1'));
    expect(a('lz11-fichas')).toEqual([]);
  });

  fact('P3.1b / VER-GB93-01', 'GB93 (OCR) 5A.3, pp. 147-148 sobre los documentos: S_1, S_2, S# y S*', () => {
    const fb1 = sysOf('gb-5a3', { P: 1 });
    // S_n with n odd is vacuous when Fb = 1 (no 1-reflexive hypothesis); n = 2 has two of them
    const r1 = analyseSentences(fb1, DOC('revision-1'));
    const r2 = analyseSentences(fb1, DOC('revision-2'));
    expect(r1.method === 'revision-n' && r1.hypotheses).toEqual([]);
    expect(r2.method === 'revision-n' && vset(r2.hypotheses)).toEqual(expected('11', '10'));
    const sharp = analyseSentences(fb1, DOC('revision-sharp'));
    const star = analyseSentences(fb1, DOC('revision-star'));
    expect(sharp.method === 'revision-sharp' && vset(sharp.hypotheses)).toEqual(expected('11', '10'));
    expect(star.method === 'revision-star' && star.exact).toBe(false);
  });

  fact('P3.1b / VER-GB93-02', 'GB93 (OCR) 5D.16, p. 189 sobre el documento: ga veraz, gb paradojica, gc mixta, gd falsa', () => {
    const sys = sysOf('gb-5d16');
    for (const id of ['revision-sharp', 'revision-star']) {
      const r = analyseSentences(sys, DOC(id));
      if (r.method !== 'revision-sharp' && r.method !== 'revision-star') throw new Error('method');
      const kind = (n: string) => r.classification.get(n)?.kind;
      expect([kind('ga'), kind('gb'), kind('gc'), kind('gd')]).toEqual([
        'truth-teller',
        'paradoxical',
        'mixed',
        'categorical',
      ]);
    }
    expect(acc(sys)).toEqual([]);
  });

  fact('P3.1b / VER-GB93-16', 'GB93 (OCR) n. 38, p. 100 sobre los documentos: tipo veraz bajo kappa', () => {
    const tt = (id: string, name: string, values?: SentenceValues) =>
      classifyNames(sysOf(id, values)).names.get(name)?.truthTeller;
    for (const [id, n] of [['truth-teller', 't'], ['no-no', 'a'], ['truth-teller-pair', 'a'], ['cycle-4', 'a'], ['gb-2d8', 'b'], ['gb-5d16', 'ga']] as const)
      expect(tt(id, n), id).toBe(true);
    for (const [id, n] of [['gb-5d16', 'gc'], ['kripke-12', 'n'], ['gb-2d1', 'b']] as const)
      expect(tt(id, n), id).toBe(false);
  });

  derived('P3.1b / VER-GB93-15', 'GB93 (OCR) 5C.3(ii), 5C.13, 5D.20 [D]: S* estrictamente dentro de S# sobre el documento', () => {
    const sys = sysOf('gb-star-gap');
    const sharp = analyseSentences(sys, DOC('revision-sharp'));
    const star = analyseSentences(sys, DOC('revision-star'));
    expect(sharp.method === 'revision-sharp' && vset(sharp.hypotheses)).toEqual(expected('01', '10'));
    // (0,0) is recurrent (secuencia 00, 10, 01, 10, 01, ... con S_omega = 00) pero no periodica
    const starSet = star.method === 'revision-star' ? vset(star.hypotheses) : [];
    expect(starSet).toContain('00');
    for (const h of expected('01', '10')) expect(starSet).toContain(h);
    expect(sharp.method === 'revision-sharp' && vset(sharp.hypotheses)).not.toContain('00');
  });

  fact('P3.1b / kripke-*: todos los metodos sobre todos los sistemas', 'Kri75 pp. 703-709; GB93 (OCR) 2B-2C', () => {
    // the least fixed point is below every fixed point and the maximal ones are fixed points
    for (const [, , id, values] of pairs) {
      const sys = sysOf(id, values);
      for (const m of ['sk', 'wk'] as const) {
        const least = analyseSentences(sys, DOC(`kripke-least-${m}`));
        const all = analyseSentences(sys, DOC(`kripke-all-${m}`));
        const max = analyseSentences(sys, DOC(`kripke-maximal-${m}`));
        const int = analyseSentences(sys, DOC(`kripke-intrinsic-${m}`));
        if (
          least.method !== 'kripke-least' ||
          all.method !== 'kripke-all' ||
          max.method !== 'kripke-maximal' ||
          int.method !== 'kripke-intrinsic'
        )
          throw new Error('method');
        for (const fp of all.fixedPoints) expect(leq(least.valuation, fp), id).toBe(true);
        for (const fp of [...max.maximal, ...int.intrinsic]) expect(vset(all.fixedPoints), id).toContain(showValuation(fp));
        expect(vset(all.fixedPoints), id).toContain(showValuation(int.greatest));
      }
    }
  });
});

describe('P3.1b: el formato kind: truth-scheme y sus errores', () => {
  const base = `cqent: 1
kind: truth-scheme
id: t
name: { es: "t", en: "t" }
`;
  const compile = (extra: string): Registry => new Registry(parseDefinitions(base + extra));
  const sys = sysOf('liar');
  /** The library plus one more document. */
  const withDoc = (text: string): Registry =>
    registryFromTexts({ ...readDefinitionTexts('logics'), 'extra.yaml': text });

  it('the library has the nine methods of the plan', () => {
    const methods = new Set(reg.truthSchemes().map((d) => d.method));
    expect(methods).toEqual(
      new Set([
        'acceptable', 'kripke-least', 'kripke-all', 'kripke-maximal', 'kripke-intrinsic',
        'supervaluation', 'revision-n', 'revision-sharp', 'revision-star',
      ]),
    );
    for (const d of reg.truthSchemes()) expect(d.sources?.length, d.id).toBeGreaterThan(0);
  });

  it('incoherent documents are a DefinitionError when applied', () => {
    const bad = (extra: string, re: RegExp) => {
      const doc = compile(extra).truthScheme('t');
      expect(() => analyseSentences(sys, doc), extra).toThrow(DefinitionError);
      expect(() => analyseSentences(sys, doc), extra).toThrow(re);
    };
    bad('matrix: classical\nmethod: kripke-least\n', /needs the matrix 'sk' or 'wk'/);
    bad('matrix: sk\nmethod: acceptable\n', /classical by construction/);
    bad('matrix: classical\nmethod: revision-n\n', /needs 'n'/);
    bad('matrix: classical\nmethod: revision-sharp\nn: 2\n', /only applies to the method 'revision-n'/);
    bad('matrix: classical\nmethod: acceptable\nvariant: b\n', /'variant' only applies/);
    bad('matrix: classical\nmethod: supervaluation\nvariant: c\n', /needs the pairs 'neg_of'/);
  });

  it('unknown fields and methods are rejected by the schema', () => {
    expect(() => parseDefinitions(base + 'matrix: sk\nmethod: magic\n')).toThrow(LoadError);
    expect(() => parseDefinitions(base + 'matrix: sk\nmethod: kripke-all\nextra: 1\n')).toThrow(LoadError);
    expect(() => parseDefinitions(base + 'method: kripke-all\n')).toThrow(LoadError);
  });

  it('reading a table needs a value for every parameter and free atom', () => {
    expect(() => reg.sentenceSystem('curry')).toThrow(DefinitionError);
    expect(() => reg.sentenceSystem('curry')).toThrow(/parameter 'B'/);
    expect(() => reg.sentenceSystem('curry-contingent')).toThrow(/atom 'p'/);
    expect(() => reg.sentenceSystem('nope')).toThrow(DefinitionError);
    expect(() => reg.truthScheme('nope')).toThrow(DefinitionError);
  });

  it('neg_of must name declared names', () => {
    const r = withDoc('cqent: 1\nkind: names\nid: bad\nname: { es: "m", en: "m" }\nnames: { a: "¬T a" }\nneg_of: [[a, zz]]\n');
    expect(() => r.sentenceSystem('bad')).toThrow(DefinitionError);
    expect(() => r.sentenceSystem('bad')).toThrow(/undeclared name/);
  });

  it('a denotation outside the Kleene fragment is a DefinitionError', () => {
    const r = withDoc('cqent: 1\nkind: names\nid: ext\nname: { es: "m", en: "m" }\nnames: { a: "Val(a, ⌜⊤⌝)" }\n');
    expect(() => r.sentenceSystem('ext')).toThrow(DefinitionError);
  });
});
