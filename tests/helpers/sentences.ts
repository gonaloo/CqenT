// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Named finite sentence systems of docs/fichas/sistemas-de-oraciones.md section 6.0, built directly
// in memory (no YAML), and shorthands for valuations.

import fc from 'fast-check';
import {
  mkSystem,
  parseValuation,
  sAnd,
  sBot,
  sImp,
  sNot,
  sOr,
  sT,
  sTop,
  showValuation,
} from '../../core/semantics/sentences';
import type { SFormula, SentenceSystem, Valuation } from '../../core/semantics/sentences';

export { parseValuation, showValuation };

/** Sorted valuation strings, to compare sets of valuations. */
export const vset = (vs: readonly Valuation[]): string[] => vs.map(showValuation).sort();
export const expected = (...ss: string[]): string[] => [...ss].sort();

export const mentiroso = mkSystem([['l', sNot(sT('l'))]]);
export const veraz = mkSystem([['t', sT('t')]]);
export const jourdain = mkSystem([
  ['m', sT('n')],
  ['n', sNot(sT('m'))],
]);
export const nixonJones = mkSystem([
  ['n1', sNot(sT('j'))],
  ['j', sT('n1')],
]);
export const noNo = mkSystem([
  ['a', sNot(sT('b'))],
  ['b', sNot(sT('a'))],
]);
export const parDeVeraces = mkSystem([
  ['a', sT('b')],
  ['b', sT('a')],
]);
/** Cycle of negations C_n: den(v_i) = not T v_(i+1) (indices mod n). */
export const negCycle = (n: number): SentenceSystem =>
  mkSystem(
    Array.from({ length: n }, (_, i) => [`v${i}`, sNot(sT(`v${(i + 1) % n}`))] as const),
  );
export const curry = (b: 0 | 1): SentenceSystem =>
  mkSystem([['c', sImp(sT('c'), b === 1 ? sTop : sBot)]]);
export const curryLibre = mkSystem([
  ['c', sImp(sT('c'), sT('b'))],
  ['b', sT('b')],
]);
export const curryContingente = (p: 0 | 1): SentenceSystem =>
  mkSystem([['n', sAnd(sNot(sT('n')), p === 1 ? sTop : sBot)]]);
export const mentirosoIterado = mkSystem([['i', sAnd(sNot(sT('i')), sNot(sT('i')))]]);
export const kripke12 = (withNeg: boolean): SentenceSystem =>
  mkSystem(
    [
      ['n', sOr(sT('n'), sT('m'))],
      ['m', sNot(sOr(sT('n'), sT('m')))],
    ],
    withNeg ? [['n', 'm']] : undefined,
  );
export const mentirosoTE = mkSystem([
  ['l', sNot(sT('l'))],
  ['s', sOr(sT('l'), sNot(sT('l')))],
]);
export const verazTE = mkSystem([
  ['p', sT('p')],
  ['q', sOr(sT('p'), sNot(sT('p')))],
]);
export const gb5d16 = mkSystem([
  ['ga', sT('ga')],
  ['gb', sNot(sT('gb'))],
  ['gc', sOr(sT('ga'), sNot(sT('gc')))],
  ['gd', sBot],
]);
/** GB93 5A.3 for a != b: ga = top, gb = Fb and not Gb. */
export const gb5a3 = (fb: 0 | 1): SentenceSystem =>
  mkSystem([
    ['ga', sTop],
    ['gb', sAnd(fb === 1 ? sTop : sBot, sNot(sT('gb')))],
  ]);
/** GB93 eq. (9): (F and H) or (F and not H and Gg) or (not F and H and not Gg). */
export const gbDef9 = (f: 0 | 1, h: 0 | 1): SentenceSystem => {
  const F = f === 1 ? sTop : sBot;
  const H = h === 1 ? sTop : sBot;
  const g = sT('g');
  return mkSystem([
    [
      'g',
      sOr(sOr(sAnd(F, H), sAnd(sAnd(F, sNot(H)), g)), sAnd(sAnd(sNot(F), H), sNot(g))),
    ],
  ]);
};
export const gb2d1 = mkSystem([
  ['a', sNot(sT('a'))],
  ['b', sAnd(sNot(sT('a')), sT('b'))],
]);
export const gb2d8 = mkSystem([
  ['a', sNot(sT('a'))],
  ['b', sT('b')],
]);
export const gb2d7 = mkSystem([
  ['a', sNot(sT('a'))],
  ['b1', sOr(sT('b1'), sNot(sT('b1')))],
  ['b2', sAnd(sOr(sT('b1'), sNot(sT('b1'))), sOr(sT('b2'), sNot(sT('b2'))))],
]);
export const yabloTrunc3 = mkSystem([
  ['y1', sAnd(sNot(sT('y2')), sNot(sT('y3')))],
  ['y2', sNot(sT('y3'))],
  ['y3', sTop],
]);
/** VER-GB93-15: S* strictly inside S# in the finite case. */
export const gb15 = mkSystem([
  ['l', sNot(sT('l'))],
  ['b', sT('l')],
]);

// ---------------------------------------------------------- random systems

const formulaArb = (names: readonly string[]): fc.Arbitrary<SFormula> => {
  const leaf = fc.oneof(
    fc.constantFrom(...names).map(sT),
    fc.constantFrom<SFormula>(sTop, sBot),
  );
  return fc.letrec<{ f: SFormula }>((tie) => ({
    f: fc.oneof(
      { depthSize: 'small', maxDepth: 2 },
      leaf,
      tie('f').map(sNot),
      fc.tuple(tie('f'), tie('f')).map(([a, b]) => sAnd(a, b)),
      fc.tuple(tie('f'), tie('f')).map(([a, b]) => sOr(a, b)),
    ),
  })).f;
};

/** Random systems of 2 to `maxNames` names. */
export const systemArb = (maxNames = 3): fc.Arbitrary<SentenceSystem> =>
  fc.integer({ min: 2, max: maxNames }).chain((k) => {
    const names = Array.from({ length: k }, (_, i) => `n${i}`);
    return fc
      .tuple(...names.map(() => formulaArb(names)))
      .map((fs) => mkSystem(names.map((n, i) => [n, fs[i] as SFormula] as const)));
  });
