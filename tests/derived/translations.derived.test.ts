// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Facts deduced (marked [D]) in docs/fichas/traducciones.md: MET-23-09, MET-23-10, the |Γ| > 1
// reading of BPS20 p. 103 (erratum D4), CTL22 constants, and the glyph choice of Girard's maps.

import { describe, expect } from 'vitest';
import { check } from '../../core/meta/validity';
import { two } from '../../core/sequents/construct';
import type { Sequent } from '../../core/sequents/types';
import { app, atom, cst } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { equalFormulas } from '../../core/syntax/formulas';
import { parseFormula } from '../../core/syntax/parse';
import { foldSequent, foldSequentCTL22, lowerOnce, lowerToL0 } from '../../core/transform/translate';
import { derived } from '../helpers/fact';
import { basic, isValid, mixed, obj } from '../helpers/meta';
import { girardCases, provedInCLL } from '../helpers/translations';
import { girardOneSided } from '../../core/transform/translate';
import { reg } from '../helpers/registry';

const p = atom('p');
const q = atom('q');
const CUT = '[⇒ p ; p ⇒] ⇒₁ [⇒]';
const lowered = (s: Sequent): Sequent => {
  const r = lowerOnce(s);
  if (!('fmt' in r)) throw new Error('expected an inference');
  return r;
};

describe('lower: MET-23-09 / MET-23-10', () => {
  derived('MET-23-09', 'BPS20 Def. 3.7 (TB25 Def. 3.4.2): Cut at level 1 lowers to p, ¬p ⇒ ⊥, LP-invalid like Cut in ST', () => {
    const st = basic('st');
    const cut = obj(st, CUT);
    expect(check(st, cut).valid).toBe(false);
    const low = lowered(cut);
    expect(low).toEqual(two('set', [p, app('neg', p)], [cst('bot')]));
    expect(check(basic('lp'), low).valid).toBe(false);
  });

  derived('MET-23-10', 'BPS20 pp. 106, 110 (Thm. 4.14, j = 1; sheet D5): Cut is valid in TS/ST, its lower is ST-valid but LP-invalid', () => {
    const l2 = mixed('ts', 'st');
    expect(isValid(l2, CUT)).toBe(true);
    const low = lowered(obj(l2, CUT));
    expect(check(basic('st'), low).valid).toBe(true);
    expect(check(basic('lp'), low).valid).toBe(false);
    // the paraphrase "j+1 descents until LP" needs n >= j+1; here n = 1 < 2
    expect(() => lowerToL0(obj(l2, CUT), 1)).toThrow();
  });
});

describe('lower: |Γ| > 1 with Δ = ∅ (BPS20 p. 103, erratum D4)', () => {
  derived('DERIVED-BPS20-D4', 'p, ¬p ⇒ is ST-valid; its lower ¬(p ∧ ¬p) is LP-valid, whereas ¬p ∧ ¬¬p is not', () => {
    const np = app('neg', p);
    const s = two('set', [p, np], []);
    expect(check(basic('st'), s).valid).toBe(true);
    const ours = foldSequent([p, np], []);
    expect(equalFormulas(ours, app('neg', app('and', p, np)))).toBe(true);
    expect(check(basic('lp'), two('set', [], [ours])).valid).toBe(true);
    const printed = app('and', app('neg', p), app('neg', np));
    expect(check(basic('lp'), two('set', [], [printed])).valid).toBe(false);
  });

  derived('DERIVED-BPS20-D4b', 'p, q ⇒ is ST-invalid; the lower is LP-invalid (p = q = 1)', () => {
    const s = two('set', [p, q], []);
    expect(check(basic('st'), s).valid).toBe(false);
    expect(check(basic('lp'), two('set', [], [foldSequent([p, q], [])])).valid).toBe(false);
  });
});

describe('CTL22 Def. 2: constants for empty sides, right nesting', () => {
  derived('DERIVED-CTL22-low', 'CTL22 Def. 2: low(⇒ p) = ⊤ ⊃ p, low(p ⇒) = p ⊃ ⊥, low(⇒) = ⊤ ⊃ ⊥', () => {
    const eq = (a: Formula, b: Formula): void => expect(equalFormulas(a, b)).toBe(true);
    eq(foldSequentCTL22([], [p]), app('imp', cst('top'), p));
    eq(foldSequentCTL22([p], []), app('imp', p, cst('bot')));
    eq(foldSequentCTL22([], []), app('imp', cst('top'), cst('bot')));
    eq(foldSequentCTL22([p, q], [p, q]), app('imp', app('and', p, q), app('or', p, q)));
  });

  derived('DERIVED-CTL22-cut', 'MET-22-06: low of the Cut premises and conclusion, then ⊃-valid classically', () => {
    const cut = obj(basic('st'), CUT);
    const r = lowerOnce(cut, 'ctl22');
    expect(r).toEqual(
      two('set', [app('imp', cst('top'), p), app('imp', p, cst('bot'))], [app('imp', cst('top'), cst('bot'))]),
    );
    expect(check(reg.semLogic('cl'), r as Sequent).valid).toBe(true);
  });
});

describe('Girard: glyph choice for Thm. 5.2.8', () => {
  derived('DERIVED-GIRARD-glyphs', 'with the two glyphs swapped, ⇒ p ⊃ (q ⊃ p) has no CLL image proof (printed glyphs do)', () => {
    const lk = reg.logic('lk').calculus.signature;
    const cll = reg.logic('cll').calculus.signature;
    const f = parseFormula('p ⊃ (q ⊃ p)', lk);
    expect(provedInCLL(girardOneSided([], [f], cll, 'printed'))).toBe(true);
    expect(provedInCLL(girardOneSided([], [f], cll, 'swapped'))).toBe(false);
    expect(girardCases.length).toBeGreaterThan(10);
  });
});
