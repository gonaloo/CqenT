// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Translations (docs/fichas/traducciones.md): Girard's tau+/tau- (TB25 Thm. 5.2.8) and the
// descent `lower` (BPS20, CTL22). IDs: MET-09-*, MET-23-*, MET-22-*. Deduced facts are in
// tests/derived/translations.derived.test.ts. If one fails, the bug is in the code.

import { describe, expect } from 'vitest';
import { atom, app } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { parseFormula } from '../../core/syntax/parse';
import { equalFormulas } from '../../core/syntax/formulas';
import {
  applyMap,
  applyTranslation,
  foldSequent,
  girard,
  girardOneSided,
} from '../../core/transform/translate';
import type { MapsSpec } from '../../core/transform/translate';
import { satisfies } from '../../core/meta/satisfy';
import { atLevel, objectLevel } from '../../core/meta/levels';
import { classicalEval, classicalValid } from '../../core/semantics/classical-valid';
import type { Valuation } from '../../core/semantics/standard';
import { bridgeImage, viaBridge } from '../../core/transform/bridge';
import { encodeObject } from '../../core/definitions/encodings';
import { searchLogic } from '../../core/search/backward';
import fc from 'fast-check';
import { check } from '../../core/meta/validity';
import { two } from '../../core/sequents/construct';
import type { Sequent } from '../../core/sequents/types';
import type { SemLogic } from '../../core/semantics/standard';
import { lowerOnce, lowerToL0 } from '../../core/transform/translate';
import { fact } from '../helpers/fact';
import { FC, CL, basic, hier, mixed, obj, objectArb } from '../helpers/meta';
import { reg } from '../helpers/registry';
import { girardCases, GIRARD_VARIANT, provedInCLL, provedInLK } from '../helpers/translations';

const lkSig = reg.logic('lk').calculus.signature;
const cllSig = reg.logic('cll').calculus.signature;

// the translations of the library as compiled documents (P4.1b): every fact below that has a
// hard-coded implementation in core/transform/translate.ts is also run on the document
const girardDoc = reg.translation('girard-lk-cll');
const docImage = (left: readonly Formula[], right: readonly Formula[]): readonly Formula[] => {
  const img = applyTranslation(girardDoc.spec, two('multiset', left, right), girardDoc.target);
  if (img.fmt !== 'one') throw new Error('the image of Girard is one-sided');
  return img.items;
};
const girardImpls: readonly (readonly [string, (l: Formula[], r: Formula[]) => Formula[]])[] = [
  ['code', (l, r) => girardOneSided(l, r, cllSig, GIRARD_VARIANT)],
  ['document', (l, r) => [...docImage(l, r)]],
];

describe('Girard embedding (TB25 Defs. 5.2.6-5.2.8)', () => {
  fact('MET-09-02', 'TB25 Defs. 5.2.6-5.2.7, p. 155: the eight clauses (glyphs of GIRARD_VARIANT)', () => {
    const p = atom('p');
    const q = atom('q');
    const sw = GIRARD_VARIANT === 'swapped';
    expect(girard(p, '+')).toEqual(p);
    expect(girard(p, '-')).toEqual(p);
    const eq = (a: ReturnType<typeof girard>, b: ReturnType<typeof girard>): void =>
      expect(equalFormulas(a, b), `${JSON.stringify(a)} vs ${JSON.stringify(b)}`).toBe(true);
    eq(girard(app('neg', p), '+', GIRARD_VARIANT), app('lneg', p));
    eq(girard(app('neg', p), '-', GIRARD_VARIANT), app('lneg', p));
    eq(
      girard(app('and', p, q), '+', GIRARD_VARIANT),
      app('with', app('whynot', p), app('whynot', q)),
    );
    eq(girard(app('and', p, q), '-', GIRARD_VARIANT), app('with', p, q));
    eq(girard(app('or', p, q), '+', GIRARD_VARIANT), app('par', p, q));
    eq(
      girard(app('or', p, q), '-', GIRARD_VARIANT),
      app(sw ? 'plus' : 'par', app('bang', p), app('bang', q)),
    );
    eq(
      girard(app('imp', p, q), '+', GIRARD_VARIANT),
      app(sw ? 'par' : 'plus', app('lneg', p), q),
    );
    eq(
      girard(app('imp', p, q), '-', GIRARD_VARIANT),
      app('plus', app('bang', app('lneg', p)), app('bang', q)),
    );
  });

  fact('MET-09-02-doc', 'TB25 Def. 5.2.6, p. 155: the compiled maps of girard-lk-cll equal the hard-coded ones on random LK formulas', () => {
    const lkFormula: fc.Arbitrary<Formula> = fc.letrec<{ f: Formula }>((tie) => ({
      f: fc.oneof(
        { depthSize: 'small', withCrossShrink: true },
        fc.constantFrom('p', 'q', 'r').map(atom),
        tie('f').map((a) => app('neg', a)),
        fc.tuple(tie('f'), tie('f')).map(([a, b]) => app('and', a, b)),
        fc.tuple(tie('f'), tie('f')).map(([a, b]) => app('or', a, b)),
        fc.tuple(tie('f'), tie('f')).map(([a, b]) => app('imp', a, b)),
      ),
    })).f;
    fc.assert(
      fc.property(lkFormula, (f) => {
        for (const sign of ['+', '-'] as const) {
          const code = girard(f, sign, GIRARD_VARIANT);
          const doc = applyMap(girardDoc.spec as MapsSpec, sign === '+' ? 'pos' : 'neg', f);
          expect(equalFormulas(code, doc)).toBe(true);
        }
      }),
      FC,
    );
  });

  fact('MET-09-01', 'TB25 Thm. 5.2.8, p. 155: Γ ⇒ Δ in LK iff !τ⁻(Γ) ⇒ ?τ⁺(Δ) in CLL (cut-free, samples)', () => {
    for (const c of girardCases) {
      const left = c.left.map((t) => parseFormula(t, lkSig));
      const right = c.right.map((t) => parseFormula(t, lkSig));
      const lk = provedInLK(left, right);
      expect(lk, `LK: ${c.left.join(', ')} ⇒ ${c.right.join(', ')}`).toBe(c.valid);
      for (const [impl, image] of girardImpls) {
        expect(
          provedInCLL(image(left, right)),
          `CLL image (${impl}) of ${c.left.join(', ')} ⇒ ${c.right.join(', ')}`,
        ).toBe(lk);
      }
    }
  }, 120_000);

  fact('MET-06-12', 'TB25 Def. 3.4.2, p. 93: the four forms of the fold (¬⋀Γ for empty Δ)', () => {
    const p = atom('p');
    const q = atom('q');
    const eq = (a: ReturnType<typeof foldSequent>, b: ReturnType<typeof foldSequent>): void =>
      expect(equalFormulas(a, b)).toBe(true);
    eq(foldSequent([p], [q]), app('imp', p, q));
    eq(foldSequent([], [q]), q);
    eq(foldSequent([p, q], []), app('neg', app('and', p, q)));
    eq(foldSequent([], []), { kind: 'const', id: 'bot' });
  });
});

// ---------------------------------------------------------------- BPS20 `lower`

const validIn = (l: SemLogic, s: Sequent): boolean => check(l, s).valid;
const asObject = (x: ReturnType<typeof lowerOnce>): Sequent => {
  if ('fmt' in x) return x;
  return two('set', [], [x]); // a formula as the inference `⇒ A`
};
/** Metainferences with a single conclusion (BPS20 writes Γ ⇒ₙ A) and at least one premise. */
const single = (n: number): fc.Arbitrary<Sequent> =>
  objectArb(n, true).filter((s) => s.fmt === 'meta' && s.conclusions.length === 1);

describe('BPS20: the descent lower (Def. 3.7, Lemma 4.15, Thm. 4.16)', () => {
  fact('MET-23-01', 'BPS20 Fact 3.8, p. 103: ⊨ST Γ ⇒ Δ iff ⊨LP lower(Γ ⇒ Δ)', () => {
    const st = basic('st');
    const lp = basic('lp');
    fc.assert(
      fc.property(objectArb(0), (s) => {
        expect(validIn(st, s)).toBe(validIn(lp, asObject(lowerOnce(s))));
      }),
      FC,
    );
  });

  fact('MET-23-04', 'BPS20 Thm. 4.16, p. 111 (j = 0, n = 1): ⊨ST Γ ⇒₁ A iff ⊨LP lower(Γ ⇒₁ A)', () => {
    const st = basic('st');
    const lp = basic('lp');
    fc.assert(
      fc.property(single(1), (s) => {
        expect(validIn(st, s)).toBe(validIn(lp, lowerToL0(s, 0)));
      }),
      { ...FC, numRuns: 60 },
    );
  });

  fact('MET-23-05', 'BPS20 Fact 4.5, p. 106 (j = 1, n = 2): ⊨TS/ST Γ ⇒₂ A iff ⊨LP lower(lower(Γ ⇒₂ A))', () => {
    const ts = mixed('ts', 'st');
    const lp = basic('lp');
    fc.assert(
      fc.property(single(2), (s) => {
        expect(validIn(ts, s)).toBe(validIn(lp, lowerToL0(s, 1)));
      }),
      { ...FC, numRuns: 25 },
    );
  });
});

// ---------------------------------------------------------------- the documents of the descent

const spec = (id: string) => reg.translation(id).spec;
const viaDoc = (id: string, s: Sequent, times?: number): Sequent =>
  applyTranslation(spec(id), s, undefined, times);
const sameSequent = (a: Sequent, b: Sequent): boolean =>
  JSON.stringify(a) === JSON.stringify(b);

describe('the compiled documents lower-bps20 and lower-ctl22 (BPS20 Def. 3.7, CTL22 Def. 2)', () => {
  fact('MET-23-04-doc', 'BPS20 Thm. 4.16, p. 111: the document lower-bps20 applied j+1 times decides L_{j+1} by L_0 = LP (j = 0 and j = 1)', () => {
    fc.assert(
      fc.property(single(1), (s) => {
        expect(validIn(basic('st'), s)).toBe(validIn(basic('lp'), viaDoc('lower-bps20', s)));
        expect(sameSequent(viaDoc('lower-bps20', s), lowerToL0(s, 0))).toBe(true);
      }),
      { ...FC, numRuns: 60 },
    );
    fc.assert(
      fc.property(single(2), (s) => {
        expect(validIn(mixed('ts', 'st'), s)).toBe(validIn(basic('lp'), viaDoc('lower-bps20', s, 2)));
      }),
      { ...FC, numRuns: 25 },
    );
  });

  fact('MET-23-03', 'BPS20 Lemma 4.15, pp. 110-111: v ⊨ L_{j+1} Γ ⇒ₙ A iff v ⊨ L_j lower(Γ ⇒ₙ A), per valuation (j = 0, 1; n = 1, 2)', () => {
    const vals: Valuation[] = [];
    for (let a = 0; a < 3; a++)
      for (let b = 0; b < 3; b++)
        for (let c = 0; c < 3; c++) vals.push(new Map([['p', a], ['q', b], ['r', c]]));
    const holds = (l: typeof CL, o: Sequent, v: Valuation): boolean =>
      satisfies(v, o, atLevel(l.std, objectLevel(o)));
    for (const [j, n, runs] of [[0, 1, 40], [1, 1, 40], [0, 2, 20], [1, 2, 20]] as const) {
      const upper = j === 0 ? basic('st') : hier('st', j);
      const lowerLogic = j === 0 ? basic('lp') : hier('st', j - 1);
      fc.assert(
        fc.property(single(n), (s) => {
          const low = viaDoc('lower-bps20', s);
          for (const v of vals) expect(holds(upper, s, v)).toBe(holds(lowerLogic, low, v));
        }),
        { ...FC, numRuns: runs },
      );
    }
  });

  fact('MET-22-01', 'CTL22 Fact 4, p. 1432: v ⊨ C Γ ⇒ Δ iff v ⊨ C low^n(Γ ⇒ Δ), with the document lower-ctl22 (levels 0, 1, 2)', () => {
    const vals: Valuation[] = [];
    for (let a = 0; a < 2; a++)
      for (let b = 0; b < 2; b++)
        for (let c = 0; c < 2; c++) vals.push(new Map([['p', a], ['q', b], ['r', c]]));
    for (const level of [0, 1, 2]) {
      fc.assert(
        fc.property(objectArb(level), (o) => {
          const low = viaDoc('lower-ctl22', o);
          expect(low.fmt === 'two' && low.left.length === 0 && low.right.length === 1).toBe(true);
          if (low.fmt !== 'two') return;
          const [phi] = low.right;
          if (phi === undefined) return;
          for (const v of vals) {
            const cv = new Map([...v].map(([k, x]) => [k, x === 1]));
            expect(satisfies(v, o, atLevel(CL.std, objectLevel(o)))).toBe(classicalEval(phi, cv));
          }
          expect(check(CL, o).valid).toBe(classicalValid([], [phi]));
        }),
        { ...FC, numRuns: level === 2 ? 25 : 60 },
      );
    }
  });
});

// ---------------------------------------------------------------- TB25 tau, DARMD, BRT15

describe('tau of TB25, the correlate of DARMD and t of BRT15 (compiled documents)', () => {
  const lp = basic('lp');
  const k3 = basic('k3');
  const vals: Valuation[] = [];
  for (let a = 0; a < 3; a++) for (let b = 0; b < 3; b++) vals.push(new Map([['p', a], ['q', b]]));
  const sat = (l: typeof CL, o: Sequent, v: Valuation): boolean =>
    satisfies(v, o, atLevel(l.std, objectLevel(o)));
  const oneConclusion = (n: number): fc.Arbitrary<Sequent> => single(n);

  fact('MET-06-01', 'TB25 Thm. 3.4.4, p. 93: S ⇒ r is locally st-valid iff tau(S ⇒ r) is tt-valid (LP)', () => {
    fc.assert(
      fc.property(oneConclusion(1), (s) => {
        expect(validIn(basic('st'), s)).toBe(validIn(lp, viaDoc('tau-tb25', s)));
      }),
      FC,
    );
  });

  fact('MET-06-03', 'TB25 Thm. 4.3.1, p. 124: S ⇒ r is in TS iff tau(S ⇒ r) is ss-valid (K3)', () => {
    fc.assert(
      fc.property(oneConclusion(1), (s) => {
        expect(validIn(basic('ts'), s)).toBe(validIn(k3, viaDoc('tau-tb25', s)));
      }),
      FC,
    );
  });

  fact('MET-06-02', 'TB25 Facts 3.4.5 and 4.3.2, pp. 94, 125: φ ⇒ ψ is st- (ts-) satisfied iff φ ⊃ ψ is designated in LP (K3)', () => {
    const pool = ['p', 'q', '¬p', 'p ∧ q', 'p ∨ ¬q', '⊥'];
    const parse = (t: string): Formula => parseFormula(t, lkSig);
    for (const a of pool) {
      for (const b of pool) {
        const inf = two('set', [parse(a)], [parse(b)]);
        const phi = viaDoc('tau-tb25', inf);
        for (const v of vals) {
          expect(sat(basic('st'), inf, v), `${a} ⇒ ${b} st`).toBe(sat(lp, phi, v));
          expect(sat(basic('ts'), inf, v), `${a} ⇒ ${b} ts`).toBe(sat(k3, phi, v));
        }
      }
    }
  });

  fact('MET-06-31', 'DARMD Fact 19, p. 20: an inference is valid in LP (K3) iff its metainference-correlate (Def. 18) is locally valid in ST (TS)', () => {
    fc.assert(
      fc.property(objectArb(0), (s) => {
        const m = viaDoc('correlate-darmd', s);
        expect(validIn(lp, s)).toBe(validIn(basic('st'), m));
        expect(validIn(k3, s)).toBe(validIn(basic('ts'), m));
      }),
      FC,
    );
  });

  fact('MET-06-20', 'BRT15 Def. 5, p. 557 (a case of Thm. 3): t(Δ ⊨ ψ) = ⋀Δ ⊃ ψ and t(⊨ ψ) = ψ; with one conclusion t agrees with tau and decides ST by LP', () => {
    fc.assert(
      fc.property(
        single(1).filter((s) => s.fmt === 'meta' && [...s.premises, ...s.conclusions].every((x) => x.fmt === 'two' && x.right.length === 1)),
        (s) => {
          const t = viaDoc('t-brt15', s);
          expect(sameSequent(t, viaDoc('tau-tb25', s))).toBe(true);
          expect(validIn(basic('st'), s)).toBe(validIn(lp, t));
        },
      ),
      { ...FC, numRuns: 60 },
    );
    expect(sameSequent(viaDoc('t-brt15', two('set', [], [atom('p')])), two('set', [], [atom('p')]))).toBe(true);
    expect(() => viaDoc('t-brt15', two('set', [atom('p')], []))).toThrow();
  });
});

// ---------------------------------------------------------------- G3C^Ω and the bridges

describe('G3C^Ω and the bridges (CTL22 Thm. 3, Cors. 4-5, Fact 4; TB25 Thm. 5.2.8)', () => {
  const encoded = (o: Sequent): Sequent | null => {
    const l = reg.logic('g3c-omega');
    if (l.encode === undefined) return null;
    try {
      return encodeObject(reg, l.encode, o, 'multiset');
    } catch {
      return null; // an empty metainference [] ⇒ₖ [] carries no depth
    }
  };

  fact('MET-22-02', 'CTL22 Thm. 3 and Cors. 4-5, pp. 1433-1434: an n-inference is C-valid iff it is derivable in G3C^Ω (levels 0, 1, 2)', () => {
    for (const level of [0, 1, 2]) {
      fc.assert(
        fc.property(objectArb(level), (o) => {
          const g = encoded(o);
          if (g === null) return;
          const r = searchLogic(reg, 'g3c-omega', g);
          expect(r.status === 'proved').toBe(check(CL, o).valid);
          expect(['proved', 'refuted']).toContain(r.status);
        }),
        { ...FC, numRuns: level === 2 ? 20 : 50 },
      );
    }
  }, 120_000);

  fact('MET-22-03', 'CTL22 Cor. 4 and Fact 4: the bridge of g3c-omega (lower-ctl22 into G3cp) agrees with the calculus', () => {
    for (const level of [0, 1, 2]) {
      fc.assert(
        fc.property(objectArb(level), (o) => {
          const g = encoded(o);
          if (g === null) return;
          const direct = searchLogic(reg, 'g3c-omega', g).status;
          const bridged = viaBridge(reg, 'g3c-omega', 0, o).status;
          expect(bridged).toBe(direct);
        }),
        { ...FC, numRuns: level === 2 ? 15 : 40 },
      );
    }
  }, 120_000);

  fact('MET-22-06', 'CTL22 §5: Cut of level 1, (⇒p), (p⇒) ▷ (⇒), is derivable in G3C^Ω (classically valid), as Cut_st is not in G3SKω', () => {
    const cut = obj(CL, '[⇒ p ; p ⇒] ⇒₁ [⇒]');
    const g = encoded(cut);
    expect(g).not.toBeNull();
    expect(searchLogic(reg, 'g3c-omega', g as Sequent).status).toBe('proved');
    expect(validIn(basic('st'), cut)).toBe(false);
  });

  fact('MET-09-05', 'TB25 Thm. 5.2.8, p. 155: the bridge of lk (girard-lk-cll into cll) decides the samples as LK does', () => {
    for (const c of girardCases) {
      const left = c.left.map((t) => parseFormula(t, lkSig));
      const right = c.right.map((t) => parseFormula(t, lkSig));
      const goal = two('multiset', left, right);
      const image = bridgeImage(reg, 'lk', 0, goal);
      expect(image.fmt).toBe('one');
      expect(provedInCLL(image.fmt === 'one' ? image.items : [])).toBe(c.valid);
    }
  }, 120_000);
});
