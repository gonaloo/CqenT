// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Facts deduced by the reader (marked [D] in docs/fichas/dualidad.md and docs/fichas/scambler.md):
// MET-07-22, MET-07-23, MET-06-33 and the count of notions of validity in Scambler's slice
// hierarchy (probable erratum, see docs/errata-metainferencial.md).

import { describe, expect } from 'vitest';
import { atLevel } from '../../core/meta/levels';
import { app, atom, cst } from '../../core/syntax/formula';
import {
  dualByTranslation,
  globalValid,
  localCounterexample,
  localValid,
  metaDual,
  polInf,
  polMeta,
  satisfiesMeta,
  valuationsOf,
} from '../../core/transform/dual';
import { derived } from '../helpers/fact';
import { basic, val } from '../helpers/meta';

const p = atom('p');
const st = atLevel(basic('st').std, 0);
const ts = atLevel(basic('ts').std, 0);

describe('duality: derived facts', () => {
  derived(
    'MET-07-22',
    'TB25 p. 131 [D]: Cut with empty conclusion is valid in TS; its dual is valid in ST and is not Reflexivity',
    () => {
      const cut = polMeta([polInf('+', [], [p]), polInf('+', [p], [])], []);
      expect(localValid(cut, ts)).toBe(true);
      const dual = metaDual(cut);
      expect(dual).toEqual(polMeta([], [polInf('-', [], [p]), polInf('-', [p], [])]));
      expect(localValid(dual, st)).toBe(true);
      // not an instance of Reflexivity (two conclusions, polarity -), but equivalent to it in ST
      const refl = polMeta([], [polInf('+', [p], [p])]);
      for (const v of valuationsOf([p], st)) {
        expect(satisfiesMeta(v, dual, st)).toBe(satisfiesMeta(v, refl, st));
      }
    },
  );

  derived(
    'MET-07-23',
    'TB25 p. 131 [D]: the dual of Reflexivity is {p ⇒⁻ p} ⇒ ∅, equivalent to Cut in TS',
    () => {
      const refl = polMeta([], [polInf('+', [p], [p])]);
      const dual = metaDual(refl);
      expect(dual).toEqual(polMeta([polInf('-', [p], [p])], []));
      expect(localValid(refl, st)).toBe(true);
      expect(localValid(dual, ts)).toBe(true);
      const cut = polMeta([polInf('+', [], [p]), polInf('+', [p], [])], []);
      for (const v of valuationsOf([p], ts)) {
        expect(satisfiesMeta(v, dual, ts)).toBe(satisfiesMeta(v, cut, ts));
      }
    },
  );

  derived(
    'MET-07-40',
    'DARMD Thm. 15, nn. 18-19 [D]: Cut with φ = p and its dual are both globally valid under Def. 14 (sample)',
    () => {
      const cutP = polMeta([polInf('+', [], [p]), polInf('+', [p], [])], [polInf('+', [], [])]);
      const dualP = metaDual(cutP);
      expect(dualP).toEqual(polMeta([polInf('-', [], [])], [polInf('-', [], [p]), polInf('-', [p], [])]));
      // with Def. 14 both tokens are globally valid (sample, phi = p only): the premise of the TS
      // token fails for some valuation, and every valuation satisfies a conclusion of the dual in ST
      expect(globalValid(cutP, ts)).toBe(true);
      expect(globalValid(dualP, st)).toBe(true);
    },
  );

  derived(
    'MET-06-33',
    'DARMD Def. 20 and p. 21 [D]: dual by translation of simple Cut, premise `⇒ ¬⊥`',
    () => {
      const cut = [
        { left: [], right: [p] },
        { left: [p], right: [] },
      ];
      const d = dualByTranslation(cut, { left: [], right: [] });
      const notBot = app('neg', cst('bot'));
      const conclusion = app('or', app('neg', p), app('neg', app('neg', p)));
      expect(d).toEqual(polMeta([polInf('+', [], [notBot])], [polInf('+', [], [conclusion])]));
      // invalid in TS (p = ½: premise satisfied, conclusion has value ½), as Cut is invalid in ST
      expect(localCounterexample(d, ts)).toEqual(val({ p: '½' }));
    },
  );
});

// ---------------------------------------------------------------- Scambler count

/** Distinct slice-hierarchy notions of depth k over the leaves S and T [Sca20a Def. 10]. */
function notions(depth: number): string[] {
  let level = ['S', 'T'];
  for (let d = 0; d < depth; d++) {
    const next: string[] = [];
    for (const a of level) for (const b of level) next.push(`(${a}/${b})`);
    level = next;
  }
  return level;
}

describe('Scambler: number of notions of validity per order', () => {
  // N_0 = 2 (S and T); N_{k+1} = N_k²: 2, 4, 16, 256, 65 536
  const expected = [2, 4, 16, 256, 65536];

  derived('MET-18-30', 'Sca20a Def. 10, p. 356 [D]: N_{k+1} = N_k² by enumeration', () => {
    for (let k = 0; k <= 4; k++) {
      const ns = notions(k);
      expect(new Set(ns).size, `depth ${k}`).toBe(ns.length);
      expect(ns.length, `depth ${k}`).toBe(expected[k]);
      if (k > 0) expect(ns.length).toBe(notions(k - 1).length ** 2);
    }
  });

  derived(
    'MET-18-31',
    'Sca20b Defs. 2-3, p. 1081 [D]: the count is 2^(2^k), so 65 536 belongs to depth 4',
    () => {
      for (let k = 0; k <= 5; k++) {
        const n = 2n ** (2n ** BigInt(k));
        if (k <= 4) expect(Number(n)).toBe(expected[k]);
        if (k > 0) expect(n).toBe((2n ** (2n ** BigInt(k - 1))) ** 2n);
      }
      // depth 5 would already give 2^32, not 65 536
      expect(2n ** (2n ** 5n)).toBe(4294967296n);
    },
  );
});
