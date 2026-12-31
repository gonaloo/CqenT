// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Facts deduced by the reader (not stated in the sources): docs/fichas/lk-lj-estructurales.md
// H13, H14 and doubt 9. If one fails, report it to the architect (do not edit it away).

import fc from 'fast-check';
import { describe, expect } from 'vitest';
import { search, searchLogic } from '../../core/search/backward';
import { two } from '../../core/sequents/construct';
import { parseSequent } from '../../core/sequents/parse';
import { app, atom } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { derived } from '../helpers/fact';
import { expectProved, reg } from '../helpers/registry';

function noStructural(id: string, switches: Record<string, 'off'>) {
  return reg.compileDoc({
    ...reg.logicDoc('lk'),
    id,
    extends: 'lk',
    switches,
    search: { complete: true },
    equivalent_to: [],
  });
}

function refutedWithout(id: string, switches: Record<string, 'off'>, text: string): boolean {
  const l = noStructural(id, switches);
  const s = parseSequent(text, l.calculus.signature, 'multiset');
  const r = search(l.calculus, s, { complete: true, maxDepth: l.search.depth });
  return r.status === 'refuted';
}

describe('derived: weakening is needed (LKJ-H13, H14)', () => {
  derived('LKJ-H13', 'reader: p, p ⇒ p needs left weakening', () => {
    expectProved('lk', 'p, p ⇒ p');
    expect(
      refutedWithout(
        'lk-no-wl',
        { weakening_left: 'off', contraction_left: 'off', contraction_right: 'off' },
        'p, p ⇒ p',
      ),
    ).toBe(true);
  });

  derived('LKJ-H14', 'reader: p ⇒ p, p needs right weakening', () => {
    expectProved('lk', 'p ⇒ p, p');
    expect(
      refutedWithout(
        'lk-no-wr',
        { weakening_right: 'off', contraction_left: 'off', contraction_right: 'off' },
        'p ⇒ p, p',
      ),
    ).toBe(true);
  });
});

const atomArb = fc.constantFrom('p', 'q', 'r').map(atom);
function formulaArb(depth: number): fc.Arbitrary<Formula> {
  if (depth === 0) return atomArb;
  const sub = formulaArb(depth - 1);
  return fc.oneof(
    atomArb,
    sub.map((a) => app('neg', a)),
    fc.tuple(sub, sub).map(([a, b]) => app('and', a, b)),
    fc.tuple(sub, sub).map(([a, b]) => app('or', a, b)),
    fc.tuple(sub, sub).map(([a, b]) => app('imp', a, b)),
  );
}
const f2 = formulaArb(2);
const smallArb = fc
  .tuple(fc.array(f2, { maxLength: 2 }), fc.array(f2, { maxLength: 1 }))
  .map(([l, r]) => two('multiset', l, r));

describe('derived: LK and G3cp derive the same sequents (doubt 9)', () => {
  derived('LKJ-lk-g3cp', 'transitivity through CL2 (NvP01 + completeness of LK)', () => {
    fc.assert(
      fc.property(smallArb, (s) => {
        const lk = searchLogic(reg, 'lk', s);
        const g3 = searchLogic(reg, 'g3cp', s);
        if (lk.status === 'proved') expect(g3.status).toBe('proved'); // soundness of the LK search
        if (g3.status === 'proved') expect(lk.status).toBe('proved'); // and its practical completeness
      }),
      { seed: 20260216, numRuns: 100 },
    );
  });

  derived(
    'LKJ-lj-g3ip',
    'NvP01 Thm. 2.4.3 + Pao02 Def. 1.6: whatever LJ proves, G3ip proves',
    () => {
      const f = formulaArb(2);
      const arb = fc
        .tuple(fc.array(f, { maxLength: 2 }), fc.array(f, { maxLength: 1 }))
        .map(([l, r]) => two('multiset', l, r));
      fc.assert(
        fc.property(arb, (s) => {
          const lj = searchLogic(reg, 'lj', s);
          const g3 = searchLogic(reg, 'g3ip', s);
          if (lj.status === 'proved') expect(g3.status).toBe('proved');
          // Only soundness is checked: the backward search of LJ applies weakening at the leaves
          // only, so it can answer 'unknown' for sequents that need WR before neg_L (e.g.
          // ¬¬p, ¬(p ∨ p) ⇒ p ∧ ¬p). Negative answers come from G3ip (decision procedure).
        }),
        { seed: 20260216, numRuns: 100 },
      );
    },
  );
});
