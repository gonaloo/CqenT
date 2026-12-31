// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// G3ip here has neg and top primitive (NvP01 defines neg A as A > bot and top as bot > bot).
// Check that it derives exactly what the reduced calculus (only and/or/imp/bot) derives
// after the translation neg A -> A > bot, top -> bot > bot.

import fc from 'fast-check';
import { describe, expect } from 'vitest';
import { search, searchLogic } from '../../core/search/backward';
import { two } from '../../core/sequents/construct';
import { app, atom, cst } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { derived } from '../helpers/fact';
import { reg } from '../helpers/registry';

const reduced = reg.compileDoc({
  ...reg.logicDoc('g3ip'),
  id: 'g3ip-reduced',
  language: { connectives: ['and', 'or', 'imp'], constants: ['bot'], display: { imp: '⊃' } },
});

function translate(f: Formula): Formula {
  switch (f.kind) {
    case 'atom':
      return f;
    case 'const':
      return f.id === 'top' ? app('imp', cst('bot'), cst('bot')) : f;
    case 'pred':
    case 'quant':
      return f;
    case 'app':
      return f.op === 'neg'
        ? app('imp', translate(f.args[0] as Formula), cst('bot'))
        : { kind: 'app', op: f.op, args: f.args.map(translate) };
  }
}

const atomArb = fc.constantFrom('p', 'q', 'r').map(atom);
function formulaArb(depth: number): fc.Arbitrary<Formula> {
  const leaf = fc.oneof(atomArb, fc.constantFrom(cst('top'), cst('bot')));
  if (depth === 0) return leaf;
  const sub = formulaArb(depth - 1);
  return fc.oneof(
    leaf,
    sub.map((a) => app('neg', a)),
    fc.tuple(sub, sub).map(([a, b]) => app('and', a, b)),
    fc.tuple(sub, sub).map(([a, b]) => app('or', a, b)),
    fc.tuple(sub, sub).map(([a, b]) => app('imp', a, b)),
  );
}
const f2 = formulaArb(2);
const seqArb = fc
  .tuple(fc.array(f2, { maxLength: 2 }), fc.array(f2, { maxLength: 1 }))
  .map(([l, r]) => two('multiset', l, r));

describe('derived: G3ip with primitive neg/top agrees with the translation to bot', () => {
  derived('G3IP-neg-top', 'NvP01 p. 52: neg A := A > bot; top := bot > bot', () => {
    fc.assert(
      fc.property(seqArb, (s) => {
        if (s.fmt !== 'two') throw new Error('unexpected format');
        const t = two('multiset', s.left.map(translate), s.right.map(translate));
        const a = searchLogic(reg, 'g3ip', s);
        const b = search(reduced.calculus, t, {
          maxDepth: reduced.search.depth,
          complete: reduced.search.complete,
          loopModuloContraction: reduced.search.loopModuloContraction,
        });
        expect(a.status).not.toBe('unknown');
        expect(b.status).not.toBe('unknown');
        expect(a.status === 'proved').toBe(b.status === 'proved');
      }),
      { seed: 20260216, numRuns: 200 },
    );
  });
});
