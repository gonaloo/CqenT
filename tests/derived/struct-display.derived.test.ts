// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// DSP-01 [F] (display theorem), checked on samples. Sources: Bel82 Theorem 3.2 (pp. 381-382),
// Wan98 Theorem 3.4 (p. 34), Pao02 Prop. 4.6 (p. 134); docs/fichas/display.md, DSP-01.
// Statement: for every sequent S and every antecedent (consequent) part X of S there is a sequent
// display-equivalent to S whose antecedent (consequent) is exactly X.
//
// Method: the equivalences of Bel82 section 3.2 (scheme P, p. 381), written in memory as one rule per
// ordered pair, and a breadth-first closure of the equivalence class of S under them, with the
// matcher of the engine (struct patterns) and the canonical form of `Struct`. The closure is cut
// by size; a sample whose theorem witness is not reached inside the cut would fail the test
// (that would show an error of ours, not of the literature). The operators are not `ac`:
// the commutativity of ∘ in the consequent is part of the rows (row 2).

import { describe, expect, it } from 'vitest';
import { ruleCandidates } from '../../core/rules/match';
import { parsePremisePat, parseSequentPat } from '../../core/rules/parsePattern';
import type { Calculus, RuleSchema } from '../../core/rules/types';
import { equalSequent, sequentKey } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import { printSequent } from '../../core/sequents/print';
import { structKey } from '../../core/sequents/struct';
import type { Struct } from '../../core/sequents/struct';
import type { Sequent } from '../../core/sequents/types';
import { makeSignature } from '../../core/syntax/signature';
import { DECLS } from '../helpers/signatures';
import { mkCalculus } from '../helpers/calc';

const neg = DECLS['neg'];
if (neg === undefined) throw new Error('fixture');
const sig = makeSignature([neg], {
  structOps: [
    { id: 'star', arity: 1, unicode: '*', latex: '^{*}', fixity: 'postfix', prec: 5 },
    {
      id: 'comp',
      arity: 2,
      unicode: '∘',
      aliases: ['%'],
      latex: '\\circ',
      fixity: 'infixl',
      prec: 2,
    },
  ],
});
const parse = (t: string): Sequent => parseSequent(t, sig, 'multiset', undefined, { struct: true });

// Bel82 p. 381, scheme P: mutually equivalent sequents (rows 1 to 3).
const ROWS: readonly (readonly string[])[] = [
  ['X ∘ Y ⇒ Z', 'X ⇒ Y* ∘ Z'],
  ['X ⇒ Y ∘ Z', 'X ∘ Y* ⇒ Z', 'X ⇒ Z ∘ Y'],
  ['X ⇒ Y', 'Y* ⇒ X*', 'X** ⇒ Y'],
];

function calculus(): Calculus {
  const opts = { vars: true, struct: true } as const;
  const rules: RuleSchema[] = [];
  ROWS.forEach((row, r) => {
    row.forEach((from, i) =>
      row.forEach((to, j) => {
        if (i === j) return;
        rules.push({
          id: `row${r + 1}:${i}>${j}`,
          label: { unicode: `D${r + 1}`, latex: `D${r + 1}` },
          premises: [parsePremisePat(to, sig, opts)],
          conclusion: parseSequentPat(from, sig, opts),
          conditions: [],
          role: 'structural',
          structural: { kind: 'other' },
          search: false,
        });
      }),
    );
  });
  return mkCalculus('bel82-p', sig, { fmt: 'struct', ctx: 'multiset' }, rules);
}
const calc = calculus();

const size = (s: Struct): number =>
  s.kind === 'leaf' ? 1 : 1 + s.args.reduce((n, a) => n + size(a), 0);
const seqSize = (s: Sequent): number => (s.fmt === 'struct' ? size(s.left) + size(s.right) : 0);

/** The equivalence class of `s` under the rows, cut by size and by the number of states. */
function closure(s: Sequent, slack: number, cap: number): Map<string, Sequent> {
  const limit = seqSize(s) + slack;
  const seen = new Map<string, Sequent>([[sequentKey(s), s]]);
  const queue: Sequent[] = [s];
  while (queue.length > 0 && seen.size < cap) {
    const cur = queue.shift() as Sequent;
    for (const rule of calc.rules.values()) {
      for (const cand of ruleCandidates(calc, rule, cur)) {
        const next = cand.premises[0];
        if (next === undefined || seqSize(next) > limit) continue;
        const k = sequentKey(next);
        if (seen.has(k)) continue;
        seen.set(k, next);
        queue.push(next);
      }
    }
  }
  return seen;
}

type Part = { readonly key: string; readonly text: string };

/** Antecedent and consequent parts of `S` (Bel82 p. 379): positive and negative substructures. */
function parts(s: Sequent): { ant: Part[]; cons: Part[] } {
  if (s.fmt !== 'struct') throw new Error('struct sequent expected');
  const ant = new Map<string, Part>();
  const cons = new Map<string, Part>();
  const walk = (x: Struct, positive: boolean, side: 'left' | 'right'): void => {
    // a substructure is positive (even number of stars above) or negative
    const isAnt = (side === 'left') === positive;
    const p = { key: structKey(x), text: structKey(x) };
    (isAnt ? ant : cons).set(p.key, p);
    if (x.kind === 'node')
      x.args.forEach((a) => walk(a, x.op === 'star' ? !positive : positive, side));
  };
  walk(s.left, true, 'left');
  walk(s.right, true, 'right');
  return { ant: [...ant.values()], cons: [...cons.values()] };
}

const SAMPLES = [
  'p ⇒ q',
  'p ∘ q ⇒ r',
  'p ⇒ q ∘ r',
  'p* ⇒ q',
  'p ⇒ q*',
  '(p ∘ q)* ⇒ r',
  'p ∘ q* ⇒ r',
  'p ⇒ (q ∘ r)*',
  'p* ∘ q ⇒ r*',
];

describe('DSP-01 [F] display theorem (Bel82 Thm 3.2; Wan98 Thm 3.4; Pao02 Prop 4.6), on samples', () => {
  for (const text of SAMPLES) {
    it(`${text}`, () => {
      const s = parse(text);
      const cls = closure(s, 6, 6000);
      const members = [...cls.values()].filter((x) => x.fmt === 'struct');
      const { ant, cons } = parts(s);
      expect(ant.length + cons.length).toBeGreaterThan(0);
      // the class is closed under the rows we used: it contains S and is symmetric by construction
      expect(cls.has(sequentKey(s))).toBe(true);
      for (const a of ant) {
        const hit = members.find((m) => m.fmt === 'struct' && structKey(m.left) === a.key);
        expect(hit, `antecedent part ${a.text} of ${text}`).toBeDefined();
      }
      for (const c of cons) {
        const hit = members.find((m) => m.fmt === 'struct' && structKey(m.right) === c.key);
        expect(hit, `consequent part ${c.text} of ${text}`).toBeDefined();
      }
    });
  }

  it('is not vacuous: a structure that is not a part never becomes a whole side', () => {
    const cls = closure(parse('p ∘ q ⇒ r'), 6, 6000);
    const swapped = parse('q ∘ p ⇒ r');
    if (swapped.fmt !== 'struct') throw new Error('format');
    const hits = [...cls.values()].filter(
      (m) => m.fmt === 'struct' && structKey(m.left) === structKey(swapped.left),
    );
    // q ∘ p (the other order) is not a part of p ∘ q ⇒ r
    expect(hits).toHaveLength(0);
  });

  it('the witnesses are display-equivalent: every member of the class prints and parses back', () => {
    const cls = closure(parse('p ∘ q ⇒ r'), 4, 2000);
    for (const m of cls.values()) {
      expect(equalSequent(parse(printSequent(m, sig, 'ascii')), m)).toBe(true);
    }
  });
});
