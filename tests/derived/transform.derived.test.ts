// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Derived facts [D] on the elimination of Cut/Mix and on admissible versus derivable
// (docs/fichas/eliminacion-corte.md: MET-14-05, MET-14-23 and the properties of P4.4).

import fc from 'fast-check';
import { describe, expect } from 'vitest';
import { Proof } from '../../core/kernel';
import { searchLogic } from '../../core/search/backward';
import { two } from '../../core/sequents/construct';
import { equalSequent } from '../../core/sequents/equal';
import type { Sequent } from '../../core/sequents/types';
import { app, atom } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { derivableLK, admissibleLK, classifyToken } from '../../core/transform/admissible';
import { tokenStatus } from '../../core/transform/ruleStatus';
import type { SemLookup } from '../../core/transform/ruleStatus';
import type { Token } from '../../core/transform/admissible';
import { eliminateCuts, mixNode, proofLeaf, renderTree } from '../../core/transform/cutelim';
import { derived } from '../helpers/fact';
import { reg } from '../helpers/registry';
import { ap, cutOn, lk, rulesUsed } from '../helpers/transform';

const FC = { seed: 20261221, numRuns: 40 };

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
const f1 = formulaArb(1);

const proveLK = (s: Sequent): Proof | null => {
  const res = searchLogic(reg, 'lk', s);
  return res.status === 'proved' ? res.proof : null;
};
const sq = (l: readonly Formula[], r: readonly Formula[]): Sequent => two('multiset', l, r);

// Formulas that entail A, and formulas entailed by A (all valid in LK).
const entailing = (a: Formula, c: Formula): Formula[] => [a, app('and', a, c), app('neg', app('neg', a))];
const entailed = (a: Formula, c: Formula): Formula[] => [a, app('or', a, c), app('imp', c, a), app('neg', app('neg', a))];

describe('Cut elimination: properties (P4.4)', () => {
  derived('P4.4-01', 'the result has no Cut or Mix, keeps the conclusion and every step is a kernel proof', () => {
    fc.assert(
      fc.property(
        f2,
        f1,
        f1,
        fc.nat(2),
        fc.nat(3),
        fc.array(f1, { maxLength: 1 }),
        fc.array(f1, { maxLength: 1 }),
        (a, c, d, i, j, gam, del) => {
          const left = proveLK(sq([(entailing(a, c)[i % 3] as Formula), ...gam], [a, ...del]));
          const mid = entailed(a, c)[j % 4] as Formula;
          const right = proveLK(sq([a, ...gam], [mid, ...del]));
          if (left === null || right === null) return;
          const cut = cutOn(left, right, a);
          const res = eliminateCuts(lk, cut);
          expect(res.omitted).toEqual([]);
          expect(res.status).toBe('done');
          const out = res.proof as Proof;
          expect(Proof.isProof(out)).toBe(true);
          expect(equalSequent(out.conclusion, cut.conclusion)).toBe(true);
          expect(rulesUsed(out)).not.toContain('cut_split');
          expect(res.steps.every((st) => Proof.isProof(st.proof) && equalSequent(st.proof.conclusion, cut.conclusion))).toBe(true);
          // a second cut on the result stays eliminable (nested cuts)
          const third = proveLK(sq([mid, d], [mid, d]));
          if (third === null) return;
          const cut2 = cutOn(cut, third, mid);
          const res2 = eliminateCuts(lk, cut2);
          expect(res2.status).toBe('done');
          expect(rulesUsed(res2.proof as Proof)).not.toContain('cut_split');
        },
      ),
      FC,
    );
  });

  derived('MET-14-23', 'TB25 pp. 47-48: Mix from Cut with n = m = 2 verifies in the kernel', () => {
    const p = atom('p');
    const id = ap('id', 'p ⇒ p');
    const l = ap('WR', 'p ⇒ p, p', id);
    const r = ap('WL', 'p, p ⇒ p', id);
    const proof = renderTree(lk, mixNode(p, proofLeaf(l), proofLeaf(r)));
    expect(Proof.isProof(proof)).toBe(true);
    expect(equalSequent(proof.conclusion, ap('WL', 'p, p ⇒ p', id).conclusion)).toBe(false);
    expect(equalSequent(proof.conclusion, sq([p], [p]))).toBe(true);
    expect(rulesUsed(proof)).toContain('cut_split');
  });
});

describe('Admissible versus derivable: derived (P4.4)', () => {
  derived('MET-14-05', 'TB25 p. 32: Meta Disjunctive Syllogism is admissible and derivable', () => {
    const p = atom('p');
    const q = atom('q');
    const t = { premises: [sq([], [app('or', p, q)]), sq([], [app('neg', p)])], conclusion: sq([], [q]) };
    expect(classifyToken(t)).toEqual({ admissible: true, derivable: true });
  });

  derived('P4.4-02', 'a token whose premises cannot both be provable is admissible whatever its conclusion', () => {
    fc.assert(
      fc.property(f1, f1, (a, b) => {
        const t = { premises: [sq([], [a]), sq([a], [])], conclusion: sq([], [b]) };
        expect(admissibleLK(t)).toBe(true);
        if (!derivableLK(t)) return;
        expect(admissibleLK(t)).toBe(true);
      }),
      FC,
    );
  });
});

describe('Status of tokens across calculi (P4.4c, R6.1)', () => {
  const p = atom('p');
  const q = atom('q');
  const sem: SemLookup = (id, o) => reg.semLogic(id, o);
  const status = (logic: string, t: Token): string => tokenStatus(reg.logic(logic), t, sem).status;
  const sqs: Sequent[] = [];
  for (const l of [[], [p]]) for (const r of [[], [p], [app('neg', p)], [app('imp', p, q)]]) sqs.push(sq(l, r));

  derived('MET-14-11b', 'derivable tokens grow from LK^-c to LK^+E-c to LK, and each step is strict (pool of tokens) [D]', () => {
    let strictLow = false;
    let strictHigh = false;
    for (const a of sqs) {
      for (const b of sqs) {
        for (const c of sqs) {
          const t = { premises: [a, b], conclusion: c };
          const low = status('st-lk', t) === 'derivable';
          const mid = status('lk-c-e', t) === 'derivable';
          const high = status('lk', t) === 'derivable';
          if (low) expect(mid, JSON.stringify(t)).toBe(true);
          if (mid) expect(high, JSON.stringify(t)).toBe(true);
          strictLow ||= mid && !low;
          strictHigh ||= high && !mid;
        }
      }
    }
    expect(strictLow).toBe(true);
    expect(strictHigh).toBe(true);
  });

  derived('P4.4c-01', 'a calculus without `rule_derivability` that is not LK gives unknown, never a guess [D]', () => {
    const t = { premises: [sq([], [p])], conclusion: sq([], [q]) };
    expect(status('lj', t)).toBe('unknown');
    expect(tokenStatus(reg.logic('lj'), t, sem).basis).toEqual({ kind: 'none' });
  });

  derived('P4.4c-02', 'the basis of a verdict is the cited theorem or the LK tables [D]', () => {
    const t = { premises: [sq([], [p])], conclusion: sq([], [p]) };
    expect(tokenStatus(reg.logic('lk-c-e'), t, sem).basis.kind).toBe('theorem');
    expect(tokenStatus(reg.logic('lk'), t, sem).basis.kind).toBe('lk-tables');
  });
});
