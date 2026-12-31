// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import fc from 'fast-check';
import { describe, expect, it } from 'vitest';
import {
  anti,
  inf,
  infDepth,
  labelled,
  litem,
  meta,
  one,
  SequentError,
  three,
  two,
} from '../../core/sequents/construct';
import { equalSequent, sequentKey } from '../../core/sequents/equal';
import { formatViolation } from '../../core/sequents/format';
import { barLabel, labelDepth, LabelError, pairLabel, S, T } from '../../core/sequents/labels';
import { parseSequent } from '../../core/sequents/parse';
import { printSequent } from '../../core/sequents/print';
import type { ContextKind, Sequent } from '../../core/sequents/types';
import { atom } from '../../core/syntax/formula';
import { ParseError } from '../../core/syntax/parse';
import { classicalSig, fullSig } from '../helpers/signatures';

const p = atom('p');
const q = atom('q');
const r = atom('r');

describe('canonical constructors', () => {
  it('multisets ignore order but keep multiplicity', () => {
    expect(equalSequent(two('multiset', [p, q], [r]), two('multiset', [q, p], [r]))).toBe(true);
    expect(equalSequent(two('multiset', [p, p, q], []), two('multiset', [p, q], []))).toBe(false);
    expect(equalSequent(two('multiset', [p, q, p], []), two('multiset', [q, p, p], []))).toBe(true);
  });

  it('sets ignore order and repetitions', () => {
    expect(equalSequent(two('set', [p, p, q], [r, r]), two('set', [q, p], [r]))).toBe(true);
  });

  it('sequences keep order and repetitions', () => {
    expect(equalSequent(two('sequence', [p, q], []), two('sequence', [q, p], []))).toBe(false);
    expect(equalSequent(two('sequence', [p, p], []), two('sequence', [p], []))).toBe(false);
    expect(equalSequent(two('sequence', [p, q], [r]), two('sequence', [p, q], [r]))).toBe(true);
  });

  it('distinguishes formats and context kinds', () => {
    expect(equalSequent(two('multiset', [p], [q]), anti('multiset', [p], [q]))).toBe(false);
    expect(equalSequent(two('multiset', [p], []), two('set', [p], []))).toBe(false);
    expect(equalSequent(one('multiset', [p]), two('multiset', [], [p]))).toBe(false);
  });

  it('canonicalises labelled items and the inner sides of inferences', () => {
    const a = labelled('multiset', [litem(S, p), litem(T, q)], []);
    const b = labelled('multiset', [litem(T, q), litem(S, p)], []);
    expect(equalSequent(a, b)).toBe(true);
    const i1 = litem(pairLabel(S, T), inf([p, q], [r]));
    const i2 = litem(pairLabel(S, T), inf([q, p, p], [r]));
    expect(equalSequent(labelled('multiset', [i1], []), labelled('multiset', [i2], []))).toBe(true);
  });

  it('rejects a label whose level differs from the level of its body', () => {
    expect(() => litem(S, inf([p], [q]))).toThrow(SequentError);
    expect(() => litem(pairLabel(S, T), p)).toThrow(SequentError);
    expect(() =>
      litem(pairLabel(pairLabel(S, T), pairLabel(T, S)), inf([inf([p], [q])], [inf([r], [])])),
    ).not.toThrow();
  });

  it('requires homogeneous inferences and balanced label trees', () => {
    expect(() => inf([inf([p], [q])], [r])).toThrow(SequentError);
    expect(() => inf([inf([p], [q])], [inf([inf([p], [q])], [])])).toThrow(SequentError);
    expect(() => pairLabel(pairLabel(S, T), T)).toThrow(LabelError);
    expect(() => pairLabel(S, pairLabel(S, T))).toThrow(LabelError);
    expect(infDepth(inf([], []))).toBe(1);
    expect(infDepth(inf([inf([p], [q])], []))).toBe(2);
    expect(labelDepth(pairLabel(pairLabel(S, T), pairLabel(T, S)))).toBe(2);
  });

  it('meta sequents are sets of lower-level sequents', () => {
    const s1 = two('multiset', [p], [q]);
    const s2 = two('multiset', [q], [r]);
    const m1 = meta(1, false, [s1, s2, s1], [s2]);
    const m2 = meta(1, false, [s2, s1], [s2]);
    expect(equalSequent(m1, m2)).toBe(true);
    expect(() => meta(2, false, [s1], [])).toThrow(SequentError);
    expect(() => meta(1, false, [m1], [])).toThrow(SequentError);
    expect(() => meta(0, false, [], [])).toThrow(SequentError);
    expect(() => meta(2, false, [m1], [m2])).not.toThrow();
  });

  it('labels: bar swaps s and t and swaps the components of a pair', () => {
    expect(barLabel(S)).toEqual(T);
    expect(barLabel(T)).toEqual(S);
    expect(barLabel(pairLabel(S, T))).toEqual(pairLabel(T, S));
    const a = pairLabel(S, T);
    const b = pairLabel(T, S);
    expect(barLabel(pairLabel(a, b))).toEqual(pairLabel(b, a));
  });
});

describe('format conformance', () => {
  it('checks fmt, context, antecedent and succedent bounds, level and conclusions', () => {
    const lj = { fmt: 'two', ctx: 'multiset', maxRight: 1 } as const;
    expect(formatViolation(two('multiset', [p], [q]), lj)).toBeNull();
    expect(formatViolation(two('multiset', [p], [q, r]), lj)).toMatch(/succedent/);
    expect(formatViolation(two('set', [p], [q]), lj)).toMatch(/context/);
    expect(formatViolation(one('multiset', [p]), lj)).toMatch(/expected a 'two'/);
    const lambek = { fmt: 'two', ctx: 'sequence', minLeft: 1, maxRight: 1 } as const;
    expect(formatViolation(two('sequence', [], [p]), lambek)).toMatch(/antecedent/);
    const mf = { fmt: 'meta', ctx: 'set', level: 1, maxConclusions: 1 } as const;
    const s = two('multiset', [p], [q]);
    expect(formatViolation(meta(1, false, [s], [s]), mf)).toBeNull();
    expect(formatViolation(meta(1, false, [s], [s, two('multiset', [], [])]), mf)).toMatch(
      /conclusions/,
    );
    expect(formatViolation(meta(2, false, [meta(1, false, [], [])], []), mf)).toMatch(/level/);
  });
});

const sample = (ctx: ContextKind): [string, Sequent][] => [
  ['p, q ⇒ r', two(ctx, [p, q], [r])],
  ['⇒', two(ctx, [], [])],
  ['⇒ p ∨ ¬p', two(ctx, [], [parseOr()])],
  ['p ⇏ q', anti(ctx, [p], [q])],
  ['⊢ p, q', one(ctx, [p, q])],
  ['⊢', one(ctx, [])],
  ['p | q | r', three(ctx, [p], [q], [r])],
  ['| p |', three(ctx, [], [p], [])],
  ['s:p, t:q ⇒ t:r', labelled(ctx, [litem(S, p), litem(T, q)], [litem(T, r)])],
  ['st:(p ⇒ q) ⇒', labelled(ctx, [litem(pairLabel(S, T), inf([p], [q]))], [])],
  [
    '[p ⇒ q ; q ⇒ r] ⇒₁ [p ⇒ r]',
    meta(1, false, [two(ctx, [p], [q]), two(ctx, [q], [r])], [two(ctx, [p], [r])]),
  ],
  ['[] ⇒₁ [p ⇒ p]', meta(1, false, [], [two(ctx, [p], [p])])],
  ['[p ⇒ q] ⇏₁ []', meta(1, true, [two(ctx, [p], [q])], [])],
  [
    '[[p ⇒ q] ⇒₁ [q ⇒ r]] ⇒₂ [[p ⇒ r] ⇒₁ []]',
    meta(
      2,
      false,
      [meta(1, false, [two(ctx, [p], [q])], [two(ctx, [q], [r])])],
      [meta(1, false, [two(ctx, [p], [r])], [])],
    ),
  ],
];

function parseOr() {
  return {
    kind: 'app' as const,
    op: 'or',
    args: [p, { kind: 'app' as const, op: 'neg', args: [p] }],
  };
}

describe('sequent print / parse', () => {
  for (const ctx of ['multiset', 'sequence', 'set'] as const) {
    it(`parses and prints every format (${ctx})`, () => {
      for (const [text, expected] of sample(ctx)) {
        const parsed = parseSequent(text, classicalSig, ctx);
        expect(sequentKey(parsed), text).toBe(sequentKey(expected));
        for (const style of ['unicode', 'ascii'] as const) {
          const printed = printSequent(parsed, classicalSig, style);
          const again = parseSequent(printed, classicalSig, ctx);
          expect(sequentKey(again), `${style}: ${printed}`).toBe(sequentKey(parsed));
        }
      }
    });
  }

  it('accepts the ASCII spellings of the arrows', () => {
    const ctx = 'multiset';
    expect(parseSequent('p => q', classicalSig, ctx)).toEqual(two(ctx, [p], [q]));
    expect(parseSequent('p =/> q', classicalSig, ctx)).toEqual(anti(ctx, [p], [q]));
    expect(parseSequent('|- p', classicalSig, ctx)).toEqual(one(ctx, [p]));
    expect(parseSequent('[p => q] =>1 [p => q]', classicalSig, ctx)).toEqual(
      parseSequent('[p ⇒ q] ⇒₁ [p ⇒ q]', classicalSig, ctx),
    );
    expect(parseSequent('[p =/> q] =/>1 []', classicalSig, ctx)).toEqual(
      parseSequent('[p ⇏ q] ⇏₁ []', classicalSig, ctx),
    );
  });

  it('prints the documented unicode and LaTeX forms', () => {
    const s = parseSequent('[p ⇒ q ; q ⇒ r] ⇒₁ [p ⇒ r]', classicalSig, 'multiset');
    expect(printSequent(s, classicalSig, 'unicode')).toBe('[p ⇒ q ; q ⇒ r] ⇒₁ [p ⇒ r]');
    expect(printSequent(s, classicalSig, 'latex')).toBe(
      '[\\,p \\Rightarrow q \\,;\\, q \\Rightarrow r\\,] \\Rightarrow_{1} [\\,p \\Rightarrow r\\,]',
    );
    expect(printSequent(parseSequent('p ⇏ q', classicalSig, 'set'), classicalSig, 'latex')).toBe(
      'p \\nRightarrow q',
    );
    expect(printSequent(parseSequent('⊢ p', classicalSig, 'set'), classicalSig, 'latex')).toBe(
      '\\vdash p',
    );
    expect(
      printSequent(parseSequent('p | q | r', classicalSig, 'set'), classicalSig, 'latex'),
    ).toBe('p \\mid q \\mid r');
    expect(
      printSequent(parseSequent('s:p ⇒ t:q', classicalSig, 'set'), classicalSig, 'latex'),
    ).toBe('s{:}p \\Rightarrow t{:}q');
    // an inference item carries its label as the index of its arrow (LaTeX only)
    expect(
      printSequent(parseSequent('⇒ st:(p ⇒ q)', classicalSig, 'set'), classicalSig, 'latex'),
    ).toBe('\\Rightarrow (p \\Rightarrow^{st} q)');
    expect(
      printSequent(parseSequent('⇒ (ts)(st):((p ⇒ q) ⇒ (p ⇒ q))', classicalSig, 'set'), classicalSig, 'latex'),
    ).toBe('\\Rightarrow ((p \\Rightarrow q) \\Rightarrow^{(ts)(st)} (p \\Rightarrow q))');
  });

  it('rejects metavariables and malformed input in concrete sequents', () => {
    for (const bad of [
      'Γ ⇒ p',
      'A ⇒ A',
      'π',
      'p ⇒ q ⇒ r',
      'p ⇒₀ q',
      'p ⇒₁ q',
      'p,',
      'x:p ⇒ q',
      'p | q',
    ]) {
      expect(() => parseSequent(bad, classicalSig, 'multiset'), bad).toThrow(ParseError);
    }
    expect(() => parseSequent('[p ⇒ q] ⇒₂ []', classicalSig, 'multiset')).toThrow(SequentError);
  });

  it('round-trips random two-sided sequents with the full signature', () => {
    const f = fc.constantFrom(
      'p',
      'q',
      'r',
      'p ∧ q',
      'p ⊗ q',
      'p^⊥',
      '¬(p ∨ q)',
      '1',
      '1/2',
      'p / q',
    );
    const side = fc.array(f, { maxLength: 3 });
    fc.assert(
      fc.property(side, side, fc.constantFrom('multiset', 'sequence', 'set'), (l, rr, ctx) => {
        const text = `${l.join(', ')} ⇒ ${rr.join(', ')}`;
        const s = parseSequent(text, fullSig, ctx);
        for (const style of ['unicode', 'ascii'] as const) {
          if (!equalSequent(parseSequent(printSequent(s, fullSig, style), fullSig, ctx), s))
            return false;
        }
        return true;
      }),
      { numRuns: 200, seed: 7 },
    );
  });
});
