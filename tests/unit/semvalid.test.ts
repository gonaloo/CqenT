// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

/**
 * P6.2b: the `valid(A ⇒ B)` side condition (V27, R7.3). It is evaluated by truth tables
 * (core/semantics/classical-valid.ts) and must fail loudly, never pass, when it cannot be decided.
 */
import fc from 'fast-check';
import { describe, expect, it } from 'vitest';
import { assume, infer, KernelError } from '../../core/kernel';
import { check } from '../../core/meta/validity';
import { checkCondition, ConditionError } from '../../core/rules/conditions';
import { parseCondition, parseSequentPat } from '../../core/rules/parsePattern';
import type { Calculus, RuleSchema } from '../../core/rules/types';
import { two } from '../../core/sequents/construct';
import { parseSequent } from '../../core/sequents/parse';
import { MAX_CLASSICAL_ATOMS } from '../../core/semantics/classical-valid';
import { app, atom } from '../../core/syntax/formula';
import { ParseError } from '../../core/syntax/parse';
import { mkCalculus, subst } from '../helpers/calc';
import { cllSig } from '../helpers/signatures';
import { F, formulaArb, klmSig as sig } from '../helpers/klm-eval';
import { CL } from '../helpers/meta';

const plain = mkCalculus('plain', sig, { fmt: 'two', ctx: 'multiset' }, []);
const FC = { seed: 20261221, numRuns: 150 };

// LLE and RW of KLM as in-memory rules over the `|∼` arrow (KLM 1990, Left Logical Equivalence and
// Right Weakening); the condition is what makes them sound.
const arrow = '|∼' as const;
const pat = (t: string) => parseSequentPat(t, sig, { vars: true, arrow });
const rule = (id: string, premise: string, conclusion: string, when: string[]): RuleSchema => ({
  id,
  label: { unicode: id, latex: id },
  premises: [pat(premise)],
  conclusion: pat(conclusion),
  conditions: when.map((c) => parseCondition(c, sig)),
  role: 'operational',
});
const klm: Calculus = mkCalculus(
  'klm-toy',
  sig,
  { fmt: 'two', ctx: 'multiset', minLeft: 1, maxLeft: 1, minRight: 1, maxRight: 1, arrow },
  [
    rule('LLE', 'A |∼ C', 'B |∼ C', ['valid(A ⇒ B)', 'valid(B ⇒ A)']),
    rule('RW', 'A |∼ B', 'A |∼ C', ['valid(B ⇒ C)']),
  ],
);
const seq = (t: string) => parseSequent(t, sig, 'multiset', arrow);

describe('valid(…): parsing', () => {
  it('parses a whole two-sided sequent, commas included', () => {
    const c = parseCondition('valid(Γ, A ⇒ B, Δ)', sig);
    expect(c.kind).toBe('semValid');
    if (c.kind !== 'semValid') return;
    expect(c.seq.fmt).toBe('two');
    expect(c.seq.left.map((i) => i.kind)).toEqual(['cvar', 'one']);
    expect(c.seq.right.map((i) => i.kind)).toEqual(['one', 'cvar']);
  });

  it('parses the ASCII arrow and nests under not / any', () => {
    const c = parseCondition('not(valid(A => B))', sig);
    expect(c.kind).toBe('not');
    expect(parseCondition('any(valid(A ⇒ B), empty(Γ))', sig).kind).toBe('any');
  });

  it('rejects a missing sequent, a one-sided sequent and a sequent without arrow', () => {
    expect(() => parseCondition('valid()', sig)).toThrow(ParseError);
    expect(() => parseCondition('valid(A)', sig)).toThrow(ParseError);
    expect(() => parseCondition('valid(⊢ A)', sig)).toThrow(ParseError);
    expect(() => parseCondition('valid(A ⇏ B)', sig)).toThrow(ParseError);
    expect(() => parseCondition('valid(A ⇒ B ⇒ C)', sig)).toThrow(ParseError);
  });

  it('parse then evaluate agrees with the same sequent parsed as a concrete one', () => {
    const c = parseCondition('valid(A, B ⇒ A ∧ B)', sig);
    expect(checkCondition(c, subst({ A: F('p'), B: F('q ∨ p') }), plain)).toBe(
      check(CL, two('multiset', [F('p'), F('q ∨ p')], [F('p ∧ (q ∨ p)')])).valid,
    );
  });
});

describe('valid(…): evaluation by truth tables', () => {
  const cond = parseCondition('valid(A ⇒ B)', sig);
  const holds = (a: string, b: string) => checkCondition(cond, subst({ A: F(a), B: F(b) }), plain);

  it('decides known cases', () => {
    expect(holds('p ∧ q', 'p')).toBe(true);
    expect(holds('p', 'p ∨ q')).toBe(true);
    expect(holds('p', 'q')).toBe(false);
    expect(holds('p ⊃ q', '¬p ∨ q')).toBe(true);
    expect(holds('⊥', 'p')).toBe(true);
    expect(holds('p', '⊤')).toBe(true);
    expect(holds('⊤', 'p')).toBe(false);
  });

  it('coincides with the semantic check of CL on random formulas (<= 3 atoms)', () => {
    const f = formulaArb(['p', 'q', 'r'], 3);
    fc.assert(
      fc.property(f, f, (a, b) => {
        const sem = check(CL, two('multiset', [a], [b])).valid;
        expect(checkCondition(cond, subst({ A: a, B: b }), plain)).toBe(sem);
      }),
      FC,
    );
  });

  it('reads context variables (Γ ⇒ Δ)', () => {
    const c = parseCondition('valid(Γ ⇒ Δ)', sig);
    const s = (l: string[], r: string[]) => subst({}, { Γ: l.map(F), Δ: r.map(F) });
    expect(checkCondition(c, s(['p', 'p ⊃ q'], ['q']), plain)).toBe(true);
    expect(checkCondition(c, s(['p'], ['q']), plain)).toBe(false);
    expect(checkCondition(c, s([], []), plain)).toBe(false);
    expect(checkCondition(c, s([], ['p ∨ ¬p']), plain)).toBe(true);
  });

  it('negates under not(...)', () => {
    const c = parseCondition('not(valid(A ⇒ B))', sig);
    expect(checkCondition(c, subst({ A: F('p'), B: F('q') }), plain)).toBe(true);
    expect(checkCondition(c, subst({ A: F('p'), B: F('p') }), plain)).toBe(false);
  });
});

describe('valid(…): limits fail loudly (trusted base)', () => {
  const cond = parseCondition('valid(A ⇒ B)', sig);
  const conj = (n: number) =>
    Array.from({ length: n }, (_, i) => atom(`x${i}`)).reduce((a, b) => app('and', a, b));

  it('accepts exactly the maximum number of atoms', () => {
    expect(
      checkCondition(cond, subst({ A: conj(MAX_CLASSICAL_ATOMS), B: atom('x0') }), plain),
    ).toBe(true);
  });

  it('throws ConditionError above the limit, also under not(...)', () => {
    const s = subst({ A: conj(MAX_CLASSICAL_ATOMS + 1), B: atom('x0') });
    expect(() => checkCondition(cond, s, plain)).toThrow(ConditionError);
    expect(() => checkCondition(cond, s, plain)).toThrow(/more than the limit/);
    expect(() => checkCondition(parseCondition('not(valid(A ⇒ B))', sig), s, plain)).toThrow(
      ConditionError,
    );
  });

  it('throws ConditionError on a formula the evaluator does not read', () => {
    const odd = app('tensor', atom('p'), atom('q')); // declared in cllSig, no classical reading
    const lin = mkCalculus('lin', cllSig, { fmt: 'two', ctx: 'multiset' }, []);
    expect(() => checkCondition(cond, subst({ A: odd, B: atom('p') }), lin)).toThrow(
      ConditionError,
    );
  });

  it('throws ConditionError on an unbound variable', () => {
    expect(() => checkCondition(cond, subst({ A: atom('p') }), plain)).toThrow();
  });
});

describe('LLE and RW as in-memory rules: the kernel checks them', () => {
  const hyp = (t: string) => assume(klm, seq(t));

  it('LLE: accepted for logically equivalent antecedents', () => {
    const pr = infer(klm, 'LLE', subst({ A: F('p ⊃ q'), B: F('¬p ∨ q'), C: F('r') }), [
      hyp('p ⊃ q |∼ r'),
    ]);
    expect(pr.conclusion).toEqual(seq('¬p ∨ q |∼ r'));
  });

  it('LLE: rejected when the antecedents are not equivalent', () => {
    expect(() =>
      infer(klm, 'LLE', subst({ A: F('p'), B: F('p ∧ q'), C: F('r') }), [hyp('p |∼ r')]),
    ).toThrow(KernelError);
  });

  it('RW: accepted when the consequent is implied, rejected otherwise', () => {
    const pr = infer(klm, 'RW', subst({ A: F('p'), B: F('q ∧ r'), C: F('q') }), [
      hyp('p |∼ q ∧ r'),
    ]);
    expect(pr.conclusion).toEqual(seq('p |∼ q'));
    expect(() =>
      infer(klm, 'RW', subst({ A: F('p'), B: F('q'), C: F('q ∧ r') }), [hyp('p |∼ q')]),
    ).toThrow(KernelError);
  });

  it('a condition that cannot be decided makes the kernel reject the step', () => {
    const big = conjOf(MAX_CLASSICAL_ATOMS + 1);
    expect(() =>
      infer(klm, 'RW', subst({ A: F('p'), B: big, C: F('q') }), [
        assume(
          klm,
          parseSequent(`p |∼ ${printConj(MAX_CLASSICAL_ATOMS + 1)}`, sig, 'multiset', arrow),
        ),
      ]),
    ).toThrow(KernelError);
  });
});

function conjOf(n: number) {
  return Array.from({ length: n }, (_, i) => atom(`x${i}`)).reduce((a, b) => app('and', a, b));
}

function printConj(n: number): string {
  return Array.from({ length: n }, (_, i) => `x${i}`).join(' ∧ ');
}
