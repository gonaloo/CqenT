// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

/**
 * P6.1e: FO-LHJ-01 of docs/fichas/primer-orden.md (§4.4, §10): the quantifier schemas 2.51, 2.52
 * and the two rules with variable condition of LHJ and LHK [Gen35, sec. V.2, pp. 419-420]. The
 * substitutions are given by hand and every step is replayed by the kernel (`infer`).
 */
import { describe, expect } from 'vitest';
import { infer, Proof } from '../../core/kernel';
import type { Subst } from '../../core/rules/types';
import { equalSequent } from '../../core/sequents/equal';
import type { Formula } from '../../core/syntax/formula';
import { fact } from '../helpers/fact';
import { fml, reg, seq } from '../helpers/hilbert';

const varT = (name: string) => ({ kind: 'var' as const, name });

/** `f`: formula metavariables (A, B, C); `t`: term metavariables, bound to variables; x := `x`. */
function step(
  logic: string,
  rule: string,
  f: Record<string, string>,
  t: Record<string, string> = {},
  from: Proof[] = [],
  x = 'x',
): Proof {
  const subst: Subst = {
    f: new Map<string, Formula | ReturnType<typeof varT>>([
      ...Object.entries(f).map(([k, v]) => [k, fml(logic, v)] as const),
      ...Object.entries(t).map(([k, v]) => [k, varT(v)] as const),
    ]) as Subst['f'],
    c: new Map(),
    l: new Map(),
    v: new Map([['x', x]]),
  };
  return infer(reg.logic(logic).calculus, rule, subst, from);
}

/** Modus ponens: from ⊢ a and ⊢ a ⊃ b infer ⊢ b. */
function mp(logic: string, a: string, b: string, pa: Proof, pab: Proof): Proof {
  const subst: Subst = {
    f: new Map([
      ['A', fml(logic, a)],
      ['B', fml(logic, b)],
    ]),
    c: new Map([
      ['Γ', []],
      ['Δ', []],
    ]),
    l: new Map(),
  };
  return infer(reg.logic(logic).calculus, 'MP', subst, [pa, pab]);
}

function proves(logic: string, p: Proof, goal: string): void {
  expect(Proof.isProof(p)).toBe(true);
  expect(p.hypotheses).toEqual([]);
  expect(equalSequent(p.conclusion, seq(logic, goal)), goal).toBe(true);
}

describe('LHJ and LHK with quantifiers (Gen35 sec. V.2)', () => {
  fact('FO-LHJ-01', 'Gen35 p. 419-420: schemas 2.51 and 2.52 are axioms', () => {
    for (const id of ['fo-lhj', 'fo-lhk']) {
      proves(id, step(id, 'G2_51', { A: 'P(x)' }, { t: 'y' }), '⊢ (∀x P(x)) ⊃ P(y)');
      proves(id, step(id, 'G2_52', { A: 'P(x)' }, { t: 'y' }), '⊢ P(y) ⊃ (∃x P(x))');
    }
  });

  fact('FO-LHJ-01 (rules)', 'Gen35 p. 420: the rules for ∀ and ∃, variable a not in the lower formula', () => {
    const id = 'fo-lhj';
    const inst = step(id, 'G2_51', { A: 'P(x)' }, { t: 'y' });
    const all = step(id, 'G_all', { C: '∀x P(x)', A: 'P(z)' }, { y: 'y' }, [inst], 'z');
    proves(id, all, '⊢ (∀x P(x)) ⊃ (∀z P(z))');

    const intro = step(id, 'G2_52', { A: 'P(x)' }, { t: 'y' });
    const ex = step(id, 'G_ex', { C: '∃x P(x)', A: 'P(z)' }, { y: 'y' }, [intro], 'z');
    proves(id, ex, '⊢ (∃z P(z)) ⊃ (∃x P(x))');
  });

  fact('FO-LHJ-01 (condition)', 'Gen35 p. 420: a free in the lower formula is rejected', () => {
    const id = 'fo-lhj';
    const self = step(id, 'G2_11', { A: 'P(y)' });
    // ⊢ P(y) ⊃ P(y) does not give ⊢ P(y) ⊃ ∀x P(x), nor ⊢ (∃x P(x)) ⊃ P(y)
    expect(() => step(id, 'G_all', { C: 'P(y)', A: 'P(x)' }, { y: 'y' }, [self])).toThrow();
    expect(() => step(id, 'G_ex', { C: 'P(y)', A: 'P(x)' }, { y: 'y' }, [self])).toThrow();
  });

  fact('FO-LHJ-01 (derivation)', 'Gen35 p. 419-420 [D]: modus ponens detaches an instance of 2.51', () => {
    const id = 'fo-lhj';
    const closed = step(id, 'G2_11', { A: 'P(z)' });
    const k = step(id, 'G2_12', { A: 'P(z) ⊃ P(z)', B: '∀x Q(x)' });
    const imp = mp(id, 'P(z) ⊃ P(z)', '(∀x Q(x)) ⊃ (P(z) ⊃ P(z))', closed, k);
    proves(id, imp, '⊢ (∀x Q(x)) ⊃ (P(z) ⊃ P(z))');
  });
});
