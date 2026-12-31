// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

/**
 * P6.1d-A, derived: sampled checks of the structural theorems of docs/fichas/primer-orden.md §6.1
 * (FO-G3C-06, 09 and FO-G3I-07), and the bounded search for FO-G3I-03 to 05 in G3i. Samples do not
 * prove the theorems, and «not found up to height k» does not prove underivability.
 */
import { describe, expect } from 'vitest';
import type { Proof } from '../../core/kernel';
import { refuteFO } from '../../core/semantics/fo';
import { printSequent } from '../../core/sequents/print';
import type { Formula } from '../../core/syntax/formula';
import { formulaKey } from '../../core/syntax/formulas';
import { derived } from '../helpers/fact';
import { expectProved, reg, run, seqOf } from '../helpers/registry';

const POOL = [
  '∀x P(x)',
  '∃x P(x)',
  'P(a)',
  '∀x Q(x)',
  '∀x (P(x) ⊃ Q(x))',
  '∃x (P(x) ∧ Q(x))',
  '(∀x P(x)) ∨ Q(a)',
  'P(a) ⊃ ⊥',
];

const proved = (logic: string, text: string): boolean => run(logic, text).status === 'proved';

const cache = new Map<string, { left: string[]; right: string }[]>();

/** Sequents `A ⇒ B` over the pool that a small search proves (the underivable ones are cut short). */
function derivable(logic: string): { left: string[]; right: string }[] {
  const hit = cache.get(logic);
  if (hit !== undefined) return hit;
  const out: { left: string[]; right: string }[] = [];
  for (const a of POOL)
    for (const b of POOL) if (run(logic, `${a} ⇒ ${b}`, { maxDepth: 8, maxNodes: 300 }).status === 'proved') out.push({ left: [a], right: b });
  cache.set(logic, out);
  return out;
}

const text = (left: readonly string[], right: string): string => `${left.join(', ')} ⇒ ${right}`;

/** The shape of a formula: its terms forgotten (subformulas are taken modulo instances, Def. 4.3.1). */
function shape(f: Formula): string {
  switch (f.kind) {
    case 'app':
      return `${f.op}(${f.args.map(shape).join(',')})`;
    case 'quant':
      return `${f.q}(${shape(f.body)})`;
    case 'pred':
      return f.op;
    default:
      return formulaKey(f);
  }
}
function subshapes(f: Formula, out: Set<string>): void {
  out.add(shape(f));
  if (f.kind === 'app') f.args.forEach((g) => subshapes(g, out));
  if (f.kind === 'quant') subshapes(f.body, out);
}

function checkSubformula(p: Proof, allowed: Set<string>, logic: string): void {
  const s = p.conclusion;
  if (s.fmt !== 'two') throw new Error('two-sided expected');
  for (const f of [...s.left, ...s.right])
    expect(allowed.has(shape(f)), printSequent(s, reg.logic(logic).calculus.signature)).toBe(true);
  p.premises.forEach((q) => checkSubformula(q, allowed, logic));
}

for (const [id, logic] of [
  ['FO-G3C-06', 'fo-g3c'],
  ['FO-G3I-07', 'fo-g3i'],
] as const) {
  describe(`${id}: structural properties, sampled (NvP01 §4.2-4.3)`, () => {
    const base = derivable(logic);

    derived(id, 'NvP01 Cor. 4.3.2: subformula property of the proofs found', () => {
      expect(base.length).toBeGreaterThan(8);
      for (const d of base) {
        const t = text(d.left, d.right);
        const r = run(logic, t);
        if (r.status !== 'proved') throw new Error(t);
        const s = seqOf(logic, t);
        if (s.fmt !== 'two') throw new Error('two-sided expected');
        const allowed = new Set<string>();
        [...s.left, ...s.right].forEach((f) => subshapes(f, allowed));
        checkSubformula(r.proof, allowed, logic);
      }
    });

    derived(id, 'NvP01 Thms. 4.2.2/4.2.4 and 4.2.7/4.2.9: weakening and contraction', () => {
      for (const d of base) {
        expectProved(logic, text([...d.left, 'R(a, b)'], d.right));
        expectProved(logic, text([...d.left, ...d.left], d.right));
      }
    });

    derived(id, 'NvP01 Thms. 4.2.5 and 4.2.10: Cut is admissible', () => {
      let cuts = 0;
      for (const d1 of base)
        for (const d2 of base) {
          if (d2.left[0] !== d1.right) continue;
          cuts++;
          expectProved(logic, text(d1.left, d2.right));
        }
      expect(cuts).toBeGreaterThan(10);
    });

    derived(id, 'NvP01 Lemmas 4.2.3 and 4.2.8: L∃ is invertible', () => {
      for (const c of ['∃x P(x)', '∃x (P(x) ∨ Q(x))', 'Q(a)']) {
        if (proved(logic, `∃x P(x) ⇒ ${c}`)) expectProved(logic, `P(z) ⇒ ${c}`);
      }
    });
  });
}

describe('FO-G3C-06: R∀ is invertible in G3c (NvP01 Lemma 4.2.8)', () => {
  derived('FO-G3C-06', 'NvP01 Lemma 4.2.8, p. 75', () => {
    for (const a of ['∀x P(x)', '∀x (P(x) ∧ Q(x))']) {
      expectProved('fo-g3c', `${a} ⇒ ∀y P(y)`);
      expectProved('fo-g3c', `${a} ⇒ P(z)`);
    }
  });
});

describe('FO-G3C-09: soundness on small domains (NvP01 Thm. 4.4.3, finite use [D])', () => {
  derived('FO-G3C-09', 'no proved sequent has a countermodel with |D| ≤ 2', () => {
    for (const logic of ['fo-g3c', 'fo-g3i']) {
      for (const d of derivable(logic)) {
        const s = seqOf(logic, text(d.left, d.right));
        if (s.fmt !== 'two') throw new Error('two-sided expected');
        expect(refuteFO(s, { maxSize: 2 }).kind).not.toBe('counter');
      }
    }
  });
});

describe('FO-G3I-03 to 05: not found in G3i up to a height (no claim of underivability)', () => {
  const goals: readonly (readonly [string, string])[] = [
    ['FO-G3I-03', '⇒ ((∀x (P(x) ⊃ ⊥)) ⊃ ⊥) ⊃ ∃x P(x)'],
    ['FO-G3I-04', '⇒ ((∀x (P(x) ∨ (P(x) ⊃ ⊥))) ⊃ ⊥) ⊃ ⊥'],
    ['FO-G3I-05', '⇒ (∀x (p ∨ Q(x))) ⊃ (p ∨ ∀x Q(x))'],
    ['FO-G3I-05', '⇒ (p ⊃ ∃x Q(x)) ⊃ ∃x (p ⊃ Q(x))'],
    ['FO-G3I-05', '⇒ ((∀x Q(x)) ⊃ p) ⊃ ∃x (Q(x) ⊃ p)'],
  ];
  for (const [id, goal] of goals) {
    derived(id, `NvP01 Thms. 4.3.5-4.3.7, height ≤ 12: ${goal}`, () => {
      expect(run('fo-g3i', goal, { maxDepth: 12, maxNodes: 20_000 }).status).toBe('unknown');
    });
  }
});
