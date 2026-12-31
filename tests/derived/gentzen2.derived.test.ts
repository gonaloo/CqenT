// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Facts deduced by the reader or by inspection ([D] in docs/fichas/gentzen-subestructurales-2.md, sections
// 6.1-6.8) and cross-checks of the Gentzen variants. If one fails, report it to the architect (do not edit
// it away).

import { describe, expect } from 'vitest';
import { ruleCandidates } from '../../core/rules/match';
import type { Sequent } from '../../core/sequents/types';
import type { Formula } from '../../core/syntax/formula';
import { atomsOfSeq, derivable, expectDerivable, expectUnderivable, gemProof, reg, runIn, seq } from '../helpers/gentzen2';
import { clnwDerivableExhaustive } from '../helpers/clnw-exhaustive';
import { derived } from '../helpers/fact';
import { satisfiesThree } from '../../core/semantics/sequent-sem';

const FS = ['p', 'q', 'p ∧ q', 'p ∨ q', 'p ⊃ q', '¬p'];
const LEFTS: string[][] = [[], ...FS.map((f) => [f]), ...FS.flatMap((a, i) => FS.slice(i).map((b) => [a, b]))];
const POOL1: string[] = LEFTS.flatMap((l) => FS.map((c) => `${l.join(', ')} ⇒ ${c}`));

describe('derived: G0i, G0c, G3ipm', () => {
  derived('GEN-G0-03', 'reader: G0c and G3cp derive the same sequents; G0i and G3ip the same single-succedent sequents (pool)', () => {
    const FC = ['p', 'q', 'p ∨ q', 'p ⊃ q', '¬p'];
    const sides: string[][] = [[], ...FC.map((f) => [f])];
    for (const l of sides) {
      for (const r of sides) {
        const t = `${l.join(', ')} ⇒ ${r.join(', ')}`;
        const a = derivable('g0c', t);
        const b = derivable('g3cp', t, { complete: true });
        expect(a, t).toBe(b);
      }
    }
    let both = 0;
    for (const t of POOL1) {
      const a = derivable('g0i', t);
      const b = derivable('g3ip', t);
      if (a) expect(b, t).toBe(true); // soundness of G0i w.r.t. G3ip
      if (b) {
        expect(a, `G0i misses ${t}`).toBe(true);
        both++;
      }
    }
    expect(both).toBeGreaterThan(30);
  });

  derived('GEN-G0-04', 'reader: Peirce is derivable in G0c and not in G0i', () => {
    expectDerivable('g0c', '⇒ ((p ⊃ q) ⊃ p) ⊃ p');
    expectUnderivable('g0i', '⇒ ((p ⊃ q) ⊃ p) ⊃ p');
  });

  derived('GEN-G0-05', 'reader: p & q ⇒ p and p ⇒ p ∨ q are derivable in G0i; ⇒ p ∨ ¬p is not', () => {
    expectDerivable('g0i', 'p ∧ q ⇒ p');
    expectDerivable('g0i', 'p ⇒ p ∨ q');
    expectUnderivable('g0i', '⇒ p ∨ ¬p');
  });

  derived('GEN-G3M-04', 'reader (NvP01 p. 114): ⇒ p, p ⊃ ⊥ is not derivable in G3ipm (the right comma is an intuitionistic disjunction); p ⇒ p, q is', () => {
    expectUnderivable('g3ipm', '⇒ p, p ⊃ ⊥', 'exhaustive');
    expectUnderivable('g3ipm', '⇒ p ∨ ¬p', 'exhaustive');
    expectDerivable('g3ipm', 'p ⇒ p, q');
  });

  derived('GEN-G3M-05', 'reader: ¬¬p ⇒ p and Peirce are not derivable in G3ipm', () => {
    expectUnderivable('g3ipm', '¬¬p ⇒ p', 'exhaustive');
    expectUnderivable('g3ipm', '⇒ ((p ⊃ q) ⊃ p) ⊃ p', 'exhaustive');
  });
});

describe('derived: G3ip with Gem-at, Wem-at and Raa-at', () => {
  derived('GEN-GEM-07', 'reader: ⇒ p ∨ ¬p, Peirce and ¬¬p ⇒ p are derivable with Gem-at (tactic of NvP01 Cor. 5.4.7)', () => {
    for (const t of ['⇒ p ∨ ¬p', '⇒ ((p ⊃ q) ⊃ p) ⊃ p', '¬¬p ⇒ p']) {
      const s = seq('g3ip-gem', t);
      const p = gemProof('g3ip-gem', s, atomsOfSeq(s));
      expect(p, t).not.toBeNull();
      expect(p?.hypotheses).toEqual([]);
    }
  });

  derived('GEN-RAA-04', 'reader: ¬¬p ⇒ p and ⇒ ¬¬p ⊃ p are derivable with Raa-at', () => {
    expectDerivable('g3ip-raa', '¬¬p ⇒ p');
    expectDerivable('g3ip-raa', '⇒ ¬¬p ⊃ p');
  });

  // Gödel's three-valued logic G3 (0 < ½ < 1; a ⊃ b is 1 if a ≤ b, else b) validates the weak excluded middle.
  const godel = (f: Formula, v: ReadonlyMap<string, number>): number => {
    if (f.kind === 'atom') return v.get(f.name) as number;
    if (f.kind === 'const') return f.id === 'bot' ? 0 : 2;
    if (f.kind !== 'app') throw new Error('formula');
    const [a, b] = f.args.map((x) => godel(x, v)) as [number, number];
    switch (f.op) {
      case 'and': return Math.min(a, b);
      case 'or': return Math.max(a, b);
      case 'imp': return a <= b ? 2 : b;
      default: throw new Error(f.op);
    }
  };
  const godelValid = (s: Sequent): boolean => {
    if (s.fmt !== 'two') throw new Error('two-sided');
    const atoms = atomsOfSeq(s);
    for (let m = 0; m < 3 ** atoms.length; m++) {
      const v = new Map(atoms.map((a, i) => [a, Math.floor(m / 3 ** i) % 3] as [string, number]));
      const l = s.left.length === 0 ? 2 : Math.min(...s.left.map((f) => godel(f, v)));
      const r = s.right.length === 0 ? 0 : Math.max(...s.right.map((f) => godel(f, v)));
      if (l > r) return false;
    }
    return true;
  };

  derived('GEN-WEM-04', 'reader: ⇒ p ∨ ¬p and Peirce are not derivable with Wem-at: every rule preserves validity in Gödel\'s G3 (checked on a pool), and G3 refutes both', () => {
    const calc = reg.logic('g3ip-wem').calculus;
    const FSm = ['p', 'q', 'p ∨ q', 'p ⊃ q', '¬p', '⊥'];
    const sides: string[][] = [[], ...FSm.map((f) => [f]), ...FSm.flatMap((a, i) => FSm.slice(i).map((b) => [a, b]))];
    let checked = 0;
    for (const l of sides) {
      for (const c of FSm) {
        const g = seq('g3ip-wem', `${l.join(', ')} ⇒ ${c}`);
        for (const rule of calc.rules.values()) {
          if (rule.id === 'wem_at') {
            for (const P of ['p', 'q']) {
              const prem = [`¬${P}`, `¬¬${P}`].map((x) => seq('g3ip-wem', `${[x, ...l].join(', ')} ⇒ ${c}`));
              if (prem.every(godelValid)) expect(godelValid(g), `wem_at ${P} on ${l} ⇒ ${c}`).toBe(true);
              checked++;
            }
            continue;
          }
          for (const cand of ruleCandidates(calc, rule, g)) {
            if (cand.unbound.length > 0) continue;
            if (cand.premises.every(godelValid)) expect(godelValid(g), `${rule.id} on ${l} ⇒ ${c}`).toBe(true);
            checked++;
          }
        }
      }
    }
    expect(checked).toBeGreaterThan(200);
    expect(godelValid(seq('g3ip-wem', '⇒ ¬p ∨ ¬¬p'))).toBe(true);
    expect(godelValid(seq('g3ip-wem', '⇒ p ∨ ¬p'))).toBe(false);
    expect(godelValid(seq('g3ip-wem', '⇒ ((p ⊃ q) ⊃ p) ⊃ p'))).toBe(false);
  });
});

describe('derived: G4ip', () => {
  derived('GEN-G4-03', 'plan P1.3: G3ip and G4ip derive the same sequents (exhaustive searches on a pool; NvP01 Thms. 5.5.3-5.5.5)', () => {
    const FS4 = ['p', 'q', 'p ∧ q', 'p ∨ q', 'p ⊃ q', '(p ⊃ q) ⊃ q', '(p ∧ q) ⊃ p', '(p ∨ q) ⊃ q'];
    const sides: string[][] = [[], ...FS4.map((f) => [f]), ...FS4.flatMap((a, i) => FS4.slice(i).map((b) => [a, b]))];
    let n = 0;
    for (const l of sides) {
      for (const c of ['p', 'q', 'p ∨ q', 'p ∧ q', 'q ⊃ p', '⊥', '¬p ∨ ¬¬p']) {
        const t = `${l.join(', ')} ⇒ ${c}`;
        const a = runIn('g4ip', t, { complete: true });
        const b = runIn('g3ip', t, { complete: true });
        expect(a.status, t).toBe(b.status);
        n++;
      }
    }
    expect(n).toBeGreaterThan(300);
  });

  derived('GEN-G4-05', 'reader (doubt D5): there is no rule for ⊥ ⊃ B, and it does not change what is derivable with respect to G3ip', () => {
    for (const t of ['⊥ ⊃ p ⇒ q ⊃ q', '⊥ ⊃ p, p ⇒ p', '⊥ ⊃ p ⇒ p']) {
      expect(runIn('g4ip', t, { complete: true }).status, t).toBe(runIn('g3ip', t, { complete: true }).status);
    }
  });
});

describe('derived: 3WK', () => {
  const l = reg.logic('3wk');
  const sem = l.seqSem;
  if (sem === undefined || sem.kind !== 'three-sided') throw new Error('3wk has no three-sided semantics');
  const wk = sem.matrix;

  derived('GEN-3WK-01', 'reader (TB25 p. 143, erratum): with 1∨ concluding Δ, φ∨ψ the six operational rules are correct for weak Kleene on every valuation; with the printed φ∧ψ they are not', () => {
    const f = (t: string) => seq('3wk', `${t}`);
    void f;
    // every instance over the atoms p, q and contexts made of one atom r (or empty) in each slot
    const ctx = ['', 'r'];
    const slotText = (xs: string[]) => xs.filter((x) => x !== '').join(', ');
    let checked = 0;
    let printedUnsound = 0;
    for (const rule of l.calculus.rules.values()) {
      if (rule.role !== 'operational') continue;
      for (const g of ctx) for (const s of ctx) for (const d of ctx) {
        const cs = [
          ['p ∧ q', 'zero'], ['p ∧ q', 'half'], ['p ∧ q', 'one'],
          ['p ∨ q', 'zero'], ['p ∨ q', 'half'], ['p ∨ q', 'one'],
          ['¬p', 'zero'], ['¬p', 'half'], ['¬p', 'one'],
        ] as const;
        for (const [fm, slot] of cs) {
          const goal = seq('3wk', `${slotText([slot === 'zero' ? fm : '', g])} | ${slotText([slot === 'half' ? fm : '', s])} | ${slotText([slot === 'one' ? fm : '', d])}`.replace(/(^| )\|/g, '$1|'));
          for (const cand of ruleCandidates(l.calculus, rule, goal)) {
            if (cand.unbound.length > 0) continue;
            checked++;
            for (const bits of [0, 1, 2, 3, 4, 5, 6, 7, 8]) {
              const v = new Map([['p', bits % 3], ['q', Math.floor(bits / 3)], ['r', 1]]);
              for (const r0 of [0, 1, 2]) {
                const vv = new Map(v).set('r', r0);
                const concl = satisfiesThree(sem, goal, vv);
                const prem = cand.premises.every((q) => satisfiesThree(sem, q, vv));
                expect(concl, `${rule.id} on ${String(goal.fmt)} p=${v.get('p')} q=${v.get('q')} r=${r0}`).toBe(prem);
              }
            }
          }
        }
      }
    }
    expect(checked).toBeGreaterThan(50);
    // the printed conclusion: Γ | Σ | Δ, φ ∧ ψ from the premises of 1∨ is refuted by some valuation
    const premises = ['| | p, q', 'p | | p', 'q | | q'].map((t) => seq('3wk', t));
    const printed = seq('3wk', '| | p ∧ q');
    for (let bits = 0; bits < 9; bits++) {
      const v = new Map([['p', bits % 3], ['q', Math.floor(bits / 3)]]);
      if (premises.every((q) => satisfiesThree(sem, q, v)) && !satisfiesThree(sem, printed, v)) printedUnsound++;
    }
    expect(printedUnsound).toBeGreaterThanOrEqual(2);
    expect(wk.domain).toEqual(['0', '½', '1']);
  });
});

// Errata of DaRe21 Rems. 3.3 (i) and 3.14: docs/errata-gentzen.md (anexo R2 of docs/plan-v1.1.md).
describe('derived: CLNW (errata of DaRe21 Rems. 3.3 and 3.14)', () => {
  const show = (p: import('../../core/kernel').Proof): boolean => p.hypotheses.length === 0;

  derived('DERIVED-CLNW-PMP', 'the pseudo modus ponens ⇒ (φ ∧ (φ → ψ)) → ψ, which DaRe21 Rem. 3.3 (i) says is not derivable, has a kernel-verified derivation in the calculus of Def. 2.1 (R∨, L∧, L∨, L¬, R¬, CR); compatible with Prop. 3.8 (one formula); erratum of the source', () => {
    const p = expectDerivable('clnw', '⇒ (p ∧ (p → q)) → q', { contractionBudget: 3 });
    expect(show(p)).toBe(true);
  });

  derived('DERIVED-CLNW-DIST', 'the distribution p ∨ (q ∧ r) ⇒ (p ∨ q) ∧ (p ∨ r), which DaRe21 Rem. 3.14 says is not derivable, has a kernel-verified derivation (∨L, ∧R, ∨R, ∧L; no structural rule); the converse direction is the one that is not derivable (additive MALL)', () => {
    const p = expectDerivable('clnw', 'p ∨ (q ∧ r) ⇒ (p ∨ q) ∧ (p ∨ r)', { contractionBudget: 3 });
    expect(show(p)).toBe(true);
    expectDerivable('clnw', '⇒ (p ∨ (q ∧ r)) → ((p ∨ q) ∧ (p ∨ r))', { contractionBudget: 3 });
  });

  derived('DERIVED-CLNW-09b', 'the converse of the distribution, (p ∨ q) ∧ (p ∨ r) ⇒ p ∨ (q ∧ r) and ⇒ ((p ∨ q) ∧ (p ∨ r)) → (p ∨ (q ∧ r)), is not derivable: exhaustive cut-free saturation over the sequents of at most two formulas of the subformulas of the goal (DaRe21 Prop. 3.8 and Rem. 3.2 justify the finite universe); the one-sided versions agree with the derivable DIST', () => {
    expect(clnwDerivableExhaustive('(p ∨ q) ∧ (p ∨ r) ⇒ p ∨ (q ∧ r)')).toBe(false);
    expect(clnwDerivableExhaustive('⇒ ((p ∨ q) ∧ (p ∨ r)) → (p ∨ (q ∧ r))')).toBe(false);
    expect(clnwDerivableExhaustive('p ∨ (q ∧ r) ⇒ (p ∨ q) ∧ (p ∨ r)')).toBe(true);
    expect(derivable('clnw', '(p ∨ q) ∧ (p ∨ r) ⇒ p ∨ (q ∧ r)', { contractionBudget: 3 })).toBe(false);
  });

  derived('DERIVED-CLNW-EXH', 'the exhaustive saturation agrees with the bounded search on the sequents of at most two formulas of a small pool (validation of the helper behind DERIVED-CLNW-09b)', () => {
    const FSx = ['p', 'q', '¬p', 'p ∧ q', 'p ∨ q', '¬(p ∧ q)'];
    const sides: string[][] = [[], ...FSx.map((f) => [f]), ...FSx.flatMap((a, i) => FSx.slice(i).map((b) => [a, b]))];
    let yes = 0;
    for (const l of sides) for (const r of sides) {
      if (l.length + r.length > 2) continue;
      const t = `${l.join(', ')} ⇒ ${r.join(', ')}`;
      const a = derivable('clnw', t, { contractionBudget: 3 });
      const b = clnwDerivableExhaustive(t);
      expect(b, t).toBe(a);
      if (b) yes++;
    }
    expect(yes).toBeGreaterThan(8);
  });

  derived('DERIVED-CLNW-06c', 'on a pool the metarule of DaRe21 Rem. 3.3 (iii) is admissible: if ⇒ φ and ⇒ φ → ψ are derivable so is ⇒ ψ. It does not settle the remark (a claim of derivability from hypotheses: SUB2-CLNW-06c)', () => {
    const FSx = ['p', 'q', '¬p', 'p ∨ ¬p', 'q ∨ ¬q', 'p → p', '¬(p ∧ ¬p)', '(p ∧ ¬p) → q'];
    let n = 0;
    for (const a of FSx) {
      if (!clnwDerivableExhaustive(`⇒ ${a}`)) continue;
      for (const b of FSx) {
        if (!clnwDerivableExhaustive(`⇒ (${a}) → (${b})`)) continue;
        expect(clnwDerivableExhaustive(`⇒ ${b}`), `φ = ${a}, ψ = ${b}`).toBe(true);
        n++;
      }
    }
    expect(n).toBeGreaterThan(10);
  });
});
