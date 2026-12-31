// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// P2.2: results DEDUCED by the reader or the architect for the calculi and the semantics of the truth
// predicate (the numbered ones are in tests/facts/truth.facts.test.ts): cross-checks over pools, the
// solutions of the fixpoint space for each table of names, the dual semantics of Ros21 and TB25 (V13).

import { describe, expect } from 'vitest';
import { signatureWithNames } from '../../core/definitions/names';
import { ruleCandidates } from '../../core/rules/match';
import { two } from '../../core/sequents/construct';
import { sequentKey } from '../../core/sequents/equal';
import type { Sequent } from '../../core/sequents/types';
import { atomChoices } from '../../core/semantics/matrix';
import { refuteByFold } from '../../core/semantics/fold-reading';
import type { FoldSemantics } from '../../core/semantics/fold-reading';
import { spaceValuations } from '../../core/semantics/space';
import type { Formula } from '../../core/syntax/formula';
import { atom } from '../../core/syntax/formula';
import { formulaKey } from '../../core/syntax/formulas';
import { parseFormula } from '../../core/syntax/parse';
import { printFormula } from '../../core/syntax/print';
import { derived } from '../helpers/fact';
import { classicallyValid } from '../helpers/gentzen2';
import { sequentPool, textOf } from '../helpers/pool';
import { fm, holds, query, reg, sigWith } from '../helpers/truth';
import type { Query } from '../helpers/truth';

const proved = (q: Query, t: string): boolean => q.prove(t).status === 'proved';

describe('IKT: the elimination of S and the constants of Zar19 [D]', () => {
  derived('VER-Z11-29', 'Zar11 Thm. 4.9, p. 526: what IKT derives with S (and K) in a universe of two formulas, ikt-s derives without them', () => {
    const k = query('ikt');
    const s = query('ikt-s');
    const forms = ['p', 'q', '¬p', 'p ⊗ q'].map((f) => fm(k, f));
    const subsets: [number[], number[]][] = [[[], []]];
    for (let i = 0; i < forms.length; i++) {
      subsets.push([[i], []], [[], [i]]);
      for (let j = i; j < forms.length; j++) subsets.push([[i, j], []], [[], [i, j]], [[i], [j]], [[j], [i]]);
    }
    const universe: Sequent[] = subsets.map(([l, r]) => two('multiset', l.map((i) => forms[i] as Formula), r.map((i) => forms[i] as Formula)));
    const rules = [...k.calc.rules.values()];
    const done = new Set<string>();
    const has = (x: Sequent): boolean => done.has(sequentKey(x));
    for (let changed = true; changed; ) {
      changed = false;
      for (const g of universe) {
        if (has(g) || g.fmt !== 'two') continue;
        let ok = rules.some((r) => [...ruleCandidates(k.calc, r, g)].some((c) => c.unbound.length === 0 && c.premises.every(has)));
        // S: Γ ⇒ Δ, A ; A, Π ⇒ Σ / Γ, Π ⇒ Δ, Σ, with the split of the contexts of the conclusion
        if (!ok) {
          ok = forms.some((a) =>
            [...Array(1 << (g.left.length + g.right.length)).keys()].some((mask) => {
              const l1 = g.left.filter((_, i) => (mask & (1 << i)) !== 0);
              const l2 = g.left.filter((_, i) => (mask & (1 << i)) === 0);
              const r1 = g.right.filter((_, i) => (mask & (1 << (g.left.length + i))) !== 0);
              const r2 = g.right.filter((_, i) => (mask & (1 << (g.left.length + i))) === 0);
              return has(two('multiset', l1, [...r1, a])) && has(two('multiset', [a, ...l2], r2));
            }),
          );
        }
        if (ok) {
          done.add(sequentKey(g));
          changed = true;
        }
      }
    }
    expect(done.size).toBeGreaterThan(0);
    for (const g of universe) {
      if (!has(g)) continue;
      expect(proved(s, textOfSeq(g, k)), textOfSeq(g, k)).toBe(true);
    }
  });

  derived('VER-Z19-02', 'Zar19 p. 184 (deduced): t ⇒ and ⇒ f are not derivable (the exhaustive search, taking S eliminable with t and f)', () => {
    const tf = query('ikt-tf');
    for (const t of ['t ⇒', '⇒ f', '⇒', 'p ⇒', '⇒ p']) {
      expect(tf.prove(t, { complete: true }).status, t).toBe('refuted');
    }
  });

  derived('VER-Z19-04', 'Zar19 pp. 183-184 against Zar11 p. 508 (deduced): without t and f, ikt-tf derives what ikt derives (pool)', () => {
    const tf = query('ikt-tf');
    const ikt = query('ikt-s');
    for (const s of sequentPool(['p', 'q', '¬p', 'p ⊗ q', 'p ⅋ q'], 2)) {
      const t = textOf(s);
      expect(proved(tf, t), t).toBe(proved(ikt, t));
    }
  });
});

describe('ST with T equals CL without T, in the three presentations [D]', () => {
  derived('R12 Thm. 3.9 / Rip13 Fact 1 (pool)', 'ST⁺ restricted to sequents without T is classical logic: two sides, three sides and the semantics', () => {
    const st = query('st-t');
    const three = query('st-3sk-t');
    const nc3 = query('r12-nc');
    for (const s of sequentPool(['p', '¬p', 'p ∧ q', 'p ∨ q'], 2)) {
      const t = textOf(s);
      const classical = classicallyValid(st.inf(t));
      expect(proved(st, t), t).toBe(classical);
      expect(st.isValid(t), t).toBe(classical);
      expect(three.isValid(t), `3sk ${t}`).toBe(classical);
      // the negated conjunctive system: only ¬ and ∧ (the sequents with ∨ have no encoding)
      if (!t.includes('∨')) expect(nc3.isValid(t), `r12-nc ${t}`).toBe(classical);
    }
  });

  derived('R12 Fact 4.5 (K3 and LP in 3SK, without T)', 'k3t and lpt encode K3 and LP: their validity is the one of the families of strong Kleene', () => {
    const pool = sequentPool(['p', '¬p', 'p ∧ q'], 2);
    for (const [id, base] of [['k3t', 'k3'], ['lpt', 'lp'], ['st-3sk-t', 'st']] as const) {
      const q = query(id);
      const plain = reg.semLogic(`kleene-basic:${base}`);
      for (const s of pool) expect(q.isValid(textOf(s)), `${id} ${textOf(s)}`).toBe(holds(plain, textOf(s)));
    }
  });

  derived('VER-R12-15', 'R12 §4.2-4.3 against TB25 Def. 4.5.4 (deduced): the three calculi agree with the semantics on a pool with λ', () => {
    const d = query('st-3sk-t', 'liar');
    const c = query('r12-nc', 'liar');
    for (const s of sequentPool(['T λ', '¬T λ', 'p'], 2)) {
      const t = textOf(s);
      // the disjunctive system with the TB25 rules is sound (no completeness theorem: it is not complete here by declaration)
      const mid = [...new Set([...s.left, ...s.right])].join(', ');
      if (proved(d, `${s.left.join(', ')} | ${mid} | ${s.right.join(', ')}`)) {
        expect(d.isValid(t), `sound ${t}`).toBe(true);
      }
      // the negated conjunctive one is sound and complete (R12 Thm. 5.5): Δ | ∅ | Γ
      const encoded = `${s.right.join(', ')} | | ${s.left.join(', ')}`;
      expect(proved(c, encoded), `r12-nc ${t}`).toBe(c.validSeq(encoded).valid);
      expect(c.validSeq(encoded).valid, `st ${t}`).toBe(d.isValid(t));
    }
  });
});

describe('the solutions of the fixpoint space for each table of names (verdad-semantica §5.2) [D]', () => {
  const sk = reg.matrix('sk');
  const space = { base: 'atoms' as const, fixpoint: 'tr' };

  /** Every solution: the values of the T n of the table, as `n=½` lists. */
  function solutions(table: string, args: Record<string, Formula> = {}): string[] {
    const sig = sigWith('st-t', table, args);
    const names = [...sig.names.keys()];
    const out: string[] = [];
    for (const v of spaceValuations(space, sk, [], undefined, sig)) {
      const key = (n: string): string => formulaKey(parseFormula(`T ${n}`, sig));
      const atoms = [...v.keys()].filter((k) => !k.startsWith('@')).sort();
      out.push([...atoms.map((a) => `${a.replace(/"/g, '')}=${sk.domain[v.get(a) ?? 0]}`), ...names.map((n) => `T${n}=${sk.domain[v.get(key(n)) ?? 0]}`)].join(' '));
    }
    return out;
  }

  derived('KK-liar', 'R12 p. 355; CERvR20 p. 1061: the liar has the single value T λ = ½', () => {
    expect(solutions('liar')).toEqual(['Tλ=½']);
  });
  derived('KK-pair', 'R12 p. 355: the pair of liars: T m = T n = ½ (only)', () => {
    expect(solutions('liar-pair')).toEqual(['Tm=½ Tn=½']);
  });
  derived('KK-iter', 'Ros21 p. 2711: the iterated liar: T ι = ½ (only)', () => {
    expect(solutions('iterated-liar')).toEqual(['Tι=½']);
  });
  derived('KK-curry', 'R12 p. 355; Rip13 p. 14: Curry c := T c ⊃ p: p = 0 gives ½, p = ½ gives ½, p = 1 gives 1', () => {
    expect(solutions('curry', { B: atom('p') })).toEqual(['p=0 Tc=½', 'p=½ Tc=½', 'p=1 Tc=1']);
  });
  derived('KK-curry-contingent', 'R12 p. 355: the contingent Curry n := (T n ⊃ ⊥) ∧ p: p = 0 gives 0, p = ½ gives ½, p = 1 gives ½', () => {
    const sig = sigWith('st-t', 'liar'); // only to have a language with T
    void sig;
    const sem = reg.semLogic('kleene-truth:st+⊤⊥⁺');
    const s2 = signatureWithNames(sem.signature, reg.namesDoc('curry-contingent'));
    const out: string[] = [];
    for (const v of spaceValuations(space, sk, [], undefined, s2)) {
      out.push(`p=${sk.domain[v.get('p') ?? 0]} Tn=${sk.domain[v.get(formulaKey(parseFormula('T n', s2))) ?? 0]}`);
    }
    expect(out).toEqual(['p=0 Tn=0', 'p=½ Tn=½', 'p=1 Tn=½']);
  });
  derived('KK-truth-teller', 'Kripke: the truth-teller has three solutions', () => {
    expect(solutions('truth-teller')).toEqual(['Tt=0', 'Tt=½', 'Tt=1']);
  });
  derived('KK-no-no', 'LZ11: the no-no sentence has three solutions: (0, 1), (½, ½), (1, 0)', () => {
    expect(solutions('no-no')).toEqual(['Ta=0 Tb=1', 'Ta=½ Tb=½', 'Ta=1 Tb=0']);
  });
  derived('KK-cycle-3', 'RRM13: the cycle of three negations has a single solution with ½ everywhere', () => {
    expect(solutions('cycle-3')).toEqual(['Ta=½ Tb=½ Tc=½']);
  });
});

describe('VER-DUAL: the dual semantics of Ros21 and of TB25 (V13) [D]', () => {
  const ncSpace = { base: 'atoms' as const, fixpoint: 'tr' };
  /** Number of valuations of the fixpoint space of the table over a pair matrix, with the atoms of the matrix. */
  function count(matrix: string, table: string): number {
    const m = reg.matrix(matrix);
    const sig = sigWith('nc', table);
    return [...spaceValuations(ncSpace, m, [], (n) => atomChoices(m, n), sig)].length;
  }

  derived('VER-DUAL-01', 'Ros21 Def. 2 against TB25 Def. 5.3.2: six pairs per atom (v⁻ ≤ v⁺) against the three of the diagonal', () => {
    expect(atomChoices(reg.matrix('nc-dual'), 'p')).toHaveLength(6);
    expect(atomChoices(reg.matrix('vnc-p'), 'p')).toHaveLength(3);
    const nc = reg.matrix('nc-dual');
    for (const i of atomChoices(nc, 'p')) {
      const [a, b] = [Math.floor(i / 3), i % 3];
      expect(a).toBeLessThanOrEqual(b);
    }
  });

  derived('VER-DUAL-02', 'Ros21 p. 2710 and TB25 p. 210: without T the two semantics have the extension of CL (pool over p, q)', () => {
    const nc = query('nc');
    const vnc = query('g3c-vncp');
    for (const s of sequentPool(['p', '¬p', 'p ∧ q', 'p ∨ q', '¬(p ∧ ¬q)'], 2)) {
      const t = textOf(s);
      const classical = classicallyValid(nc.inf(t));
      expect(nc.isValid(t), `nc ${t}`).toBe(classical);
      expect(vnc.isValid(t), `vnc ${t}`).toBe(classical);
    }
  });

  derived('VER-DUAL-03', 'verdad-semantica §5.5: with T and the fixpoint, the liar has 2 valuations in Ros21 and 1 on the diagonal; ι has 1 and none', () => {
    expect(count('nc-dual', 'liar')).toBe(2);
    expect(count('vnc-p', 'liar')).toBe(1);
    expect(count('nc-dual', 'iterated-liar')).toBe(1);
    expect(count('vnc-p', 'iterated-liar')).toBe(0);
    expect(count('nc-dual', 'liar-pair')).toBe(2);
    expect(count('vnc-p', 'liar-pair')).toBe(1);
    expect(count('nc-dual', 'truth-teller')).toBe(6);
    expect(count('vnc-p', 'truth-teller')).toBe(3);
    expect(count('nc-dual', 'cycle-3')).toBe(2);
    expect(count('vnc-p', 'cycle-3')).toBe(1);
  });

  derived('VER-DUAL-03b', 'VNC^p with T (hypothetical, TB25 defines no T): ι leaves no valuation, so every sequent is vacuous and ⇒ is not valid', () => {
    const doc = reg.logicDoc('nc');
    const vnc = reg.compileDoc({ ...doc, id: 'vnc-t', semantics: { ...doc.semantics, matrix: 'vnc-p' } } as typeof doc);
    const sem = { ...vnc.fold!, signature: sigWith('nc', 'iterated-liar') };
    const q = query('nc', 'iterated-liar');
    const v = q.inf('⇒');
    expect(v.fmt).toBe('two');
    const r = ruleless(sem, v);
    expect(r).toBe('vacuous');
  });

  derived('VER-ROS21-06', 'verdad-semantica §6.6: NC does not validate ⇒ ¬T λ, ¬T λ ⇒ or ⇒ T λ, while ST does', () => {
    const nc = query('nc', 'liar');
    const st = query('st-t', 'liar');
    for (const t of ['⇒ ¬T λ', '¬T λ ⇒', '⇒ T λ', 'T λ ⇒']) {
      expect(nc.isValid(t), `nc ${t}`).toBe(false);
      expect(st.isValid(t), `st ${t}`).toBe(true);
    }
  });

  derived('VER-ROS21-05', 'Ros21 Defs. 2-3 (deduced): the values of T λ in NC are (0, 1) and (½, ½) [the project reading of the atom condition]', () => {
    const q = query('nc', 'liar');
    const seen = new Set<number>();
    // the counter-valuations of ⇒ (every valuation refutes it) enumerate the space
    const sig = q.calc.signature;
    const m = reg.matrix('nc-dual');
    for (const v of spaceValuations({ base: 'atoms', fixpoint: 'tr' }, m, [], (n) => atomChoices(m, n), sig)) {
      seen.add(v.get(formulaKey(parseFormula('T λ', sig))) ?? -1);
    }
    expect([...seen].sort()).toEqual([m.domain.indexOf('(0,1)'), m.domain.indexOf('(½,½)')].sort());
  });
});

describe('the family with truth: transparent [D]', () => {
  derived('family-truth', 'ST⁺, TS⁺, LP⁺ and K3⁺ of kleene-truth agree with the calculi on a pool with the liar', () => {
    const st = query('st-t', 'liar');
    const fam = (x: string) => {
      const s = reg.semLogic(`kleene-truth:${x}⁺`);
      return { ...s, signature: signatureWithNames(s.signature, reg.namesDoc('liar')) };
    };
    for (const s of sequentPool(['T λ', '¬T λ', 'p'], 2)) {
      const t = textOf(s);
      expect(holds(fam('st'), t), t).toBe(st.isValid(t));
    }
    expect([...new Set(reg.familyLogics().filter((f) => f.family === 'kleene-truth').map((f) => f.space?.fixpoint))]).toEqual(['tr']);
  });
});

// ------------------------------------------------------------------ helpers

function textOfSeq(s: Sequent, q: Query): string {
  if (s.fmt !== 'two') throw new Error('two-sided');
  const p = (f: Formula): string => printFormula(f, q.calc.signature);
  return `${s.left.map(p).join(', ')} ⇒ ${s.right.map(p).join(', ')}`;
}

function ruleless(sem: FoldSemantics, s: Sequent): 'vacuous' | 'refuted' | 'holds' {
  const r = refuteByFold(sem, s);
  if (r.refuted) return 'refuted';
  return r.vacuous === true ? 'vacuous' : 'holds';
}
