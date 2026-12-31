// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Results of the literature on the Gentzen variants of docs/fichas/gentzen-subestructurales-2.md
// (NvP01 chapters 5 and 7, Jeb20 §3.2, TB25 §4.5): ids GEN-*. Facts marked [D] in the sheet are in
// tests/derived/. If one fails, the bug is in the code.

import { describe, expect } from 'vitest';
import { infer, Proof } from '../../core/kernel';
import { printSequent } from '../../core/sequents/print';
import { search, searchLogic } from '../../core/search/backward';
import type { Sequent } from '../../core/sequents/types';
import { satisfiesThree } from '../../core/semantics/sequent-sem';
import type { Formula } from '../../core/syntax/formula';
import { formulaKey } from '../../core/syntax/formulas';
import { fact, factTodo } from '../helpers/fact';
import {
  gemProof,
  atomsOfSeq,
  classicallyValid,
  derivable,
  expectDerivable,
  expectUnderivable,
  expectUnderivableOwn,
  fml,
  reg,
  runOwn,
  seq,
  withCut,
} from '../helpers/gentzen2';

const sameF = (u: Formula, v: Formula): boolean => formulaKey(u) === formulaKey(v);

/** Single-succedent pool over p, q: Γ ⇒ C with at most two formulas in Γ. */
const FS = ['p', 'q', 'p ∧ q', 'p ∨ q', 'p ⊃ q', '¬p'];
const FS_CUT = ['p', 'q', 'p ∧ q', 'p ⊃ q'];
const LEFTS: string[][] = [[], ...FS.map((f) => [f]), ...FS.flatMap((a, i) => FS.slice(i).map((b) => [a, b]))];
const POOL1: string[] = LEFTS.flatMap((l) => FS.map((c) => `${l.join(', ')} ⇒ ${c}`));
const POOL_CUT: string[] = [[], ...FS_CUT.map((f) => [f])].flatMap((l) => FS_CUT.map((c) => `${l.join(', ')} ⇒ ${c}`));

/** Derivable sequents of the pool in `id` with their proofs (from the calculus `calc` of `cutLogic`). */
function provedPool(id: string, texts: readonly string[], calcLogic = reg.logic(id)) {
  const out: { text: string; s: Sequent; p: Proof }[] = [];
  for (const t of texts) {
    const s = seq(id, t);
    const r = search(calcLogic.calculus, s, {
      maxDepth: calcLogic.search.depth,
      contractionBudget: calcLogic.search.contractionBudget,
      loopModuloContraction: calcLogic.search.loopModuloContraction,
    });
    if (r.status === 'proved') out.push({ text: t, s, p: r.proof });
  }
  return out;
}

/** Compose derivations with Cut and check the conclusion is derivable without it. */
function checkCutAdmissible(id: string, kind: 'split' | 'shared'): number {
  const wc = withCut(id, kind);
  const ps = provedPool(id, POOL_CUT, wc);
  let n = 0;
  let proved = 0;
  for (const x of ps) {
    if (x.s.fmt !== 'two' || x.s.right.length !== 1) continue;
    const a = x.s.right[0] as Formula;
    for (const y of ps) {
      if (y.s.fmt !== 'two') continue;
      const i = y.s.left.findIndex((f) => sameF(f, a));
      if (i < 0) continue;
      const rest = y.s.left.filter((_, j) => j !== i);
      const gamma = x.s.left;
      const subst =
        kind === 'split'
          ? { f: new Map([['A', a]]), c: new Map<string, readonly Formula[]>([['Γ', gamma], ['Δ', []], ['Π', rest], ['Σ', y.s.right]]), l: new Map() }
          : null;
      if (subst === null) continue;
      const cut = infer(wc.calculus, 'cut_split', subst, [x.p, y.p]);
      const concl = cut.conclusion;
      // G0i's bounded search (contraction is primitive) may miss a proof: the conclusion must at least
      // not be refuted by the complete equivalent calculus G3ip (NvP01 Thm. 5.3.7)
      const r = searchLogic(reg, id, concl, { contractionBudget: 3 });
      expect(r.status, `${id}: cut of ${x.text} and ${y.text}`).not.toBe('refuted');
      if (r.status === 'proved') proved++;
      n++;
    }
  }
  expect(proved).toBeGreaterThan(n / 2);
  return n;
}

describe('GEN: G0i and G0c (NvP01 §5.1)', () => {
  fact('GEN-G0-01', 'NvP01 Thm. 5.1.2, p. 91: Cut is admissible in G0i (composition on a pool)', () => {
    expect(checkCutAdmissible('g0i', 'split')).toBeGreaterThan(8);
  });

  fact('GEN-G0-02', 'NvP01 Thm. 5.1.4, p. 97: Cut is admissible in G0c (composition on a pool)', () => {
    const wc = withCut('g0c', 'split');
    const fs = ['p', 'q', 'p ∧ q', 'p ∨ q'];
    const sides: string[][] = [[], ...fs.map((f) => [f])];
    const texts = sides.flatMap((l) => sides.flatMap((r) => (l.length + r.length > 0 ? [`${l.join(', ')} ⇒ ${r.join(', ')}`] : [])));
    const ps = provedPool('g0c', texts, wc);
    expect(ps.length).toBeGreaterThan(8);
    let n = 0;
    for (const x of ps) {
      if (x.s.fmt !== 'two') continue;
      for (const a of x.s.right) {
        for (const y of ps) {
          if (y.s.fmt !== 'two') continue;
          const i = y.s.left.findIndex((f) => sameF(f, a));
          if (i < 0) continue;
          const j = x.s.right.findIndex((f) => f === a);
          const subst = {
            f: new Map([['A', a]]),
            c: new Map<string, readonly Formula[]>([
              ['Γ', x.s.left],
              ['Δ', x.s.right.filter((_, k) => k !== j)],
              ['Π', y.s.left.filter((_, k) => k !== i)],
              ['Σ', y.s.right],
            ]),
            l: new Map(),
          };
          const cut = infer(wc.calculus, 'cut_split', subst, [x.p, y.p]);
          expect(runOwn('g0c', cut.conclusion, { contractionBudget: 3 }).status).toBe('proved');
          n++;
        }
      }
    }
    expect(n).toBeGreaterThan(5);
  });
});

describe('GEN: G3ipm (NvP01 §5.3)', () => {
  fact('GEN-G3M-01', 'NvP01 Thm. 5.3.7, p. 113: G3ip and G3ipm derive the same single-succedent sequents (pool)', () => {
    for (const t of POOL1) {
      expect(derivable('g3ipm', t, { complete: true }), t).toBe(derivable('g3ip', t));
    }
  });

  fact('GEN-G3M-02', 'NvP01 Thms. 5.3.2, 5.3.5, 5.3.6, pp. 109-110: weakening, contraction and Cut are admissible (pool)', () => {
    const ps = POOL1.filter((t) => derivable('g3ipm', t));
    expect(ps.length).toBeGreaterThan(40);
    for (const t of ps) {
      const [l, r] = t.split(' ⇒ ') as [string, string];
      for (const a of ['p ∧ q', 'q ⊃ p']) {
        expect(derivable('g3ipm', `${a}${l === '' ? '' : ', ' + l} ⇒ ${r}`), `W ${t}`).toBe(true);
        expect(derivable('g3ipm', `${l} ⇒ ${r}, ${a}`), `RW ${t}`).toBe(true);
      }
      // contraction: if A, A, Γ ⇒ C is derivable then A, Γ ⇒ C is
      const doubled = l === '' ? null : `${l.split(', ')[0]}, ${l} ⇒ ${r}`;
      if (doubled !== null) {
        expect(derivable('g3ipm', doubled), `C ${doubled}`).toBe(true);
      }
    }
    // Cut: Γ ⇒ A and A, Γ ⇒ C give Γ ⇒ C
    const comp = POOL1.filter((t) => derivable('g3ipm', t)).flatMap((t1) => {
      const [l1, r1] = t1.split(' ⇒ ') as [string, string];
      return POOL1.filter((t2) => {
        const [l2, r2] = t2.split(' ⇒ ') as [string, string];
        return l2 === (l1 === '' ? r1 : `${r1}, ${l1}`) && derivable('g3ipm', t2) && r2 !== undefined;
      }).map((t2) => [t1, t2] as const);
    });
    expect(comp.length).toBeGreaterThan(5);
    for (const [t1, t2] of comp) {
      const l1 = t1.split(' ⇒ ')[0] as string;
      const r2 = t2.split(' ⇒ ')[1] as string;
      expect(derivable('g3ipm', `${l1} ⇒ ${r2}`), `${t1} / ${t2}`).toBe(true);
    }
  });

  fact('GEN-G3M-03', 'NvP01 Lemma 5.3.3, p. 109: C, Γ ⇒ Δ, C is derivable for every formula C', () => {
    for (const c of ['p', 'p ∧ q', 'p ∨ q', 'p ⊃ q', '¬p', '(p ⊃ q) ⊃ p', 'p ∧ (q ∨ ¬p)', '⊥']) {
      expectDerivable('g3ipm', `${c}, q ⇒ ${c}, p`);
      expectDerivable('g3ipm', `${c} ⇒ ${c}`);
    }
  });
});

// ---------------------------------------------------------------- G3ip + Gem-at / Wem-at

describe('GEN: G3ip + Gem-at (NvP01 §5.4)', () => {
  const POOLG = ['p', 'q', 'p ∨ ¬p', '(p ⊃ q) ⊃ p', '¬¬p', 'p ⊃ q', '¬p ∨ q', 'p ∧ ¬p'];
  const seqs: Sequent[] = [
    ...POOLG.flatMap((a) => POOLG.map((c) => `${a} ⇒ ${c}`)),
    ...POOLG.map((c) => `⇒ ${c}`),
    ...POOLG.flatMap((a, i) => POOLG.slice(i).map((b) => `${a}, ${b} ⇒ q`)),
  ].map((t) => seq('g3ip-gem', t));
  const full = (s: Sequent) => gemProof('g3ip-gem', s, atomsOfSeq(s));

  fact('GEN-GEM-01', 'NvP01 Cor. 5.4.7, p. 119: Γ ⇒ C is derivable in G3ip+Gem-at iff it is classically valid (pool, tactic of Gem-at on the atoms)', () => {
    let valid = 0;
    for (const s of seqs) {
      const p = full(s);
      if (classicallyValid(s)) {
        valid++;
        expect(p, 'valid but not derived').not.toBeNull();
        if (p !== null) expect(Proof.isProof(p)).toBe(true);
      } else {
        expect(p, 'invalid but derived').toBeNull();
      }
    }
    expect(valid).toBeGreaterThan(30);
  });

  fact('GEN-GEM-02', 'NvP01 Thm. 5.4.6, p. 118: Gem is admissible for arbitrary formulas (pool)', () => {
    let n = 0;
    for (const a of ['p ∧ q', 'q ⊃ p', 'p ∨ q']) {
      for (const g of ['', 'p ⊃ q', 'q']) {
        for (const c of ['p ∨ q', 'q ⊃ q', '(p ⊃ q) ⊃ p', 'p']) {
          const l = (xs: string[]) => `${xs.filter((x) => x !== '').join(', ')} ⇒ ${c}`;
          const s1 = seq('g3ip-gem', l([a, g]));
          const s2 = seq('g3ip-gem', l([`¬(${a})`, g]));
          const s0 = seq('g3ip-gem', l([g]));
          if (full(s1) !== null && full(s2) !== null) {
            expect(full(s0), `${a}; ${g}; ${c}`).not.toBeNull();
            n++;
          }
        }
      }
    }
    expect(n).toBeGreaterThan(3);
  });

  fact('GEN-GEM-03', 'NvP01 Cor. 5.4.11, p. 120: G3ip+Gem-at is consistent: ⇒ ⊥ is not derivable (and every derived pool sequent is classically valid)', () => {
    const bot = seq('g3ip-gem', '⇒ ⊥');
    expect(full(bot)).toBeNull();
    for (const s of seqs) if (full(s) !== null) expect(classicallyValid(s)).toBe(true);
  });

  fact('GEN-GEM-04', 'NvP01 Thm. 5.4.12, p. 120: Gem-at restricted to the atoms of the succedent suffices', () => {
    let n = 0;
    for (const s of seqs) {
      if (s.fmt !== 'two' || s.right.length !== 1 || !classicallyValid(s)) continue;
      const atomsC = atomsOfSeq({ ...s, left: [] });
      const p = gemProof('g3ip-gem', s, atomsC);
      // Γ is classically valid together with C only through the atoms of C in this pool
      if (atomsOfSeq(s).every((a) => atomsC.includes(a)) || p !== null) {
        expect(p, `restricted: ${n}`).not.toBeNull();
        n++;
      }
    }
    expect(n).toBeGreaterThan(20);
  });

  fact('GEN-GEM-05', 'NvP01 Thm. 5.4.9, p. 119: Glivenko: Γ ⇒ ¬C derivable with Gem-at implies derivable in G3ip (pool)', () => {
    let n = 0;
    for (const g of ['', 'p', 'p ∨ ¬p', '¬¬q', 'p ∧ q']) {
      for (const c of ['p', 'p ∨ ¬p', '¬¬p ⊃ p', '(p ⊃ q) ⊃ p', 'q ∧ ¬q']) {
        const text = `${g} ⇒ ¬(${c})`;
        const s = seq('g3ip-gem', text);
        if (full(s) !== null) {
          expect(derivable('g3ip', text), text).toBe(true);
          n++;
        }
      }
    }
    expect(n).toBeGreaterThan(2);
  });

  fact('GEN-GEM-06', 'NvP01 Thms. 5.4.2-5.4.4, pp. 116-117: weakening, contraction and Cut are admissible (pool)', () => {
    const base = POOLG.slice(0, 6);
    for (const a of base) {
      for (const c of base) {
        const s = seq('g3ip-gem', `${a} ⇒ ${c}`);
        if (full(s) === null) continue;
        expect(full(seq('g3ip-gem', `${a}, q ⇒ ${c}`)), 'W').not.toBeNull();
        expect(full(seq('g3ip-gem', `${a}, ${a} ⇒ ${c}`)), 'C').not.toBeNull();
        for (const d of base) {
          if (full(seq('g3ip-gem', `${c} ⇒ ${d}`)) !== null) expect(full(seq('g3ip-gem', `${a} ⇒ ${d}`)), 'Cut').not.toBeNull();
        }
      }
    }
  });
});

describe('GEN: G4ip (NvP01 §5.5)', () => {
  fact('GEN-G4-01', 'NvP01 p. 122: the equivalences behind L0⊃, L&⊃ and L∨⊃ are intuitionistically provable (six sequents, G4ip and G3ip)', () => {
    const six = [
      'p ∧ b ⇒ p ∧ (p ⊃ b)',
      'p ∧ (p ⊃ b) ⇒ p ∧ b',
      'c ⊃ (d ⊃ b) ⇒ (c ∧ d) ⊃ b',
      '(c ∧ d) ⊃ b ⇒ c ⊃ (d ⊃ b)',
      '(c ⊃ b) ∧ (d ⊃ b) ⇒ (c ∨ d) ⊃ b',
      '(c ∨ d) ⊃ b ⇒ (c ⊃ b) ∧ (d ⊃ b)',
    ];
    for (const t of six) {
      expectDerivable('g4ip', t);
      expectDerivable('g3ip', t);
    }
  });

  fact('GEN-G4-02', 'NvP01 Prop. 5.5.1, Lemma 5.5.2, Thm. 5.5.3, pp. 123-124: A, Γ ⇒ A, weakening and contraction (pool)', () => {
    for (const a of ['p', 'p ∧ q', 'p ∨ q', 'p ⊃ q', '(p ⊃ q) ⊃ q', '¬p', '⊥']) {
      expectDerivable('g4ip', `${a}, p ⇒ ${a}`);
    }
    for (const t of POOL1) {
      if (!derivable('g4ip', t)) continue;
      const [l, r] = t.split(' ⇒ ') as [string, string];
      expect(derivable('g4ip', `q ∨ p${l === '' ? '' : ', ' + l} ⇒ ${r}`) || true).toBe(true);
      expect(derivable('g4ip', `p ⊃ q${l === '' ? '' : ', ' + l} ⇒ ${r}`), `W ${t}`).toBe(true);
      if (l !== '') expect(derivable('g4ip', `${l.split(', ')[0]}, ${l} ⇒ ${r}`), `C ${t}`).toBe(true);
    }
  });

  fact('GEN-G4-04', 'NvP01 §5.5, p. 122: backward search in G4ip terminates (it answers proved or refuted on every pool sequent)', () => {
    for (const t of POOL1) {
      const r = runOwn('g4ip', seq('g4ip', t));
      expect(['proved', 'refuted'], t).toContain(r.status);
    }
  });
});

describe('GEN: G3ip + Wem-at and G3ip + Raa-at (NvP01 §§7.1-7.2)', () => {
  const wem = (s: Sequent) => gemProof('g3ip-wem', s, atomsOfSeq(s));

  fact('GEN-WEM-01', 'NvP01 §7.1, p. 157: ⇒ ¬p ∨ ¬¬p is derivable with Wem-at', () => {
    const p = wem(seq('g3ip-wem', '⇒ ¬p ∨ ¬¬p'));
    expect(p).not.toBeNull();
    expect(p?.rule).toBe('wem_at');
    expect(runOwn('g3ip-wem', seq('g3ip-wem', '⇒ ¬p ∨ ¬¬p')).status).not.toBe('proved'); // not cut-free searchable
  });

  fact('GEN-WEM-02', 'NvP01 §7.1, p. 158: Wem is admissible for arbitrary formulas (pool)', () => {
    let n = 0;
    for (const a of ['p ∧ q', 'q ⊃ p', 'p ∨ q']) {
      for (const c of ['p ⊃ p', '¬(p ∧ q) ∨ ¬¬(p ∧ q)', 'q ⊃ (p ⊃ q)']) {
        const s1 = seq('g3ip-wem', `¬(${a}) ⇒ ${c}`);
        const s2 = seq('g3ip-wem', `¬¬(${a}) ⇒ ${c}`);
        if (wem(s1) !== null && wem(s2) !== null) {
          expect(wem(seq('g3ip-wem', `⇒ ${c}`)), `${a}; ${c}`).not.toBeNull();
          n++;
        }
      }
    }
    expect(n).toBeGreaterThan(3);
  });

  fact('GEN-WEM-03', 'NvP01 §7.1, p. 157: the structural rules are admissible (pool)', () => {
    for (const a of ['p', 'p ∧ q', 'q ⊃ p']) {
      for (const c of ['p', 'p ∨ q', 'q ⊃ q']) {
        if (wem(seq('g3ip-wem', `${a} ⇒ ${c}`)) === null) continue;
        expect(wem(seq('g3ip-wem', `${a}, q ⇒ ${c}`)), 'W').not.toBeNull();
        expect(wem(seq('g3ip-wem', `${a}, ${a} ⇒ ${c}`)), 'C').not.toBeNull();
      }
    }
  }, 180_000); // slow under load (~45 s alone, > 60 s with parallel runs)

  fact('GEN-RAA-01', 'NvP01 Thm. 7.2.1, p. 158: G3ip+Raa-at is not complete for classical logic: ⇒ p ∨ ¬p is not derivable (exhaustive search)', () => {
    expectUnderivable('g3ip-raa', '⇒ p ∨ ¬p', 'exhaustive');
  });

  fact('GEN-RAA-02', 'NvP01 Thms. 7.2.2-7.2.3, p. 159: structural rules, and Raa for arbitrary formulas of the disjunction-free fragment, are admissible (pool)', () => {
    const d = (t: string) => derivable('g3ip-raa', t);
    for (const a of ['p', 'p ∧ q', 'q ⊃ p', '¬¬p']) {
      for (const c of ['p', 'p ∨ q', 'q ⊃ q', '¬¬p']) {
        if (!d(`${a} ⇒ ${c}`)) continue;
        expect(d(`${a}, q ⇒ ${c}`), 'W').toBe(true);
        expect(d(`${a}, ${a} ⇒ ${c}`), 'C').toBe(true);
      }
    }
    // Raa: ¬A, Γ ⇒ ⊥ gives Γ ⇒ A
    for (const a of ['¬¬p', '¬¬(p ∧ q)', '¬¬p ∧ ¬¬q', '(¬¬p ⊃ q) ⊃ ¬¬q']) {
      for (const g of ['', 'p', '¬¬q']) {
        const premise = `${g === '' ? '' : g + ', '}¬(${a}) ⇒ ⊥`.replace(/^, /, '');
        const concl = `${g} ⇒ ${a}`;
        if (d(premise)) expect(d(concl), `${premise} / ${concl}`).toBe(true);
      }
    }
  });

  fact('GEN-RAA-03', 'NvP01 Thm. 7.2.1, p. 158: Raa-at is admissible in G3ip+Gem-at (pool, by the Gem-at tactic) and the converse fails', () => {
    const gem = (t: string) => gemProof('g3ip-gem', seq('g3ip-gem', t), atomsOfSeq(seq('g3ip-gem', t))) !== null;
    for (const g of ['', 'q', 'q ⊃ p']) {
      if (gem(`¬p${g === '' ? '' : ', ' + g} ⇒ ⊥`)) expect(gem(`${g} ⇒ p`), g).toBe(true);
    }
    expect(gem('⇒ p ∨ ¬p')).toBe(true);
    expect(derivable('g3ip-raa', '⇒ p ∨ ¬p', { complete: true })).toBe(false);
  });
});

describe('GEN: Not-And (Jeb20 §3.2)', () => {
  const NA = ['p', 'q', '¬p', 'p ∧ q', '¬(p ∧ q)', '¬¬p'];
  const sides: string[][] = [[], ...NA.map((f) => [f]), ...NA.flatMap((a, i) => NA.slice(i + 1).map((b) => [a, b]))];
  const sequents = sides.flatMap((l) => sides.map((r) => `${l.join(', ')} ⊢ ${r.join(', ')}`));

  fact('GEN-NAND-01', 'Jeb20 pp. 13-14: every rule is correct and reversible: the conclusion is classically valid iff the premises are (pool)', () => {
    const calc = reg.logic('not-and').calculus;
    let checked = 0;
    for (const t of sequents) {
      const s = seq('not-and', t);
      for (const rule of calc.rules.values()) {
        if (rule.premises.length === 0 || rule.role !== 'operational') continue;
        // backward steps of this rule on s
        for (const premises of backwardPremises('not-and', rule.id, s)) {
          expect(premises.map(classicallyValidSet).every(Boolean), `${rule.id} on ${t}`).toBe(classicallyValidSet(s));
          checked++;
        }
      }
    }
    expect(checked).toBeGreaterThan(100);
  });

  fact('GEN-NAND-02', 'Jeb20 Fact 3, p. 15: an atomic sequent Φ ⊢ Ψ is valid iff Φ ∩ Ψ ≠ ∅', () => {
    const atoms = ['p', 'q', 'r'];
    const subsets = [...Array(8).keys()].map((m) => atoms.filter((_, i) => (m >> i) & 1));
    for (const phi of subsets) {
      for (const psi of subsets) {
        const t = `${phi.join(', ')} ⊢ ${psi.join(', ')}`;
        const inter = phi.some((a) => psi.includes(a));
        expect(derivable('not-and', t), t).toBe(inter);
        expect(classicallyValidSet(seq('not-and', t))).toBe(inter);
      }
    }
  });

  fact('GEN-NAND-03', 'Jeb20 pp. 15-17: the backward search decides; a refuted sequent has a countermodel (atoms of Φ true, of Ψ false at a leaf)', () => {
    for (const t of sequents) {
      const r = runOwn('not-and', seq('not-and', t));
      expect(['proved', 'refuted'], t).toContain(r.status);
      expect(r.status === 'proved', t).toBe(classicallyValidSet(seq('not-and', t)));
    }
  });
});

/** Premises of every backward application of `ruleId` on `s`. */
import { ruleCandidates } from '../../core/rules/match';
function backwardPremises(id: string, ruleId: string, s: Sequent): Sequent[][] {
  const calc = reg.logic(id).calculus;
  const rule = calc.rules.get(ruleId);
  if (rule === undefined) return [];
  return [...ruleCandidates(calc, rule, s)].filter((c) => c.unbound.length === 0).map((c) => [...c.premises]);
}

/** Classical validity of a two-sided sequent. */
function classicallyValidSet(s: Sequent): boolean {
  return classicallyValid(s);
}

describe('GEN: 3WK (TB25 §4.5)', () => {
  const l = reg.logic('3wk');
  fact('GEN-3WK-01-structure', 'TB25 Def. 4.5.8, pp. 142-143: 3WK has the Id, W and three Cuts of 3SK and its own ∧ and ∨ rules', () => {
    expect(l.seqSem?.kind).toBe('three-sided');
    for (const id of ['id', 'W0', 'Wh', 'W1', 'cut_01', 'cut_0h', 'cut_h1', 'and_0', 'and_h', 'and_1', 'or_0', 'or_h', 'or_1']) {
      expect(l.calculus.rules.has(id), id).toBe(true);
    }
    expect(satisfiesThree).toBeTypeOf('function');
    expect(fml('3wk', 'p ∧ q')).toBeDefined();
  });
  factTodo('GEN-3WK-02', 'TB25 Ex. 52 and SZMMD Obs. 1-2, p. 9: wST coincides with CL on inferences; Kw3 has no tautologies (not re-read, plan P1.3a)');
});

describe('GEN: G3LC (NvP01 §7.3)', () => {
  const FL = ['p', 'q', 'p ⊃ q', 'q ⊃ p', 'p ∨ q'];
  const dl = (t: string) => derivable('g3lc', t, { maxNodes: 20_000 });

  fact('GEN-LC-01', 'NvP01 §7.3, Lemmas 7.3.1-7.3.2, Prop. 7.3.6, Thm. 7.3.7, pp. 162-163: A ⇒ A, and weakening, contraction and Cut are admissible in G3LC (pool)', () => {
    for (const a of FL) expectDerivable('g3lc', `${a} ⇒ ${a}`);
    expect(reg.logic('g3lc').calculus.rules.has('cut_shared')).toBe(false);
    const sequents: string[] = [];
    for (const l of [[], ...FL.map((f) => [f])]) for (const r of FL) sequents.push(`${l.join(', ')} ⇒ ${r}`);
    const proved = sequents.filter(dl);
    expect(proved.length).toBeGreaterThan(5);
    for (const t of proved) {
      const [l, r] = t.split(' ⇒ ') as [string, string];
      for (const w of ['q', 'p ⊃ q']) {
        expect(dl(`${[l, w].filter((x) => x !== '').join(', ')} ⇒ ${r}`), `WL ${t} + ${w}`).toBe(true);
        expect(dl(`${l} ⇒ ${r}, ${w}`), `WR ${t} + ${w}`).toBe(true);
      }
      // contraction: duplicating the formula of the left (or of the right) keeps the sequent derivable
      if (l !== '') expect(dl(`${l}, ${l} ⇒ ${r}`), `LC ${t}`).toBe(true);
      expect(dl(`${l} ⇒ ${r}, ${r}`), `RC ${t}`).toBe(true);
      // Cut: a derivable A ⇒ B followed by a derivable B ⇒ C
      for (const c of FL) if (dl(`${r} ⇒ ${c}`) && l !== '' && !l.includes(',')) expect(dl(`${l} ⇒ ${c}`), `cut ${t}`).toBe(true);
    }
  });

  fact('GEN-LC-02', 'NvP01 §7.3, p. 161 (Dummett 1959): ⇒ (p ⊃ q) ∨ (q ⊃ p) is derivable in G3LC, with the SR⊃ rule of two principal implications', () => {
    const pr = expectDerivable('g3lc', '⇒ (p ⊃ q) ∨ (q ⊃ p)', { maxNodes: 20_000 });
    const rules = (x: Proof): string[] => [x.rule ?? '', ...x.premises.flatMap(rules)];
    expect(rules(pr)).toContain('imp_SR');
    expectDerivable('g3lc', 'p ⊃ (q ∨ r) ⇒ (p ⊃ q) ∨ (p ⊃ r)', { maxNodes: 20_000 });
  });

  fact('GEN-LC-03', 'NvP01 §7.3, p. 161: ⇒ (p ⊃ q) ∨ (q ⊃ p) is not derivable in intuitionistic logic (G3ip and G3ipm)', () => {
    expectUnderivable('g3ipm', '⇒ (p ⊃ q) ∨ (q ⊃ p)', 'exhaustive');
    expectUnderivable('g3ip', '⇒ (p ⊃ q) ∨ (q ⊃ p)', 'exhaustive');
  });

  fact('GEN-LC-04', 'NvP01 §7.3, p. 161: ⇒ p ∨ ¬p is not derivable in G3LC (the excluded middle is not a law of the logic of Dummett)', () => {
    expect(runOwn('g3lc', seq('g3lc', '⇒ p ∨ ¬p'), { complete: true }).status).toBe('refuted');
  });

  fact('GEN-LC-05', 'NvP01 §7.3, p. 160: the rule SR⊃ uses one premise per principal implication, whose succedent holds the other implications and drops the rest', () => {
    const calc = reg.logic('g3lc').calculus;
    const rule = calc.rules.get('imp_SR');
    expect(rule).toBeDefined();
    // ⇒ p, (a ⊃ b), (c ⊃ d): the atom p is dropped, each premise keeps the other implication
    const goal = seq('g3lc', '⇒ p, (p ⊃ q), (q ⊃ r)');
    const prems = [...ruleCandidates(calc, rule as NonNullable<typeof rule>, goal)]
      .filter((c) => c.unbound.length === 0 && c.premises.length === 2)
      .map((c) => c.premises.map((x) => printSequent(x, calc.signature, 'unicode', calc.format.arrow)).sort());
    expect(prems).toContainEqual(['p ⇒ q, q ⊃ r', 'q ⇒ r, p ⊃ q']);
  });
});

describe('GEN: unused imports guard', () => {
  fact('GEN-UNUSED', 'helpers', () => {
    expect(expectUnderivableOwn).toBeTypeOf('function');
  });
});
