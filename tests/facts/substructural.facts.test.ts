// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Results of the literature on substructural logics (docs/fichas/subestructurales.md sec. 8 and
// docs/fichas/lk-lj-estructurales.md sec. 6). IDs: SUB-CLL-*, SUB-AFF-*, SUB-REL-*, SUB-LAM-*,
// LKJ-H*. Facts marked [D]/[I] in the sheet are in tests/derived/. If one fails, the bug is in
// the code, not in the test.

import fc from 'fast-check';
import { describe, expect } from 'vitest';
import { Proof, KernelError, infer } from '../../core/kernel';
import type { Subst } from '../../core/rules/types';
import { search } from '../../core/search/backward';
import { equalSequent } from '../../core/sequents/equal';
import { formatViolation } from '../../core/sequents/format';
import { one, two } from '../../core/sequents/construct';
import type { Sequent } from '../../core/sequents/types';
import { app, atom, cst } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { dualize, formulaKey, subformulas } from '../../core/syntax/formulas';
import { fact, factTodo } from '../helpers/fact';
import { expectProved, expectRefuted, reg, run, runCalc, seqOf } from '../helpers/registry';

const FC = { seed: 20260217, numRuns: 80 };
const EX = 'exhaustive-cut-free' as const;

/** One-sided: ⊢ A^⊥, B and ⊢ B^⊥, A (A ⊣⊢ B). */
function expectEquivalent(id: string, a: string, b: string): void {
  expectProved(id, `⊢ (${a})^⊥, ${b}`);
  expectProved(id, `⊢ (${b})^⊥, ${a}`);
}

// ---------------------------------------------------------------- generators (one-sided)

const lit = fc.constantFrom('p', 'q').chain((n) => fc.constantFrom(atom(n), app('lneg', atom(n))));
function llArb(depth: number, exp = false): fc.Arbitrary<Formula> {
  const leaf = fc.oneof(lit, fc.constantFrom(cst('one'), cst('bot'), cst('top'), cst('zero')));
  if (depth === 0) return leaf;
  const sub = llArb(depth - 1, exp);
  const bin = fc
    .tuple(fc.constantFrom('tensor', 'par', 'with', 'plus'), sub, sub)
    .map(([op, a, b]) => app(op, a, b));
  const un = sub.chain((a) => fc.constantFrom(app('bang', a), app('whynot', a)));
  return exp ? fc.oneof(leaf, bin, un) : fc.oneof(leaf, bin);
}
const mall = reg.logic('mall');
const cll = reg.logic('cll');
const sigM = mall.calculus.signature;

// An atomic-identity variant: the general identity must then be *derived* [Res00 Thm. 6.1].
const mallAtomicId = reg.compileDoc({
  cqent: 1,
  kind: 'logic',
  id: 'mall-atomic-id',
  extends: 'mall',
  rules: [
    {
      id: 'id',
      role: 'axiom',
      switch: 'identity',
      structural: { kind: 'identity' },
      label: { unicode: 'Id', latex: 'Id' },
      conclusion: '⊢ A^⊥, A',
      when: ['atom(A)'],
    },
  ],
});

function proofSequents(p: Proof): Sequent[] {
  return [p.conclusion, ...p.premises.flatMap(proofSequents)];
}

// ================================================================ CLL

describe('SUB-CLL: one-sided classical linear logic', () => {
  fact('SUB-CLL-01', 'Gir87 Def. 1.15, p. 22; Res00 Thm. 6.1: ⊢ A^⊥, A derivable from atomic identity', () => {
    fc.assert(
      fc.property(llArb(2), (a) => {
        const s = one('multiset', [dualize(a, sigM), a]);
        const r = search(mallAtomicId.calculus, s, { maxDepth: 200, complete: true });
        expect(r.status).toBe('proved');
        expect(proofSequents((r as { proof: Proof }).proof).length).toBeGreaterThan(0);
      }),
      FC,
    );
    // with exponentials, too
    fc.assert(
      fc.property(llArb(1, true), (a) => {
        const s = one('multiset', [dualize(a, cll.calculus.signature), a]);
        expect(search(cll.calculus, s, { contractionBudget: 2, maxDepth: 40 }).status).toBe('proved');
      }),
      { seed: FC.seed, numRuns: 40 },
    );
  });

  fact('SUB-CLL-02', 'Tro92 Prop. 3.3(ii)(1), p. 27: ⊢ A^⊥ ⅋ A', () => {
    fc.assert(
      fc.property(llArb(2), (a) => {
        const s = one('multiset', [app('par', dualize(a, sigM), a)]);
        expect(search(mall.calculus, s, { maxDepth: 200, complete: true }).status).toBe('proved');
      }),
      FC,
    );
  });

  fact('SUB-CLL-03', 'Gir87 Def. 1.15, p. 22: ⊢ 1 and ⊢ Γ, ⊤', () => {
    expectProved('mall', '⊢ 1');
    fc.assert(
      fc.property(fc.array(llArb(2), { maxLength: 3 }), (g) => {
        const s = one('multiset', [...g, cst('top')]);
        expect(search(mall.calculus, s, { maxDepth: 200 }).status).toBe('proved');
      }),
      FC,
    );
  });

  fact('SUB-CLL-05', 'Tro92 Prop. 3.3(iii)(17), p. 27; Pao02 Prop. 2.1(xxiv): ⊗ distributes over ⊕', () => {
    expectEquivalent('mall', 'p ⊗ (q ⊕ r)', '(p ⊗ q) ⊕ (p ⊗ r)');
  });

  fact('SUB-CLL-06', 'Tro92 sec. 8 after 8.9, p. 75: & does not distribute over ⊕ (the converse does, Pao02 Prop. 2.1(xxii))', () => {
    expectRefuted('mall', '⊢ (p & (q ⊕ r))^⊥, (p & q) ⊕ (p & r)', EX);
    expectProved('mall', '⊢ ((p & q) ⊕ (p & r))^⊥, p & (q ⊕ r)');
  });

  fact('SUB-CLL-07', 'Pao02 Prop. 2.4(i), 2.5, pp. 48-49: no weakening, p ⊬ q ⊸ p', () => {
    expectRefuted('mall', '⊢ p^⊥, q ⊸ p', EX);
    expectRefuted('ll', 'p ⇒ q → p', EX);
  });

  fact('SUB-CLL-08', 'Pao02 Prop. 2.4(ii)-(v), p. 48: no contraction', () => {
    expectRefuted('mall', '⊢ (p ⊸ (p ⊸ q))^⊥, p ⊸ q', EX);
    expectRefuted('mall', '⊢ p^⊥, p ⊗ p', EX);
    expectRefuted('ll', 'p → (p → q) ⇒ p → q', EX);
    expectRefuted('ll', 'p → (q → r), p → q ⇒ p → r', EX);
    expectRefuted('ll', '¬p → p ⇒ p', EX);
  });

  fact('SUB-CLL-11', 'Tro92 Prop. 3.5(i)(1), p. 28; Pao02 Prop. 2.23(i), p. 66: !A ⊢ 1 & A & (!A ⊗ !A)', () => {
    expectProved('cll', '⊢ (!p)^⊥, 1 & p & (!p ⊗ !p)');
  });

  fact('SUB-CLL-12', 'Tro92 Prop. 3.5(i)(2)(5), (ii)(6), p. 28; Pao02 Prop. 2.23(ii)(v)(vi)', () => {
    expectEquivalent('cll', '!(p & q)', '!p ⊗ !q');
    expectEquivalent('cll', '1', '!⊤');
    expectEquivalent('cll', '⊥', '?0');
  });

  fact('SUB-CLL-13', 'Tro92 Prop. 3.5(ii)(7), p. 28; Pao02 Prop. 2.23(vii): ?(A ⊕ B) ⊣⊢ ?A ⅋ ?B', () => {
    expectEquivalent('cll', '?(p ⊕ q)', '?p ⅋ ?q');
  });

  fact('SUB-CLL-15', 'Tro92 Prop. 3.3(iv), p. 27: De Morgan dualities (⊢ F^⊥, F for each dual pair)', () => {
    for (const f of ['p ⊗ q', 'p ⅋ q', 'p & q', 'p ⊕ q', '1', '⊥', '⊤', '0', '!p', '?p']) {
      expectProved('cll', `⊢ (${f})^⊥, ${f}`);
    }
  });

  fact('SUB-CLL-16', 'Gir87; Tro92 sec. 3.14, p. 33: Cut elimination (composing two cut-free proofs with Cut)', () => {
    const lits = [atom('p'), app('lneg', atom('p')), atom('q'), app('lneg', atom('q'))];
    const formulas: Formula[] = [...lits];
    for (const op of ['tensor', 'par', 'with', 'plus'])
      for (const a of lits) for (const b of lits) formulas.push(app(op, a, b));
    const seqs: Sequent[] = [];
    for (const a of formulas) {
      seqs.push(one('multiset', [a]));
      for (const b of formulas) seqs.push(one('multiset', [a, b]));
    }
    const proofs = new Map<string, { s: Sequent; p: Proof }>();
    for (const s of seqs) {
      const r = search(mall.calculus, s, { maxDepth: 200 });
      if (r.status === 'proved') proofs.set(JSON.stringify(s), { s, p: r.proof });
    }
    type Triple = { a: Formula; s1: Sequent; s2: Sequent; p1: Proof; p2: Proof };
    const triples: Triple[] = [];
    const list = [...proofs.values()];
    for (const x of list) {
      if (x.s.fmt !== 'one') continue;
      for (const a of new Set(x.s.items.map(formulaKey))) {
        const A = x.s.items.find((f) => formulaKey(f) === a) as Formula;
        const d = formulaKey(dualize(A, sigM));
        for (const y of list) {
          if (y.s.fmt === 'one' && y.s.items.some((f) => formulaKey(f) === d)) {
            triples.push({ a: A, s1: x.s, s2: y.s, p1: x.p, p2: y.p });
          }
        }
      }
    }
    expect(triples.length).toBeGreaterThan(50);
    fc.assert(
      fc.property(fc.constantFrom(...triples), ({ a, s1, s2, p1, p2 }) => {
        if (s1.fmt !== 'one' || s2.fmt !== 'one') throw new Error('format');
        const drop = (xs: readonly Formula[], f: Formula): Formula[] => {
          const i = xs.findIndex((g) => formulaKey(g) === formulaKey(f));
          return xs.filter((_, j) => j !== i);
        };
        const gamma = drop(s1.items, a);
        const delta = drop(s2.items, dualize(a, sigM));
        const subst: Subst = {
          f: new Map([['A', a]]),
          c: new Map([['Γ', gamma], ['Δ', delta]]),
          l: new Map(),
        };
        const cut = infer(mall.calculus, 'cut_split', subst, [p1, p2]);
        expect(Proof.isProof(cut)).toBe(true);
        const goal = one('multiset', [...gamma, ...delta]);
        expect(equalSequent(cut.conclusion, goal)).toBe(true);
        const free = search(mall.calculus, goal, { maxDepth: 200 });
        expect(free.status).toBe('proved');
        if (free.status === 'proved') {
          const rules = new Set<string | null>();
          const walk = (q: Proof): void => {
            rules.add(q.rule);
            q.premises.forEach(walk);
          };
          walk(free.proof);
          expect(rules.has('cut_split')).toBe(false);
        }
      }),
      { seed: FC.seed, numRuns: 200 },
    );
  });

  fact('SUB-CLL-17', 'Tro92 p. 38: subformula property of cut-free proofs', () => {
    fc.assert(
      fc.property(fc.array(llArb(2), { minLength: 1, maxLength: 2 }), (g) => {
        const s = one('multiset', g);
        const r = search(mall.calculus, s, { maxDepth: 200 });
        if (r.status !== 'proved') return;
        const allowed = new Set(g.flatMap(subformulas).map(formulaKey));
        for (const q of proofSequents(r.proof)) {
          if (q.fmt !== 'one') continue;
          for (const f of q.items) expect(allowed.has(formulaKey(f))).toBe(true);
        }
      }),
      { seed: FC.seed, numRuns: 200 },
    );
  });

  fact('SUB-CLL-18', 'Tro92 Prop. 3.3(iii)(13)(14), p. 27; Pao02 Prop. 2.1(x)(xi): contraposition and A^⊥⊥ = A', () => {
    expectEquivalent('mall', 'p ⊸ q', 'q^⊥ ⊸ p^⊥');
    fc.assert(
      fc.property(llArb(2, true), llArb(2, true), (a, b) => {
        const sig = cll.calculus.signature;
        expect(formulaKey(dualize(dualize(a, sig), sig))).toBe(formulaKey(a));
        const lhs = app('par', dualize(a, sig), b);
        const rhs = app('par', dualize(dualize(b, sig), sig), dualize(a, sig));
        const s = one('multiset', [dualize(lhs, sig), rhs]);
        expect(search(cll.calculus, s, { contractionBudget: 1, maxDepth: 30 }).status).toBe('proved');
      }),
      { seed: FC.seed, numRuns: 30 },
    );
  });

  fact('SUB-CLL-19', 'Gir87 p. 23; Pao02 p. 55: with W and C, ⊗ ≡ & and ⅋ ≡ ⊕', () => {
    expectEquivalent('cll-wc', 'p ⊗ q', 'p & q');
    expectEquivalent('cll-wc', 'p ⅋ q', 'p ⊕ q');
    // they do not coincide without W and C
    expectRefuted('mall', '⊢ (p ⊗ q)^⊥, p & q', EX);
  });
});

// ================================================================ affine

describe('SUB-AFF: affine logic LA = LL + WL + WR', () => {
  fact('SUB-AFF-01', 'Pao02 Prop. 2.13(i), p. 56: A ⇒ B → A', () => {
    expectProved('la', 'p ⇒ q → p');
  });
  fact('SUB-AFF-02', 'Pao02 Prop. 2.13(ix): A ⊗ B ⇒ A ∧ B', () => {
    expectProved('la', 'p ⊗ q ⇒ p ∧ q');
  });
  fact('SUB-AFF-03', 'Pao02 Prop. 2.13(x)(xi): A ⊗ A ⇒ A and A ⇒ A ⅋ A', () => {
    expectProved('la', 'p ⊗ p ⇒ p');
    expectProved('la', 'p ⇒ p ⅋ p');
  });
  fact('SUB-AFF-04', 'Pao02 Prop. 2.14(i), pp. 56-57: p → (p → r) ⇒ p → r is not derivable (exhaustive search)', () => {
    expectRefuted('la', 'p → (p → r) ⇒ p → r', EX);
  });
  fact('SUB-AFF-05', 'Pao02 Prop. 2.14(ii)-(iv), p. 57', () => {
    expectRefuted('la', 'p → (q → r), p → q ⇒ p → r', EX);
    expectRefuted('la', '¬p → p ⇒ p', EX);
    expectRefuted('la', '⇒ p ∨ ¬p', EX);
  });
  fact('SUB-AFF-06', 'Pao02 Prop. 2.12, pp. 55-56: ⊤ ⇔ 1, ⊥ ⇔ 0, and LA plus the empty sequent is trivial', () => {
    for (const t of ['⊤ ⇒ 1', '1 ⇒ ⊤', '⊥ ⇒ 0', '0 ⇒ ⊥']) expectProved('la', t);
    const trivial = reg.compileDoc({
      cqent: 1,
      kind: 'logic',
      id: 'la-empty',
      extends: 'la',
      rules: [
        {
          id: 'empty_ax',
          role: 'axiom',
          label: { unicode: '∅', latex: '\\emptyset' },
          conclusion: '⇒',
        },
      ],
    });
    expect(runCalc(trivial, 'p ⇒ q').status).toBe('proved');
    expect(runCalc(trivial, '⇒ ⊥').status).toBe('proved');
  });
});

// ================================================================ relevant

type Sign = 'neg' | 'pos';
function polarities(f: Formula, sign: Sign, out: Map<string, Set<Sign>>): void {
  const flip = (s: Sign): Sign => (s === 'pos' ? 'neg' : 'pos');
  if (f.kind === 'atom') {
    const set = out.get(f.name) ?? new Set<Sign>();
    set.add(sign);
    out.set(f.name, set);
  } else if (f.kind === 'app') {
    if (f.op === 'neg') polarities(f.args[0] as Formula, flip(sign), out);
    else if (f.op === 'imp') {
      polarities(f.args[0] as Formula, flip(sign), out);
      polarities(f.args[1] as Formula, sign, out);
    } else f.args.forEach((a) => polarities(a, sign, out));
  }
}
/** Pao02 Prop. 2.9: every variable occurs both in antecedent and in consequent position. */
function relevant(s: Sequent): boolean {
  if (s.fmt !== 'two') throw new Error('two-sided expected');
  const m = new Map<string, Set<Sign>>();
  s.left.forEach((f) => polarities(f, 'neg', m));
  s.right.forEach((f) => polarities(f, 'pos', m));
  return [...m.values()].every((v) => v.size === 2);
}

describe('SUB-REL: basic relevant logic LR_ND = LL + CL + CR', () => {
  fact('SUB-REL-01', 'Pao02 Prop. 2.8(i), p. 51: A → (A → B) ⇒ A → B', () => {
    expectProved('lrnd', 'p → (p → q) ⇒ p → q');
  });
  fact('SUB-REL-02', 'Pao02 Prop. 2.8(viii)(ix): A ⇒ A ⊗ A and A ⅋ A ⇒ A', () => {
    expectProved('lrnd', 'p ⇒ p ⊗ p');
    expectProved('lrnd', 'p ⅋ p ⇒ p');
  });
  fact('SUB-REL-03', 'Pao02 Prop. 2.8(vii): A ∧ B ⇒ A ⊗ B', () => {
    expectProved('lrnd', 'p ∧ q ⇒ p ⊗ q');
  });
  fact('SUB-REL-04', 'Pao02 Prop. 2.11, p. 54 (via Props. 2.9, 2.10): p ⇒ q → p and p ⇒ ¬p → q are not derivable', () => {
    for (const t of ['p ⇒ q → p', 'p ⇒ ¬p → q']) {
      expect(run('lrnd', t).status).not.toBe('proved'); // bounded search, never exhaustive
      expect(relevant(seqOf('lrnd', t))).toBe(false); // the relevance criterion fails
    }
  });
  fact('SUB-REL-05', 'Pao02 Prop. 2.9, p. 52: derivable sequents of the ∧,∨-free fragment share variables', () => {
    const atomA = fc.constantFrom('p', 'q').map(atom);
    const arb = (d: number): fc.Arbitrary<Formula> =>
      d === 0
        ? atomA
        : fc.oneof(
            atomA,
            arb(d - 1).map((a) => app('neg', a)),
            fc.tuple(fc.constantFrom('tensor', 'par', 'imp'), arb(d - 1), arb(d - 1)).map(([o, a, b]) => app(o, a, b)),
          );
    const seq = fc
      .tuple(fc.array(arb(2), { maxLength: 2 }), fc.array(arb(2), { maxLength: 2 }))
      .map(([l, r]) => two('multiset', l, r));
    let proved = 0;
    fc.assert(
      fc.property(seq, (s) => {
        const r = search(reg.logic('lrnd').calculus, s, { maxDepth: 14, contractionBudget: 2, maxNodes: 4000 });
        if (r.status === 'proved') {
          proved++;
          expect(relevant(s)).toBe(true);
        }
      }),
      { seed: FC.seed, numRuns: 80 },
    );
    expect(proved).toBeGreaterThan(0);
  }, 180_000);
  fact('SUB-REL-07', 'Pao02 Prop. 2.1(xxii), p. 45: (A ∧ B) ∨ (A ∧ C) ⇒ A ∧ (B ∨ C)', () => {
    expectProved('lrnd', '(p ∧ q) ∨ (p ∧ r) ⇒ p ∧ (q ∨ r)');
    expectProved('ll', '(p ∧ q) ∨ (p ∧ r) ⇒ p ∧ (q ∨ r)');
  });
});

// ================================================================ Lambek

const F1 = (() => {
  const xs: string[] = ['a', 'b'];
  const base = [...xs];
  for (const x of base) for (const y of base) xs.push(`(${x}/${y})`, `(${x}\\${y})`, `(${x}•${y})`);
  return xs;
})();

describe('SUB-LAM: Lambek calculus', () => {
  fact('SUB-LAM-01', 'Lam58 rule (IV), p. 162: a ⇒ b/(a\\b)', () => {
    expectProved('lambek', 'a ⇒ b/(a\\b)');
  });
  fact('SUB-LAM-02', 'Lam58 rule (IV), p. 162: a ⇒ (b/a)\\b', () => {
    expectProved('lambek', 'a ⇒ (b/a)\\b');
  });
  fact('SUB-LAM-03', 'Lam58 rule (III), p. 162: composition', () => {
    expectProved('lambek', 'a/b, b/c ⇒ a/c');
    expectProved('lambek', 'c\\b, b\\a ⇒ c\\a');
  });
  fact('SUB-LAM-04', 'Lam58 rules (I)-(II), p. 156 and (c)(d), p. 163', () => {
    expectProved('lambek', '(a/b) • b ⇒ a');
    expectProved('lambek', 'b • (b\\a) ⇒ a');
  });
  fact('SUB-LAM-05', 'Lam58 (c)(c\')(d)(d\'), p. 163: residuation', () => {
    const fm = fc.constantFrom('a', 'b', 'c', '(a/b)', '(b\\a)', '(a•b)', '(b/c)', '(c\\b)');
    fc.assert(
      fc.property(fc.oneof(fc.tuple(fm, fm, fm), fc.tuple(fm, fm).map(([x, y]) => [x, y, `(${x}•${y})`] as const)), ([x, y, z]) => {
        const d1 = run('lambek', `${x} • ${y} ⇒ ${z}`).status === 'proved';
        const d2 = run('lambek', `${x} ⇒ ${z}/${y}`).status === 'proved';
        const d3 = run('lambek', `${y} ⇒ ${x}\\${z}`).status === 'proved';
        expect(d2).toBe(d1);
        expect(d3).toBe(d1);
      }),
      { seed: FC.seed, numRuns: 150 },
    );
  });
  fact('SUB-LAM-07', 'Tro92 p. 24; Pao02 p. 273: with exchange A\\B ⇔ B/A (Lambek-P); without it a/b ⇒ b\\a fails', () => {
    expectProved('lambek-p', 'a\\b ⇒ b/a');
    expectProved('lambek-p', 'b/a ⇒ a\\b');
    expectProved('lambek-p', 'a/b ⇒ b\\a');
  });
  fact('SUB-LAM-08', 'Lam58 (b)(b\'), p. 163: associativity of •', () => {
    expectProved('lambek', 'a • (b • c) ⇒ (a • b) • c');
    expectProved('lambek', '(a • b) • c ⇒ a • (b • c)');
  });
  fact('SUB-LAM-09', 'Lam58 rule (l), p. 164 (verified in T0(c)): (x/y)/z ⇄ x/(z•y)', () => {
    expectProved('lambek', '(a/b)/c ⇒ a/(c • b)');
    expectProved('lambek', 'a/(c • b) ⇒ (a/b)/c');
    expectRefuted('lambek', '(a/b)/c ⇒ a/(b • c)', EX);
  });
  fact('SUB-LAM-11', 'Lam58 p. 165: sequents with an empty antecedent do not exist', () => {
    const l = reg.logic('lambek');
    expect(formatViolation(two('sequence', [], [atom('a')]), l.calculus.format)).not.toBeNull();
    const id = infer(
      l.calculus,
      'id',
      { f: new Map([['A', atom('a')]]), c: new Map(), l: new Map() },
      [],
    );
    const subst: Subst = {
      f: new Map([['A', atom('a')], ['B', atom('a')]]),
      c: new Map([['Γ', []]]),
      l: new Map(),
    };
    expect(() => infer(l.calculus, 'over_R', subst, [id])).toThrow(KernelError);
    expect(run('lambek', '⇒ a/a').status).not.toBe('proved');
  });
  fact('SUB-LAM-12', 'Lam58 sec. 9, pp. 167-169: Cut elimination (composing two cut-free proofs)', () => {
    const calc = reg.logic('lambek').calculus;
    const seqs: Sequent[] = [];
    const fs = F1.map((t) => seqOf('lambek', `${t} ⇒ ${t}`)).map((s) => (s.fmt === 'two' ? s.left[0] : undefined)) as Formula[];
    for (const r of fs) {
      for (const a of fs) {
        seqs.push(two('sequence', [a], [r]));
        for (const b of fs) seqs.push(two('sequence', [a, b], [r]));
      }
    }
    const proved: { s: Extract<Sequent, { fmt: 'two' }>; p: Proof }[] = [];
    for (const s of seqs) {
      const r = search(calc, s, { maxDepth: 200 });
      if (r.status === 'proved' && s.fmt === 'two') proved.push({ s, p: r.proof });
    }
    type T = { gamma: readonly Formula[]; a: Formula; d1: readonly Formula[]; d2: readonly Formula[]; c: Formula; p1: Proof; p2: Proof };
    const triples: T[] = [];
    for (const x of proved) {
      const a = x.s.right[0] as Formula;
      for (const y of proved) {
        y.s.left.forEach((f, i) => {
          if (formulaKey(f) === formulaKey(a)) {
            triples.push({ gamma: x.s.left, a, d1: y.s.left.slice(0, i), d2: y.s.left.slice(i + 1), c: y.s.right[0] as Formula, p1: x.p, p2: y.p });
          }
        });
      }
    }
    expect(triples.length).toBeGreaterThan(50);
    fc.assert(
      fc.property(fc.constantFrom(...triples), (t) => {
        const subst: Subst = {
          f: new Map([['A', t.a], ['C', t.c]]),
          c: new Map([['Γ', t.gamma], ['Δ', t.d1], ["Δ'", t.d2]]),
          l: new Map(),
        };
        const cut = infer(calc, 'cut_split', subst, [t.p1, t.p2]);
        expect(Proof.isProof(cut)).toBe(true);
        const goal = two('sequence', [...t.d1, ...t.gamma, ...t.d2], [t.c]);
        expect(equalSequent(cut.conclusion, goal)).toBe(true);
        expect(search(calc, goal, { maxDepth: 200 }).status).toBe('proved');
      }),
      { seed: FC.seed, numRuns: 150 },
    );
  });
  fact('SUB-LAM-14', 'Lam58 secs. 3 and 6, pp. 156, 161: grammatical examples', () => {
    expectProved('lambek', 'n, n\\s ⇒ s');
    expectProved('lambek', 's/(n\\s), n\\s ⇒ s');
    expectProved('lambek', 'n ⇒ s/(n\\s)');
  });
});

// ================================================================ LK/LJ sheet, substructural parts

describe('LKJ: structural rules in the substructural calculi', () => {
  fact('LKJ-H10', 'Pao02 Prop. 2.8(i), p. 51: p ⊃ (p ⊃ q) ⇒ p ⊃ q is derivable with contraction (LR_ND)', () => {
    expectProved('lrnd', 'p → (p → q) ⇒ p → q');
    expectProved('lk', 'p ⊃ (p ⊃ q) ⇒ p ⊃ q');
  });
  fact('LKJ-H12', 'Pao02 Prop. 2.13(i), p. 55: p ⇒ q ⊃ p needs weakening (derivable in LA, not in LL)', () => {
    expectProved('la', 'p ⇒ q → p');
    expectRefuted('ll', 'p ⇒ q → p', EX);
  });
  fact('LKJ-H15', 'Pao02 p. 273: in the Lambek calculus p, p\\q ⇒ q is derivable and p\\q, p ⇒ q needs exchange', () => {
    expectProved('lambek', 'p, p\\q ⇒ q');
    expectRefuted('lambek', 'p\\q, p ⇒ q', EX);
    expectProved('lambek-p', 'p\\q, p ⇒ q');
  });
  fact('LKJ-H17', 'Pao02 Prop. 2.1(vi)(xxx), p. 45: p ∧ q ⇒ q ∧ p in LL and LK; p ⊗ q ⇒ q ⊗ p in LL, not in Lambek', () => {
    expectProved('ll', 'p ∧ q ⇒ q ∧ p');
    expectProved('lk', 'p ∧ q ⇒ q ∧ p');
    expectProved('ll', 'p ⊗ q ⇒ q ⊗ p');
    expectRefuted('lambek', 'p • q ⇒ q • p', EX);
  });
  fact('LKJ-H18', 'Pao02 Prop. 2.8(viii), p. 51: p ⇒ p ⊗ p is derivable in LR_ND', () => {
    expectProved('lrnd', 'p ⇒ p ⊗ p');
  });
});

describe('pending', () => {
  factTodo('SUB-AFF-07', 'Pao02 cut elimination for LA (the sheet marks it as not verified)');
});
