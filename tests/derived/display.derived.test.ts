// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Display calculi, first part (P5.3b): facts deduced by the reader or the architect (docs/fichas/
// display.md, section 6), checked on samples: the display theorem (DSP-01), the generalised
// identity by induction on the formula (DSP-04) and the boolean reading of DL{b} and DCPL
// (DSP-10, DSP-11, and DSP-30 for DCPL). Sources: [Bel82] Thm. 3.2, Thm. 3.3, sec. 5.1;
// [Wan98] Obs. 3.9 and Cor. 3.19.

import fc from 'fast-check';
import { describe, expect } from 'vitest';
import { Proof } from '../../core/kernel';
import { checkSequentSem } from '../../core/semantics/sequent-sem';
import { equalSequent } from '../../core/sequents/equal';
import { printSequent } from '../../core/sequents/print';
import { structKey } from '../../core/sequents/struct';
import type { Struct } from '../../core/sequents/struct';
import type { Sequent } from '../../core/sequents/types';
import { app, atom, cst } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { printFormula } from '../../core/syntax/print';
import { displayKit, genericIdentity } from '../helpers/display';
import type { DisplayKit } from '../helpers/display';
import { reg } from '../helpers/registry';
import { derived } from '../helpers/fact';

// ------------------------------------------------------------------ DSP-01

type Part = { readonly s: Struct; readonly antecedent: boolean };

/** Every substructure of the sequent, tagged as an antecedent part or a consequent part. */
function parts(s: Sequent, starOps: ReadonlySet<string>): Part[] {
  if (s.fmt !== 'struct') throw new Error('struct sequent expected');
  const out: Part[] = [];
  const walk = (x: Struct, antecedent: boolean): void => {
    out.push({ s: x, antecedent });
    if (x.kind === 'node') x.args.forEach((a) => walk(a, starOps.has(x.op) ? !antecedent : antecedent));
  };
  walk(s.left, true);
  walk(s.right, false);
  return out;
}

describe('DSP-01: the display theorem on samples', () => {
  const cases: [string, readonly string[], string[], number][] = [
    ['dl-b', ['dsp_star'], ['p ∘ q ⇒ r', 'p* ∘ q ⇒ r ∘ s', '(p ∘ q)* ⇒ r'], 6],
    ['dkt', ['dsp_pstar'], ['p ∘ •q ⇒ r', '*p ∘ q ⇒ •r'], 6],
  ];
  for (const [id, stars, samples, depth] of cases) {
    derived('DSP-01', `Bel82 Thm. 3.2, pp. 381-382; Wan98 Thm. 3.4, p. 34 (${id})`, () => {
      const k = displayKit(id);
      for (const text of samples) {
        const goal = k.S(text);
        const eqs = k.equivalents(text, depth);
        for (const part of parts(goal, new Set(stars))) {
          const found = eqs.some((t) =>
            t.fmt === 'struct' &&
            structKey(part.antecedent ? t.left : t.right) === structKey(part.s),
          );
          expect(found, `${text}: ${part.antecedent ? 'antecedent' : 'consequent'} part not displayed`).toBe(true);
        }
      }
    });
  }
});

// ------------------------------------------------------------------ DSP-04

const rulesUsed = (p: Proof, out = new Set<string>()): Set<string> => {
  if (p.rule !== null) out.add(p.rule);
  p.premises.forEach((q) => rulesUsed(q, out));
  return out;
};

const star = (postfix: boolean) => (t: string): string => (postfix ? `${t}*` : `*${t}`);

function formulaArb(ops: readonly string[], consts: boolean): fc.Arbitrary<Formula> {
  const leafArb: fc.Arbitrary<Formula> = fc.oneof(
    fc.constantFrom('p', 'q', 'r').map((n) => atom(n)),
    ...(consts ? [fc.constantFrom('top', 'bot').map((c) => cst(c))] : []),
  );
  return fc.letrec<{ f: Formula }>((tie) => ({
    f: fc.oneof(
      { depthSize: 'small', maxDepth: 3 },
      leafArb,
      ...ops.map((op) =>
        ['neg', 'box', 'dia', 'dsp_pbox', 'dsp_pdia'].includes(op)
          ? tie('f').map((a) => app(op, a))
          : fc.tuple(tie('f'), tie('f')).map(([a, b]) => app(op, a, b)),
      ),
    ),
  })).f;
}

describe('DSP-04: generalised identity by induction on the formula', () => {
  const cases: [string, boolean, string[]][] = [
    ['dl-b', true, ['neg', 'and', 'or', 'imp']],
    ['dl-r', true, ['neg', 'and', 'or', 'imp']],
    ['dkt', false, ['neg', 'and', 'or', 'imp', 'box', 'dia', 'dsp_pbox', 'dsp_pdia']],
    ['dk', false, ['neg', 'and', 'or', 'imp', 'box', 'dia']],
    ['dcpl', false, ['neg', 'and', 'or', 'imp']],
  ];
  for (const [id, postfix, ops] of cases) {
    derived('DSP-04', `Bel82 Thm. 3.3, p. 383; Wan98 Obs. 3.9, p. 40 (${id}; the biconditional is excluded)`, () => {
      const k = displayKit(id);
      fc.assert(
        fc.property(formulaArb(ops, true), (f) => {
          const t = printFormula(f, k.calc.signature, 'unicode');
          const p = genericIdentity(k, f, star(postfix), !postfix);
          expect(Proof.isProof(p)).toBe(true);
          expect(equalSequent(p.conclusion, k.S(`(${t}) ⇒ (${t})`))).toBe(true);
          expect(p.hypotheses).toEqual([]);
          // no cut: the proof only uses the atomic identity, display rules and connective rules
          expect(rulesUsed(p).has('cut')).toBe(false);
        }),
        { numRuns: 25 },
      );
    }, 60000);
  }
});

// ------------------------------------------------------------------ DSP-10, DSP-11, DSP-30

/** The classical truth value of a formula of {neg, and, or, imp, top, bot}, written afresh. */
function truth(f: Formula, v: ReadonlyMap<string, boolean>): boolean {
  switch (f.kind) {
    case 'atom':
      return v.get(f.name) === true;
    case 'const':
      return f.id === 'top';
    case 'app': {
      const [a, b] = f.args;
      if (a === undefined) throw new Error('arity');
      if (f.op === 'neg') return !truth(a, v);
      if (b === undefined) throw new Error('arity');
      if (f.op === 'and') return truth(a, v) && truth(b, v);
      if (f.op === 'or') return truth(a, v) || truth(b, v);
      if (f.op === 'imp') return !truth(a, v) || truth(b, v);
      throw new Error(f.op);
    }
    default:
      throw new Error(f.kind);
  }
}

/** The reading of a structure (Bel82 p. 380; Wan98 p. 30): conjunction before ⇒, disjunction after. */
function reading(s: Struct, v: ReadonlyMap<string, boolean>, ant: boolean, star: string): boolean {
  if (s.kind === 'leaf') return truth(s.f, v);
  if (s.op === 'dsp_unit') return ant;
  if (s.op === star) return !reading(s.args[0] as Struct, v, !ant, star);
  if (s.op === 'dsp_comp') {
    const [a, b] = s.args as [Struct, Struct];
    return ant ? reading(a, v, true, star) && reading(b, v, true, star) : reading(a, v, false, star) || reading(b, v, false, star);
  }
  throw new Error(s.op);
}

function atomsOf(s: Struct, out: Set<string>): void {
  if (s.kind === 'leaf') {
    const walk = (f: Formula): void => {
      if (f.kind === 'atom') out.add(f.name);
      else if (f.kind === 'app') f.args.forEach(walk);
    };
    walk(s.f);
  } else s.args.forEach((a) => atomsOf(a, out));
}

/** Does `X ⇒ Y` hold in every valuation? (independent of the semantics of the logic) */
function tautologically(s: Sequent, star: string): boolean {
  if (s.fmt !== 'struct') throw new Error('struct');
  const names = new Set<string>();
  atomsOf(s.left, names);
  atomsOf(s.right, names);
  const xs = [...names];
  for (let bits = 0; bits < 1 << xs.length; bits++) {
    const v = new Map(xs.map((n, i) => [n, (bits >> i & 1) === 1] as const));
    if (reading(s.left, v, true, star) && !reading(s.right, v, false, star)) return false;
  }
  return true;
}

const SAMPLES = [
  'p ⇒ p',
  'p ∘ q ⇒ p',
  'p ∘ q ⇒ q ∘ p',
  'p ⇒ p ∘ q',
  'p ⇒ q',
  'p ∘ q ⇒ p ∧ q',
  'p ∧ q ⇒ q ∧ p',
  'p ∨ q ⇒ q ∨ p',
  'p ∨ q ⇒ p',
  'p ⊃ q ⇒ ¬q ⊃ ¬p',
  '¬¬p ⇒ p',
  'p ⇒ ¬q',
  'I ⇒ p ∨ ¬p',
  'I ⇒ p ∧ ¬p',
  'I ⇒ ⊤',
  '⊥ ⇒ p',
  'p ∘ (p ⊃ q) ⇒ q',
  'p ∘ (q ⊃ r) ⇒ r',
  'I ⇒ ((p ⊃ q) ⊃ p) ⊃ p',
  'p* ∘ q ⇒ r',
  'p* ⇒ p* ∘ q',
  'p ⇒ p*',
  'I ⇒ p ∘ p*',
];

function readingSuite(id: string, star: string, prefixStar: boolean): void {
  const l = reg.logic(id);
  const sem = l.seqSem;
  if (sem === undefined) throw new Error(`${id} has no semantics`);
  const k = displayKit(id);
  const texts = SAMPLES.map((t) => (prefixStar ? t.replace(/(\w)\*/g, '*$1') : t));

  derived('DSP-10', `Bel82 sec. 5.1, p. 396 (${id}: X ⇒ Y holds iff X implies Y tautologically)`, () => {
    expect(sem.kind).toBe('struct-reading');
    for (const t of texts) {
      const s = k.S(t);
      expect(checkSequentSem(sem, s, l.calculus.signature).valid, `${t} (${printSequent(s, l.calculus.signature, 'ascii')})`).toBe(tautologically(s, star));
    }
  });

  derived('DSP-10', `Bel82 sec. 5.1, p. 396 (${id}: Y is a tautology iff I ⇒ Y)`, () => {
    fc.assert(
      fc.property(formulaArb(['neg', 'and', 'or', 'imp'], true), (f) => {
        const s = k.S(`I ⇒ (${printFormula(f, l.calculus.signature, 'unicode')})`);
        const names = new Set<string>();
        const walk = (g: Formula): void => {
          if (g.kind === 'atom') names.add(g.name);
          else if (g.kind === 'app') g.args.forEach(walk);
        };
        walk(f);
        const xs = [...names];
        let taut = true;
        for (let bits = 0; bits < 1 << xs.length; bits++) {
          if (!truth(f, new Map(xs.map((n, i) => [n, (bits >> i & 1) === 1] as const)))) taut = false;
        }
        expect(checkSequentSem(sem, s, l.calculus.signature).valid).toBe(taut);
      }),
      { numRuns: 60 },
    );
  });
}

describe('DL{b}: the boolean reading', () => {
  readingSuite('dl-b', 'dsp_star', false);

  derived('DSP-11', 'Bel82 sec. 5.1, p. 396 (consequence of DSP-10): p ∧ q ⇒ q ∧ p valid, p ⇒ q refuted by p = 1, q = 0', () => {
    const l = reg.logic('dl-b');
    const sem = l.seqSem;
    if (sem === undefined) throw new Error('no semantics');
    const k = displayKit('dl-b');
    expect(checkSequentSem(sem, k.S('p ∧ q ⇒ q ∧ p'), l.calculus.signature).valid).toBe(true);
    const r = checkSequentSem(sem, k.S('p ⇒ q'), l.calculus.signature);
    expect(r.valid).toBe(false);
    if (r.valid || r.counterexample.kind !== 'valuation') throw new Error('no counter-valuation');
    expect(r.counterexample.v.get('p')).toBe(1);
    expect(r.counterexample.v.get('q')).toBe(0);
  });
});

describe('DCPL: the classical reading', () => {
  readingSuite('dcpl', 'dsp_pstar', true);

  derived('DSP-11', 'Wan98 Cor. 3.19, p. 46: p ∧ q ⇒ q ∧ p is proved in DCPL by (P) and agrees with CPL', () => {
    const k: DisplayKit = displayKit('dcpl');
    const idp = k.by('id', 'p ⇒ p');
    const idq = k.by('id', 'q ⇒ q');
    const a = k.by('and_R', 'q ∘ p ⇒ q ∧ p', idq, idp);
    const b = k.by('P_l', 'p ∘ q ⇒ q ∧ p', a);
    const c = k.by('and_L', 'p ∧ q ⇒ q ∧ p', b);
    expect(equalSequent(c.conclusion, k.S('p ∧ q ⇒ q ∧ p'))).toBe(true);
    const l = reg.logic('dcpl');
    if (l.seqSem === undefined) throw new Error('no semantics');
    expect(checkSequentSem(l.seqSem, c.conclusion, l.calculus.signature).valid).toBe(true);
    // the exact semantics refutes p ⇒ q, which therefore has no proof
    expect(checkSequentSem(l.seqSem, k.S('p ⇒ q'), l.calculus.signature).valid).toBe(false);
  });
});
