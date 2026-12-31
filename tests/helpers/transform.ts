// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Helpers of the tests of core/transform: build kernel proofs of LK by rule name and conclusion.

import { infer } from '../../core/kernel';
import type { Proof } from '../../core/kernel';
import { ruleCandidates } from '../../core/rules/match';
import type { Calculus, Subst } from '../../core/rules/types';
import { equalSequent } from '../../core/sequents/equal';
import type { Sequent } from '../../core/sequents/types';
import { app, atom } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { equalFormulas } from '../../core/syntax/formulas';
import { reg, seqOf } from './registry';

export const lk: Calculus = reg.logic('lk').calculus;
export const lkc = (text: string): Sequent => seqOf('lk', text);

/** Apply `rule` to the premise proofs so that the conclusion is `concl` (text). */
export function ap(rule: string, concl: string, ...prems: Proof[]): Proof {
  const goal = lkc(concl);
  const r = lk.rules.get(rule);
  if (r === undefined) throw new Error(`no rule ${rule}`);
  for (const c of ruleCandidates(lk, r, goal)) {
    if (c.unbound.length > 0 || c.premises.length !== prems.length) continue;
    if (c.premises.every((q, i) => equalSequent(q, (prems[i] as Proof).conclusion))) {
      return infer(lk, rule, c.subst, prems);
    }
  }
  throw new Error(`rule ${rule} does not give ${concl}`);
}

const without = (xs: readonly Formula[], f: Formula): Formula[] => {
  const i = xs.findIndex((x) => equalFormulas(x, f));
  return i < 0 ? [...xs] : [...xs.slice(0, i), ...xs.slice(i + 1)];
};

/** Cut on `a` between the proofs `l` (a on the right) and `r` (a on the left). */
export function cutOn(l: Proof, r: Proof, a: Formula): Proof {
  const x = l.conclusion;
  const y = r.conclusion;
  if (x.fmt !== 'two' || y.fmt !== 'two') throw new Error('two-sided only');
  const subst: Subst = {
    f: new Map([['A', a]]),
    c: new Map<string, readonly Formula[]>([
      ['Γ', x.left],
      ['Δ', without(x.right, a)],
      ['Π', without(y.left, a)],
      ['Σ', y.right],
    ]),
    l: new Map(),
  };
  return infer(lk, 'cut_split', subst, [l, r]);
}

export function rulesUsed(p: Proof): string[] {
  return [...(p.rule === null ? [] : [p.rule]), ...p.premises.flatMap(rulesUsed)];
}

const p = atom('p');
const q = atom('q');

/** Cut proofs of LK, one for each connective as cut formula, plus structural variants. */
export function cutProofs(): { name: string; proof: Proof }[] {
  const id = (a: string): Proof => ap('id', `${a} ⇒ ${a}`);
  const conj = cutOn(
    ap('and_R', 'p, q ⇒ p ∧ q', ap('WL', 'q, p ⇒ p', id('p')), ap('WL', 'p, q ⇒ q', id('q'))),
    ap('and_L1', 'p ∧ q ⇒ p', id('p')),
    app('and', p, q),
  );
  const neg = cutOn(ap('neg_R', '⇒ ¬p, p', id('p')), ap('neg_L', '¬p, p ⇒', id('p')), app('neg', p));
  const disj = cutOn(
    ap('or_R1', 'p ⇒ p ∨ q', id('p')),
    ap('or_L', 'p ∨ q ⇒ p, q', ap('WR', 'p ⇒ p, q', id('p')), ap('WR', 'q ⇒ p, q', id('q'))),
    app('or', p, q),
  );
  const impl = cutOn(
    ap('imp_R', 'q ⇒ p ⊃ q', ap('WL', 'p, q ⇒ q', id('q'))),
    ap('imp_L', 'p ⊃ q, p ⇒ q', id('p'), id('q')),
    app('imp', p, q),
  );
  const repeated = cutOn(ap('WR', 'p ⇒ p, p', id('p')), ap('WL', 'p, p ⇒ p', id('p')), p);
  const nested = cutOn(conj, ap('or_R1', 'p ⇒ p ∨ q', id('p')), p);
  return [
    { name: 'conjunction', proof: conj },
    { name: 'negation', proof: neg },
    { name: 'disjunction', proof: disj },
    { name: 'implication', proof: impl },
    { name: 'repeated cut formula', proof: repeated },
    { name: 'nested cuts', proof: nested },
  ];
}

