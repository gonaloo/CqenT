// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// "Admissible versus derivable" for tokens and rules of classical LK (TB25 sec. 2.3.1, Defs. 2.3.1-2.3.6,
// Lemma 2.3.7, Facts 2.3.8-2.3.10; sec. 3.3.1, Facts 3.3.1 and 3.3.3).
//
// LK proves exactly the classically valid sequents (TB25 Thms. 2.2.7 and 2.2.12), so provability is decided by
// truth tables. For tokens, "derivable" is decided as local validity (TB25 sec. 2.3.2, Thm. 2.3.33): every
// valuation that satisfies the premises satisfies the conclusion [D, see docs/fichas/eliminacion-corte.md 6.5].

import type { Calculus } from '../rules/types';
import type { Sequent } from '../sequents/types';
import type { Formula } from '../syntax/formula';
import { app, atom } from '../syntax/formula';
import { atoms } from '../syntax/formulas';

export class AdmissibilityError extends Error {}

/** A finite token `S => s`: premises and conclusion are sequents. */
export type Token = { readonly premises: readonly Sequent[]; readonly conclusion: Sequent };

/** A rule scheme: variables over formulas and the token obtained for each instance. */
export type RuleScheme = {
  readonly name: string;
  readonly vars: readonly string[];
  readonly instance: (sub: ReadonlyMap<string, Formula>) => Token;
};

type Two = Extract<Sequent, { readonly fmt: 'two' }>;

function asTwo(s: Sequent): Two {
  if (s.fmt !== 'two') throw new AdmissibilityError('Only two-sided sequents are supported');
  return s;
}

type Valuation = ReadonlyMap<string, boolean>;

function truth(f: Formula, v: Valuation): boolean {
  switch (f.kind) {
    case 'atom':
      return v.get(f.name) ?? false;
    case 'const':
      if (f.id === 'top') return true;
      if (f.id === 'bot') return false;
      throw new AdmissibilityError(`Unsupported constant ${f.id}`);
    case 'app': {
      const [a, b] = f.args;
      if (f.op === 'neg' && a !== undefined) return !truth(a, v);
      if (a !== undefined && b !== undefined) {
        if (f.op === 'and') return truth(a, v) && truth(b, v);
        if (f.op === 'or') return truth(a, v) || truth(b, v);
        if (f.op === 'imp') return !truth(a, v) || truth(b, v);
      }
      throw new AdmissibilityError(`Unsupported connective ${f.op}`);
    }
    case 'pred':
      throw new AdmissibilityError('Predicates are not part of classical LK');
    case 'quant':
      throw new AdmissibilityError('Quantifiers are not part of propositional LK');
  }
}

/** The sequent holds under `v`: some antecedent is false or some succedent is true. */
export function sequentHolds(s: Sequent, v: Valuation): boolean {
  const t = asTwo(s);
  return t.left.some((f) => !truth(f, v)) || t.right.some((f) => truth(f, v));
}

function* valuations(names: readonly string[]): Generator<Valuation> {
  const total = 2 ** names.length;
  for (let m = 0; m < total; m++) {
    yield new Map(names.map((n, i) => [n, (m >> i & 1) === 1]));
  }
}

function atomsOf(ss: readonly Sequent[]): string[] {
  const out = new Set<string>();
  for (const s of ss) {
    const t = asTwo(s);
    for (const f of [...t.left, ...t.right]) for (const a of atoms(f)) out.add(a);
  }
  return [...out].sort();
}

/** Provable in LK (equivalently, in LK without Cut): classical validity of the sequent. */
export function provableLK(s: Sequent): boolean {
  for (const v of valuations(atomsOf([s]))) if (!sequentHolds(s, v)) return false;
  return true;
}

/** Admissible in a calculus whose provable sequents are given by `provable` (Def. 2.3.1). */
export function admissibleWith(provable: (s: Sequent) => boolean, token: Token): boolean {
  return provable(token.conclusion) || token.premises.some((p) => !provable(p));
}

/** Admissible in LK (and in every calculus with the same theorems, Fact 3.3.1). */
export function admissibleLK(token: Token): boolean {
  return admissibleWith(provableLK, token);
}

/** Derivable in LK (Def. 2.3.2), decided as local validity over boolean valuations. */
export function derivableLK(token: Token): boolean {
  const all = [...token.premises, token.conclusion];
  for (const v of valuations(atomsOf(all))) {
    if (token.premises.every((p) => sequentHolds(p, v)) && !sequentHolds(token.conclusion, v)) return false;
  }
  return true;
}

export type TokenStatus = { readonly admissible: boolean; readonly derivable: boolean };

export function classifyToken(token: Token): TokenStatus {
  return { admissible: admissibleLK(token), derivable: derivableLK(token) };
}

// ------------------------------------------------------------------ rules (families of tokens)

/** All the substitutions of the variables of `rule` by formulas of `pool`. */
export function* substitutions(
  vars: readonly string[],
  pool: readonly Formula[],
): Generator<ReadonlyMap<string, Formula>> {
  const go = function* (i: number, acc: Map<string, Formula>): Generator<ReadonlyMap<string, Formula>> {
    const name = vars[i];
    if (name === undefined) {
      yield new Map(acc);
      return;
    }
    for (const f of pool) {
      acc.set(name, f);
      yield* go(i + 1, acc);
    }
    acc.delete(name);
  };
  yield* go(0, new Map());
}

/** A rule is admissible (derivable) when every instance over the pool is (Defs. 2.3.1-2.3.2). */
export function ruleStatus(rule: RuleScheme, pool: readonly Formula[]): TokenStatus {
  let admissible = true;
  let derivable = true;
  for (const sub of substitutions(rule.vars, pool)) {
    const t = classifyToken(rule.instance(sub));
    admissible &&= t.admissible;
    derivable &&= t.derivable;
  }
  return { admissible, derivable };
}

// ------------------------------------------------------------------ horizontalisation (Def. 2.3.6)

const conj = (fs: readonly Formula[]): Formula =>
  fs.slice(1).reduce((acc, f) => app('and', acc, f), fs[0] as Formula);
const disj = (fs: readonly Formula[]): Formula =>
  fs.slice(1).reduce((acc, f) => app('or', acc, f), fs[0] as Formula);

/**
 * Formula that says the sequent. With both sides empty the source gives a sequent and not a formula; here the
 * formula `(q or not q) imp (p and not p)` plays that role (a contradiction) [D].
 */
export function horizontal(s: Sequent): Formula {
  const t = asTwo(s);
  if (t.left.length > 0 && t.right.length > 0) return app('imp', conj(t.left), disj(t.right));
  if (t.left.length === 0 && t.right.length > 0) return disj(t.right);
  if (t.left.length > 0) return app('neg', conj(t.left));
  const p = atom('p');
  const q = atom('q');
  return app('imp', app('or', q, app('neg', q)), app('and', p, app('neg', p)));
}

/** Sequent form of the horizontalisation of a token: premises on the left, conclusion on the right. */
export function horizontalToken(token: Token, make: (l: readonly Formula[], r: readonly Formula[]) => Sequent): Sequent {
  return make(token.premises.map(horizontal), [horizontal(token.conclusion)]);
}

// ------------------------------------------------------------------ calculi without Cut (Fact 3.3.3)

/**
 * True when every rule of the calculus has a conclusion with at least one explicit formula, so the empty
 * sequent is never concluded by a rule. Cut (all-context conclusion) breaks this property.
 */
export function everyRuleConcludesNonEmpty(calc: Calculus): boolean {
  for (const rule of calc.rules.values()) {
    const c = rule.conclusion;
    if (c.fmt !== 'two') return false;
    if (![...c.left, ...c.right].some((i) => i.kind === 'one')) return false;
  }
  return true;
}

/**
 * Derivability of a token in a calculus without rules that conclude the empty sequent: returns `false` when the
 * conclusion is the empty sequent and no premise is empty (the premises added as axioms never produce it);
 * returns `null` when this argument does not decide.
 */
export function notDerivableByEmptiness(calc: Calculus, token: Token): boolean | null {
  const isEmpty = (s: Sequent): boolean => {
    const t = asTwo(s);
    return t.left.length === 0 && t.right.length === 0;
  };
  if (!everyRuleConcludesNonEmpty(calc)) return null;
  if (isEmpty(token.conclusion) && !token.premises.some(isEmpty)) return false;
  return null;
}
