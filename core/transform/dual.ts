// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Duality between ST and TS and its variants. Pure functions, no search and no proofs.
// Sources (definitions only, no text): [TB25 §4.3.2] Defs. 4.3.3-4.3.5, 4.3.11-4.3.14,
// 4.3.17, 4.3.20-4.3.21; [DARMD] Defs. 5, 7-11, 14, 16, 20.
//
// Polarised objects live here, not in `core/sequents`: an inference `Γ ⇒⁺ Δ` or `Γ ⇒⁻ Δ`
// is a pair of sets of formulas plus a polarity, and a metainference has a SET of premises and
// a SET of conclusions (multiple conclusion, read disjunctively; the empty set of conclusions is
// never satisfied, [DARMD n. 14]). Satisfaction does not touch `core/meta/satisfy`.

import { evalFormula } from '../semantics/evaluate';
import { atomValuations } from '../semantics/space';
import { atomChoicesOf } from '../semantics/standard';
import type { Leaf, Std, Valuation } from '../semantics/standard';
import { app, cst } from '../syntax/formula';
import type { Formula } from '../syntax/formula';
import { atoms } from '../syntax/formulas';

export class DualityError extends Error {}

export type Polarity = '+' | '-';

/** `Γ ⇒⁺ Δ` or `Γ ⇒⁻ Δ`; the sides are read as sets. */
export type PolInference = {
  readonly pol: Polarity;
  readonly left: readonly Formula[];
  readonly right: readonly Formula[];
};

/** `⟨S₁, S₂⟩`: every premise holds ⇒ some conclusion holds [TB25 Def. 4.3.12]. */
export type PolMetainference = {
  readonly premises: readonly PolInference[];
  readonly conclusions: readonly PolInference[];
};

export const polInf = (
  pol: Polarity,
  left: readonly Formula[],
  right: readonly Formula[],
): PolInference => ({ pol, left, right });

export const polMeta = (
  premises: readonly PolInference[],
  conclusions: readonly PolInference[],
): PolMetainference => ({ premises, conclusions });

// ------------------------------------------------------------------ duals of inferences

const neg = (f: Formula): Formula => app('neg', f);

/** Dual by negation [TB25 Defs. 4.3.3-4.3.4]: `Γ ⇒ Δ` ↦ `¬Δ ⇒ ¬Γ`. */
export function negationDual(left: readonly Formula[], right: readonly Formula[]) {
  return { left: right.map(neg), right: left.map(neg) };
}

/** Structural dual [TB25 Def. 4.3.18]: `Γ ⇒ Δ` ↦ `Δ ⇒ Γ`. */
export function structuralDual(left: readonly Formula[], right: readonly Formula[]) {
  return { left: [...right], right: [...left] };
}

/**
 * Refined negation `∼` [TB25 Def. 4.3.20]: it fixes atoms, swaps `⊤` and `⊥`, commutes with `¬`
 * and swaps `∧` with `∨`. Any other symbol is outside the definition.
 */
export function refinedNegation(f: Formula): Formula {
  switch (f.kind) {
    case 'atom':
      return f;
    case 'const':
      if (f.id === 'top') return cst('bot');
      if (f.id === 'bot') return cst('top');
      throw new DualityError(`The refined negation is undefined for the constant '${f.id}'`);
    case 'app': {
      const args = f.args.map(refinedNegation);
      if (f.op === 'neg') return app('neg', ...args);
      if (f.op === 'and') return app('or', ...args);
      if (f.op === 'or') return app('and', ...args);
      throw new DualityError(`The refined negation is undefined for '${f.op}'`);
    }
    case 'pred':
      throw new DualityError('The refined negation is undefined for predicates');
    case 'quant':
      throw new DualityError('The refined negation is undefined for quantifiers');
  }
}

/** Dual by refined negation [TB25 Def. 4.3.21]: `Γ ⇒ Δ` ↦ `∼Δ ⇒ ∼Γ`. */
export function refinedDual(left: readonly Formula[], right: readonly Formula[]) {
  return { left: right.map(refinedNegation), right: left.map(refinedNegation) };
}

/** `∼Γ ⇒ ∼Δ`, without swapping sides (the right-hand side of [TB25 Def. 4.3.24, Fact 4.3.23]). */
export function refinedMap(left: readonly Formula[], right: readonly Formula[]) {
  return { left: left.map(refinedNegation), right: right.map(refinedNegation) };
}

// ------------------------------------------------------------------ metainferential dual

/** Flip the polarity of an inference: `Γ ⇒⁺ Δ` ↔ `Γ ⇒⁻ Δ` (an involution, [DARMD p. 11]). */
export function flipPolarity(i: PolInference): PolInference {
  return { pol: i.pol === '+' ? '-' : '+', left: i.left, right: i.right };
}

/** Dual of a metainference [TB25 Defs. 4.3.13-4.3.14]: `⟨S₁, S₂⟩` ↦ `⟨S₂*, S₁*⟩`. */
export function metaDual(m: PolMetainference): PolMetainference {
  return {
    premises: m.conclusions.map(flipPolarity),
    conclusions: m.premises.map(flipPolarity),
  };
}

// ------------------------------------------------------------------ dual by translation

const conj = (fs: readonly Formula[]): Formula => {
  const [first, ...rest] = fs;
  if (first === undefined) throw new DualityError('Empty conjunction');
  return rest.reduce((acc, f) => app('and', acc, f), first);
};
const disj = (fs: readonly Formula[]): Formula => {
  const [first, ...rest] = fs;
  if (first === undefined) throw new DualityError('Empty disjunction');
  return rest.reduce((acc, f) => app('or', acc, f), first);
};

/**
 * τ₁ [TB25 Def. 3.4.2 = DARMD Def. 16]: the inference as a formula.
 * `⋀Γ ⊃ ⋁Δ`; `⋁Δ`; `¬⋀Γ`; `⊥` for the empty inference.
 */
export function tau1(left: readonly Formula[], right: readonly Formula[]): Formula {
  if (left.length > 0 && right.length > 0) return app('imp', conj(left), disj(right));
  if (right.length > 0) return disj(right);
  if (left.length > 0) return neg(conj(left));
  return cst('bot');
}

/**
 * Dual by translation of `⟨{s₁..sₙ}, s⟩` [DARMD Def. 20] (n ≥ 1): from `⇒ ¬τ₁(s)` to
 * `⇒ ¬τ₁(s₁) ∨ … ∨ ¬τ₁(sₙ)`. Here `τ₂(φ)` is `⇒ φ` [D] (decision of the architect).
 * For the empty conclusion `⇒` the premise is `⇒ ¬⊥` (the printed `⇒ ⊥` is a misprint).
 */
export function dualByTranslation(
  premises: readonly { readonly left: readonly Formula[]; readonly right: readonly Formula[] }[],
  conclusion: { readonly left: readonly Formula[]; readonly right: readonly Formula[] },
): PolMetainference {
  if (premises.length === 0) throw new DualityError('The dual by translation needs a premise');
  return {
    premises: [polInf('+', [], [neg(tau1(conclusion.left, conclusion.right))])],
    conclusions: [polInf('+', [], [disj(premises.map((s) => neg(tau1(s.left, s.right))))])],
  };
}

// ------------------------------------------------------------------ satisfaction

type Pair = { readonly prem: Leaf; readonly conc: Leaf };

function pairOf(std: Std): Pair {
  if (std.kind !== 'pair' || std.prem.kind !== 'leaf' || std.conc.kind !== 'leaf') {
    throw new DualityError('A level-0 standard (a pair of leaves) is needed');
  }
  return { prem: std.prem, conc: std.conc };
}

const premDesignated = (p: Pair, f: Formula, v: Valuation): boolean =>
  p.prem.designated.has(evalFormula(p.prem.matrix, f, v));
const concDesignated = (p: Pair, f: Formula, v: Valuation): boolean =>
  p.conc.designated.has(evalFormula(p.conc.matrix, f, v));

/** Satisfaction of an ordinary inference `Γ ⇒⁺ Δ`: some γ is not premise-designated or some δ is conclusion-designated. */
export function satisfiesPositive(
  v: Valuation,
  left: readonly Formula[],
  right: readonly Formula[],
  std: Std,
): boolean {
  const p = pairOf(std);
  if (!left.every((f) => premDesignated(p, f, v))) return true;
  return right.some((f) => concDesignated(p, f, v));
}

/**
 * Satisfaction of `Γ ⇒⁻ Δ` [TB25 Def. 4.3.11]: `v` satisfies `⇒⁺ γ` for all γ and `δ ⇒⁺` for all δ.
 * (In SK: ST needs γ ∈ {1,½} and δ ∈ {½,0}; TS needs γ = 1 and δ = 0.)
 */
export function satisfiesNegative(
  v: Valuation,
  left: readonly Formula[],
  right: readonly Formula[],
  std: Std,
): boolean {
  const p = pairOf(std);
  return left.every((g) => concDesignated(p, g, v)) && right.every((d) => !premDesignated(p, d, v));
}

/** Satisfaction of an anti-inference `Γ ⇏ Δ` [TB25 Def. 4.3.5]: the inference is not satisfied. */
export function satisfiesAnti(
  v: Valuation,
  left: readonly Formula[],
  right: readonly Formula[],
  std: Std,
): boolean {
  return !satisfiesPositive(v, left, right, std);
}

export function satisfiesPol(v: Valuation, i: PolInference, std: Std): boolean {
  return i.pol === '+'
    ? satisfiesPositive(v, i.left, i.right, std)
    : satisfiesNegative(v, i.left, i.right, std);
}

/** `v` satisfies the token: some premise fails or some conclusion holds [TB25 Def. 4.3.12]. */
export function satisfiesMeta(v: Valuation, m: PolMetainference, std: Std): boolean {
  if (!m.premises.every((p) => satisfiesPol(v, p, std))) return true;
  return m.conclusions.some((c) => satisfiesPol(v, c, std));
}

// ------------------------------------------------------------------ validity

function formulasOf(m: PolMetainference): Formula[] {
  return [...m.premises, ...m.conclusions].flatMap((i) => [...i.left, ...i.right]);
}

/** Every valuation of the atoms of `fs`, ascending in the domain of `std`. */
export function valuationsOf(fs: readonly Formula[], std: Std): Generator<Valuation> {
  const p = pairOf(std);
  const names = [...new Set(fs.flatMap((f) => [...atoms(f)]))].sort();
  return atomValuations(names, p.prem.matrix.domain.length, atomChoicesOf(std));
}

/** First valuation that does not satisfy the token, or `null` (local validity, [TB25 Def. 4.3.12]). */
export function localCounterexample(m: PolMetainference, std: Std): Valuation | null {
  for (const v of valuationsOf(formulasOf(m), std)) {
    if (!satisfiesMeta(v, m, std)) return v;
  }
  return null;
}

export const localValid = (m: PolMetainference, std: Std): boolean =>
  localCounterexample(m, std) === null;

/** Is the inference satisfied by every valuation? */
export function validInference(i: PolInference, std: Std): boolean {
  return localValid(polMeta([], [i]), std);
}

/**
 * Global validity of a token [DARMD Def. 14, "collective" reading]: some valuation fails some
 * premise, or EVERY valuation satisfies SOME conclusion (forall v, exists conclusion). With no
 * conclusions no valuation satisfies anything, so the second disjunct fails.
 */
export function globalValid(m: PolMetainference, std: Std): boolean {
  const vs = [...valuationsOf(formulasOf(m), std)];
  const holds = (i: PolInference): boolean => vs.every((v) => satisfiesPol(v, i, std));
  if (!m.premises.every(holds)) return true;
  return vs.every((v) => m.conclusions.some((c) => satisfiesPol(v, c, std)));
}

/** Global validity by DARMD Def. 13: some single conclusion is satisfied by all valuations. */
export function globalValidDef13(m: PolMetainference, std: Std): boolean {
  const vs = [...valuationsOf(formulasOf(m), std)];
  const holds = (i: PolInference): boolean => vs.every((v) => satisfiesPol(v, i, std));
  return !m.premises.every(holds) || m.conclusions.some(holds);
}

/**
 * Antivalidity of `Γ ⇒ Δ` for the standard `std` [TB25 Def. 4.3.17, read on the page image]:
 * for every v, if no γ is premise-designated then some δ is not conclusion-designated.
 */
export function antivalidXY(
  left: readonly Formula[],
  right: readonly Formula[],
  std: Std,
): boolean {
  const p = pairOf(std);
  for (const v of valuationsOf([...left, ...right], std)) {
    if (
      left.every((g) => !premDesignated(p, g, v)) &&
      !right.some((d) => !concDesignated(p, d, v))
    ) {
      return false;
    }
  }
  return true;
}
