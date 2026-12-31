// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Fold semantics of sequents. The antecedent and the succedent are each folded into one
// formula and the sequent is satisfied by a valuation according to the values of the folds.
//
//   - Implication reading [Pao02 Prop. 2.2, p. 46; p. 57]: A1,...,An => B1,...,Bm is read as
//     (A1 x ... x An) -> (B1 + ... + Bm), folding the left side with one operation and the
//     right side with another (tensor and par), and it is satisfied when that formula takes a
//     designated value.
//   - Conditional reading (V20): a list of `if/then` conditions on the VALUES of the two folds;
//     a valuation satisfies the sequent when, for every condition, the value of the left fold
//     being in `if` implies the value of the right fold being in `then`.
//   - Before folding, each item of a side can be rewritten by a pattern (for instance `¬A` for
//     the items of the succedent).
//
// The empty side: a constant of the matrix (`emptyLeft`/`emptyRight`), or the unit of the fold
// operation (`unitLeft`/`unitRight`, `fold.unit`: ⋀∅ is the maximum, ⋁∅ the minimum, by the
// convention of the project because the sources do not fix them [R3 point 6]).
//
// A reading is either `soundOnly` (it can only REFUTE a sequent: the reading is sound for the
// calculus but not complete, e.g. Pao02 for LL) or exact (it IS the semantics of the source and
// decides validity; it then carries `semanticSource`). The old `fold-reading` kind is the
// implication reading with `soundOnly: true`.

import type { SourceRef } from '../rules/types';
import type { Sequent } from '../sequents/types';
import { app, cst } from '../syntax/formula';
import type { Formula, FormulaPat } from '../syntax/formula';
import { instFormulaPat } from '../syntax/formulas';
import type { Signature } from '../syntax/signature';
import { evalFormula } from './evaluate';
import { atomChoices } from './matrix';
import type { Matrix, ValueIx } from './matrix';
import { spaceValuations } from './space';
import type { ValSpace } from './space';
import type { Valuation } from './standard';
import { SemanticsError } from './validity0';

export type FoldCondition = {
  readonly if: ReadonlySet<ValueIx>;
  readonly then: ReadonlySet<ValueIx>;
};

export type FoldSemantics = {
  readonly id: string;
  readonly matrix: Matrix;
  readonly signature: Signature;
  readonly leftFold: string; // operation folding the antecedent (tensor)
  readonly rightFold: string; // operation folding the succedent (par)
  readonly emptyLeft?: string; // constant for the empty antecedent (one)
  readonly emptyRight?: string; // constant for the empty succedent (bot)
  /** Value of the empty antecedent / succedent when no constant is given: the unit of the fold. */
  readonly unitLeft?: ValueIx;
  readonly unitRight?: ValueIx;
  /** Space of valuations (V16); `atoms` when absent. `fixpoint` for the truth predicate. */
  readonly space?: ValSpace;
  /** Implication reading: the residual implication; the folded formula must be designated. */
  readonly imp?: string;
  readonly designated: ReadonlySet<ValueIx>;
  /** Conditional reading: used instead of `imp` when present. */
  readonly conditions?: readonly FoldCondition[];
  /** Rewriting of each item of the antecedent / succedent (metavariable `A`). */
  readonly itemLeft?: FormulaPat;
  readonly itemRight?: FormulaPat;
  /** `true`: only refutes. `false`: exact, decides validity (needs `semanticSource`). */
  readonly soundOnly: boolean;
  readonly semanticSource?: SourceRef;
};

/** `vacuous`: the space of valuations is empty, so nothing refutes the sequent and nothing proves it. */
export type FoldVerdict =
  | { readonly refuted: true; readonly v: Valuation }
  | { readonly refuted: false; readonly vacuous?: true };

function fold(op: string, empty: string | undefined, fs: readonly Formula[]): Formula {
  const [first, ...rest] = fs;
  if (first === undefined) {
    if (empty === undefined) throw new SemanticsError('An empty side needs a constant');
    return cst(empty);
  }
  return rest.reduce<Formula>((acc, f) => app(op, acc, f), first);
}

function mapItems(
  sem: FoldSemantics,
  pat: FormulaPat | undefined,
  fs: readonly Formula[],
): Formula[] {
  if (pat === undefined) return [...fs];
  return fs.map((f) => instFormulaPat(pat, () => f, sem.signature));
}

/** The items of the two sides after the rewriting by `items` (still not folded). */
function sideItems(
  sem: FoldSemantics,
  s: Sequent,
): { readonly left: Formula[]; readonly right: Formula[] } {
  if (s.fmt !== 'two') throw new SemanticsError(`Cannot fold a '${s.fmt}' sequent`);
  return {
    left: mapItems(sem, sem.itemLeft, s.left),
    right: mapItems(sem, sem.itemRight, s.right),
  };
}

/** The two folded formulas of a two-sided sequent. */
export function foldSides(
  sem: FoldSemantics,
  s: Sequent,
): { readonly left: Formula; readonly right: Formula } {
  if (s.fmt !== 'two') throw new SemanticsError(`Cannot fold a '${s.fmt}' sequent`);
  return {
    left: fold(sem.leftFold, sem.emptyLeft, mapItems(sem, sem.itemLeft, s.left)),
    right: fold(sem.rightFold, sem.emptyRight, mapItems(sem, sem.itemRight, s.right)),
  };
}

/** The formula that a two-sided sequent stands for (implication reading). */
export function foldTranslation(sem: FoldSemantics, s: Sequent): Formula {
  if (sem.imp === undefined) {
    throw new SemanticsError(`Semantics '${sem.id}' has no implication reading`);
  }
  const { left, right } = foldSides(sem, s);
  return app(sem.imp, left, right);
}

/** Value of one folded side: the unit of the fold when the side is empty and has no constant. */
function sideValue(
  sem: FoldSemantics,
  op: string,
  empty: string | undefined,
  unit: ValueIx | undefined,
  items: readonly Formula[],
  v: Valuation,
): ValueIx {
  if (items.length === 0 && empty === undefined) {
    if (unit === undefined) throw new SemanticsError('An empty side needs a constant or a unit');
    return unit;
  }
  return evalFormula(sem.matrix, fold(op, empty, items), v);
}

/** Does `v` satisfy the sequent under this reading? */
export function foldSatisfies(sem: FoldSemantics, s: Sequent, v: Valuation): boolean {
  if (sem.conditions !== undefined) {
    const { left: li, right: ri } = sideItems(sem, s);
    const l = sideValue(sem, sem.leftFold, sem.emptyLeft, sem.unitLeft, li, v);
    const r = sideValue(sem, sem.rightFold, sem.emptyRight, sem.unitRight, ri, v);
    return sem.conditions.every((c) => !c.if.has(l) || c.then.has(r));
  }
  return sem.designated.has(evalFormula(sem.matrix, foldTranslation(sem, s), v));
}

/** A valuation that does not satisfy the sequent, if any (for a sound-only reading never a proof of validity). */
export function refuteByFold(sem: FoldSemantics, s: Sequent): FoldVerdict {
  const { left, right } = sideItems(sem, s);
  const choices = (n: string): readonly ValueIx[] => atomChoices(sem.matrix, n);
  let any = false;
  for (const v of spaceValuations(sem.space, sem.matrix, [...left, ...right], choices, sem.signature)) {
    any = true;
    if (!foldSatisfies(sem, s, v)) return { refuted: true, v };
  }
  return any ? { refuted: false } : { refuted: false, vacuous: true };
}
