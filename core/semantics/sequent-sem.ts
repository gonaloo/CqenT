// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Semantics of the sequent formats that are not plain inferences: three-sided sequents (3SK,
// disjunctive reading [TB25 Defs. 4.5.1-4.5.3; R12 Def. 4.1]), labelled sequents (G3SK and
// G3SKω [CTL22 Defs. 2-3; PD23 Def. 8.1.2]), hypersequents (V24: a hypersequent holds under a
// valuation when SOME component does, each component read by a fold semantics) and struct
// sequents (V25: a sequent `X ⇒ Y` holds when the formula `a(X) imp c(Y)` is valid, with `a` and `c`
// the readings of the structural operators as antecedent and as succedent). All are evaluated
// over the valuations of the atoms of the sequent, with a deterministic matrix.

import type { SourceRef } from '../rules/types';
import type { Struct, StructOps } from '../sequents/struct';
import type { Inf, Label, Sequent } from '../sequents/types';
import { app } from '../syntax/formula';
import type { Formula, FormulaPat } from '../syntax/formula';
import { instFormulaPat } from '../syntax/formulas';
import type { Signature } from '../syntax/signature';
import { evalFormula } from './evaluate';
import { foldSatisfies } from './fold-reading';
import type { FoldSemantics } from './fold-reading';
import { atomChoices } from './matrix';
import type { Matrix, ValueIx } from './matrix';
import { spaceValuations } from './space';
import type { ValSpace } from './space';
import { VACUOUS } from './standard';
import type { Valuation, Verdict } from './standard';

/**
 * Reading of a three-sided sequent: `disjunctive` (some formula of a slot takes a value of the
 * slot [TB25 Defs. 4.5.1-4.5.3; R12 Def. 4.1]) or `negated-conjunctive` (NOT every slot has all
 * its formulas in the values of the slot [R12 Def. 4.3]).
 */
export type ThreeReading = 'disjunctive' | 'negated-conjunctive';

export type ThreeSemantics = {
  readonly kind: 'three-sided';
  readonly matrix: Matrix;
  readonly reading?: ThreeReading;
  /** Space of valuations (V16): `atoms` when absent; `fixpoint` for the truth predicate. */
  readonly space?: ValSpace;
  /** Values that make a formula of each slot "satisfy" the sequent (0 | ½ | 1). */
  readonly slots: {
    readonly zero: ReadonlySet<ValueIx>;
    readonly half: ReadonlySet<ValueIx>;
    readonly one: ReadonlySet<ValueIx>;
  };
};

export type LabelledSemantics = {
  readonly kind: 'labelled';
  readonly matrix: Matrix;
  readonly space?: ValSpace;
  /** Designated values of the labels `s` (strict) and `t` (tolerant). */
  readonly labels: { readonly s: ReadonlySet<ValueIx>; readonly t: ReadonlySet<ValueIx> };
};

/**
 * Hypersequents [Pao02 Def. 4.6 and Prop. 4.4 for LLuk3′]: valid when, under every valuation,
 * some component satisfies `component` (a fold reading of two-sided sequents).
 */
export type HyperSemantics = {
  readonly kind: 'hyper';
  readonly matrix: Matrix;
  readonly space?: ValSpace;
  readonly component: FoldSemantics;
};

/** The formulas that stand for a structural operator as an antecedent and as a succedent. */
export type StructReading = { readonly ant: FormulaPat; readonly cons: FormulaPat };

/**
 * Struct sequents read as formulas. In a reading pattern the variables `A1`, `A2` stand for the
 * antecedent reading of the arguments 1 and 2, and `C1`, `C2` for their succedent reading. An `ac`
 * node with more than two children is read as the left-nested binary node (so the reading of such
 * an operator should itself be associative and commutative).
 */
export type StructSemantics = {
  readonly kind: 'struct-reading';
  readonly matrix: Matrix;
  readonly space?: ValSpace;
  readonly signature: Signature;
  /** Connective of the implication joining the two readings. */
  readonly imp: string;
  /** Values a valid formula takes (the conclusion standard). */
  readonly designated: ReadonlySet<ValueIx>;
  readonly ops: StructOps;
  readonly reading: ReadonlyMap<string, StructReading>;
  /** `true`: it only refutes. */
  readonly soundOnly: boolean;
  readonly semanticSource?: SourceRef;
};

export type SequentSemantics =
  ThreeSemantics | LabelledSemantics | HyperSemantics | StructSemantics;

export class SequentSemanticsError extends Error {}

// ------------------------------------------------------------------ satisfaction

export function satisfiesThree(sem: ThreeSemantics, s: Sequent, v: Valuation): boolean {
  if (s.fmt !== 'three') throw new SequentSemanticsError(`Not a three-sided sequent: '${s.fmt}'`);
  const some = (xs: readonly Formula[], vals: ReadonlySet<ValueIx>): boolean =>
    xs.some((f) => vals.has(evalFormula(sem.matrix, f, v)));
  if (sem.reading === 'negated-conjunctive') {
    const all = (xs: readonly Formula[], vals: ReadonlySet<ValueIx>): boolean =>
      xs.every((f) => vals.has(evalFormula(sem.matrix, f, v)));
    return !(all(s.zero, sem.slots.zero) && all(s.half, sem.slots.half) && all(s.one, sem.slots.one));
  }
  return some(s.zero, sem.slots.zero) || some(s.half, sem.slots.half) || some(s.one, sem.slots.one);
}

/** `v ⊩_l inf`: a formula with a level-0 label, or an inference with a pair label [CTL22 Def. 3]. */
function satLabelled(sem: LabelledSemantics, label: Label, body: Inf, v: Valuation): boolean {
  if (body.kind !== 'inf') {
    if (label.kind === 'pair') throw new SequentSemanticsError('A formula needs a level-0 label');
    const x = evalFormula(sem.matrix, body, v);
    return (label.kind === 's' ? sem.labels.s : sem.labels.t).has(x);
  }
  if (label.kind !== 'pair') throw new SequentSemanticsError('An inference needs a pair label');
  const allPrem = body.left.every((g) => satLabelled(sem, label.prem, g, v));
  if (!allPrem) return true;
  return body.right.some((d) => satLabelled(sem, label.conc, d, v));
}

export function satisfiesLabelled(sem: LabelledSemantics, s: Sequent, v: Valuation): boolean {
  if (s.fmt !== 'labelled') {
    throw new SequentSemanticsError(`Not a labelled sequent: '${s.fmt}'`);
  }
  if (!s.left.every((it) => satLabelled(sem, it.label, it.body, v))) return true;
  return s.right.some((it) => satLabelled(sem, it.label, it.body, v));
}

export function satisfiesHyper(sem: HyperSemantics, s: Sequent, v: Valuation): boolean {
  if (s.fmt !== 'hyper') throw new SequentSemanticsError(`Not a hypersequent: '${s.fmt}'`);
  return s.components.some((c) => foldSatisfies(sem.component, c, v));
}

// ------------------------------------------------------------------ struct readings

/** The formula a structure stands for, as an antecedent (`ant`) or as a succedent. */
function readStruct(sem: StructSemantics, s: Struct, ant: boolean): Formula {
  if (s.kind === 'leaf') return s.f;
  const reading = sem.reading.get(s.op);
  if (reading === undefined) {
    throw new SequentSemanticsError(`The structural operator '${s.op}' has no reading`);
  }
  let args = s.args;
  if (args.length > 2) {
    // an ac node holds all its children: read it as the left-nested binary node
    const last = args[args.length - 1] as Struct;
    args = [{ kind: 'node', op: s.op, args: args.slice(0, -1) }, last];
  }
  const parts = args.map((a) => [readStruct(sem, a, true), readStruct(sem, a, false)] as const);
  return instFormulaPat(
    ant ? reading.ant : reading.cons,
    (name) => {
      const m = /^([AC])([12])$/.exec(name);
      const part = m?.[2] === undefined ? undefined : parts[Number(m[2]) - 1];
      if (m?.[1] === undefined || part === undefined) {
        throw new SequentSemanticsError(`The reading of '${s.op}' mentions the unknown '${name}'`);
      }
      return m[1] === 'A' ? part[0] : part[1];
    },
    sem.signature,
  );
}

/** The formula `a(X) imp c(Y)` that the struct sequent `X ⇒ Y` stands for. */
export function structFormula(sem: StructSemantics, s: Sequent): Formula {
  if (s.fmt !== 'struct') throw new SequentSemanticsError(`Not a struct sequent: '${s.fmt}'`);
  return app(sem.imp, readStruct(sem, s.left, true), readStruct(sem, s.right, false));
}

// ------------------------------------------------------------------ validity

function infFormulas(i: Inf, out: Formula[]): void {
  if (i.kind === 'inf') {
    for (const x of [...i.left, ...i.right]) infFormulas(x, out);
  } else out.push(i);
}

/** Every formula of a three-sided, labelled or hyper sequent. */
function sequentFormulas(s: Sequent): Formula[] {
  const out: Formula[] = [];
  switch (s.fmt) {
    case 'three':
      out.push(...s.zero, ...s.half, ...s.one);
      break;
    case 'labelled':
      [...s.left, ...s.right].forEach((it) => infFormulas(it.body, out));
      break;
    case 'hyper':
      for (const c of s.components) out.push(...c.left, ...c.right);
      break;
    default:
      throw new SequentSemanticsError(`Not a three-sided, labelled or hyper sequent: '${s.fmt}'`);
  }
  return out;
}

/**
 * Validity of a three-sided, labelled, hyper or struct sequent, with a counter-valuation when
 * invalid. `sig` gives the table of names of a fixpoint space; an empty space is «vacuous». When
 * the semantics is `soundOnly` (a fold component or a struct reading), «valid» only means that no
 * counter-valuation exists: it never proves the sequent.
 */
export function checkSequentSem(sem: SequentSemantics, s: Sequent, sig?: Signature): Verdict {
  const choices = (n: string): readonly number[] => atomChoices(sem.matrix, n);
  const target = sem.kind === 'struct-reading' ? structFormula(sem, s) : undefined;
  const formulas = target !== undefined ? [target] : sequentFormulas(s);
  let any = false;
  for (const v of spaceValuations(sem.space, sem.matrix, formulas, choices, sig)) {
    any = true;
    let ok: boolean;
    switch (sem.kind) {
      case 'three-sided':
        ok = satisfiesThree(sem, s, v);
        break;
      case 'labelled':
        ok = satisfiesLabelled(sem, s, v);
        break;
      case 'hyper':
        ok = satisfiesHyper(sem, s, v);
        break;
      case 'struct-reading':
        ok = sem.designated.has(evalFormula(sem.matrix, target as Formula, v));
        break;
    }
    if (!ok) return { valid: false, counterexample: { kind: 'valuation', v } };
  }
  return any ? { valid: true, method: 'exhaustive' } : VACUOUS;
}

/** Does this semantics only refute (a valid verdict proves nothing)? */
export const isSoundOnlySem = (sem: SequentSemantics): boolean =>
  sem.kind === 'hyper' ? sem.component.soundOnly : sem.kind === 'struct-reading' ? sem.soundOnly : false;
