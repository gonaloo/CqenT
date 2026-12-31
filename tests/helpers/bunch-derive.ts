// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Helper of the tests of the bunch logics (P5.4b): a derivation is written as a tree
// `{ r, g, k }` (rule, conclusion as text, sub-derivations). Every node is replayed with the
// kernel (`infer`): the rule candidates of the engine are enumerated against the stated
// conclusion and the one whose premises are the stated sub-derivations is applied. Nothing
// here builds a Proof; if no candidate fits, the derivation is wrong and the helper throws.

import { expect } from 'vitest';
import type { CompiledLogic } from '../../core/definitions/types';
import { assume, infer, Proof } from '../../core/kernel';
import { instantiatePremises } from '../../core/rules/instantiate';
import { ruleCandidates } from '../../core/rules/match';
import type { Subst } from '../../core/rules/types';
import { ctxBindingKey, HOLE } from '../../core/sequents/struct';
import type { Struct, StructCtx } from '../../core/sequents/struct';
import type { Formula } from '../../core/syntax/formula';
import { equalSequent } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import { printSequent } from '../../core/sequents/print';
import type { Sequent } from '../../core/sequents/types';
import { reg } from './registry';

export type Deriv = {
  readonly r: string;
  readonly g: string;
  readonly k?: readonly Deriv[];
  /**
   * Forces the context variable `name` to `with op □` (a bunch `with` joined by the structural
   * operator `op`). Needed when the context is not a position of the conclusion: the idempotence of
   * `,` makes `Φ , Φ` and `Φ` the same bunch (the matcher only finds contexts at positions).
   */
  readonly w?: { readonly name: string; readonly op: string; readonly with: string };
};

/** A node `rule` concluding `g` from the sub-derivations `k`. */
export const d = (r: string, g: string, ...k: Deriv[]): Deriv => ({ r, g, k });
/** The axiom `Id` (A ⇒ A). */
export const id = (g: string): Deriv => d('id', g);
/** A hypothesis (a premise of a derived rule). */
/** `d` with the context `name` forced (see `Deriv.w`). */
export const dw = (r: string, g: string, w: NonNullable<Deriv['w']>, ...k: Deriv[]): Deriv => ({ r, g, k, w });
export const hyp = (g: string): Deriv => ({ r: 'hyp', g });

export const logicOf = (logic: string | CompiledLogic): CompiledLogic =>
  typeof logic === 'string' ? reg.logic(logic) : logic;

export const bunchSeq = (logic: string | CompiledLogic, text: string): Sequent => {
  const c = logicOf(logic).calculus;
  return parseSequent(text, c.signature, c.format.ctx, c.format.arrow, { struct: true });
};

/** The formulas (and subformulas) in the conclusions of `ps`. */
function formulaPool(ps: readonly Proof[]): Formula[] {
  const out = new Map<string, Formula>();
  const addF = (f: Formula): void => {
    out.set(JSON.stringify(f), f);
    if (f.kind === 'app') f.args.forEach(addF);
  };
  const addS = (s: Struct): void => {
    if (s.kind === 'leaf') addF(s.f);
    else s.args.forEach(addS);
  };
  for (const p of ps) {
    const c = p.conclusion;
    if (c.fmt !== 'struct') continue;
    addS(c.left);
    addS(c.right);
  }
  return [...out.values()];
}

function* completions(base: Subst, unbound: readonly string[], pool: readonly Formula[]): Generator<Subst> {
  const [v, ...rest] = unbound;
  if (v === undefined) {
    yield base;
    return;
  }
  for (const f of pool) {
    const f2 = new Map(base.f);
    f2.set(v, f);
    yield* completions({ ...base, f: f2 }, rest, pool);
  }
}

function forceCtx(logic: string | CompiledLogic, s: Subst, w: NonNullable<Deriv['w']>): Subst {
  const sq = bunchSeq(logic, `${w.with} ⇒ p`);
  if (sq.fmt !== 'struct') throw new Error('struct expected');
  const toCtx = (x: Struct): StructCtx =>
    x.kind === 'leaf' ? { kind: 'leaf', f: x.f } : { kind: 'node', op: x.op, args: x.args.map(toCtx) };
  const f = new Map(s.f);
  f.set(ctxBindingKey(w.name), { kind: 'node', op: w.op, args: [toCtx(sq.left), HOLE] });
  return { ...s, f };
}

/** Replay the derivation with the kernel of `logic`. */
export function replayBunch(logic: string | CompiledLogic, t: Deriv): Proof {
  const calc = logicOf(logic).calculus;
  const go = (n: Deriv): Proof => {
    const goal = bunchSeq(logic, n.g);
    if (n.r === 'hyp') return assume(calc, goal);
    const kids = (n.k ?? []).map(go);
    const rule = calc.rules.get(n.r);
    if (rule === undefined) throw new Error(`no rule ${n.r}`);
    const pool = formulaPool(kids);
    for (const c of ruleCandidates(calc, rule, goal)) {
      // variables of the premises that the conclusion does not fix (the `A` of →E): tried over
      // the formulas of the sub-derivations; the premises must then be exactly the sub-derivations
      for (const subst0 of completions(c.subst, c.unbound, pool)) {
        const subst = n.w === undefined ? subst0 : forceCtx(logic, subst0, n.w);
        let prem: readonly Sequent[];
        try {
          prem = instantiatePremises(rule.premises, subst, calc.signature, calc.format.ctx);
        } catch {
          continue;
        }
        if (prem.length === kids.length && prem.every((p, i) => equalSequent(p, (kids[i] as Proof).conclusion)))
          return infer(calc, n.r, subst, kids);
      }
    }
    throw new Error(
      `${n.r}: no instance with conclusion ${printSequent(goal, calc.signature)} and premises ` +
        kids.map((p) => printSequent(p.conclusion, calc.signature)).join(' | '),
    );
  };
  return go(t);
}

/** Replay and check the conclusion of the root and the hypotheses (as texts). */
export function expectBunchProof(
  logic: string | CompiledLogic,
  t: Deriv,
  hypotheses: readonly string[] = [],
): Proof {
  const p = replayBunch(logic, t);
  expect(Proof.isProof(p)).toBe(true);
  expect(equalSequent(p.conclusion, bunchSeq(logic, t.g))).toBe(true);
  expect(p.hypotheses.length).toBe(new Set(hypotheses.map((h) => h)).size);
  for (const h of hypotheses) {
    const hs = bunchSeq(logic, h);
    expect(p.hypotheses.some((x) => equalSequent(x, hs)), `hypothesis ${h}`).toBe(true);
  }
  return p;
}
