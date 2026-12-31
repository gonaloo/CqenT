// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Helpers of the tests of the Hilbert systems and the natural deduction (P1.5): parsing with the
// arrow of the format, and hand-written derivations written as a list of steps and replayed with
// `infer` (the kernel checks every step; nothing here builds a Proof).

import { expect } from 'vitest';
import { infer, Proof } from '../../core/kernel';
import { instantiate } from '../../core/rules/instantiate';
import { sequentVars } from '../../core/rules/patterns';
import type { Subst } from '../../core/rules/types';
import { two as twoSequent } from '../../core/sequents/construct';
import { app } from '../../core/syntax/formula';
import { equalSequent } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import type { Sequent } from '../../core/sequents/types';
import type { Formula } from '../../core/syntax/formula';
import { parseFormula } from '../../core/syntax/parse';
import { reg } from './registry';

export { reg };

/** Parse a sequent with the signature, context kind and arrow of logic `id`. */
export function seq(id: string, text: string): Sequent {
  const c = reg.logic(id).calculus;
  return parseSequent(text, c.signature, c.format.ctx, c.format.arrow);
}

export const fml = (id: string, text: string): Formula =>
  parseFormula(text, reg.logic(id).calculus.signature);

/**
 * One step of a derivation. `r` names the rule; `f` and `c` give the substitution of the formula
 * and context variables (as text); `from` lists the earlier steps used as premises (0-based).
 * `mp` is modus ponens: the substitution is read off the two premises (A from the first, B and the
 * implication from the second; the contexts Γ and Δ are the left sides of the premises).
 */
export type Step =
  | { readonly r: string; readonly f?: Record<string, string>; readonly c?: Record<string, string[]>; readonly from?: readonly number[] }
  | { readonly mp: readonly [number, number]; readonly rule?: string };

function two(p: Proof): { left: readonly Formula[]; right: readonly Formula[] } {
  const s = p.conclusion;
  if (s.fmt !== 'two') throw new Error('expected a two-sided sequent');
  return s;
}

/** Replay `steps` in logic `id` with the kernel; returns the proofs of all the steps. */
export function replay(id: string, steps: readonly Step[]): Proof[] {
  const calc = reg.logic(id).calculus;
  const proofs: Proof[] = [];
  for (const st of steps) {
    let subst: Subst;
    let ruleId: string;
    let prem: Proof[];
    if ('mp' in st) {
      const pa = proofs[st.mp[0]];
      const pab = proofs[st.mp[1]];
      if (pa === undefined || pab === undefined) throw new Error('mp: unknown step');
      const a = two(pa).right[0];
      const imp = two(pab).right[0];
      if (a === undefined || imp === undefined || imp.kind !== 'app') throw new Error('mp: not an implication');
      const b = imp.args[1];
      if (b === undefined) throw new Error('mp: not an implication');
      ruleId = st.rule ?? 'MP';
      subst = {
        f: new Map([
          ['A', a],
          ['B', b],
        ]),
        c: new Map([
          ['Γ', two(pa).left],
          ['Δ', two(pab).left],
        ]),
        l: new Map(),
      };
      prem = [pa, pab];
    } else {
      ruleId = st.r;
      subst = {
        f: new Map(Object.entries(st.f ?? {}).map(([k, v]) => [k, fml(id, v)])),
        c: new Map(Object.entries(st.c ?? {}).map(([k, v]) => [k, v.map((t) => fml(id, t))])),
        l: new Map(),
      };
      prem = (st.from ?? []).map((i) => {
        const p = proofs[i];
        if (p === undefined) throw new Error(`unknown step ${i}`);
        return p;
      });
    }
    proofs.push(infer(calc, ruleId, subst, prem));
  }
  return proofs;
}

/** Replay a derivation and check that its last step proves `goal`, with no hypotheses. */
export function expectDerivation(id: string, steps: readonly Step[], goal: string): Proof {
  const proofs = replay(id, steps);
  const last = proofs[proofs.length - 1];
  if (last === undefined) throw new Error('empty derivation');
  expect(Proof.isProof(last)).toBe(true);
  expect(equalSequent(last.conclusion, seq(id, goal)), `${id}: ${goal}`).toBe(true);
  expect(last.hypotheses).toEqual([]);
  return last;
}

// ------------------------------------------------------------------ axiom instances

/** Names of the formula metavariables of the conclusion of rule `rule` of logic `id`. */
export function axiomVars(id: string, rule: string): string[] {
  const r = reg.logic(id).calculus.rules.get(rule);
  if (r === undefined) throw new Error(`no rule ${rule} in ${id}`);
  return [...sequentVars(r.conclusion).fvars].sort();
}

/** The formula of the axiom `rule` of logic `id` with its metavariables replaced by `vars`. */
export function axiomFormula(id: string, rule: string, vars: Record<string, Formula>): Formula {
  const calc = reg.logic(id).calculus;
  const r = calc.rules.get(rule);
  if (r === undefined) throw new Error(`no rule ${rule} in ${id}`);
  const s = instantiate(r.conclusion, { f: new Map(Object.entries(vars)), c: new Map(), l: new Map() }, calc.signature, calc.format.ctx);
  if (s.fmt !== 'two' || s.left.length !== 0 || s.right.length !== 1) throw new Error(`${rule} is not an axiom ⊢ A`);
  return s.right[0] as Formula;
}

/** Every assignment of the variables `names` to formulas of `pool`. */
export function assignments(names: readonly string[], pool: readonly Formula[]): Record<string, Formula>[] {
  let out: Record<string, Formula>[] = [{}];
  for (const n of names) out = out.flatMap((o) => pool.map((f) => ({ ...o, [n]: f })));
  return out;
}

/** Rename connectives (for example lolli -> imp) in a formula. */
export function mapOps(f: Formula, m: Readonly<Record<string, string>>): Formula {
  return f.kind === 'app' ? app(m[f.op] ?? f.op, ...f.args.map((a) => mapOps(a, m))) : f;
}

/** The sequent `⇒ A` (empty left side) for the calculus of `id`. */
export function theoremGoal(id: string, f: Formula): Sequent {
  return twoSequent(reg.logic(id).calculus.format.ctx, [], [f]);
}

/** Connective and constant ids of a formula. */
export function symbolsOf(f: Formula, out = new Set<string>()): Set<string> {
  if (f.kind === 'const') out.add(f.id);
  else if (f.kind === 'app') {
    out.add(f.op);
    f.args.forEach((a) => symbolsOf(a, out));
  }
  return out;
}

export const inSignature = (id: string, f: Formula): boolean =>
  [...symbolsOf(f)].every((s) => reg.logic(id).calculus.signature.connectives.has(s));
