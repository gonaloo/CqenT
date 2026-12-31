// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Proof construction in S⁺_{X/Y} and S⁻_{X/Y}, following the completeness proofs of [DP22
// Thms. 4.3, 4.8, 4.15] (PD23 Thms. 8.2.6, 8.2.11, 8.2.18):
//   [Γ] ⇒ₙ [δ] is globally valid in X/Y iff some premise is X-invalid or the conclusion is Y-valid.
//   - δ is Y-valid: take the S⁺_Y proof of δ, translate it with τ⁺, and apply Weakening Up.
//   - some Γᵢ is X-invalid: take the S⁻_X proof of Γᵢ, translate it with τ⁻, apply Weakening Up
//     (the other premises) and Weakening Down (the conclusion).
//   [Γ] ⇏ₙ [δ] holds iff every Γᵢ is X-valid and δ is Y-invalid: the S⁺_X proofs of the premises
//   are collapsed, from their axiom leaves up, into one set of sequents with τ^{R+}; the S⁻_Y
//   proof of δ is then replayed on the right with τ^{R−}.
// The decision is semantic (`isGloballyValid`); the proof is built from the proofs of level n-1
// (search at level 0, this tactic below) and every step goes through the kernel's `infer`.

import type { Registry } from '../../definitions/registry';
import { infer } from '../../kernel';
import type { Proof } from '../../kernel';
import { check } from '../../meta/validity';
import { RULE, specLevel, sxyCalculi, vars } from '../../meta/sxy';
import type { SxyCalculi, SxySpec } from '../../meta/sxy';
import type { Calculus, Subst } from '../../rules/types';
import { anti, meta, two } from '../../sequents/construct';
import { equalSequent, sequentKey } from '../../sequents/equal';
import type { Sequent } from '../../sequents/types';
import { searchLogic } from '../backward';

export class SxyTacticError extends Error {}

export type SxyOutcome =
  | { readonly status: 'proved'; readonly proof: Proof }
  /** Not derivable: the metainference is invalid (S⁺) or valid (S⁻). */
  | { readonly status: 'refuted' };

// ------------------------------------------------------------------ objects

const isAnti = (s: Sequent): boolean => s.fmt === 'anti' || (s.fmt === 'meta' && s.anti);

/** The antisequent form of an object: `Γ ⇒ Δ` becomes `Γ ⇏ Δ`, `Π ⇒ₙ Σ` becomes `Π ⇏ₙ Σ`. */
export function antiForm(s: Sequent): Sequent {
  if (s.fmt === 'two') return anti(s.ctx, s.left, s.right);
  if (s.fmt === 'meta') return meta(s.level, true, s.premises, s.conclusions);
  if (isAnti(s)) return s;
  throw new SxyTacticError(`A '${s.fmt}' sequent has no antisequent form`);
}

/** The validity form: `Γ ⇏ Δ` becomes `Γ ⇒ Δ`. */
export function validForm(s: Sequent): Sequent {
  if (s.fmt === 'anti') return two(s.ctx, s.left, s.right);
  if (s.fmt === 'meta') return meta(s.level, false, s.premises, s.conclusions);
  if (s.fmt === 'two') return s;
  throw new SxyTacticError(`A '${s.fmt}' sequent has no validity form`);
}

/** ∅ₙ: `⇒` at level 0 and `∅ ⇒ₙ [∅ₙ₋₁]` above [DP22 p. 336]. */
function isEmptyObj(s: Sequent): boolean {
  if (s.fmt === 'two' || s.fmt === 'anti') return s.left.length === 0 && s.right.length === 0;
  if (s.fmt === 'meta') {
    const c = s.conclusions[0];
    return s.premises.length === 0 && s.conclusions.length === 1 && c !== undefined && isEmptyObj(c);
  }
  return false;
}

// ------------------------------------------------------------------ semantic decision

/**
 * Global validity of an object in the logic `spec` [PD23 Defs. 2.2.7, 8.2.3; DP22 Defs. 1.7, 4.14],
 * recursively: some premise is globally invalid in X, or some conclusion is globally valid in Y.
 * At level 0 it is validity in ST, TS, K3 or LP (local = global).
 */
export function isGloballyValid(reg: Registry, spec: SxySpec, obj: Sequent): boolean {
  const o = validForm(obj);
  if (spec.kind === 'base') {
    if (o.fmt !== 'two') throw new SxyTacticError('A level-0 logic evaluates inferences');
    return check(reg.semLogic(`kleene-basic:${spec.id}`), o, { kind: 'local' }).valid;
  }
  if (o.fmt !== 'meta') throw new SxyTacticError('A level-n logic evaluates metainferences');
  return (
    o.premises.some((p) => !isGloballyValid(reg, spec.prem, p)) ||
    o.conclusions.some((c) => isGloballyValid(reg, spec.conc, c))
  );
}

// ------------------------------------------------------------------ proof surgery

/** Replay a proof of the level n-1 calculus in the lifted calculus under another rule name. */
function relift(p: Proof, prefix: string, calc: Calculus): Proof {
  if (p.rule === null || p.subst === null) {
    throw new SxyTacticError('A proof with hypotheses cannot be translated');
  }
  return infer(
    calc,
    `${prefix}${p.rule}`,
    p.subst,
    p.premises.map((q) => relift(q, prefix, calc)),
  );
}

function metaOf(s: Sequent): Extract<Sequent, { fmt: 'meta' }> {
  if (s.fmt !== 'meta') throw new SxyTacticError('Expected a metasequent');
  return s;
}

const subst = (
  f: Record<string, Sequent>,
  c: Record<string, readonly Sequent[]>,
  extra: Partial<Subst> = {},
): Subst => ({
  f: new Map(Object.entries(f)),
  c: new Map(Object.entries(c)),
  l: new Map(),
  ...extra,
});

function weakenUp(cal: SxyCalculi, p: Proof, sigma: readonly Sequent[]): Proof {
  const m = metaOf(p.conclusion);
  const delta = m.conclusions[0];
  if (delta === undefined) throw new SxyTacticError('Weakening needs a conclusion');
  return infer(cal.plus, RULE.weakenUp, subst({ δ: delta }, { Γ: m.premises, Σ: sigma }), [p]);
}

function weakenDown(cal: SxyCalculi, p: Proof, pi: Sequent): Proof {
  const m = metaOf(p.conclusion);
  return infer(cal.plus, RULE.weakenDown, subst({ π: pi }, { Γ: m.premises }), [p]);
}

/** Collapse the S⁺_X proofs of the premises and replay the S⁻_Y proof of the conclusion. */
function assembleMinus(
  cal: SxyCalculi,
  goal: Sequent,
  plusProofs: readonly Proof[],
  q: Proof,
): Proof {
  const n = cal.level;
  const v = vars(n);
  const key = (p: Proof): string => sequentKey(p.conclusion);

  // the chain of S⁻_Y: axiom leaf, then single-premise rules up to the root
  const chain: Proof[] = [];
  let leafQ = q;
  while (leafQ.premises.length > 0) {
    if (leafQ.premises.length !== 1) throw new SxyTacticError('S⁻ rules have one premise');
    chain.push(leafQ);
    leafQ = leafQ.premises[0] as Proof;
  }
  chain.reverse(); // from the rule just above the axiom down to the root
  if (leafQ.rule === null || leafQ.subst === null) throw new SxyTacticError('Bad S⁻ proof');

  // the S⁺_X proofs as a DAG: one derivation per sequent, leaves preferred
  const byKey = new Map<string, Proof>();
  const index = (p: Proof): void => {
    p.premises.forEach(index);
    const hit = byKey.get(key(p));
    if (hit === undefined || (hit.premises.length > 0 && p.premises.length === 0)) {
      byKey.set(key(p), p);
    }
  };
  plusProofs.forEach(index);
  const order: Proof[] = []; // internal nodes, children before parents
  const leaves: Proof[] = [];
  const seen = new Set<string>();
  const need = (k: string): void => {
    if (seen.has(k)) return;
    seen.add(k);
    const p = byKey.get(k);
    if (p === undefined) throw new SxyTacticError('Missing derivation');
    if (p.premises.length === 0) leaves.push(p);
    else {
      p.premises.forEach((c) => need(key(c)));
      order.push(p);
    }
  };
  const rootKeys = new Set(plusProofs.map(key));
  rootKeys.forEach(need);

  // the axiom: `[Σ] ⇏ [A°]` with Σ the axiom instances of S⁺_X that the proofs use
  const witnesses = leaves.map((l) => {
    if (l.rule === null || l.subst === null) throw new SxyTacticError('Bad S⁺ leaf');
    return { rule: l.rule, subst: l.subst };
  });
  const w0 = new Map(leafQ.subst.w ?? []);
  w0.set(v.xi, witnesses);
  const s0: Subst = {
    f: leafQ.subst.f,
    c: new Map(leafQ.subst.c).set(
      v.xi,
      leaves.map((l) => l.conclusion),
    ),
    l: leafQ.subst.l,
    w: w0,
  };
  let cur = infer(cal.minus, RULE.axiom(leafQ.rule), s0, []);

  // the premises are consumed (τ^{R+}) as soon as no later step nor the goal needs them
  const current = new Map<string, Sequent>(leaves.map((l) => [key(l), l.conclusion]));
  const needsAfter: Set<string>[] = [];
  const acc = new Set(rootKeys);
  for (let j = order.length - 1; j >= 0; j--) {
    needsAfter[j] = new Set(acc);
    for (const c of (order[j] as Proof).premises) acc.add(key(c));
  }
  order.forEach((node, j) => {
    if (node.rule === null || node.subst === null) throw new SxyTacticError('Bad S⁺ node');
    const own = key(node);
    const drop = new Set(
      node.premises.map(key).filter((k) => !(needsAfter[j] as Set<string>).has(k) && k !== own),
    );
    const omega = [...current.entries()].filter(([k]) => !drop.has(k)).map(([, s]) => s);
    const chi = metaOf(cur.conclusion).conclusions[0];
    if (chi === undefined) throw new SxyTacticError('The antisequent has no conclusion');
    const sj: Subst = {
      f: new Map(node.subst.f).set(v.chi, chi),
      c: new Map(node.subst.c).set(v.omega, omega),
      l: node.subst.l,
      ...(node.subst.w !== undefined ? { w: node.subst.w } : {}),
    };
    cur = infer(cal.minus, RULE.rPlus(node.rule), sj, [cur]);
    drop.forEach((k) => current.delete(k));
    current.set(own, node.conclusion);
  });
  const omegaEnd = [...current.values()];
  for (const node of chain) {
    if (node.rule === null || node.subst === null) throw new SxyTacticError('Bad S⁻ node');
    cur = infer(
      cal.minus,
      RULE.rMinus(node.rule),
      {
        f: node.subst.f,
        c: new Map(node.subst.c).set(v.omega, omegaEnd),
        l: node.subst.l,
        ...(node.subst.w !== undefined ? { w: node.subst.w } : {}),
      },
      [cur],
    );
  }
  if (!equalSequent(cur.conclusion, goal)) {
    throw new SxyTacticError('The assembled derivation does not end in the goal');
  }
  return cur;
}

// ------------------------------------------------------------------ the tactic

function prove(reg: Registry, spec: SxySpec, goal: Sequent): Proof | null {
  const minus = isAnti(goal);
  if (spec.kind === 'base') {
    const r = searchLogic(reg, `${minus ? 's-minus' : 's-plus'}-${spec.id}`, goal);
    if (r.status === 'proved') return r.proof;
    if (r.status === 'refuted') return null;
    throw new SxyTacticError(`The level-0 search did not decide the goal (${r.reason})`);
  }
  const cal = sxyCalculi(reg, spec);
  const g = metaOf(goal);
  if (g.level !== cal.level) {
    throw new SxyTacticError(`A level-${g.level} goal for a level-${cal.level} logic`);
  }
  if (g.conclusions.length !== 1) {
    throw new SxyTacticError('The calculi S± have a single conclusion (SET-MET)');
  }
  const delta = g.conclusions[0] as Sequent;
  const valid = validForm(delta);

  if (!minus) {
    if (isGloballyValid(reg, spec.conc, valid)) {
      const pY = prove(reg, spec.conc, valid);
      if (pY === null) throw new SxyTacticError('Y-valid conclusion without an S⁺_Y proof');
      const p = relift(pY, 'tp_', cal.plus);
      return g.premises.length > 0 ? weakenUp(cal, p, g.premises) : p;
    }
    const bad = g.premises.find((x) => !isGloballyValid(reg, spec.prem, x));
    if (bad === undefined) return null; // globally invalid
    const pX = prove(reg, spec.prem, antiForm(bad));
    if (pX === null) throw new SxyTacticError('X-invalid premise without an S⁻_X proof');
    let p = relift(pX, 'tm_', cal.plus);
    const others = g.premises.filter((x) => !equalSequent(x, bad));
    if (others.length > 0) p = weakenUp(cal, p, others);
    return isEmptyObj(delta) ? p : weakenDown(cal, p, delta);
  }

  // S⁻: every premise X-valid and the conclusion Y-invalid
  if (g.premises.some((x) => !isGloballyValid(reg, spec.prem, x))) return null;
  if (isGloballyValid(reg, spec.conc, valid)) return null;
  const ps = g.premises.map((x) => {
    const p = prove(reg, spec.prem, validForm(x));
    if (p === null) throw new SxyTacticError('X-valid premise without an S⁺_X proof');
    return p;
  });
  const q = prove(reg, spec.conc, antiForm(valid));
  if (q === null) throw new SxyTacticError('Y-invalid conclusion without an S⁻_Y proof');
  return assembleMinus(cal, goal, ps, q);
}

/**
 * Derive `goal` in S⁺_{X/Y} (a metasequent `[Γ] ⇒ₙ [δ]`) or S⁻_{X/Y} (`[Γ] ⇏ₙ [δ]`), or two-sided
 * and antisequents at level 0. The nested sequents must be multisets (the calculi's contexts).
 * Returns `refuted` exactly when the sequent is not derivable.
 */
export function proveSxy(reg: Registry, spec: SxySpec, goal: Sequent): SxyOutcome {
  const level = specLevel(spec);
  const goalLevel = goal.fmt === 'meta' ? goal.level : 0;
  if (goalLevel !== level) {
    throw new SxyTacticError(`A level-${goalLevel} object for a level-${level} logic`);
  }
  const p = prove(reg, spec, goal);
  return p === null ? { status: 'refuted' } : { status: 'proved', proof: p };
}
