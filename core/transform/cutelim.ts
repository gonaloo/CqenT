// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Step-by-step elimination of Cut in LK through Mix (TB25 sec. 2.4, Defs. 2.4.1-2.4.7, Thm. 2.4.3,
// Cor. 2.4.8). Pure functions. Every snapshot of the process is a complete proof built and checked by the
// kernel: an intermediate Mix node is rendered as "contract, then Cut" (Mix from Cut, TB25 p. 48).
//
// The reductions for conjunction follow the source (case (d)); negation, disjunction and implication are
// own reconstructions [D] (the source leaves them as an exercise); each result is verified by the kernel.
// Weakening and contraction are used one formula at a time (the "with non-empty context" forms of the source
// are sequences of them).

import type { Proof } from '../kernel';
import { infer } from '../kernel';
import { instantiate, instantiatePremises } from '../rules/instantiate';
import { ruleCandidates } from '../rules/match';
import type { Calculus, RuleSchema, SequentPat, Subst } from '../rules/types';
import { two } from '../sequents/construct';
import { equalSequent } from '../sequents/equal';
import type { Sequent } from '../sequents/types';
import type { Formula } from '../syntax/formula';
import { app, isFormula } from '../syntax/formula';
import { equalFormulas, formulaKey } from '../syntax/formulas';

/** Raised when a case lies outside the supported fragment (reported as `omitted`, never forced). */
export class ElimError extends Error {}

type Two = Extract<Sequent, { readonly fmt: 'two' }>;

/** A proof tree that may contain Mix nodes (a proof of LK*) or Cut already turned into Mix. */
export type ProofTree =
  | { readonly kind: 'proof'; readonly proof: Proof }
  | {
      readonly kind: 'rule';
      readonly rule: string;
      readonly subst?: Subst;
      readonly concl: Sequent;
      readonly premises: readonly ProofTree[];
    }
  | {
      readonly kind: 'mix';
      readonly formula: Formula;
      readonly left: ProofTree;
      readonly right: ProofTree;
      readonly concl: Sequent;
    };

export type ElimStep = {
  /** A complete kernel proof of the original conclusion (it may still contain Cut). */
  readonly proof: Proof;
  readonly kind: 'start' | 'reduce' | 'done';
  /** Name of the reduction case applied to reach this snapshot. */
  readonly reduction?: string;
  readonly formula?: Formula;
  readonly grade?: number;
  readonly rank?: number;
};

export type ElimResult = {
  readonly status: 'done' | 'stuck';
  readonly steps: readonly ElimStep[];
  /** The proof without Cut (only when `status` is `done`). */
  readonly proof?: Proof;
  /** Cases that could not be closed (empty when `status` is `done`). */
  readonly omitted: readonly string[];
};

export type ElimOptions = { readonly maxSteps?: number };

// ------------------------------------------------------------------ multiset helpers

function asTwo(s: Sequent): Two {
  if (s.fmt !== 'two' || s.ctx !== 'multiset') {
    throw new ElimError('Only two-sided sequents over multisets are supported');
  }
  return s;
}

const mk = (l: readonly Formula[], r: readonly Formula[]): Two => asTwo(two('multiset', l, r));
const count = (xs: readonly Formula[], f: Formula): number =>
  xs.filter((x) => equalFormulas(x, f)).length;
const without = (xs: readonly Formula[], f: Formula): Formula[] =>
  xs.filter((x) => !equalFormulas(x, f));
function removeOne(xs: readonly Formula[], f: Formula): Formula[] {
  const i = xs.findIndex((x) => equalFormulas(x, f));
  return i < 0 ? [...xs] : [...xs.slice(0, i), ...xs.slice(i + 1)];
}

/** Conclusion of Mix(phi): both premises are consumed whole, the marked copies of phi vanish. */
export function mixConclusion(phi: Formula, l: Sequent, r: Sequent): Sequent {
  const a = asTwo(l);
  const b = asTwo(r);
  return mk([...a.left, ...without(b.left, phi)], [...without(a.right, phi), ...b.right]);
}

const conclOf = (t: ProofTree): Two => asTwo(t.kind === 'proof' ? t.proof.conclusion : t.concl);

const leaf = (p: Proof): ProofTree => ({ kind: 'proof', proof: p });

/** Mix node; fails when phi is missing from the succedent of the left or the antecedent of the right. */
export function mixNode(phi: Formula, left: ProofTree, right: ProofTree): ProofTree {
  const a = conclOf(left);
  const b = conclOf(right);
  if (count(a.right, phi) < 1 || count(b.left, phi) < 1) {
    throw new ElimError('Mix needs the formula on the right of the left premise and on the left of the right one');
  }
  return { kind: 'mix', formula: phi, left, right, concl: mixConclusion(phi, a, b) };
}

/** Leaf of a tree for a kernel proof (for building Mix proofs by hand). */
export const proofLeaf = leaf;

const ruleNode = (
  rule: string,
  concl: Sequent,
  premises: readonly ProofTree[],
  subst?: Subst,
): ProofTree => (subst === undefined ? { kind: 'rule', rule, concl, premises } : { kind: 'rule', rule, concl, premises, subst });

// ------------------------------------------------------------------ rendering to kernel proofs

function buildRule(calc: Calculus, id: string, concl: Sequent, prems: readonly Proof[]): Proof {
  const rule = calc.rules.get(id);
  if (rule === undefined) throw new ElimError(`The calculus has no rule '${id}'`);
  for (const cand of ruleCandidates(calc, rule, concl)) {
    if (cand.unbound.length > 0 || cand.premises.length !== prems.length) continue;
    if (cand.premises.every((q, i) => equalSequent(q, (prems[i] as Proof).conclusion))) {
      return infer(calc, id, cand.subst, prems);
    }
  }
  throw new ElimError(`Rule '${id}' does not apply to the given premises`);
}

function renderMix(calc: Calculus, phi: Formula, lp: Proof, rp: Proof): Proof {
  let l = lp;
  let r = rp;
  for (let k = count(asTwo(lp.conclusion).right, phi); k > 1; k--) {
    const c = asTwo(l.conclusion);
    l = buildRule(calc, 'CR', mk(c.left, removeOne(c.right, phi)), [l]);
  }
  for (let k = count(asTwo(rp.conclusion).left, phi); k > 1; k--) {
    const c = asTwo(r.conclusion);
    r = buildRule(calc, 'CL', mk(removeOne(c.left, phi), c.right), [r]);
  }
  const a = asTwo(l.conclusion);
  const b = asTwo(r.conclusion);
  const subst: Subst = {
    f: new Map([['A', phi]]),
    c: new Map<string, readonly Formula[]>([
      ['Γ', a.left],
      ['Δ', without(a.right, phi)],
      ['Π', without(b.left, phi)],
      ['Σ', b.right],
    ]),
    l: new Map(),
  };
  return infer(calc, 'cut_split', subst, [l, r]);
}

/** Render a tree as a kernel proof (Mix becomes contractions plus Cut). */
export function renderTree(calc: Calculus, t: ProofTree, cache = new Map<ProofTree, Proof>()): Proof {
  const hit = cache.get(t);
  if (hit !== undefined) return hit;
  let out: Proof;
  switch (t.kind) {
    case 'proof':
      out = t.proof;
      break;
    case 'rule': {
      const ps = t.premises.map((p) => renderTree(calc, p, cache));
      out = t.subst === undefined ? buildRule(calc, t.rule, t.concl, ps) : infer(calc, t.rule, t.subst, ps);
      break;
    }
    case 'mix':
      out = renderMix(calc, t.formula, renderTree(calc, t.left, cache), renderTree(calc, t.right, cache));
      break;
  }
  cache.set(t, out);
  return out;
}

// ------------------------------------------------------------------ structural adjustment

/** Contract and weaken (one formula at a time) until the conclusion of `t` is `target`. */
function adjust(t: ProofTree, target: Sequent): ProofTree {
  const tg = asTwo(target);
  let cur = t;
  for (const side of ['left', 'right'] as const) {
    const keys = new Map<string, Formula>();
    for (const f of [...conclOf(cur)[side], ...tg[side]]) keys.set(formulaKey(f), f);
    for (const f of keys.values()) {
      for (;;) {
        const c = conclOf(cur);
        const have = count(c[side], f);
        const want = count(tg[side], f);
        if (have === want) break;
        if (have > want) {
          if (want === 0) throw new ElimError('A formula cannot be removed from a sequent');
          const next = side === 'left' ? mk(removeOne(c.left, f), c.right) : mk(c.left, removeOne(c.right, f));
          cur = ruleNode(side === 'left' ? 'CL' : 'CR', next, [cur]);
        } else {
          const next = side === 'left' ? mk([...c.left, f], c.right) : mk(c.left, [...c.right, f]);
          cur = ruleNode(side === 'left' ? 'WL' : 'WR', next, [cur]);
        }
      }
    }
  }
  return cur;
}

// ------------------------------------------------------------------ grade, rank, index

/** Grade (Def. 2.4.6): number of connectives of the formula. */
export function grade(f: Formula): number {
  if (f.kind === 'quant') return 1 + grade(f.body);
  return f.kind === 'app' ? 1 + f.args.reduce((n, a) => n + grade(a), 0) : 0;
}

function height(p: Proof, phi: Formula, side: 'left' | 'right'): number {
  const s = asTwo(p.conclusion);
  if (count(s[side], phi) === 0) return 0;
  return 1 + Math.max(0, ...p.premises.map((q) => height(q, phi, side)));
}

/** Rank of a premise (Def. 2.4.5): longest branch of sequents with phi on that side, minus one. */
export function rankOf(p: Proof, phi: Formula, side: 'left' | 'right'): number {
  return Math.max(0, height(p, phi, side) - 1);
}

/** Index (Def. 2.4.7) of the Mix(phi) whose premises are the cut-free proofs `l` and `r`. */
export function mixIndex(
  phi: Formula,
  l: Proof,
  r: Proof,
): { readonly grade: number; readonly rank: number; readonly rankLeft: number; readonly rankRight: number } {
  const rankLeft = rankOf(l, phi, 'right');
  const rankRight = rankOf(r, phi, 'left');
  return { grade: grade(phi), rank: rankLeft + rankRight, rankLeft, rankRight };
}

// ------------------------------------------------------------------ reductions

const RIGHT_LOGICAL = new Set(['neg_R', 'and_R', 'or_R1', 'or_R2', 'imp_R']);
const LEFT_LOGICAL = new Set(['neg_L', 'and_L1', 'and_L2', 'or_L', 'imp_L']);

type Ctx = { readonly calc: Calculus };

function fvar(s: Subst | null, name: string): Formula {
  const v = s?.f.get(name);
  if (v === undefined || !isFormula(v)) throw new ElimError(`Missing formula variable ${name}`);
  return v;
}

function principal(ctx: Ctx, p: Proof): Formula | null {
  const id = p.rule;
  if (id === null || !(RIGHT_LOGICAL.has(id) || LEFT_LOGICAL.has(id))) return null;
  const con = ctx.calc.rules.get(id)?.connective;
  if (con === undefined) return null;
  return con === 'neg' ? app(con, fvar(p.subst, 'A')) : app(con, fvar(p.subst, 'A'), fvar(p.subst, 'B'));
}

const isConst = (f: Formula, id: string): boolean => f.kind === 'const' && f.id === id;

function principalLeft(ctx: Ctx, p: Proof, phi: Formula): boolean {
  if (p.rule === 'top_R') return isConst(phi, 'top');
  if (p.rule === null || !RIGHT_LOGICAL.has(p.rule)) return false;
  const f = principal(ctx, p);
  return f !== null && equalFormulas(f, phi);
}

function principalRight(ctx: Ctx, p: Proof, phi: Formula): boolean {
  if (p.rule === 'bot_L') return isConst(phi, 'bot');
  if (p.rule === null || !LEFT_LOGICAL.has(p.rule)) return false;
  const f = principal(ctx, p);
  return f !== null && equalFormulas(f, phi);
}

/** Mix when phi is present on both sides, otherwise the premise named by `fallback`. */
function mixOr(phi: Formula, a: ProofTree, b: ProofTree, fallback: 'a' | 'b'): ProofTree {
  if (count(conclOf(a).right, phi) >= 1 && count(conclOf(b).left, phi) >= 1) return mixNode(phi, a, b);
  return fallback === 'a' ? a : b;
}

function cvarsOf(items: readonly { readonly kind: string; readonly name?: string }[]): string[] {
  return items.flatMap((i) => (i.kind === 'cvar' && i.name !== undefined ? [i.name] : []));
}

function twoPat(p: SequentPat): Extract<SequentPat, { readonly fmt: 'two' | 'anti' }> {
  if (p.fmt !== 'two' && p.fmt !== 'anti') throw new ElimError('Only two-sided rules are supported');
  return p;
}

/** Push the Mix up through the last rule of the left (`L`) or right (`R`) premise. */
function pushThrough(ctx: Ctx, phi: Formula, l: Proof, r: Proof, side: 'L' | 'R', target: Two): ProofTree {
  const x = side === 'L' ? l : r;
  if (x.rule === null || x.subst === null || x.premises.length === 0) {
    throw new ElimError('Cannot push a Mix through a leaf');
  }
  const phiSide = side === 'L' ? 'right' : 'left';
  const rule: RuleSchema | undefined = ctx.calc.rules.get(x.rule);
  if (rule === undefined) throw new ElimError(`Unknown rule ${x.rule}`);
  const other = side === 'L' ? r : l;
  const mixWith = (prem: Proof): ProofTree =>
    side === 'L' ? mixNode(phi, leaf(prem), leaf(other)) : mixNode(phi, leaf(other), leaf(prem));
  const has = (prem: Proof): boolean => count(asTwo(prem.conclusion)[phiSide], phi) >= 1;

  // weakening or contraction whose principal formula is phi itself
  const structuralId = side === 'L' ? ['WR', 'CR'] : ['WL', 'CL'];
  if (structuralId.includes(x.rule) && equalFormulas(fvar(x.subst, 'A'), phi)) {
    const prem = x.premises[0] as Proof;
    return adjust(has(prem) ? mixWith(prem) : leaf(prem), target);
  }

  const o = asTwo(other.conclusion);
  const addLeft = side === 'L' ? without(o.left, phi) : o.left;
  const addRight = side === 'L' ? o.right : without(o.right, phi);
  const lc = new Map(x.subst.c);
  const strip = new Set<string>();
  for (const p of rule.premises) {
    const pat = twoPat(p as SequentPat);
    for (const n of cvarsOf(side === 'L' ? pat.right : pat.left)) strip.add(n);
  }
  for (const n of strip) lc.set(n, without((lc.get(n) ?? []) as readonly Formula[], phi));
  const extended = new Set<string>();
  const extend = (name: string | undefined, add: readonly Formula[]): void => {
    if (name === undefined) throw new ElimError('The rule has no context variable to extend');
    if (extended.has(name)) return;
    extended.add(name);
    lc.set(name, [...((lc.get(name) ?? []) as readonly Formula[]), ...add]);
  };
  const mixed = x.premises.map(has);
  rule.premises.forEach((p, i) => {
    if (!mixed[i]) return;
    const pat = twoPat(p as SequentPat);
    extend(cvarsOf(pat.left)[0], addLeft);
    extend(cvarsOf(pat.right)[0], addRight);
  });
  const subst: Subst = { f: x.subst.f, c: lc, l: x.subst.l };
  const sig = ctx.calc.signature;
  const cx = ctx.calc.format.ctx;
  const expected = instantiatePremises(rule.premises, subst, sig, cx);
  const subs = x.premises.map((prem, i) => {
    const base = mixed[i] ? mixWith(prem) : leaf(prem);
    return adjust(base, expected[i] as Sequent);
  });
  const concl = instantiate(rule.conclusion, subst, sig, cx);
  return adjust(ruleNode(x.rule, concl, subs, subst), target);
}

/** Both premises end in a logical rule that introduces phi: reduce the grade. */
function compound(ctx: Ctx, phi: Formula, l: Proof, r: Proof, target: Two): ProofTree {
  const fail = (): never => {
    throw new ElimError(`Unsupported combination of rules ${String(l.rule)} / ${String(r.rule)}`);
  };
  const L = leaf(l);
  const R = leaf(r);
  const prem = (p: Proof, i: number): ProofTree => {
    const q = p.premises[i];
    return q === undefined ? fail() : leaf(q);
  };
  if (l.rule === 'neg_R' && r.rule === 'neg_L') {
    const a = fvar(l.subst, 'A');
    const p = mixOr(phi, L, prem(r, 0), 'b');
    const q = mixOr(phi, prem(l, 0), R, 'a');
    return adjust(mixNode(a, p, q), target);
  }
  if (l.rule === 'and_R' && (r.rule === 'and_L1' || r.rule === 'and_L2')) {
    const k = r.rule === 'and_L1' ? 0 : 1;
    const sub = fvar(l.subst, k === 0 ? 'A' : 'B');
    const p = mixOr(phi, L, prem(r, 0), 'b');
    const q = mixOr(phi, prem(l, k), R, 'a');
    return adjust(mixNode(sub, q, p), target);
  }
  if ((l.rule === 'or_R1' || l.rule === 'or_R2') && r.rule === 'or_L') {
    const k = l.rule === 'or_R1' ? 0 : 1;
    const sub = fvar(l.subst, k === 0 ? 'A' : 'B');
    const p = mixOr(phi, L, prem(r, k), 'b');
    const q = mixOr(phi, prem(l, 0), R, 'a');
    return adjust(mixNode(sub, q, p), target);
  }
  if (l.rule === 'imp_R' && r.rule === 'imp_L') {
    const a = fvar(l.subst, 'A');
    const b = fvar(l.subst, 'B');
    const p1 = mixOr(phi, L, prem(r, 0), 'b');
    const p2 = mixOr(phi, L, prem(r, 1), 'b');
    const q = mixOr(phi, prem(l, 0), R, 'a');
    return adjust(mixNode(b, mixNode(a, p1, q), p2), target);
  }
  return fail();
}

/** One reduction of Mix(phi) over the cut-free proofs `l` and `r`. */
function reduceMix(ctx: Ctx, phi: Formula, l: Proof, r: Proof): { tree: ProofTree; name: string } {
  const target = asTwo(mixConclusion(phi, l.conclusion, r.conclusion));
  const rules = ctx.calc.rules;
  if (rules.has('bot_L') && rules.has('top_R')) {
    const axiom =
      target.left.some((f) => isConst(f, 'bot')) ? 'bot_L' : target.right.some((f) => isConst(f, 'top')) ? 'top_R' : null;
    if (axiom !== null) return { tree: ruleNode(axiom, target, []), name: 'axiom' };
  }
  if (l.rule === 'id') return { tree: adjust(leaf(r), target), name: 'identity-left' };
  if (r.rule === 'id') return { tree: adjust(leaf(l), target), name: 'identity-right' };
  if (!principalLeft(ctx, l, phi)) return { tree: pushThrough(ctx, phi, l, r, 'L', target), name: 'push-left' };
  if (!principalRight(ctx, r, phi)) return { tree: pushThrough(ctx, phi, l, r, 'R', target), name: 'push-right' };
  return { tree: compound(ctx, phi, l, r, target), name: `principal-${phi.kind === 'app' ? phi.op : 'const'}` };
}

// ------------------------------------------------------------------ driver

type Found = { readonly tree: ProofTree; readonly info: ElimStep };

function stepOnce(ctx: Ctx, t: ProofTree, cache: Map<ProofTree, Proof>): Found | null {
  switch (t.kind) {
    case 'proof':
      return null;
    case 'rule': {
      for (let i = 0; i < t.premises.length; i++) {
        const f = stepOnce(ctx, t.premises[i] as ProofTree, cache);
        if (f !== null) {
          const premises = t.premises.map((p, j) => (j === i ? f.tree : p));
          return { tree: { ...t, premises }, info: f.info };
        }
      }
      return null;
    }
    case 'mix': {
      const fl = stepOnce(ctx, t.left, cache);
      if (fl !== null) return { tree: { ...t, left: fl.tree }, info: fl.info };
      const fr = stepOnce(ctx, t.right, cache);
      if (fr !== null) return { tree: { ...t, right: fr.tree }, info: fr.info };
      const lp = renderTree(ctx.calc, t.left, cache);
      const rp = renderTree(ctx.calc, t.right, cache);
      const idx = mixIndex(t.formula, lp, rp);
      const red = reduceMix(ctx, t.formula, lp, rp);
      return {
        tree: red.tree,
        info: { proof: lp, kind: 'reduce', reduction: red.name, formula: t.formula, grade: idx.grade, rank: idx.rank },
      };
    }
  }
}

function hasMix(t: ProofTree): boolean {
  if (t.kind === 'proof') return false;
  if (t.kind === 'mix') return true;
  return t.premises.some(hasMix);
}

/** Eliminate every Mix of the tree, one reduction at a time. */
export function eliminateMix(calc: Calculus, tree: ProofTree, opts: ElimOptions = {}): ElimResult {
  const ctx: Ctx = { calc };
  const maxSteps = opts.maxSteps ?? 5000;
  const steps: ElimStep[] = [];
  let cur = tree;
  try {
    steps.push({ proof: renderTree(calc, cur), kind: 'start' });
    for (let n = 0; hasMix(cur); n++) {
      if (n >= maxSteps) {
        return { status: 'stuck', steps, omitted: [`Step limit (${maxSteps}) reached`] };
      }
      const cache = new Map<ProofTree, Proof>();
      const found = stepOnce(ctx, cur, cache);
      if (found === null) break;
      cur = found.tree;
      steps.push({ ...found.info, proof: renderTree(calc, cur) });
    }
    const proof = renderTree(calc, cur);
    const last = steps[steps.length - 1] as ElimStep;
    if (steps.length > 1) steps[steps.length - 1] = { ...last, kind: 'done' };
    return { status: 'done', steps, proof, omitted: [] };
  } catch (e) {
    if (e instanceof ElimError) return { status: 'stuck', steps, omitted: [e.message] };
    throw e;
  }
}

// ------------------------------------------------------------------ Cut -> Mix

function hasCut(p: Proof): boolean {
  return p.rule === 'cut_split' || p.rule === 'cut_shared' || p.premises.some(hasCut);
}

/** Replace every Cut of an LK proof by a Mix followed by the weakenings that restore its conclusion. */
export function cutsToMix(p: Proof): ProofTree {
  if (!hasCut(p)) return leaf(p);
  if (p.rule === 'cut_shared') throw new ElimError('Cut with a shared context is not supported');
  if (p.rule === null || p.subst === null) return leaf(p);
  const kids = p.premises.map(cutsToMix);
  if (p.rule === 'cut_split') {
    const [a, b] = kids;
    if (a === undefined || b === undefined) throw new ElimError('Malformed Cut');
    return adjust(mixNode(fvar(p.subst, 'A'), a, b), p.conclusion);
  }
  return ruleNode(p.rule, p.conclusion, kids, p.subst);
}

/** Eliminate Cut from a proof of LK, step by step (Cor. 2.4.8). */
export function eliminateCuts(calc: Calculus, proof: Proof, opts: ElimOptions = {}): ElimResult {
  try {
    const tree = cutsToMix(proof);
    const r = eliminateMix(calc, tree, opts);
    if (r.steps.length > 0) {
      // the first snapshot is the input proof itself
      const first = r.steps[0] as ElimStep;
      return { ...r, steps: [{ ...first, proof }, ...r.steps.slice(1)] };
    }
    return r;
  } catch (e) {
    if (e instanceof ElimError) return { status: 'stuck', steps: [{ proof, kind: 'start' }], omitted: [e.message] };
    throw e;
  }
}

/** True when the proof uses no Cut rule. */
export const isCutFree = (p: Proof): boolean => !hasCut(p);
