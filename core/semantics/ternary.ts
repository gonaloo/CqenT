// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Ternary frames for the bunch logics (P5.4d). Source: Res99 ch. 11 [Defs. 11.4-11.9, 11.17,
// Table 11.1, Thm. 11.20], read through docs/fichas/marcos-ternarios.md.
//
// A frame is a finite poset of points (`⊑`), a ternary relation R that is «plump» (R xyz,
// x' ⊑ x, y' ⊑ y, z ⊑ z' give R x'y'z'; Def. 11.5) and a truth set T (an upset). A valuation gives
// each atom an upset (heredity; Lemma 11.10 does the rest). Formulas and bunches are evaluated by
// Def. 11.9 (`;` by R, `,` as a conjunction, `0` by T).
//
// SOUNDNESS ONLY: a frame fit for a logic (it meets, by Def. 11.17, the condition of EVERY structural
// rule of the logic) and a point forcing the antecedent but not the consequent show that the
// sequent is NOT derivable in the logic (Thm. 11.20). Nothing here proves validity. Not part of
// the trusted kernel: no `Proof` is built.
//
// The condition of a structural rule is computed from its pattern, as the core represents
// `struct` rules: premise `Y⟦L⟧ ⇒ A`, conclusion `Y⟦R⟧ ⇒ A` (the rule «L ⇐ R»). Def. 11.17:
// for all points x, x1..xn: SR(R) → SR(L), with SR(Xi) = xi ⊑ x, SR(0) = T x,
// SR(X,Y) = SR(X) ∧ SR(Y) and SR(X;Y) = ∃y∃z (R y z x ∧ SR(X)[y] ∧ SR(Y)[z]). It is the general
// form (no plumpness needed, unlike Table 11.1); Push/Pop need nothing special [D, §5.3].

import type { RuleSchema, StructPat } from '../rules/types';
import type { Struct } from '../sequents/struct';
import type { Formula } from '../syntax/formula';
import { atoms } from '../syntax/formulas';

export class TernaryError extends Error {}

/** Ids of the structural operators and of the connectives that carry a meaning in the frames. */
export type TernarySyntax = {
  /** Intensional comma `;` (binary, interpreted by R). */
  readonly seq: string;
  /** Extensional comma `,` (interpreted as a conjunction). */
  readonly comma: string;
  /** The unit `0` (interpreted by T). */
  readonly unit: string;
  /** `A→B`, `B←A` (arguments: `[B, A]`), `A∘B`, `∧`, `∨`. */
  readonly imp?: string;
  readonly lpm?: string;
  readonly fuse?: string;
  readonly and?: string;
  readonly or?: string;
  /** Constants: `t` (true at T), `⊤`, `⊥`. */
  readonly t?: string;
  readonly top?: string;
  readonly bot?: string;
};

/** A frame as plain data. `order` lists generating pairs `a ⊑ b` (closed reflexively and transitively). */
export type TernarySpec = {
  readonly points: readonly string[];
  readonly order?: readonly (readonly [string, string])[];
  /** The triples `(x, y, z)` with `R x y z`. */
  readonly r: readonly (readonly [string, string, string])[];
  readonly t: readonly string[];
};

export type TernaryFrame = {
  readonly names: readonly string[];
  readonly n: number;
  /** `leq[i][j]`: `i ⊑ j`. */
  readonly leq: readonly (readonly boolean[])[];
  /** `rel[(x*n+y)*n+z]`: `R x y z`. */
  readonly rel: readonly boolean[];
  readonly t: readonly boolean[];
};

/** Atom -> the points where it is true (an upset). */
export type Valuation = ReadonlyMap<string, readonly boolean[]>;

const on = (a: readonly boolean[], i: number): boolean => a[i] === true;
export const relIndex = (n: number, x: number, y: number, z: number): number => (x * n + y) * n + z;

// ------------------------------------------------------------------ frames

export function isUpset(leq: readonly (readonly boolean[])[], set: readonly boolean[]): boolean {
  const n = set.length;
  for (let i = 0; i < n; i++) {
    if (!on(set, i)) continue;
    for (let j = 0; j < n; j++) if (on(leq[i] ?? [], j) && !on(set, j)) return false;
  }
  return true;
}

/** Def. 11.5, plump version: R xyz, x' ⊑ x, y' ⊑ y and z ⊑ z' give R x'y'z'. */
export function isPlump(f: TernaryFrame): boolean {
  const { n, leq } = f;
  for (let x = 0; x < n; x++)
    for (let y = 0; y < n; y++)
      for (let z = 0; z < n; z++) {
        if (!on(f.rel, relIndex(n, x, y, z))) continue;
        for (let x2 = 0; x2 < n; x2++) {
          if (!on(leq[x2] ?? [], x)) continue;
          for (let y2 = 0; y2 < n; y2++) {
            if (!on(leq[y2] ?? [], y)) continue;
            for (let z2 = 0; z2 < n; z2++)
              if (on(leq[z] ?? [], z2) && !on(f.rel, relIndex(n, x2, y2, z2))) return false;
          }
        }
      }
  return true;
}

/** Builds a frame from its data; throws `TernaryError` if it is not a poset, plump R and an upset T. */
export function makeFrame(spec: TernarySpec): TernaryFrame {
  const names = spec.points;
  const n = names.length;
  if (n === 0) throw new TernaryError('A frame needs at least one point');
  const idx = new Map<string, number>();
  names.forEach((p, i) => {
    if (idx.has(p)) throw new TernaryError(`Duplicate point '${p}'`);
    idx.set(p, i);
  });
  const ix = (p: string): number => {
    const i = idx.get(p);
    if (i === undefined) throw new TernaryError(`Unknown point '${p}'`);
    return i;
  };
  const leq: boolean[][] = names.map((_, i) => names.map((__, j) => i === j));
  for (const [a, b] of spec.order ?? []) (leq[ix(a)] as boolean[])[ix(b)] = true;
  for (let k = 0; k < n; k++)
    for (let i = 0; i < n; i++)
      for (let j = 0; j < n; j++)
        if (on(leq[i] ?? [], k) && on(leq[k] ?? [], j)) (leq[i] as boolean[])[j] = true;
  for (let i = 0; i < n; i++)
    for (let j = i + 1; j < n; j++)
      if (on(leq[i] ?? [], j) && on(leq[j] ?? [], i))
        throw new TernaryError(`The order is not antisymmetric: '${names[i]}' and '${names[j]}'`);
  const rel: boolean[] = new Array<boolean>(n * n * n).fill(false);
  for (const [x, y, z] of spec.r) rel[relIndex(n, ix(x), ix(y), ix(z))] = true;
  const t: boolean[] = names.map(() => false);
  for (const p of spec.t) t[ix(p)] = true;
  const frame: TernaryFrame = { names, n, leq, rel, t };
  if (!isUpset(leq, t)) throw new TernaryError('T must be closed upwards (a proposition, Def. 11.7)');
  if (!isPlump(frame)) throw new TernaryError('R is not plump (Def. 11.5)');
  return frame;
}

/** The plain data of a frame (the order with every pair `a ⊑ b`, `a ≠ b`). */
export function frameSpec(f: TernaryFrame): TernarySpec {
  const order: [string, string][] = [];
  const r: [string, string, string][] = [];
  const nm = (i: number): string => f.names[i] ?? String(i);
  for (let i = 0; i < f.n; i++)
    for (let j = 0; j < f.n; j++) if (i !== j && on(f.leq[i] ?? [], j)) order.push([nm(i), nm(j)]);
  for (let x = 0; x < f.n; x++)
    for (let y = 0; y < f.n; y++)
      for (let z = 0; z < f.n; z++)
        if (on(f.rel, relIndex(f.n, x, y, z))) r.push([nm(x), nm(y), nm(z)]);
  return { points: f.names, order, r, t: f.names.filter((_, i) => on(f.t, i)) };
}

/** All the upsets of the poset (the propositions), as point sets. */
export function upsets(f: TernaryFrame): boolean[][] {
  const out: boolean[][] = [];
  for (let m = 0; m < 1 << f.n; m++) {
    const set = Array.from({ length: f.n }, (_, i) => ((m >> i) & 1) === 1);
    if (isUpset(f.leq, set)) out.push(set);
  }
  return out;
}

// ------------------------------------------------------------------ evaluation (Def. 11.9)

/** The points that force `f`. */
export function evalFormula(
  fr: TernaryFrame,
  val: Valuation,
  syn: TernarySyntax,
  f: Formula,
): boolean[] {
  const { n } = fr;
  const all = (v: boolean): boolean[] => new Array<boolean>(n).fill(v);
  switch (f.kind) {
    case 'atom': {
      const v = val.get(f.name);
      if (v === undefined) throw new TernaryError(`No valuation for the atom '${f.name}'`);
      return [...v];
    }
    case 'const':
      if (f.id === syn.top) return all(true);
      if (f.id === syn.bot) return all(false);
      if (f.id === syn.t) return [...fr.t];
      throw new TernaryError(`Constant '${f.id}' has no reading in ternary frames`);
    case 'app': {
      const a0 = f.args[0];
      const a1 = f.args[1];
      if (a0 === undefined) throw new TernaryError(`Connective '${f.op}' without arguments`);
      const e0 = evalFormula(fr, val, syn, a0);
      const e1 = a1 === undefined ? undefined : evalFormula(fr, val, syn, a1);
      const two = (): boolean[] => {
        if (e1 === undefined) throw new TernaryError(`Connective '${f.op}' needs two arguments`);
        return e1;
      };
      if (f.op === syn.and) return e0.map((v, i) => v && on(two(), i));
      if (f.op === syn.or) return e0.map((v, i) => v || on(two(), i));
      if (f.op === syn.imp) {
        // x ⊩ A→B iff for all y, z with R x y z: y ⊩ A implies z ⊩ B
        const b = two();
        return Array.from({ length: n }, (_, x) => {
          for (let y = 0; y < n; y++)
            for (let z = 0; z < n; z++)
              if (on(fr.rel, relIndex(n, x, y, z)) && on(e0, y) && !on(b, z)) return false;
          return true;
        });
      }
      if (f.op === syn.lpm) {
        // x ⊩ B←A iff for all y, z with R y x z: y ⊩ A implies z ⊩ B (arguments [B, A])
        const a = two();
        return Array.from({ length: n }, (_, x) => {
          for (let y = 0; y < n; y++)
            for (let z = 0; z < n; z++)
              if (on(fr.rel, relIndex(n, y, x, z)) && on(a, y) && !on(e0, z)) return false;
          return true;
        });
      }
      if (f.op === syn.fuse) return fusion(fr, e0, two());
      throw new TernaryError(`Connective '${f.op}' has no reading in ternary frames`);
    }
    default:
      throw new TernaryError('Predicates and quantifiers have no reading in ternary frames');
  }
}

/** x ⊩ X;Y iff exist y, z with R y z x, y ⊩ X, z ⊩ Y. */
function fusion(fr: TernaryFrame, a: readonly boolean[], b: readonly boolean[]): boolean[] {
  const { n } = fr;
  return Array.from({ length: n }, (_, x) => {
    for (let y = 0; y < n; y++) {
      if (!on(a, y)) continue;
      for (let z = 0; z < n; z++) if (on(b, z) && on(fr.rel, relIndex(n, y, z, x))) return true;
    }
    return false;
  });
}

/** The points that force a bunch (Def. 11.9: `;` by R, `,` as ∧, `0` by T). */
export function evalStruct(fr: TernaryFrame, val: Valuation, syn: TernarySyntax, s: Struct): boolean[] {
  if (s.kind === 'leaf') return evalFormula(fr, val, syn, s.f);
  if (s.op === syn.unit) return [...fr.t];
  const ev = s.args.map((a) => evalStruct(fr, val, syn, a));
  if (s.op === syn.comma) {
    return Array.from({ length: fr.n }, (_, x) => ev.every((e) => on(e, x)));
  }
  const [a, b] = ev;
  if (s.op === syn.seq && a !== undefined && b !== undefined && ev.length === 2) return fusion(fr, a, b);
  throw new TernaryError(`Structural operator '${s.op}' has no reading in ternary frames`);
}

/** Atoms of a bunch and of the succedent formula, sorted. */
export function sequentAtoms(left: Struct, right: Formula): string[] {
  const out = new Set<string>(atoms(right));
  const go = (s: Struct): void => {
    if (s.kind === 'leaf') atoms(s.f).forEach((a) => out.add(a));
    else s.args.forEach(go);
  };
  go(left);
  return [...out].sort();
}

/** A point that forces `left` but not `right` under `val` (the sequent fails in the model). */
export function refutingPoint(
  fr: TernaryFrame,
  val: Valuation,
  syn: TernarySyntax,
  left: Struct,
  right: Formula,
): number | undefined {
  const l = evalStruct(fr, val, syn, left);
  const r = evalFormula(fr, val, syn, right);
  for (let x = 0; x < fr.n; x++) if (on(l, x) && !on(r, x)) return x;
  return undefined;
}

export type FrameRefutation =
  | { readonly kind: 'found'; readonly valuation: Valuation; readonly point: number }
  | { readonly kind: 'none' }
  /** More than `maxValuations` valuations: nothing can be said. */
  | { readonly kind: 'truncated' };

/** Looks for a valuation (atoms to upsets) and a point refuting `left ⇒ right` on the frame. */
export function refuteOnFrame(
  fr: TernaryFrame,
  syn: TernarySyntax,
  left: Struct,
  right: Formula,
  maxValuations = 20_000,
): FrameRefutation {
  const names = sequentAtoms(left, right);
  const ups = upsets(fr);
  const total = Math.pow(ups.length, names.length);
  const digits: number[] = names.map(() => 0);
  const limit = Math.min(total, maxValuations);
  for (let k = 0; k < limit; k++) {
    const val: Valuation = new Map(
      names.map((a, i) => [a, ups[digits[i] ?? 0] ?? []] as const),
    );
    const point = refutingPoint(fr, val, syn, left, right);
    if (point !== undefined) return { kind: 'found', valuation: val, point };
    for (let i = 0; i < digits.length; i++) {
      digits[i] = (digits[i] ?? 0) + 1;
      if ((digits[i] ?? 0) < ups.length) break;
      digits[i] = 0;
    }
  }
  return limit < total ? { kind: 'truncated' } : { kind: 'none' };
}

// ------------------------------------------------------------------ conditions of structural rules (Def. 11.17)

/** The shape SR(X) of a structure of a rule, with variables numbered. */
export type SR =
  | { readonly kind: 'var'; readonly i: number }
  | { readonly kind: 'unit' }
  | { readonly kind: 'and'; readonly args: readonly SR[] }
  | { readonly kind: 'seq'; readonly a: SR; readonly b: SR };

/** The condition `∀x, x1..xn (SR(R) → SR(L))` of the rule `L ⇐ R`. */
export type StructCondition = {
  readonly ruleId: string;
  readonly vars: readonly string[];
  /** SR of the structure of the conclusion (the `R` of the rule `L ⇐ R`). */
  readonly antecedent: SR;
  /** SR of the structure of the premise (the `L`). */
  readonly consequent: SR;
};

function toSR(p: StructPat, syn: TernarySyntax, vars: string[], fail: (m: string) => never): SR {
  const v = (name: string): SR => {
    let i = vars.indexOf(name);
    if (i < 0) i = vars.push(name) - 1;
    return { kind: 'var', i };
  };
  switch (p.kind) {
    case 'sleaf':
      return p.pat.kind === 'fvar' ? v(p.pat.name) : fail('a concrete formula inside a structural rule');
    case 'svar':
      return v(p.name);
    case 'ctx':
      return fail('a nested context');
    case 'snode': {
      if (p.rest !== undefined) return fail('a rest variable in a structure (not supported)');
      const args = p.args.map((a) => toSR(a, syn, vars, fail));
      if (p.op === syn.unit && args.length === 0) return { kind: 'unit' };
      if (p.op === syn.comma && args.length >= 1) return { kind: 'and', args };
      const [a, b] = args;
      if (p.op === syn.seq && args.length === 2 && a !== undefined && b !== undefined)
        return { kind: 'seq', a, b };
      return fail(`the operator '${p.op}' (${args.length} argument(s))`);
    }
  }
}

/**
 * The frame condition of a structural rule written `Y⟦L⟧ ⇒ A / Y⟦R⟧ ⇒ A` (or, without context,
 * `L ⇒ A / R ⇒ A`). Throws `TernaryError` if the rule has another shape.
 */
export function ruleCondition(rule: RuleSchema, syn: TernarySyntax): StructCondition {
  const fail = (m: string): never => {
    throw new TernaryError(`Rule '${rule.id}': ${m}`);
  };
  const prem = rule.premises[0];
  if (rule.premises.length !== 1 || prem === undefined || prem.fmt !== 'struct')
    return fail('a structural rule of bunches has exactly one premise, a structure sequent');
  const concl = rule.conclusion;
  if (concl.fmt !== 'struct') return fail('the conclusion is not a structure sequent');
  if (JSON.stringify(prem.right) !== JSON.stringify(concl.right))
    return fail('premise and conclusion have different succedents');
  let lp: StructPat;
  let rp: StructPat;
  if (prem.left.kind === 'ctx' && concl.left.kind === 'ctx') {
    if (prem.left.name !== concl.left.name) return fail('different context variables');
    lp = prem.left.fill;
    rp = concl.left.fill;
  } else if (prem.left.kind !== 'ctx' && concl.left.kind !== 'ctx') {
    lp = prem.left;
    rp = concl.left;
  } else return fail('only one side has a context');
  const vars: string[] = [];
  const consequent = toSR(lp, syn, vars, fail);
  const antecedent = toSR(rp, syn, vars, fail);
  return { ruleId: rule.id, vars, antecedent, consequent };
}

/**
 * The conditions of the structural rules of a logic. Identity and Cut rules impose none (Thm.
 * 11.20 handles them for every frame); every other structural rule must have the shape of
 * `ruleCondition` or the call throws.
 */
export function structuralConditions(
  rules: readonly RuleSchema[],
  syn: TernarySyntax,
): StructCondition[] {
  return rules
    .filter(
      (r) =>
        r.role === 'structural' && r.structural?.kind !== 'identity' && r.structural?.kind !== 'cut',
    )
    .map((r) => ruleCondition(r, syn));
}

type Rel = (x: number, y: number, z: number) => boolean;

function evalSR(
  sr: SR,
  x: number,
  env: readonly number[],
  n: number,
  leq: readonly (readonly boolean[])[],
  t: readonly boolean[],
  rel: Rel,
): boolean {
  switch (sr.kind) {
    case 'var':
      return on(leq[env[sr.i] ?? 0] ?? [], x);
    case 'unit':
      return on(t, x);
    case 'and':
      return sr.args.every((a) => evalSR(a, x, env, n, leq, t, rel));
    case 'seq':
      for (let y = 0; y < n; y++)
        for (let z = 0; z < n; z++)
          if (
            rel(y, z, x) &&
            evalSR(sr.a, y, env, n, leq, t, rel) &&
            evalSR(sr.b, z, env, n, leq, t, rel)
          )
            return true;
      return false;
  }
}

/**
 * Is there a point x and an assignment with SR(antecedent) true under `relAnt` and SR(consequent)
 * false under `relCons`? With `relAnt = relCons = R` this is the failure of the condition; with
 * `relAnt` the triples already in and `relCons` those not yet excluded it is a certain failure
 * of every completion (SR is monotone in R), used to prune the search.
 */
export function conditionFails(
  n: number,
  leq: readonly (readonly boolean[])[],
  t: readonly boolean[],
  c: StructCondition,
  relAnt: Rel,
  relCons: Rel,
): boolean {
  const env: number[] = c.vars.map(() => 0);
  const go = (k: number, x: number): boolean => {
    if (k === env.length)
      return (
        evalSR(c.antecedent, x, env, n, leq, t, relAnt) &&
        !evalSR(c.consequent, x, env, n, leq, t, relCons)
      );
    for (let p = 0; p < n; p++) {
      env[k] = p;
      if (go(k + 1, x)) return true;
    }
    return false;
  };
  for (let x = 0; x < n; x++) if (go(0, x)) return true;
  return false;
}

/** The ids of the rules whose condition the frame violates (empty: the frame is fit, Def. 11.19). */
export function violatedRules(fr: TernaryFrame, conds: readonly StructCondition[]): string[] {
  const rel: Rel = (x, y, z) => on(fr.rel, relIndex(fr.n, x, y, z));
  return conds.filter((c) => conditionFails(fr.n, fr.leq, fr.t, c, rel, rel)).map((c) => c.ruleId);
}

export const isFit = (fr: TernaryFrame, conds: readonly StructCondition[]): boolean =>
  violatedRules(fr, conds).length === 0;
