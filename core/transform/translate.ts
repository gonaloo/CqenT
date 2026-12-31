// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Translations between levels and towards CLL (docs/fichas/traducciones.md):
//  - Girard's mutual maps tau+ / tau- of LK into CLL (TB25 Defs. 5.2.6-5.2.7, Thm. 5.2.8);
//  - the sequent -> formula fold of TB25 Def. 3.4.2 (using ¬⋀Γ);
//  - `lower`, the descent from level n to n-1 (BPS20 Def. 3.7 / Lemma 4.15);
//  - `low` of CTL22 Def. 2 (right-nested, constants for empty sides).
// Pure functions over concrete syntax. Connective ids follow logics/connectives.yaml.

import { meta, one, two } from '../sequents/construct';
import type { ContextKind, Sequent } from '../sequents/types';
import { app, cst } from '../syntax/formula';
import type { Formula } from '../syntax/formula';
import { dualize } from '../syntax/formulas';
import type { Signature } from '../syntax/signature';

export class TranslateError extends Error {}

// ------------------------------------------------------------------ Girard (TB25 Def. 5.2.6)

/**
 * `printed`: the glyphs exactly as the source prints them (additive `∨` in tau+(φ→ψ), `⅋` in
 * tau-(φ∨ψ)); `swapped`: those two glyphs exchanged (doubt D2 of the sheet; see
 * docs/errata-gentzen.md for the one that the Thm. 5.2.8 test selects).
 */
export type GirardVariant = 'printed' | 'swapped';

const lneg = (a: Formula): Formula => app('lneg', a);
const bang = (a: Formula): Formula => app('bang', a);
const whynot = (a: Formula): Formula => app('whynot', a);

/** Definition 5.2.6 over LK formulas (neg, and, or, imp); atoms are fixed by both maps. */
export function girard(
  f: Formula,
  sign: '+' | '-',
  variant: GirardVariant = 'printed',
): Formula {
  const pos = (g: Formula): Formula => girard(g, '+', variant);
  const neg = (g: Formula): Formula => girard(g, '-', variant);
  if (f.kind === 'atom') return f;
  if (f.kind !== 'app') throw new TranslateError(`Girard translation: unsupported formula (${f.kind})`);
  const [a, b] = f.args;
  switch (f.op) {
    case 'neg':
      if (a === undefined) break;
      return sign === '+' ? lneg(neg(a)) : lneg(pos(a));
    case 'and':
      if (a === undefined || b === undefined) break;
      return sign === '+'
        ? app('with', whynot(pos(a)), whynot(pos(b)))
        : app('with', neg(a), neg(b));
    case 'or':
      if (a === undefined || b === undefined) break;
      if (sign === '+') return app('par', pos(a), pos(b));
      return app(variant === 'printed' ? 'par' : 'plus', bang(neg(a)), bang(neg(b)));
    case 'imp':
      if (a === undefined || b === undefined) break;
      if (sign === '+') return app(variant === 'printed' ? 'plus' : 'par', lneg(neg(a)), pos(b));
      return app('plus', bang(lneg(pos(a))), bang(neg(b)));
  }
  throw new TranslateError(`Girard translation: unsupported connective '${f.op}'`);
}

/** Definition 5.2.8 on a sequent Γ ⇒ Δ of LK: the two-sided CLL sequent !τ⁻(Γ) ⇒ ?τ⁺(Δ). */
export function girardSequent(
  left: readonly Formula[],
  right: readonly Formula[],
  variant: GirardVariant = 'printed',
): { readonly left: readonly Formula[]; readonly right: readonly Formula[] } {
  return {
    left: left.map((g) => bang(girard(g, '-', variant))),
    right: right.map((d) => whynot(girard(d, '+', variant))),
  };
}

/** Negation normal form: every `lneg` over a compound is pushed in with `dualize` (needs `sig.duals`). */
export function linearNnf(f: Formula, sig: Signature): Formula {
  if (f.kind !== 'app') return f;
  if (f.op === 'lneg') {
    const [a] = f.args;
    if (a === undefined) throw new TranslateError('Malformed lneg');
    return dualize(linearNnf(a, sig), sig);
  }
  return app(f.op, ...f.args.map((x) => linearNnf(x, sig)));
}

/**
 * The one-sided form of Thm. 5.2.8: ⊢ (!τ⁻γ)^⊥ for each γ ∈ Γ, followed by ?τ⁺δ for each δ ∈ Δ,
 * in negation normal form (the shape of the project's one-sided `cll`).
 */
export function girardOneSided(
  left: readonly Formula[],
  right: readonly Formula[],
  sig: Signature,
  variant: GirardVariant = 'printed',
): Formula[] {
  const t = girardSequent(left, right, variant);
  return [
    ...t.left.map((g) => linearNnf(lneg(g), sig)),
    ...t.right.map((d) => linearNnf(d, sig)),
  ];
}

// ------------------------------------------------------------------ folds and `lower`

/** Right-nested conjunction (`⊤` for the empty list when `emptyTop`). */
function conj(fs: readonly Formula[]): Formula {
  const last = fs[fs.length - 1];
  if (last === undefined) return cst('top');
  return fs.slice(0, -1).reduceRight<Formula>((acc, g) => app('and', g, acc), last);
}

/** Right-nested disjunction (`⊥` for the empty list). */
function disj(fs: readonly Formula[]): Formula {
  const last = fs[fs.length - 1];
  if (last === undefined) return cst('bot');
  return fs.slice(0, -1).reduceRight<Formula>((acc, g) => app('or', g, acc), last);
}

/**
 * TB25 Def. 3.4.2 (also BPS20 Def. 3.7 with the `¬⋀Γ` reading of p. 103, erratum D4):
 * Γ,Δ ≠ ∅: ⋀Γ ⊃ ⋁Δ; Γ = ∅: ⋁Δ; Δ = ∅: ¬⋀Γ; both empty: ⊥.
 */
export function foldSequent(left: readonly Formula[], right: readonly Formula[]): Formula {
  if (left.length === 0 && right.length === 0) return cst('bot');
  if (left.length === 0) return disj(right);
  if (right.length === 0) return app('neg', conj(left));
  return app('imp', conj(left), disj(right));
}

/** CTL22 Def. 2, case n = 0: ⋀A ⊃ ⋁B, with ⊤ / ⊥ for the empty sides. */
export function foldSequentCTL22(left: readonly Formula[], right: readonly Formula[]): Formula {
  return app('imp', conj(left), disj(right));
}

/** `brt15`: the single-conclusion fold of BRT15 Def. 5 (`t(Δ ⊨ ψ) = ⋀Δ ⊃ ψ`, `t(⊨ ψ) = ψ`). */
export type LowerConvention = 'bps20' | 'ctl22' | 'brt15';

/** BRT15 Def. 5: one conclusion required; no antecedent leaves `ψ` alone. */
export function foldSequentBRT15(left: readonly Formula[], right: readonly Formula[]): Formula {
  const [psi, ...rest] = right;
  if (psi === undefined || rest.length > 0) {
    throw new TranslateError('BRT15 fold: exactly one conclusion is required');
  }
  return left.length === 0 ? psi : app('imp', conj(left), psi);
}

/**
 * One descent step. An inference between formulas becomes a formula (the fold of the chosen
 * convention); a meta-sequent of level n becomes one of level n-1 (a two-sided inference when
 * n = 1) with every element lowered. Formulas cannot be lowered.
 */
export function lowerOnce(s: Sequent, conv: LowerConvention = 'bps20'): Formula | Sequent {
  const fold =
    conv === 'bps20' ? foldSequent : conv === 'ctl22' ? foldSequentCTL22 : foldSequentBRT15;
  if (s.fmt === 'two') return fold(s.left, s.right);
  if (s.fmt !== 'meta') throw new TranslateError(`lower: unsupported format '${s.fmt}'`);
  if (s.anti) throw new TranslateError('lower: anti-sequents are not covered');
  const down = (x: Sequent): Formula | Sequent => lowerOnce(x, conv);
  const ps = s.premises.map(down);
  const cs = s.conclusions.map(down);
  if (s.level === 1) {
    const fs = (xs: (Formula | Sequent)[]): Formula[] =>
      xs.map((x) => {
        if ('fmt' in x) throw new TranslateError('lower: expected formulas at level 1');
        return x;
      });
    return two('set', fs(ps), fs(cs));
  }
  const ss = (xs: (Formula | Sequent)[]): Sequent[] =>
    xs.map((x) => {
      if (!('fmt' in x)) throw new TranslateError('lower: expected sequents above level 1');
      return x;
    });
  return meta(s.level - 1, false, ss(ps), ss(cs));
}

/** `lowerⁿ`: `times` descents (CTL22 p. 1432); throws if the object has too few levels. */
export function lowerTimes(
  s: Sequent,
  times: number,
  conv: LowerConvention = 'bps20',
): Formula | Sequent {
  let cur: Formula | Sequent = s;
  for (let i = 0; i < times; i++) {
    if (!('fmt' in cur)) throw new TranslateError('lower: cannot descend below formulas');
    cur = lowerOnce(cur, conv);
  }
  return cur;
}

/** Depth of a sequent in the sense of `infDepth`: inference between formulas = 1, meta level n = n + 1. */
export function sequentDepth(s: Sequent): number {
  return s.fmt === 'meta' ? s.level + 1 : 1;
}

/**
 * BPS20 Lemma 4.15 / Thm. 4.16: to decide `L_{j+1}` validity of `Γ ⇒ₙ A` by LP validity, apply
 * `lower` j+1 times; requires n ≥ j+1 (the result is then a level-(n-j-1) inference, never a
 * formula). With n < j+1 the paraphrase of the source fails (MET-23-10).
 */
export function lowerToL0(s: Sequent, j: number, conv: LowerConvention = 'bps20'): Sequent {
  const n = sequentDepth(s) - 1;
  if (n < j + 1) throw new TranslateError(`lower: needs n >= j+1 (n=${n}, j=${j})`);
  const r = lowerTimes(s, j + 1, conv);
  if ('fmt' in r) return r;
  throw new TranslateError('lower: unexpected formula');
}

// ------------------------------------------------------------------ translations as data (V29)

/**
 * The image of a connective in a map clause: `op(t, ...)`, a constant `id`, the argument `#i`
 * untouched, or the argument `#i` sent through a map `m#i` (maps may be mutually recursive).
 */
export type Term =
  | { readonly t: 'op'; readonly op: string; readonly args: readonly Term[] }
  | { readonly t: 'const'; readonly id: string }
  | { readonly t: 'arg'; readonly i: number }
  | { readonly t: 'map'; readonly map: string; readonly i: number };

/** Parse the text of an image (`with(whynot(pos#0), neg#1)`); `TranslateError` if malformed. */
export function parseTerm(text: string): Term {
  let pos = 0;
  const fail = (msg: string): never => {
    throw new TranslateError(`Bad translation term '${text}': ${msg} (at ${pos})`);
  };
  const skip = (): void => {
    while (text[pos] === ' ') pos++;
  };
  const ident = (): string => {
    const m = /^[A-Za-z_][A-Za-z0-9_-]*/.exec(text.slice(pos));
    if (m === null) return fail('identifier expected');
    pos += m[0].length;
    return m[0];
  };
  const term = (): Term => {
    skip();
    if (text[pos] === '#') {
      pos++;
      return { t: 'arg', i: index() };
    }
    const id = ident();
    if (text[pos] === '#') {
      pos++;
      return { t: 'map', map: id, i: index() };
    }
    if (text[pos] !== '(') return { t: 'const', id };
    pos++;
    const args: Term[] = [];
    for (;;) {
      args.push(term());
      skip();
      if (text[pos] === ',') {
        pos++;
        continue;
      }
      if (text[pos] === ')') {
        pos++;
        break;
      }
      return fail("',' or ')' expected");
    }
    return { t: 'op', op: id, args };
  };
  const index = (): number => {
    const m = /^[0-9]+/.exec(text.slice(pos));
    if (m === null) return fail('argument index expected');
    pos += m[0].length;
    return Number(m[0]);
  };
  const t = term();
  skip();
  if (pos !== text.length) fail('unexpected trailing text');
  return t;
}

export type MapClause = { readonly map: string; readonly connective: string; readonly image: Term };
export type ConstClause = { readonly map: string; readonly constant: string; readonly image: Term };
export type SideSpec = { readonly map: string; readonly wrap?: string };

/** Mutually recursive formula maps of a source language into a target one, and how they act on sequents. */
export type MapsSpec = {
  readonly type: 'maps';
  readonly maps: readonly string[];
  readonly clauses: readonly MapClause[];
  readonly constants: readonly ConstClause[];
  /** `Γ ⇒ Δ` goes to `wrap(left.map(γ)) ⇒ wrap(right.map(δ))`; one-sided targets use `negation`. */
  readonly left: SideSpec;
  readonly right: SideSpec;
  readonly negation?: string;
};

/** Sequent-to-formula fold iterated `steps` times (a number, or `full` = down to a formula). */
export type DescentSpec = {
  readonly type: 'descent';
  readonly empty: 'negate' | 'constants' | 'single';
  readonly steps: number | 'full';
};

/** DARMD Def. 18: an inference becomes the metainference `⇒ ⋀Γ  /  ⇒ ⋁Δ`. */
export type CorrelateSpec = { readonly type: 'correlate' };

export type TranslationSpec = MapsSpec | DescentSpec | CorrelateSpec;

/** Where the image lives: a two-sided or one-sided sequent of the target calculus. */
export type TranslationTarget = {
  readonly fmt: 'two' | 'one';
  readonly ctx: ContextKind;
  readonly sig: Signature;
};

function evalTerm(spec: MapsSpec, t: Term, args: readonly Formula[]): Formula {
  const arg = (i: number): Formula => {
    const a = args[i];
    if (a === undefined) throw new TranslateError(`Translation: argument #${i} missing`);
    return a;
  };
  switch (t.t) {
    case 'const':
      return cst(t.id);
    case 'arg':
      return arg(t.i);
    case 'map':
      return applyMap(spec, t.map, arg(t.i));
    case 'op':
      return app(t.op, ...t.args.map((x) => evalTerm(spec, x, args)));
  }
}

/** The map `name` of a `maps` translation on a formula; atoms are fixed. */
export function applyMap(spec: MapsSpec, name: string, f: Formula): Formula {
  if (f.kind === 'atom') return f;
  if (f.kind === 'const') {
    const c = spec.constants.find((x) => x.map === name && x.constant === f.id);
    if (c === undefined) throw new TranslateError(`Translation: no image for the constant '${f.id}'`);
    return evalTerm(spec, c.image, []);
  }
  if (f.kind !== 'app') throw new TranslateError(`Translation: unsupported formula (${f.kind})`);
  const c = spec.clauses.find((x) => x.map === name && x.connective === f.op);
  if (c === undefined) throw new TranslateError(`Translation: no clause for '${f.op}' in map '${name}'`);
  return evalTerm(spec, c.image, f.args);
}

function mapsSequent(spec: MapsSpec, obj: Sequent, target: TranslationTarget | undefined): Sequent {
  if (obj.fmt !== 'two') throw new TranslateError(`Translation: expected a two-sided inference, got '${obj.fmt}'`);
  if (target === undefined) throw new TranslateError('Translation: a `maps` translation needs a target');
  const wrap = (w: string | undefined, f: Formula): Formula => (w === undefined ? f : app(w, f));
  const l = obj.left.map((g) => wrap(spec.left.wrap, applyMap(spec, spec.left.map, g)));
  const r = obj.right.map((d) => wrap(spec.right.wrap, applyMap(spec, spec.right.map, d)));
  if (target.fmt === 'two') return two(target.ctx, l, r);
  if (spec.negation === undefined) throw new TranslateError('Translation: a one-sided target needs `negation`');
  const neg = spec.negation;
  return one(target.ctx, [...l.map((g) => linearNnf(app(neg, g), target.sig)), ...r.map((d) => linearNnf(d, target.sig))]);
}

const CONV: Readonly<Record<DescentSpec['empty'], LowerConvention>> = {
  negate: 'bps20',
  constants: 'ctl22',
  single: 'brt15',
};

/**
 * Apply a translation to an object. A descent returns a formula as the inference `⇒ φ`; `times`
 * overrides the number of steps (BPS20 Thm. 4.16 uses j+1 of them). Throws `TranslateError`
 * when the object is outside the domain of the translation.
 */
export function applyTranslation(
  spec: TranslationSpec,
  obj: Sequent,
  target?: TranslationTarget,
  times?: number,
): Sequent {
  switch (spec.type) {
    case 'maps':
      return mapsSequent(spec, obj, target);
    case 'correlate': {
      if (obj.fmt !== 'two') throw new TranslateError(`Translation: expected an inference, got '${obj.fmt}'`);
      const concl = obj.right.length === 0 ? two('set', [], []) : two('set', [], [disj(obj.right)]);
      return meta(1, false, [two('set', [], [conj(obj.left)])], [concl]);
    }
    case 'descent': {
      const n = times ?? (spec.steps === 'full' ? sequentDepth(obj) : spec.steps);
      const r = lowerTimes(obj, n, CONV[spec.empty]);
      return 'fmt' in r ? r : two('set', [], [r]);
    }
  }
}
