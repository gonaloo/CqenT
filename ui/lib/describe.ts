// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Plain-data descriptions of semantic results and of logics, shared by the interface and the
// compute worker (no React here, nothing that cannot be cloned between threads).

import type { CompiledLogic } from '../../core/definitions/types';
import { LevelError, atLevel, objectLevel } from '../../core/meta/levels';
import { ATOM_WARNING_THRESHOLD, check } from '../../core/meta/validity';
import type { CounterModel } from '../../core/search/compare';
import type { TernaryCounter } from '../../core/search/frame-search';
import type { PrefKind } from '../../core/semantics/preferential';
import { app, atom, cst, nameTerm, pred, quoteTerm } from '../../core/syntax/formula';
import type { Formula, Term } from '../../core/syntax/formula';
import { depth as depthOf } from '../../core/syntax/formulas';
import { printFormula } from '../../core/syntax/print';
import type { Signature } from '../../core/syntax/signature';
import { KripkeError, refuteKripke } from '../../core/semantics/kripke';
import type { KripkeModel } from '../../core/semantics/kripke';
import { refuteByFold } from '../../core/semantics/fold-reading';
import type { Matrix } from '../../core/semantics/matrix';
import { checkSequentSem } from '../../core/semantics/sequent-sem';
import { stdLeaves } from '../../core/semantics/standard';
import type { Counterexample, SemLogic, Valuation } from '../../core/semantics/standard';
import { SemanticsError } from '../../core/semantics/validity0';
import { objectAtomsSafe } from './atoms';
import type { Sequent } from '../../core/sequents/types';

// ------------------------------------------------------------------ counter-models

/** A counter-model, ready to print (the words are put by the interface, in its language). */
export type ModelView =
  | { readonly kind: 'valuation'; readonly text: string }
  | { readonly kind: 'global'; readonly text: string }
  | { readonly kind: 'global2'; readonly premises: readonly number[] }
  | { readonly kind: 'absGlobal'; readonly sets: readonly string[]; readonly text?: string }
  /** A counter-instance of a schema (global-substitutional validity): the instance and its valuation. */
  | { readonly kind: 'instance'; readonly instance: string; readonly text?: string }
  /**
   * A ternary-frame countermodel of a bunch sequent (P5.4d): the sequent is not derivable, by
   * soundness (Res99 Thm. 11.20). Points, order pairs `a ⊑ b`, triples `R(x, y, z)`, the truth set
   * T, the valuation of each atom and the refuting point.
   */
  | {
      readonly kind: 'ternary';
      readonly points: readonly string[];
      readonly order: readonly string[];
      readonly triples: readonly string[];
      readonly t: readonly string[];
      readonly valuation: readonly string[];
      readonly point: string;
      readonly frameId: string;
    }
  /**
   * A finite first-order countermodel (refuter only). `domain`: the elements; `functions`:
   * `a = 0`, `f(0) = 1`; `predicates`: `P = {0}`, `R = {(0, 1)}`, `p = 1` with two values, else
   * one entry per tuple (`P(0) = ½`); `assignment`: the free variables (`x = 0`).
   */
  | {
      readonly kind: 'fo';
      readonly domain: readonly string[];
      readonly functions: readonly string[];
      readonly predicates: readonly string[];
      readonly assignment: readonly string[];
    }
  /**
   * No finite countermodel with |D| ≤ `upTo` (it proves nothing); `exhausted`: the cap on the
   * number of structures stopped the search before the largest domain of the logic.
   */
  | { readonly kind: 'fo-bound'; readonly upTo: number; readonly exhausted: boolean }
  /**
   * A KLM model: states `s1…`, each labelled with worlds (`p=1, q=0`), and the pairs `s1 ≺ s2`
   * (the first state is preferred). `modelKind` is the class of the model.
   */
  | {
      readonly kind: 'preferential';
      readonly modelKind: PrefKind;
      readonly states: readonly { readonly name: string; readonly worlds: readonly string[] }[];
      readonly order: readonly string[];
    }
  /** System M: a world (`p=1, q=0`) where the antecedent holds and the consequent does not. */
  | { readonly kind: 'klm-monotone'; readonly valuation: string }
  /** The space of valuations is empty: shown as «vacuous», never as valid (R3 point 8). */
  | { readonly kind: 'vacuous' }
  /** A Kripke countermodel (not certified, V35): worlds numbered from 1, the relation and the true atoms as text. */
  | {
      readonly kind: 'kripke';
      readonly worlds: number;
      readonly world: number;
      readonly rel: string;
      readonly val: string;
    };

/** A Kripke countermodel ready to print: `world` is the 0-based index of the refuting world. */
export function kripkeView(model: KripkeModel, world: number): ModelView {
  const pairs: string[] = [];
  model.rel.forEach((row, a) =>
    row.forEach((r, b) => {
      if (r) pairs.push(`${a + 1}→${b + 1}`);
    }),
  );
  const val = [...model.val.entries()]
    .sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0))
    .map(([name, row]) => `${name}: {${row.flatMap((v, w) => (v ? [String(w + 1)] : [])).join(',')}}`);
  return {
    kind: 'kripke',
    worlds: model.worlds,
    world: world + 1,
    rel: pairs.length === 0 ? '∅' : pairs.join(', '),
    val: val.length === 0 ? '∅' : val.join('; '),
  };
}

/** The view of a ternary counter-model (plain strings; the words are put by the interface). */
export function ternaryView(c: TernaryCounter): ModelView {
  return {
    kind: 'ternary',
    points: c.frame.points,
    order: (c.frame.order ?? []).map(([a, b]) => `${a} ⊑ ${b}`),
    triples: c.frame.r.map(([x, y, z]) => `R(${x}, ${y}, ${z})`),
    t: c.frame.t,
    valuation: Object.entries(c.valuation).map(([a, ps]) => `${a} = {${ps.join(', ')}}`),
    point: c.point,
    frameId: c.frameId,
  };
}

type FOCounter = Extract<CounterModel, { kind: 'fo' }>;

function foView(c: FOCounter): ModelView {
  const { size } = c.model;
  // the arguments of each cell of a row-major table of arity n
  const cells = (arities: ReadonlyMap<string, number>, name: string, table: readonly number[]) => {
    const n = arities.get(name) ?? 0;
    return table.map((_, i) =>
      Array.from({ length: n }, (__, j) => Math.floor(i / size ** (n - 1 - j)) % size),
    );
  };
  const call = (name: string, args: readonly number[]): string =>
    args.length === 0 ? name : `${name}(${args.join(', ')})`;
  const byName = <T>(m: ReadonlyMap<string, T>): [string, T][] =>
    [...m].sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0));
  const functions = byName(c.model.funs).flatMap(([name, table]) =>
    cells(c.symbols.funs, name, table).map((args, i) => `${call(name, args)} = ${table[i] ?? '?'}`),
  );
  const classical = c.domain.length === 2;
  const predicates = byName(c.model.preds).flatMap(([name, table]) => {
    const at = cells(c.symbols.preds, name, table);
    if (classical && (at[0]?.length ?? 0) > 0) {
      const ext = at
        .filter((_, i) => table[i] === 1)
        .map((args) => (args.length === 1 ? String(args[0]) : `(${args.join(', ')})`));
      return [`${name} = {${ext.join(', ')}}`];
    }
    return at.map((args, i) => `${call(name, args)} = ${c.domain[table[i] ?? -1] ?? '?'}`);
  });
  return {
    kind: 'fo',
    domain: Array.from({ length: size }, (_, d) => String(d)),
    functions,
    predicates,
    assignment: [...c.assignment].map(([v, d]) => `${v} = ${d}`),
  };
}

/** A world over the atoms of a KLM model: atom `i` is true iff bit `i` of `w` is set. */
const worldText = (atoms: readonly string[], w: number): string =>
  atoms.length === 0 ? '∅' : atoms.map((a, i) => `${a}=${(w >> i) & 1}`).join(', ');

/** The view of a first-order or KLM countermodel. */
export function counterView(c: CounterModel): ModelView {
  switch (c.kind) {
    case 'fo':
      return foView(c);
    case 'preferential':
      return {
        kind: 'preferential',
        modelKind: c.modelKind,
        states: c.model.states.map((s, i) => ({
          name: `s${i + 1}`,
          worlds: s.worlds.map((w) => worldText(c.model.atoms, w)),
        })),
        order: c.model.prec.map(([s, t]) => `s${s + 1} ≺ s${t + 1}`),
      };
    case 'klm-monotone': {
      const entries = [...c.valuation].map(([a, v]) => `${a}=${v ? 1 : 0}`);
      return { kind: 'klm-monotone', valuation: entries.length === 0 ? '∅' : entries.join(', ') };
    }
  }
}

/**
 * The formula behind the key of a compound entry of a valuation (the `formulaKey` of the core:
 * `"p"` an atom, `#top` a constant, `neg("p")` an application), or null when `key` is not one.
 */
export function formulaOfKey(key: string): Formula | null {
  let i = 0;
  const fail = Symbol('fail');
  const term = (): Term | typeof fail => {
    if (key.charAt(i) === '$' && key.charAt(i + 1) === '"') {
      let j = i + 2;
      while (j < key.length && key.charAt(j) !== '"') j += key.charAt(j) === '\\' ? 2 : 1;
      if (j >= key.length) return fail;
      try {
        const id: unknown = JSON.parse(key.slice(i + 1, j + 1));
        if (typeof id !== 'string') return fail;
        i = j + 1;
        return nameTerm(id);
      } catch {
        return fail;
      }
    }
    if (key.charAt(i) === '⌜') {
      i++;
      const body = go();
      if (body === fail || key.charAt(i) !== '⌝') return fail;
      i++;
      return quoteTerm(body);
    }
    return fail;
  };
  const go = (): Formula | typeof fail => {
    const c = key.charAt(i);
    if (c === '"') {
      let j = i + 1;
      while (j < key.length && key.charAt(j) !== '"') j += key.charAt(j) === '\\' ? 2 : 1;
      if (j >= key.length) return fail;
      try {
        const name: unknown = JSON.parse(key.slice(i, j + 1));
        if (typeof name !== 'string') return fail;
        i = j + 1;
        return atom(name);
      } catch {
        return fail;
      }
    }
    const word = /^[^(),"⌜⌝$]+/.exec(key.slice(i))?.[0];
    if (word === undefined) return fail;
    i += word.length;
    if (word.startsWith('#')) return word.length > 1 ? cst(word.slice(1)) : fail;
    if (key.charAt(i) !== '(') return fail;
    i++;
    if (word.startsWith('@')) {
      // a predicate formula: its arguments are names (`$"id"`) or quotations (`⌜…⌝`)
      const targs: Term[] = [];
      for (;;) {
        const t = term();
        if (t === fail) return fail;
        targs.push(t);
        const sep = key.charAt(i++);
        if (sep === ')') return word.length > 1 ? pred(word.slice(1), ...targs) : fail;
        if (sep !== ',') return fail;
      }
    }
    const args: Formula[] = [];
    for (;;) {
      const a = go();
      if (a === fail) return fail;
      args.push(a);
      const sep = key.charAt(i++);
      if (sep === ')') return app(word, ...args);
      if (sep !== ',') return fail;
    }
  };
  const f = go();
  return f === fail || i !== key.length ? null : f;
}

/** An entry of a valuation: a plain name is an atom; anything else is the key of a compound formula. */
const isAtomEntry = (name: string): boolean => /^[^(),"#]+$/.test(name);

/** The text of one entry of a valuation and the depth of its formula (for ordering). */
function entryText(name: string, sig: Signature | undefined): { text: string; depth: number } {
  if (sig === undefined || isAtomEntry(name)) return { text: name, depth: 0 };
  const f = formulaOfKey(name);
  if (f === null) return { text: name, depth: 0 };
  try {
    return { text: printFormula(f, sig, 'unicode'), depth: depthOf(f) };
  } catch {
    return { text: name, depth: 0 };
  }
}

/**
 * `p=½, q=0`. A valuation over the subformulas (the legal valuations of a non-deterministic
 * matrix) also has an entry per compound formula, written as that formula: `p=½, ¬p=1`. The
 * atoms come first. Without `sig` the compound entries keep their raw key.
 */
export function printValuation(
  v: Valuation,
  domain: readonly string[],
  sig?: Signature,
): string {
  const entries = [...v.keys()].sort().map((n) => ({
    compound: !isAtomEntry(n),
    ...entryText(n, sig),
    value: domain[v.get(n) ?? 0] ?? '?',
  }));
  if (entries.length === 0) return '∅';
  const atoms = entries.filter((e) => !e.compound);
  // the subformulas from the inside out: shallow ones first, then by their text
  const rest = entries
    .filter((e) => e.compound)
    .sort((a, b) => a.depth - b.depth || (a.text < b.text ? -1 : a.text > b.text ? 1 : 0));
  return [...atoms, ...rest].map((e) => `${e.text}=${e.value}`).join(', ');
}

export function modelView(
  ce: Counterexample,
  domain: readonly string[],
  sig?: Signature,
): ModelView {
  switch (ce.kind) {
    case 'valuation':
      return { kind: 'valuation', text: printValuation(ce.v, domain, sig) };
    case 'global':
      return { kind: 'global', text: printValuation(ce.v, domain, sig) };
    case 'global2':
      return { kind: 'global2', premises: ce.invalidPremises };
    case 'absGlobal':
      return {
        kind: 'absGlobal',
        sets: ce.set.map((v) => printValuation(v, domain, sig)),
        ...(ce.v !== undefined ? { text: printValuation(ce.v, domain, sig) } : {}),
      };
    case 'vacuous':
      return { kind: 'vacuous' };
  }
}

/**
 * The semantics of the logic can only refute (V19, V20): it is a sound reading, not the semantics of
 * the source, so «no counter-model» proves nothing and it is never shown as «valid».
 */
export function refuteOnlyOf(l: CompiledLogic): boolean {
  if (l.sem !== undefined) return l.sem.soundOnly === true;
  if (l.fold !== undefined) return l.fold.soundOnly;
  // the refuters of Kripke models (V35), of first order and of KLM never prove validity
  return l.kripke !== undefined || l.fo !== undefined || l.preferential !== undefined;
}

/** The matrix whose values appear in the counter-models of a compiled logic. */
export function matrixOf(l: CompiledLogic): Matrix | undefined {
  if (l.sem !== undefined) return stdLeaves(firstStd(l.sem))[0]?.matrix;
  if (l.seqSem !== undefined) return l.seqSem.matrix;
  return l.fold?.matrix;
}

function firstStd(sem: SemLogic): Parameters<typeof stdLeaves>[0] {
  return sem.std.kind === 'omega' ? sem.std.at(1) : sem.std;
}

/** Domain of a semantic logic at the level of an object. */
export function domainAt(sem: SemLogic, obj: Sequent): readonly string[] {
  try {
    return stdLeaves(atLevel(sem.std, objectLevel(obj)))[0]?.matrix.domain ?? [];
  } catch {
    return stdLeaves(firstStd(sem))[0]?.matrix.domain ?? [];
  }
}

// ------------------------------------------------------------------ semantic verdict of a goal

/** What the semantics of a logic says about a goal (shown apart from the proof state). */
export type SemanticView =
  | { readonly kind: 'none' }
  /** `citation`: the semantics is exact because of a cited definition or theorem (fold readings). */
  | { readonly kind: 'valid'; readonly citation?: string }
  | { readonly kind: 'invalid'; readonly model: ModelView; readonly refuteOnly: boolean }
  /** No valuation satisfies the constraints of the truth predicate: neither valid nor invalid. */
  | { readonly kind: 'vacuous' }
  /** A semantics that only refutes found no counter-model: that does not make the goal valid. */
  | { readonly kind: 'noCounter' }
  | { readonly kind: 'skipped'; readonly atoms: number };

/**
 * The semantic verdict of `goal` in logic `l`. Only semantics can give counter-models here.
 * A sound-only semantics (a fold reading such as Ł3 of Pao02, or a `standard` marked `sound_only`)
 * never says «valid»: a counter-model it finds is labelled `refuteOnly`; not finding one is
 * `noCounter` for a `standard` semantics and nothing at all for a fold reading. An exact fold reading says «valid» together with the citation that makes it exact.
 */
export function semanticView(l: CompiledLogic, goal: Sequent): SemanticView {
  try {
    if (l.sem !== undefined && (goal.fmt === 'two' || goal.fmt === 'meta')) {
      const n = objectAtomsSafe(goal);
      if (n > ATOM_WARNING_THRESHOLD) return { kind: 'skipped', atoms: n };
      const v = check(l.sem, goal);
      const soundOnly = l.sem.soundOnly === true;
      if (v.valid) return soundOnly ? { kind: 'noCounter' } : { kind: 'valid' };
      if (v.counterexample.kind === 'vacuous') return { kind: 'vacuous' };
      return {
        kind: 'invalid',
        model: modelView(v.counterexample, domainAt(l.sem, goal), l.calculus.signature),
        refuteOnly: soundOnly,
      };
    }
    if (l.seqSem !== undefined && (goal.fmt === 'three' || goal.fmt === 'labelled')) {
      const v = checkSequentSem(l.seqSem, goal, l.calculus.signature);
      if (!v.valid && v.counterexample.kind === 'vacuous') return { kind: 'vacuous' };
      return v.valid
        ? { kind: 'valid' }
        : {
            kind: 'invalid',
            model: modelView(v.counterexample, l.seqSem.matrix.domain, l.calculus.signature),
            refuteOnly: false,
          };
    }
    if (l.kripke !== undefined && goal.fmt === 'two') {
      const r = refuteKripke(l.kripke, goal, l.calculus.signature);
      // not finding a model is not validity: the refuter is an aid and never says «valid»
      return r === null
        ? { kind: 'noCounter' }
        : { kind: 'invalid', model: kripkeView(r.model, r.world), refuteOnly: true };
    }
    if (l.fold !== undefined && goal.fmt === 'two') {
      const r = refuteByFold(l.fold, goal);
      if (r.refuted) {
        return {
          kind: 'invalid',
          model: modelView({ kind: 'valuation', v: r.v }, l.fold.matrix.domain, l.calculus.signature),
          refuteOnly: l.fold.soundOnly,
        };
      }
      // an empty space of valuations is «vacuous»: it is shown as such, never as valid
      if (r.vacuous === true) return { kind: 'vacuous' };
      // a sound-only reading that finds no counter-model has nothing to say (v1 behaviour)
      const src = l.fold.soundOnly ? undefined : l.fold.semanticSource;
      return src === undefined
        ? { kind: 'none' }
        : { kind: 'valid', citation: `${src.ref}, ${src.where}` };
    }
  } catch (e) {
    if (e instanceof KripkeError) {
      return e.reason === 'too-many-atoms'
        ? { kind: 'skipped', atoms: objectAtomsSafe(goal) }
        : { kind: 'none' };
    }
    if (e instanceof SemanticsError || e instanceof LevelError) return { kind: 'none' };
    throw e;
  }
  return { kind: 'none' };
}

// ------------------------------------------------------------------ logics

export type Group =
  'classical' | 'intuitionistic' | 'substructural' | 'metainferential' | 'calculi' | 'other';
export const GROUP_ORDER: readonly Group[] = [
  'classical',
  'intuitionistic',
  'substructural',
  'metainferential',
  'calculi',
  'other',
];

/** The group of a logic in the selectors, from its tags. */
export function groupOf(tags: readonly string[]): Group {
  if (tags.includes('calculus')) return 'calculi';
  if (tags.includes('substructural')) return 'substructural';
  if (tags.includes('intuitionistic')) return 'intuitionistic';
  if (tags.includes('classical')) return 'classical';
  if (tags.includes('kleene') || tags.includes('metainferential')) return 'metainferential';
  return 'other';
}
