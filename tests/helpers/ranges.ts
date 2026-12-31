// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Local ranges of a calculus over a finite pool of formulas [TB25 Defs. 3.3.9 and 4.2.6]: the trivaluations
// (assignments of 0, ½ or 1 to every formula of the pool, nothing else required) at which every instance of every
// rule of the calculus is locally xy-valid, for x/y = st or ts [TB25 Defs. 3.2.4-3.2.6, pp. 63, 107-108].
//
// Local validity is valuation by valuation, so the range is the set of valuations that satisfy each instance
// ("premises xy-satisfied imply conclusion xy-satisfied"). The instances use empty contexts: a context only adds
// the same formulas to premise and conclusion, and a valuation that violates an instance with contexts violates
// the one without them (the contexts are all tolerated / none is strict at that valuation). The formulas of the
// instances are the atoms of the pool in every position.

import { instantiate } from '../../core/rules/instantiate';
import type { Calculus, Item, RuleSchema, SequentPat, Subst } from '../../core/rules/types';
import type { Sequent } from '../../core/sequents/types';
import { legalValuations, valuationKey } from '../../core/semantics/nmatrix';
import type { Matrix } from '../../core/semantics/matrix';
import type { Formula, FormulaPat } from '../../core/syntax/formula';
import { formulaKey } from '../../core/syntax/formulas';
import { parseFormula } from '../../core/syntax/parse';
import { reg } from './registry';

export type Mode = 'st' | 'ts';

/** A valuation over the pool, as the values (0, 0.5, 1) in the order of the pool. */
export type Vec = readonly number[];

function patVars(p: FormulaPat, out: Set<string>): void {
  if (p.kind === 'fvar') out.add(p.name);
  else if (p.kind === 'app') p.args.forEach((a) => patVars(a, out));
  else if (p.kind === 'dual') patVars(p.arg, out);
}

function itemVars(items: readonly Item<FormulaPat>[], f: Set<string>, c: Set<string>): void {
  for (const it of items) {
    if (it.kind === 'cvar') c.add(it.name);
    else if (it.kind === 'one' || it.kind === 'copies') patVars(it.pat, f);
  }
}

/** Formula variables and context variables of a two-sided rule. */
function ruleVars(r: RuleSchema): { f: string[]; c: string[] } {
  const f = new Set<string>();
  const c = new Set<string>();
  const pats: SequentPat[] = [...r.premises.map((p) => (p.fmt === 'each' ? p.pat : p)), r.conclusion];
  for (const s of pats) {
    if (s.fmt !== 'two') throw new Error('two-sided rules only');
    itemVars(s.left, f, c);
    itemVars(s.right, f, c);
  }
  return { f: [...f], c: [...c] };
}

export type Instance = { readonly rule: string; readonly premises: readonly Sequent[]; readonly conclusion: Sequent };

/** Every instance of the rules of `calc` with formula variables over `atoms` and empty contexts. */
export function ruleInstances(calc: Calculus, atoms: readonly Formula[]): Instance[] {
  const out: Instance[] = [];
  for (const r of calc.rules.values()) {
    const { f, c } = ruleVars(r);
    const total = atoms.length ** f.length;
    for (let n = 0; n < total; n++) {
      const fm = new Map<string, Formula>();
      let k = n;
      for (const v of f) {
        fm.set(v, atoms[k % atoms.length] as Formula);
        k = Math.floor(k / atoms.length);
      }
      const subst: Subst = { f: fm, c: new Map(c.map((v) => [v, []])), l: new Map() };
      out.push({
        rule: r.id,
        premises: r.premises.map((p) => {
          if (p.fmt === 'each') throw new Error('variadic premise');
          return instantiate(p, subst, calc.signature, calc.format.ctx);
        }),
        conclusion: instantiate(r.conclusion, subst, calc.signature, calc.format.ctx),
      });
    }
  }
  return out;
}

/** xy-satisfaction of a two-sided sequent: st = (premises strict, conclusions tolerant), ts = the converse. */
export function satisfies(mode: Mode, s: Sequent, val: (f: Formula) => number): boolean {
  if (s.fmt !== 'two') throw new Error('two-sided sequent expected');
  if (mode === 'st') return s.left.some((g) => val(g) !== 1) || s.right.some((d) => val(d) !== 0);
  return s.left.some((g) => val(g) === 0) || s.right.some((d) => val(d) === 1);
}

const VALUES = [0, 0.5, 1] as const;

/** Parse the formulas of a pool with the signature of `calc`. */
export const poolOf = (calc: Calculus, texts: readonly string[]): Formula[] =>
  texts.map((t) => parseFormula(t, calc.signature));

/**
 * The local xy-range of `calc` in V³ restricted to the pool (a set of formulas closed under subformulas): the
 * valuations of the pool that make every instance of every rule locally xy-valid. Instances that mention a
 * formula outside the pool are skipped.
 */
export function localRange(calc: Calculus, mode: Mode, pool: readonly Formula[], atoms: readonly Formula[]): Set<string> {
  const index = new Map(pool.map((f, i) => [formulaKey(f), i]));
  const inPool = (s: Sequent): boolean =>
    s.fmt === 'two' && [...s.left, ...s.right].every((f) => index.has(formulaKey(f)));
  const instances = ruleInstances(calc, atoms).filter((i) => inPool(i.conclusion) && i.premises.every(inPool));
  const out = new Set<string>();
  const total = VALUES.length ** pool.length;
  for (let n = 0; n < total; n++) {
    const vec: number[] = [];
    let k = n;
    for (let i = 0; i < pool.length; i++) {
      vec.push(VALUES[k % 3] as number);
      k = Math.floor(k / 3);
    }
    const val = (f: Formula): number => vec[index.get(formulaKey(f)) as number] as number;
    const ok = instances.every(
      (i) => !i.premises.every((p) => satisfies(mode, p, val)) || satisfies(mode, i.conclusion, val),
    );
    if (ok) out.add(vec.join(','));
  }
  return out;
}

/** The valuations of the pool legal for `matrix` (V^SK, V^Sch, V^SSch restricted to the pool), as vectors. */
export function legalSet(matrix: Matrix, pool: readonly Formula[]): Set<string> {
  const out = new Set<string>();
  const num = (ix: number): number => Number((matrix.domain[ix] as string).replace('½', '0.5'));
  for (const v of legalValuations(matrix, pool)) {
    out.add(pool.map((f) => num(v.get(valuationKey(f)) as number)).join(','));
  }
  return out;
}

export const matrix = (id: string): Matrix => reg.matrix(id);

/** `lk-c`-like variants of a registered logic without the constants of `lk` (the language of TB25 has none). */
export function withoutConstants(id: string, as: string): Calculus {
  return reg.compileDoc({
    cqent: 1,
    kind: 'logic',
    id: as,
    extends: id,
    language: { connectives: ['neg', 'and', 'or', 'imp'], constants: [] },
  }).calculus;
}
