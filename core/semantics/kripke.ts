// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import type { Sequent } from '../sequents/types';
import type { Formula } from '../syntax/formula';
import { atoms, instFormulaPat } from '../syntax/formulas';
import type { Signature } from '../syntax/signature';

/**
 * Pure Kripke countermodel finder for normal modal logics (Wan98 Tables VII and VIII, p. 98, give
 * the frame conditions). It only REFUTES: finding no model within the bounds proves nothing, and
 * the result is an uncertified aid (V35, D6). Not part of the trusted kernel.
 */

export type FrameCond = 'reflexive' | 'transitive' | 'symmetric' | 'serial' | 'euclidean';

export type KripkeModel = {
  readonly worlds: number;
  /** rel[w][v] is true iff w R v. */
  readonly rel: readonly (readonly boolean[])[];
  /** Atom name -> truth value at each world. */
  readonly val: ReadonlyMap<string, readonly boolean[]>;
};

export type KripkeSpec = {
  /** Id of the necessity connective. */
  readonly box: string;
  /** Id of the possibility connective; absent when it is only an abbreviation of the signature. */
  readonly dia?: string;
  readonly frame: readonly FrameCond[];
  readonly maxWorlds: number;
  readonly maxAtoms: number;
};

/**
 * Raised when the search cannot be run: more atoms than `maxAtoms` (not the same as "no
 * model found", which returns null), a sequent format other than two-sided, or a connective that
 * has no classical-modal reading.
 */
export class KripkeError extends Error {
  constructor(
    message: string,
    readonly reason: 'too-many-atoms' | 'unsupported',
  ) {
    super(message);
    this.name = 'KripkeError';
  }
}

type Rel = readonly (readonly boolean[])[];

function frameOk(rel: Rel, n: number, conds: readonly FrameCond[]): boolean {
  const r = (a: number, b: number): boolean => rel[a]?.[b] === true;
  for (const c of conds) {
    for (let a = 0; a < n; a++) {
      if (c === 'reflexive' && !r(a, a)) return false;
      if (c === 'serial') {
        let any = false;
        for (let b = 0; b < n; b++) if (r(a, b)) any = true;
        if (!any) return false;
      }
      for (let b = 0; b < n; b++) {
        if (c === 'symmetric' && r(a, b) && !r(b, a)) return false;
        for (let d = 0; d < n; d++) {
          if (c === 'transitive' && r(a, b) && r(b, d) && !r(a, d)) return false;
          if (c === 'euclidean' && r(a, b) && r(a, d) && !r(b, d)) return false;
        }
      }
    }
  }
  return true;
}

/** Every relation on n worlds satisfying `conds`, in increasing bit-mask order. */
function* relations(n: number, conds: readonly FrameCond[]): Generator<Rel> {
  const bits = n * n;
  for (let mask = 0; mask < 2 ** bits; mask++) {
    const rel: boolean[][] = [];
    for (let a = 0; a < n; a++) {
      const row: boolean[] = [];
      for (let b = 0; b < n; b++) row.push(((mask >> (a * n + b)) & 1) === 1);
      rel.push(row);
    }
    if (frameOk(rel, n, conds)) yield rel;
  }
}

type Evaluator = (f: Formula, w: number) => boolean;

function makeEvaluator(
  spec: KripkeSpec,
  sig: Signature,
  rel: Rel,
  n: number,
  val: ReadonlyMap<string, readonly boolean[]>,
): Evaluator {
  const ev: Evaluator = (f, w) => {
    switch (f.kind) {
      case 'atom':
        return val.get(f.name)?.[w] === true;
      case 'const':
        if (f.id === 'top') return true;
        if (f.id === 'bot') return false;
        throw new KripkeError(`Unsupported constant '${f.id}'`, 'unsupported');
      case 'pred':
        throw new KripkeError(`Unsupported predicate '${f.op}'`, 'unsupported');
      case 'quant':
        throw new KripkeError(`Unsupported quantifier '${f.q}'`, 'unsupported');
      case 'app': {
        const [a, b] = f.args;
        if (f.op === spec.box && a !== undefined) {
          for (let v = 0; v < n; v++) if (rel[w]?.[v] === true && !ev(a, v)) return false;
          return true;
        }
        if (f.op === spec.dia && a !== undefined) {
          for (let v = 0; v < n; v++) if (rel[w]?.[v] === true && ev(a, v)) return true;
          return false;
        }
        if (f.op === 'neg' && a !== undefined) return !ev(a, w);
        if (f.op === 'and' && a !== undefined && b !== undefined) return ev(a, w) && ev(b, w);
        if (f.op === 'or' && a !== undefined && b !== undefined) return ev(a, w) || ev(b, w);
        if ((f.op === 'imp' || f.op === 'aimp') && a !== undefined && b !== undefined) {
          return !ev(a, w) || ev(b, w);
        }
        const abbr = sig.abbreviations.get(f.op);
        if (abbr !== undefined) {
          const env = new Map(abbr.params.map((p, i) => [p, f.args[i]] as const));
          const body = instFormulaPat(
            abbr.body,
            (name) => {
              const x = env.get(name);
              if (x === undefined) throw new KripkeError(`Unbound '${name}'`, 'unsupported');
              return x;
            },
            sig,
          );
          return ev(body, w);
        }
        throw new KripkeError(`Unsupported connective '${f.op}'`, 'unsupported');
      }
    }
  };
  return ev;
}

/**
 * Looks for a model with at most `maxWorlds` worlds (searched from fewer to more worlds, then by
 * increasing relation and valuation masks, so the result is deterministic) and a world where every
 * premise holds and no conclusion holds. Returns null when none is found, which says nothing about
 * validity. Throws `KripkeError` when the sequent has more than `maxAtoms` atoms (reason
 * 'too-many-atoms') or cannot be read ('unsupported').
 */
export function refuteKripke(
  spec: KripkeSpec,
  seq: Sequent,
  sig: Signature,
): { model: KripkeModel; world: number } | null {
  if (seq.fmt !== 'two') {
    throw new KripkeError(
      `Kripke refutation needs a two-sided sequent, got '${seq.fmt}'`,
      'unsupported',
    );
  }
  const names = [...new Set([...seq.left, ...seq.right].flatMap(atoms))].sort();
  if (names.length > spec.maxAtoms) {
    throw new KripkeError(
      `The sequent has ${names.length} atoms, more than the limit ${spec.maxAtoms}`,
      'too-many-atoms',
    );
  }
  const k = names.length;
  for (let n = 1; n <= spec.maxWorlds; n++) {
    for (const rel of relations(n, spec.frame)) {
      for (let vm = 0; vm < 2 ** (n * k); vm++) {
        const val = new Map<string, readonly boolean[]>();
        names.forEach((name, i) => {
          const row: boolean[] = [];
          for (let w = 0; w < n; w++) row.push(((vm >> (i * n + w)) & 1) === 1);
          val.set(name, row);
        });
        const ev = makeEvaluator(spec, sig, rel, n, val);
        for (let w = 0; w < n; w++) {
          if (seq.left.every((f) => ev(f, w)) && !seq.right.some((f) => ev(f, w))) {
            return { model: { worlds: n, rel, val }, world: w };
          }
        }
      }
    }
  }
  return null;
}
