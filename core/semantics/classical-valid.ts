// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import type { Formula } from '../syntax/formula';
import { atoms, instFormulaPat } from '../syntax/formulas';
import type { Signature } from '../syntax/signature';

/**
 * Pure two-valued evaluator and brute-force classical validity, with no dependency on
 * `core/rules` (R7.3: the `semValid` condition of the rules and the KLM refuter share it).
 * Reads `neg`, `and`, `or`, `imp`, `aimp` and the constants `top` and `bot`; anything else
 * raises `ClassicalError`. Not part of the trusted kernel.
 */

/** Largest number of atoms the brute-force check accepts (V27). */
export const MAX_CLASSICAL_ATOMS = 14;

/** Raised for more atoms than the limit ('too-many-atoms') or a symbol with no classical reading. */
export class ClassicalError extends Error {
  constructor(
    message: string,
    readonly reason: 'too-many-atoms' | 'unsupported',
  ) {
    super(message);
    this.name = 'ClassicalError';
  }
}

export type ClassicalValuation = ReadonlyMap<string, boolean>;

/** Truth value of `f` under `v`. Abbreviations are expanded through `sig` when it is given. */
export function classicalEval(f: Formula, v: ClassicalValuation, sig?: Signature): boolean {
  const ev = (g: Formula): boolean => classicalEval(g, v, sig);
  switch (f.kind) {
    case 'atom': {
      const x = v.get(f.name);
      if (x === undefined) throw new ClassicalError(`Atom '${f.name}' has no value`, 'unsupported');
      return x;
    }
    case 'const':
      if (f.id === 'top') return true;
      if (f.id === 'bot') return false;
      throw new ClassicalError(`Unsupported constant '${f.id}'`, 'unsupported');
    case 'pred':
      throw new ClassicalError(`Unsupported predicate '${f.op}'`, 'unsupported');
    case 'quant':
      throw new ClassicalError(`Unsupported quantifier '${f.q}'`, 'unsupported');
    case 'app': {
      const [a, b] = f.args;
      if (f.op === 'neg' && a !== undefined) return !ev(a);
      if (f.op === 'and' && a !== undefined && b !== undefined) return ev(a) && ev(b);
      if (f.op === 'or' && a !== undefined && b !== undefined) return ev(a) || ev(b);
      if ((f.op === 'imp' || f.op === 'aimp') && a !== undefined && b !== undefined) {
        return !ev(a) || ev(b);
      }
      const abbr = sig?.abbreviations.get(f.op);
      if (sig !== undefined && abbr !== undefined) {
        const env = new Map(abbr.params.map((p, i) => [p, f.args[i]] as const));
        const body = instFormulaPat(
          abbr.body,
          (name) => {
            const x = env.get(name);
            if (x === undefined) throw new ClassicalError(`Unbound '${name}'`, 'unsupported');
            return x;
          },
          sig,
        );
        return ev(body);
      }
      throw new ClassicalError(`Unsupported connective '${f.op}'`, 'unsupported');
    }
  }
}

/** Sorted atom names occurring in the given formulas. */
export function atomsOf(fs: readonly Formula[]): string[] {
  return [...new Set(fs.flatMap(atoms))].sort();
}

/**
 * A valuation that makes every premise true and every conclusion false, or null when there is
 * none (the sequent `premises ⇒ conclusions` is classically valid). Valuations are tried in
 * increasing bit-mask order (atom i is the bit i of the mask), so the result is deterministic.
 * Throws `ClassicalError('too-many-atoms')` above `MAX_CLASSICAL_ATOMS` atoms.
 */
export function classicalRefutation(
  premises: readonly Formula[],
  conclusions: readonly Formula[],
  sig?: Signature,
): ClassicalValuation | null {
  const names = atomsOf([...premises, ...conclusions]);
  if (names.length > MAX_CLASSICAL_ATOMS) {
    throw new ClassicalError(
      `The sequent has ${names.length} atoms, more than the limit ${MAX_CLASSICAL_ATOMS}`,
      'too-many-atoms',
    );
  }
  for (let mask = 0; mask < 2 ** names.length; mask++) {
    const v = new Map(names.map((n, i) => [n, ((mask >> i) & 1) === 1] as const));
    if (
      premises.every((f) => classicalEval(f, v, sig)) &&
      !conclusions.some((f) => classicalEval(f, v, sig))
    ) {
      return v;
    }
  }
  return null;
}

/** Is `premises ⇒ conclusions` classically valid? (all valuations of its atoms, at most 14.) */
export function classicalValid(
  premises: readonly Formula[],
  conclusions: readonly Formula[],
  sig?: Signature,
): boolean {
  return classicalRefutation(premises, conclusions, sig) === null;
}
