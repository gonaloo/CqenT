// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import type { Formula } from '../syntax/formula';
import { formulaKey } from '../syntax/formulas';
import { tableIndex } from './matrix';
import type { Matrix, ValueIx } from './matrix';
import type { Valuation } from './standard';

export class EvaluationError extends Error {}

/**
 * Value of a formula under a valuation (V16): atoms by name; a compound formula takes the value
 * the valuation gives it (legal and uniform spaces) and otherwise the value of the deterministic
 * table (a valuation of the atoms alone).
 */
export function evalFormula(m: Matrix, f: Formula, v: Valuation): ValueIx {
  switch (f.kind) {
    case 'atom': {
      const x = v.get(f.name);
      if (x === undefined) throw new EvaluationError(`Atom '${f.name}' has no value`);
      return x;
    }
    case 'const': {
      const x = m.constants.get(f.id);
      if (x === undefined) throw new EvaluationError(`Matrix '${m.id}' has no constant '${f.id}'`);
      return x;
    }
    case 'pred': {
      // the truth predicate and Val are interpreted by the fixed-point spaces, not by a table
      const given = v.get(formulaKey(f));
      if (given !== undefined) return given;
      // a quotation denotes its body, so T⌜A⌝ takes the value of A directly (V10)
      const arg = f.args[0];
      if (f.args.length === 1 && arg?.kind === 'quote') return evalFormula(m, arg.body, v);
      throw new EvaluationError(`Predicate formula '${f.op}' has no value`);
    }
    case 'quant':
      throw new EvaluationError(`Quantifier '${f.q}' is not evaluated by a matrix (P6.1b)`);
    case 'app': {
      const given = v.get(formulaKey(f));
      if (given !== undefined) return given;
      const t = m.ops.get(f.op);
      if (t === undefined) throw new EvaluationError(`Matrix '${m.id}' has no operation '${f.op}'`);
      if (t.kind === 'nondet') {
        throw new EvaluationError(`Operation '${f.op}' is non-deterministic: use legal valuations`);
      }
      const args = f.args.map((a) => evalFormula(m, a, v));
      const out = t.out[tableIndex(args, m.domain.length)];
      if (out === undefined) throw new EvaluationError(`Bad table for '${f.op}'`);
      return out;
    }
  }
}
