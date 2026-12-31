// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { equalSequentSets } from '../sequents/equal';
import type { Sequent } from '../sequents/types';
import { sequentFreeVars } from '../sequents/vars';
import { isFormula, isTerm } from '../syntax/formula';
import type { Formula } from '../syntax/formula';
import { formulaKey, instFormulaPat } from '../syntax/formulas';
import type { Signature } from '../syntax/signature';
import { ClassicalError, classicalValid } from '../semantics/classical-valid';
import { instantiate } from './instantiate';
import type { Calculus, Condition, FormulaClass, Subst } from './types';

/** Raised when a condition mentions an unbound variable or an unknown calculus. */
export class ConditionError extends Error {}

/**
 * The negation of an atom: `lneg(p)` in the one-sided linear logic (`language.atom_negation`);
 * in signatures without that declaration, the primitive negation `neg(p)`.
 */
function isNegAtom(f: Formula, sig: Signature): boolean {
  return (
    f.kind === 'app' &&
    f.op === (sig.atomNegation ?? 'neg') &&
    f.args.length === 1 &&
    f.args[0]?.kind === 'atom'
  );
}

/** A predication of `pred`, or a compound whose immediate subformulas are all built from predications of `pred`. */
function isBuiltFrom(f: Formula, pred: string): boolean {
  if (f.kind === 'pred') return f.op === pred;
  return f.kind === 'app' && f.args.length > 0 && f.args.every((a) => isBuiltFrom(a, pred));
}

/**
 * Membership of `f` in a formula class. `{ negConst: c }` matches the formula
 * `app('neg', [const c])` (the primitive negation of the signature must be called `neg`).
 */
export function inClass(f: Formula, cls: FormulaClass, sig: Signature): boolean {
  if (typeof cls === 'string') {
    switch (cls) {
      case 'atom':
        return f.kind === 'atom';
      case 'negAtom':
        return isNegAtom(f, sig);
      case 'literal':
        return f.kind === 'atom' || isNegAtom(f, sig);
      case 'const':
        return f.kind === 'const';
      case 'pred':
        return f.kind === 'pred';
      case 'atomic':
        return f.kind === 'atom' || (f.kind === 'pred' && sig.predicates.has(f.op));
    }
  }
  if ('pred' in cls) return f.kind === 'pred' && f.op === cls.pred;
  if ('const' in cls) return f.kind === 'const' && f.id === cls.const;
  if ('built' in cls) return isBuiltFrom(f, cls.built);
  if ('negConst' in cls) {
    const a = f.kind === 'app' && f.op === 'neg' ? f.args[0] : undefined;
    return a !== undefined && a.kind === 'const' && a.id === cls.negConst;
  }
  return f.kind === 'app' && f.op === cls.head;
}

function boundFormula(s: Subst, name: string): Formula {
  const v = s.f.get(name);
  if (v === undefined || !isFormula(v))
    throw new ConditionError(`'${name}' is not bound to a formula`);
  return v;
}

function boundList(s: Subst, name: string): readonly Formula[] {
  const v = s.c.get(name);
  if (v === undefined) throw new ConditionError(`Context variable '${name}' is unbound`);
  if (!v.every(isFormula))
    throw new ConditionError(`Context variable '${name}' does not hold formulas`);
  return v as readonly Formula[];
}

function emptySequent(q: Sequent): boolean {
  switch (q.fmt) {
    case 'two':
    case 'anti':
    case 'labelled':
      return q.left.length === 0 && q.right.length === 0;
    case 'one':
      return q.items.length === 0;
    case 'three':
      return q.zero.length === 0 && q.half.length === 0 && q.one.length === 0;
    case 'hyper':
      return q.components.length === 0;
    case 'struct':
      return false; // no unit is rewritten (V25): an empty struct sequent does not exist
    case 'meta': {
      // ∅₀ = (∅ ⇒ ∅) and ∅ᵢ₊₁ = (∅ ⇒ᵢ₊₁ ∅ᵢ) [DP22 p. 336; PD23 p. 97]
      const c = q.conclusions[0];
      return (
        q.premises.length === 0 && q.conclusions.length === 1 && c !== undefined && emptySequent(c)
      );
    }
  }
}

/**
 * Evaluate a rule condition. Returns false when the condition does not hold; throws
 * `ConditionError` when it cannot be evaluated (unbound variable, unknown calculus).
 * `axiomInstances` instantiates the witnesses in `Subst.w`; it never performs matching.
 */
export function checkCondition(c: Condition, s: Subst, calc: Calculus): boolean {
  const sig = calc.signature;
  switch (c.kind) {
    case 'is': {
      const f = boundFormula(s, c.fvar);
      return c.cls.some((k) => inClass(f, k, sig));
    }
    case 'each':
      return boundList(s, c.cvar).every((f) => c.cls.some((k) => inClass(f, k, sig)));
    case 'nonempty':
      return boundList(s, c.cvar).length > 0;
    case 'empty':
      return boundList(s, c.cvar).length === 0;
    case 'disjoint': {
      const keys = new Set(boundList(s, c.a).map(formulaKey));
      return !boundList(s, c.b).some((f) => keys.has(formulaKey(f)));
    }
    case 'noComplementary': {
      const xs = boundList(s, c.cvar);
      const keys = new Set(xs.map(formulaKey));
      return !xs.some((f) => {
        if (f.kind === 'app' && f.op === 'neg' && f.args[0] !== undefined) {
          return keys.has(formulaKey(f.args[0]));
        }
        if (isNegAtom(f, sig) && f.kind === 'app' && f.args[0] !== undefined) {
          return keys.has(formulaKey(f.args[0]));
        }
        return false;
      });
    }
    case 'contains':
    case 'lacks': {
      const target = instFormulaPat(c.pat, (n) => boundFormula(s, n), sig);
      const has = boundList(s, c.cvar).some((f) => formulaKey(f) === formulaKey(target));
      return c.kind === 'contains' ? has : !has;
    }
    case 'notEmptySequent': {
      const v = s.f.get(c.svar);
      if (v === undefined || !('fmt' in v))
        throw new ConditionError(`'${c.svar}' is not bound to a sequent`);
      return !emptySequent(v);
    }
    case 'axiomInstances': {
      const sub = calc.subcalculi.get(c.calculus);
      if (sub === undefined) throw new ConditionError(`Unknown subcalculus '${c.calculus}'`);
      const claimed = s.c.get(c.cvar);
      const witnesses = s.w?.get(c.cvar);
      if (claimed === undefined || witnesses === undefined) {
        throw new ConditionError(`No witnesses for '${c.cvar}'`);
      }
      const produced: Sequent[] = [];
      for (const w of witnesses) {
        const rule = sub.rules.get(w.rule);
        if (rule === undefined || rule.role !== 'axiom' || rule.premises.length !== 0) {
          throw new ConditionError(`'${w.rule}' is not an axiom of '${c.calculus}'`);
        }
        produced.push(instantiate(rule.conclusion, w.subst, sub.signature, sub.format.ctx));
      }
      const claimedSeqs = claimed.filter((x): x is Sequent => 'fmt' in x);
      return claimedSeqs.length === claimed.length && equalSequentSets(produced, claimedSeqs);
    }
    case 'semValid': {
      const q = instantiate(c.seq, s, sig, 'multiset');
      if (q.fmt !== 'two') throw new ConditionError('valid(…) needs a two-sided sequent');
      try {
        return classicalValid(q.left, q.right, sig);
      } catch (e) {
        // too many atoms or an unreadable symbol: the condition must not be taken as satisfied
        if (e instanceof ClassicalError) {
          throw new ConditionError(`valid(…) cannot be decided: ${e.message}`);
        }
        throw e;
      }
    }
    case 'fresh': {
      const t = s.f.get(c.tvar);
      if (t === undefined) throw new ConditionError(`'${c.tvar}' is unbound`);
      if (!isTerm(t) || t.kind !== 'var') return false; // the eigenvariable must be a variable
      const owner = c.scope === undefined ? undefined : calc.rules.get(c.scope);
      if (owner === undefined) {
        throw new ConditionError(`No rule of '${calc.id}' owns this 'fresh' condition`);
      }
      // free in the instantiated conclusion of the owning rule: not allowed
      return !sequentFreeVars(instantiate(owner.conclusion, s, sig, calc.format.ctx)).has(t.name);
    }
    case 'not':
      return !checkCondition(c.c, s, calc);
    case 'any':
      return c.cs.some((x) => checkCondition(x, s, calc));
  }
}
