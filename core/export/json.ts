// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// JSON interchange of proofs. `toJSON` records, for every step, the rule and the substitution;
// `fromJSON` is the ONLY way to import a proof: it replays every step through the kernel's
// `infer`, so a tampered file is rejected (KernelError) or reported as malformed (ImportError).

import type { Registry } from '../definitions/registry';
import { assume, infer } from '../kernel';
import type { Proof } from '../kernel';
import type { Calculus, Subst } from '../rules/types';
import {
  anti,
  hyper,
  inf,
  labelled,
  litem,
  meta,
  one,
  structSeq,
  three,
  two,
} from '../sequents/construct';
import {
  HOLE,
  holeCount,
  isStruct,
  isStructCtx,
  leaf,
  node,
  validateCtx,
} from '../sequents/struct';
import type { Struct, StructCtx, StructOps } from '../sequents/struct';
import { printSequent } from '../sequents/print';
import type { ContextKind, Inf, Label, LItem, Sequent } from '../sequents/types';
import { isTerm } from '../syntax/formula';
import type { Formula, Term } from '../syntax/formula';
import { checkFormula, checkTerm } from '../syntax/formulas';

export class ImportError extends Error {
  constructor(message: string) {
    super(message);
    this.name = 'ImportError';
  }
}

type Json = null | boolean | number | string | readonly Json[] | { readonly [k: string]: Json };

export type StepJSON = {
  readonly rule: string | null;
  /** Unicode rendering of the conclusion: a human-readable check, verified on import. */
  readonly conclusion: string;
  /** Only for hypothesis leaves (rule = null). */
  readonly sequent?: Json;
  readonly subst?: Json;
  readonly premises: readonly StepJSON[];
};

export type ProofJSON = {
  readonly cqent: 1;
  readonly kind: 'proof';
  readonly logic: string;
  readonly proof: StepJSON;
};

// ------------------------------------------------------------------ export

const plain = (x: unknown): Json => JSON.parse(JSON.stringify(x)) as Json;

function recordOf<V>(m: ReadonlyMap<string, V>, f: (v: V) => unknown): Json {
  return Object.fromEntries([...m.entries()].map(([k, v]) => [k, plain(f(v))]));
}

function substToJSON(s: Subst): Json {
  return {
    f: recordOf(s.f, (v) => v),
    c: recordOf(s.c, (v) => v),
    l: recordOf(s.l, (v) => v),
    ...(s.v !== undefined ? { v: Object.fromEntries(s.v) } : {}),
    ...(s.w !== undefined
      ? {
          w: recordOf(s.w, (ws) => ws.map((w) => ({ rule: w.rule, subst: substToJSON(w.subst) }))),
        }
      : {}),
  };
}

function stepToJSON(p: Proof): StepJSON {
  const text = printSequent(p.conclusion, p.calculus.signature, 'unicode', p.calculus.format.arrow);
  if (p.rule === null || p.subst === null) {
    return { rule: null, conclusion: text, sequent: plain(p.conclusion), premises: [] };
  }
  return {
    rule: p.rule,
    conclusion: text,
    subst: substToJSON(p.subst),
    premises: p.premises.map(stepToJSON),
  };
}

export function toJSON(proof: Proof): ProofJSON {
  return { cqent: 1, kind: 'proof', logic: proof.calculus.id, proof: stepToJSON(proof) };
}

// ------------------------------------------------------------------ import

const bad = (what: string): never => {
  throw new ImportError(`Malformed proof file: ${what}`);
};

type Obj = { readonly [k: string]: unknown };
const isObj = (x: unknown): x is Obj => typeof x === 'object' && x !== null && !Array.isArray(x);
const asArr = (x: unknown, what: string): readonly unknown[] =>
  Array.isArray(x) ? (x as unknown[]) : bad(what);
const asStr = (x: unknown, what: string): string => (typeof x === 'string' ? x : bad(what));
const asObj = (x: unknown, what: string): Obj => (isObj(x) ? x : bad(what));

function reviveTerm(t: unknown): Term {
  const to = asObj(t, 'term');
  if (to['kind'] === 'name') return { kind: 'name', id: asStr(to['id'], 'name') };
  if (to['kind'] === 'quote') return { kind: 'quote', body: reviveFormula(to['body']) };
  if (to['kind'] === 'var') return { kind: 'var', name: asStr(to['name'], 'variable') };
  if (to['kind'] === 'fn') {
    return {
      kind: 'fn',
      op: asStr(to['op'], 'function symbol'),
      args: asArr(to['args'], 'arguments').map(reviveTerm),
    };
  }
  return bad('unknown term kind');
}

function reviveFormula(x: unknown): Formula {
  const o = asObj(x, 'formula');
  switch (o['kind']) {
    case 'atom':
      return { kind: 'atom', name: asStr(o['name'], 'atom name') };
    case 'const':
      return { kind: 'const', id: asStr(o['id'], 'constant id') };
    case 'app':
      return {
        kind: 'app',
        op: asStr(o['op'], 'connective'),
        args: asArr(o['args'], 'arguments').map(reviveFormula),
      };
    case 'pred':
      // a predicate formula (T n, Val(t, u)): its arguments are names or quotations
      return {
        kind: 'pred',
        op: asStr(o['op'], 'predicate'),
        args: asArr(o['args'], 'arguments').map(reviveTerm),
      };
    case 'quant':
      return {
        kind: 'quant',
        q: asStr(o['q'], 'quantifier'),
        v: asStr(o['v'], 'bound variable'),
        body: reviveFormula(o['body']),
      };
    default:
      return bad('unknown formula kind');
  }
}

function reviveLabel(x: unknown): Label {
  const o = asObj(x, 'label');
  if (o['kind'] === 's') return { kind: 's' };
  if (o['kind'] === 't') return { kind: 't' };
  if (o['kind'] === 'pair') {
    return { kind: 'pair', prem: reviveLabel(o['prem']), conc: reviveLabel(o['conc']) };
  }
  return bad('unknown label kind');
}

function reviveInf(x: unknown): Inf {
  if (isObj(x) && x['kind'] === 'inf') {
    return inf(
      asArr(x['left'], 'inference side').map(reviveInf),
      asArr(x['right'], 'inference side').map(reviveInf),
    );
  }
  return reviveFormula(x);
}

function reviveCtx(x: unknown): ContextKind {
  return x === 'sequence' || x === 'multiset' || x === 'set' ? x : bad('context kind');
}

function reviveItem(x: unknown): LItem {
  const o = asObj(x, 'labelled item');
  return litem(reviveLabel(o['label']), reviveInf(o['body']));
}

function reviveStruct(x: unknown, ops: StructOps): Struct {
  const o = asObj(x, 'structure');
  if (o['kind'] === 'leaf') return leaf(reviveFormula(o['f']));
  if (o['kind'] === 'node') {
    return node(
      ops,
      asStr(o['op'], 'structural operator'),
      asArr(o['args'], 'arguments').map((a) => reviveStruct(a, ops)),
    );
  }
  return bad('unknown structure kind');
}

/** A context (binding of `Y⟦…⟧`): operators, arities and the single hole are validated. */
function reviveStructCtx(x: unknown, ops: StructOps): StructCtx {
  const go = (y: unknown): StructCtx => {
    const o = asObj(y, 'context');
    if (o['kind'] === 'hole') return HOLE;
    if (o['kind'] === 'leaf') return leaf(reviveFormula(o['f']));
    if (o['kind'] === 'node') {
      return {
        kind: 'node',
        op: asStr(o['op'], 'structural operator'),
        args: asArr(o['args'], 'arguments').map(go),
      };
    }
    return bad('unknown context kind');
  };
  const c = go(x);
  try {
    validateCtx(ops, c);
  } catch (e) {
    return bad(e instanceof Error ? e.message : 'invalid context');
  }
  return c;
}

function reviveSequent(x: unknown, ops: StructOps): Sequent {
  const o = asObj(x, 'sequent');
  const fs = (k: string): Formula[] => asArr(o[k], k).map(reviveFormula);
  switch (o['fmt']) {
    case 'two':
      return two(reviveCtx(o['ctx']), fs('left'), fs('right'));
    case 'anti':
      return anti(reviveCtx(o['ctx']), fs('left'), fs('right'));
    case 'one':
      return one(reviveCtx(o['ctx']), fs('items'));
    case 'three':
      return three(reviveCtx(o['ctx']), fs('zero'), fs('half'), fs('one'));
    case 'labelled':
      return labelled(
        reviveCtx(o['ctx']),
        asArr(o['left'], 'left').map(reviveItem),
        asArr(o['right'], 'right').map(reviveItem),
      );
    case 'struct':
      return structSeq(ops, reviveStruct(o['left'], ops), reviveStruct(o['right'], ops));
    case 'hyper':
      return hyper(
        reviveCtx(o['ctx']),
        asArr(o['components'], 'components').map((c) => reviveSequent(c, ops)),
      );
    case 'meta':
      return meta(
        typeof o['level'] === 'number' ? o['level'] : bad('level'),
        o['anti'] === true,
        asArr(o['premises'], 'premises').map((q) => reviveSequent(q, ops)),
        asArr(o['conclusions'], 'conclusions').map((q) => reviveSequent(q, ops)),
      );
    default:
      return bad('unknown sequent format');
  }
}

/** A value of a substitution: a sequent, an inference, a labelled item, a formula, a term or a structure. */
function reviveAny(x: unknown, ops: StructOps): Formula | Inf | LItem | Sequent | Term | Struct {
  const o = asObj(x, 'substitution value');
  if (['name', 'quote', 'var', 'fn'].includes(o['kind'] as string)) return reviveTerm(o);
  if ('fmt' in o) return reviveSequent(o, ops);
  if (o['kind'] === 'leaf' || o['kind'] === 'node') return reviveStruct(o, ops);
  if ('label' in o && 'body' in o) return reviveItem(o);
  return reviveInf(o);
}

function checkStructLeaves(s: Struct | StructCtx, calc: Calculus): void {
  if (s.kind === 'leaf') checkFormula(s.f, calc.signature);
  else if (s.kind === 'node') s.args.forEach((a) => checkStructLeaves(a, calc));
}

function reviveSubst(x: unknown, calc: Calculus): Subst {
  const o = asObj(x, 'substitution');
  const entries = (k: string): [string, unknown][] =>
    Object.entries(asObj(o[k] ?? {}, `substitution field '${k}'`));
  const f = new Map(
    entries('f').map(([k, v]) => [
      k,
      // the keys `⟦Y⟧` hold contexts; every other key holds an ordinary value
      k.startsWith('⟦')
        ? reviveStructCtx(v, calc.signature.structOps)
        : (reviveAny(v, calc.signature.structOps) as Formula | Inf | Sequent | Term | Struct),
    ]),
  );
  const c = new Map(
    entries('c').map(([k, v]) => [
      k,
      asArr(v, 'context').map((e) => reviveAny(e, calc.signature.structOps)) as (
        Formula | LItem | Inf | Sequent | Struct
      )[],
    ]),
  );
  const l = new Map(entries('l').map(([k, v]) => [k, reviveLabel(v)]));
  for (const v of [...f.values(), ...[...c.values()].flat()]) {
    if (isStructCtx(v) && holeCount(v) > 0) checkStructLeaves(v, calc);
    else if (isStruct(v)) checkStructLeaves(v, calc);
    else if (isTerm(v)) checkTerm(v, calc.signature);
    else if ('kind' in v && v.kind !== 'inf') {
      checkFormula(v as Formula, calc.signature);
    }
  }
  const v = o['v'] === undefined ? undefined : reviveVars(o['v']);
  const base = v === undefined ? { f, c, l } : { f, c, l, v };
  if (o['w'] === undefined) return base;
  const w = new Map(
    Object.entries(asObj(o['w'], 'witnesses')).map(([k, v]) => [
      k,
      asArr(v, 'witness list').map((e) => {
        const eo = asObj(e, 'witness');
        return { rule: asStr(eo['rule'], 'witness rule'), subst: reviveSubst(eo['subst'], calc) };
      }),
    ]),
  );
  return { ...base, w };
}

function replay(step: unknown, calc: Calculus): Proof {
  const o = asObj(step, 'proof step');
  const claimed = asStr(o['conclusion'], 'conclusion');
  let p: Proof;
  if (o['rule'] === null) {
    p = assume(calc, reviveSequent(o['sequent'], calc.signature.structOps));
  } else {
    const premises = asArr(o['premises'], 'premises').map((q) => replay(q, calc));
    p = infer(calc, asStr(o['rule'], 'rule'), reviveSubst(o['subst'], calc), premises);
  }
  const actual = printSequent(p.conclusion, calc.signature, 'unicode', calc.format.arrow);
  if (actual !== claimed) {
    throw new ImportError(`Conclusion text '${claimed}' does not match the replayed '${actual}'`);
  }
  return p;
}

/** Rebuild a proof from its JSON form, checking every step with the kernel. */
export function fromJSON(json: unknown, reg: Registry): Proof {
  const o = asObj(json, 'document');
  if (o['cqent'] !== 1 || o['kind'] !== 'proof') bad("not a CqenT proof ('cqent: 1, kind: proof')");
  const id = asStr(o['logic'], 'logic');
  if (!reg.hasLogic(id)) throw new ImportError(`Unknown logic '${id}'`);
  return replay(o['proof'], reg.logic(id).calculus);
}

/** The bound-variable bindings of a substitution (`v`): metavariable name to variable name. */
function reviveVars(x: unknown): ReadonlyMap<string, string> {
  return new Map(Object.entries(asObj(x, 'bound variables')).map(([k, v]) => [k, asStr(v, 'variable')]));
}
