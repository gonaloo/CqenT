// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Axiom blocks: every rule of a calculus without premises is offered whole, as the sequent it
// concludes, with holes where its metavariables are. The blocks are made from the rule schemas of
// the calculus (no logic is named here). A block is only a drawing: the step it makes is judged
// by the kernel like any other (`checkStep`, then `analyze`), and a node with open holes is never
// read by the parser or seen by the kernel.

import type { Registry } from '../../core/definitions/registry';
import type { CompiledLogic } from '../../core/definitions/types';
import type { FormulaPat } from '../../core/syntax/formula';
import type { Signature } from '../../core/syntax/signature';
import type {
  Calculus,
  Condition,
  FormulaClass,
  InfPat,
  Item,
  LabelPat,
  LItemPat,
  RuleSchema,
  SequentPat,
} from '../../core/rules/types';
import type { Key, Params } from '../i18n';
import { checkStep, readSequent } from './check';
import type { ReadFailure, Rejection } from './check';
import type { DraftNode } from './draft';
import { connectiveToken, hasHoles, holeIndexes, tokensToText } from './tokens';
import type { Token } from './tokens';

// ------------------------------------------------------------------ the blocks

export type AxiomBlock = {
  readonly ruleId: string;
  /** Label of the rule (Unicode). */
  readonly label: string;
  readonly role: RuleSchema['role'];
  /** The schema as tokens with holes; null when it cannot be written as tokens. */
  readonly tokens: readonly Token[] | null;
  /** The schema as text (`A ⇒ A`), empty when `tokens` is null. */
  readonly text: string;
  readonly conditions: readonly Condition[];
};

const MAX_COPIES = 16;
const SUB = '₀₁₂₃₄₅₆₇₈₉';

const hole = (text: string, sort: 'formula' | 'context' | 'label' | 'sequent'): Token => ({
  kind: 'hole',
  text,
  sort,
});
const structure = (text: string): Token => ({ kind: 'structure', text });
const paren = (text: '(' | ')' | '[' | ']'): Token => ({ kind: 'paren', text });
const COMMA = structure(',');

function join(parts: readonly (readonly Token[])[], sep: Token): Token[] {
  const out: Token[] = [];
  parts.forEach((p, i) => {
    if (i > 0) out.push(sep);
    out.push(...p);
  });
  return out;
}

// ---- formulas: parenthesised as the printer of the core does

function fpTokens(p: FormulaPat, sig: Signature): Token[] | null {
  switch (p.kind) {
    case 'fvar':
      return [hole(p.name, 'formula')];
    case 'atom':
      return [{ kind: 'atom', text: p.name }];
    case 'const': {
      const d = sig.connectives.get(p.id);
      return d === undefined ? null : [{ kind: 'constant', text: d.unicode }];
    }
    case 'pred':
    case 'den':
    case 'quant':
    case 'qpat':
    case 'subst':
      return null; // predicates and quantifiers are not offered as blocks yet
    case 'dual': {
      const d = sig.atomNegation === undefined ? undefined : sig.connectives.get(sig.atomNegation);
      const inner = fpTokens(p.arg, sig);
      if (d === undefined || inner === null) return null;
      return [...inner, { kind: 'connective', text: d.unicode, postfix: true }];
    }
    case 'app': {
      const d = sig.connectives.get(p.op);
      if (d === undefined) return null;
      const operand = (a: FormulaPat, wrap: boolean): Token[] | null => {
        const ts = fpTokens(a, sig);
        return ts === null ? null : wrap ? [paren('('), ...ts, paren(')')] : ts;
      };
      if (d.arity === 2 && p.args.length === 2) {
        const [l, r] = p.args as [FormulaPat, FormulaPat];
        const needs = (child: FormulaPat, side: 'left' | 'right'): boolean => {
          if (child.kind !== 'app') return false;
          const c = sig.connectives.get(child.op);
          if (c === undefined || c.arity !== 2) return false;
          if (c.prec !== d.prec) return c.prec < d.prec;
          if (c.fixity !== d.fixity || d.fixity === 'infixn') return true;
          return d.fixity === 'infixl' ? side === 'right' : side === 'left';
        };
        const ls = operand(l, needs(l, 'left'));
        const rs = operand(r, needs(r, 'right'));
        if (ls === null || rs === null) return null;
        return [...ls, connectiveToken(d.unicode, 2, d.fixity), ...rs];
      }
      const a = p.args[0];
      if (d.arity !== 1 || p.args.length !== 1 || a === undefined) return null;
      const ad = a.kind === 'app' ? sig.connectives.get(a.op) : undefined;
      const compound = ad !== undefined && ad.arity === 2;
      if (d.fixity === 'postfix') {
        const ts = operand(a, compound || (ad !== undefined && ad.fixity === 'prefix'));
        return ts === null ? null : [...ts, connectiveToken(d.unicode, 1, 'postfix')];
      }
      const ts = operand(a, compound);
      return ts === null ? null : [connectiveToken(d.unicode, 1, d.fixity), ...ts];
    }
  }
}

// ---- items, labels, inference objects

function itemsTokens<P>(
  items: readonly Item<P>[],
  one: (p: P) => Token[] | null,
  labelled: ((it: Extract<Item<P>, { kind: 'lcvar' }>) => Token[] | null) | null = null,
  sep: Token = COMMA,
  // a context variable of a hypersequent stands for whole components, not formulas
  cvarSort: 'context' | 'sequent' = 'context',
): Token[] | null {
  const parts: Token[][] = [];
  for (const it of items) {
    switch (it.kind) {
      case 'one': {
        const t = one(it.pat);
        if (t === null) return null;
        parts.push(t);
        break;
      }
      case 'copies': {
        const t = one(it.pat);
        if (t === null || it.n < 0 || it.n > MAX_COPIES) return null;
        for (let i = 0; i < it.n; i++) parts.push(t);
        break;
      }
      case 'cvar':
        parts.push([hole(it.name, cvarSort)]);
        break;
      case 'lcvar': {
        const t = labelled === null ? null : labelled(it);
        if (t === null) return null;
        parts.push(t);
        break;
      }
    }
  }
  return join(parts, sep);
}

function labelTokens(l: LabelPat): Token[] | null {
  switch (l.kind) {
    case 's':
      return [{ kind: 'label', text: 's:' }];
    case 't':
      return [{ kind: 'label', text: 't:' }];
    case 'lvar':
      return [hole(l.name, 'label')];
    default:
      return null; // composite labels have no token
  }
}

function infTokens(p: InfPat, sig: Signature): Token[] | null {
  if (p.kind !== 'inf') return fpTokens(p, sig);
  const side = (xs: readonly Item<InfPat>[]): Token[] | null =>
    itemsTokens(xs, (x) => infTokens(x, sig));
  const l = side(p.left);
  const r = side(p.right);
  if (l === null || r === null) return null;
  return [paren('('), ...l, structure('⇒'), ...r, paren(')')];
}

function litemTokens(p: LItemPat, sig: Signature): Token[] | null {
  const l = labelTokens(p.label);
  const b = infTokens(p.body, sig);
  return l === null || b === null ? null : [...l, ...b];
}

// ---- sequents

function sequentTokens(pat: SequentPat, calc: Calculus): Token[] | null {
  const sig = calc.signature;
  const fs = (xs: readonly Item<FormulaPat>[]): Token[] | null =>
    itemsTokens(xs, (p) => fpTokens(p, sig));
  const sides = (...parts: (Token[] | null)[]): Token[] | null => {
    const out: Token[] = [];
    for (const p of parts) {
      if (p === null) return null;
      out.push(...p);
    }
    return out;
  };
  switch (pat.fmt) {
    case 'two':
      return sides(fs(pat.left), [structure(calc.format.arrow ?? '⇒')], fs(pat.right));
    case 'anti':
      return sides(fs(pat.left), [structure('⇏')], fs(pat.right));
    case 'one':
      return sides([structure('⊢')], fs(pat.items));
    case 'three':
      return sides(fs(pat.zero), [structure('|')], fs(pat.half), [structure('|')], fs(pat.one));
    case 'labelled': {
      const side = (xs: readonly Item<LItemPat>[]): Token[] | null =>
        itemsTokens(
          xs,
          (x) => litemTokens(x, sig),
          (it) => {
            const l = labelTokens(it.label);
            return l === null ? null : [...l, hole(it.name, 'context')];
          },
        );
      return sides(side(pat.left), [structure('⇒')], side(pat.right));
    }
    case 'meta': {
      const side = (xs: readonly Item<SequentPat>[]): Token[] | null => {
        const inner = itemsTokens(xs, (x) => sequentTokens(x, calc), null, structure(';'));
        return inner === null ? null : [paren('['), ...inner, paren(']')];
      };
      const level = [...String(pat.level)].map((d) => SUB.charAt(Number(d))).join('');
      return sides(
        side(pat.premises),
        [structure(`${pat.anti ? '⇏' : '⇒'}${level}`)],
        side(pat.conclusions),
      );
    }
    case 'struct':
      // display and bunch sequents: one `sequent` hole, with no blocks for structure operators
      return [hole('S', 'sequent')];
    case 'hyper': {
      const inner = itemsTokens(
        pat.components,
        (x) => sequentTokens(x, calc),
        null,
        structure('‖'),
        'sequent',
      );
      return inner;
    }
    case 'svar':
      return [hole(pat.name, 'sequent')];
  }
}

/** The axiom blocks of a calculus: every rule with no premises, in the order of the calculus. */
export function axiomsOf(calc: Calculus): AxiomBlock[] {
  const out: AxiomBlock[] = [];
  for (const r of calc.rules.values()) {
    if (r.premises.length !== 0) continue;
    const tokens = sequentTokens(r.conclusion, calc);
    out.push({
      ruleId: r.id,
      label: r.label.unicode,
      role: r.role,
      tokens,
      text: tokens === null ? '' : tokensToText(tokens),
      conditions: r.conditions,
    });
  }
  return out;
}

// ------------------------------------------------------------------ conditions as notes

export type Translate = (key: Key, params?: Params) => string;

function classText(c: FormulaClass, t: Translate, sig: Signature): string {
  const glyph = (id: string): string => sig.connectives.get(id)?.unicode ?? id;
  if (typeof c === 'string') return t(`builder.cls.${c}` as Key);
  if ('pred' in c)
    return t('builder.cls.predId', { id: sig.predicates.get(c.pred)?.unicode ?? c.pred });
  if ('const' in c) return t('builder.cls.constId', { id: glyph(c.const) });
  if ('negConst' in c) return t('builder.cls.negConst', { id: glyph(c.negConst) });
  if ('built' in c) {
    return t('builder.cls.built', { id: sig.predicates.get(c.built)?.unicode ?? c.built });
  }
  return t('builder.cls.head', { id: glyph(c.head) });
}

function patText(p: FormulaPat, sig: Signature): string {
  const ts = fpTokens(p, sig);
  return ts === null ? '…' : tokensToText(ts);
}

/** A condition of a rule as a sentence, so the user knows what the kernel will ask of the filling. */
export function describeCondition(c: Condition, t: Translate, sig: Signature): string {
  const classes = (cls: readonly FormulaClass[]): string =>
    cls.map((x) => classText(x, t, sig)).join(' / ');
  switch (c.kind) {
    case 'is':
      return t('builder.cond.is', { v: c.fvar, cls: classes(c.cls) });
    case 'each':
      return t('builder.cond.each', { v: c.cvar, cls: classes(c.cls) });
    case 'nonempty':
    case 'empty':
      return t(`builder.cond.${c.kind}` as Key, { v: c.cvar });
    case 'disjoint':
      return t('builder.cond.disjoint', { a: c.a, b: c.b });
    case 'noComplementary':
      return t('builder.cond.noComplementary', { v: c.cvar });
    case 'contains':
    case 'lacks':
      return t(`builder.cond.${c.kind}` as Key, { v: c.cvar, pat: patText(c.pat, sig) });
    case 'notEmptySequent':
      return t('builder.cond.notEmptySequent', { v: c.svar });
    case 'axiomInstances':
      return t('builder.cond.axiomInstances', { v: c.cvar, calculus: c.calculus });
    case 'fresh':
      return t('builder.cond.fresh', { v: c.tvar });
    case 'semValid': {
      const side = (items: (typeof c.seq)['left']): string =>
        items
          .map((i) => (i.kind === 'one' ? patText(i.pat, sig) : i.kind === 'cvar' ? i.name : '…'))
          .join(', ');
      return t('builder.cond.semValid', { seq: `${side(c.seq.left)} ⇒ ${side(c.seq.right)}` });
    }
    case 'not':
      return t('builder.cond.not', { c: describeCondition(c.c, t, sig) });
    case 'any':
      return t('builder.cond.any', {
        cs: c.cs.map((x) => describeCondition(x, t, sig)).join('; '),
      });
  }
}

// ------------------------------------------------------------------ dropping a block

export type DropRejection =
  | { readonly code: 'step'; readonly why: Rejection }
  | { readonly code: 'premises' }
  | { readonly code: 'holes' }
  | { readonly code: 'noSchema' }
  | { readonly code: 'unreadable'; readonly failure: ReadFailure };

export type BlockDrop =
  /** Write the schema (with its holes) and set the rule, in one step. */
  | { readonly kind: 'insert'; readonly tokens: readonly Token[]; readonly caret: number }
  /** The sequent is already written and the rule fits: only the rule is set. */
  | { readonly kind: 'close' }
  | { readonly kind: 'reject'; readonly why: DropRejection };

/** Caret of a freshly written schema: just after its first hole, or at the end. */
export function schemaCaret(tokens: readonly Token[]): number {
  const first = holeIndexes(tokens)[0];
  return first === undefined ? tokens.length : first + 1;
}

/** What a block does on a free space (a new tree). */
export function planFree(block: AxiomBlock): BlockDrop {
  return block.tokens === null
    ? { kind: 'reject', why: { code: 'noSchema' } }
    : { kind: 'insert', tokens: block.tokens, caret: schemaCaret(block.tokens) };
}

/**
 * What a block does on a node: write the schema on an empty one; close a leaf that is already
 * written when the rule fits it (the kernel's own check, `checkStep` with no premises); refuse
 * anything else with its reason. Nothing here changes the draft: the caller applies the plan.
 */
export function planOnNode(
  reg: Registry,
  logic: CompiledLogic,
  block: AxiomBlock,
  node: Pick<DraftNode, 'tokens' | 'children'>,
): BlockDrop {
  if (node.children.length > 0) return { kind: 'reject', why: { code: 'premises' } };
  if (node.tokens.length === 0) return planFree(block);
  if (hasHoles(node.tokens)) return { kind: 'reject', why: { code: 'holes' } };
  const read = readSequent(reg, logic, node.tokens);
  if (read.kind === 'error') {
    return { kind: 'reject', why: { code: 'unreadable', failure: read.failure } };
  }
  if (read.kind !== 'ok') return { kind: 'reject', why: { code: 'holes' } };
  const step = checkStep(logic.calculus, block.ruleId, read.sequent, []);
  return step.kind === 'rejected'
    ? { kind: 'reject', why: { code: 'step', why: step.why } }
    : { kind: 'close' };
}
