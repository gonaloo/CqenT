// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// What the side panel offers for a logic. Everything comes from the data of the logic (its
// signature, the format of its sequents, its rules): there is no case for a particular logic.

import type { CompiledLogic } from '../../core/definitions/types';
import type { Condition, RuleSchema } from '../../core/rules/types';
import { printFormula } from '../../core/syntax/print';
import { symbolTable } from '../../core/syntax/signature';
import type { Signature } from '../../core/syntax/signature';
import { isVariable } from '../../core/syntax/signature';
import { axiomsOf } from './axioms';
import type { AxiomBlock } from './axioms';
import { connectiveToken } from './tokens';
import type { Token } from './tokens';

export type PaletteGroupId =
  | 'atoms'
  | 'connectives'
  | 'quantifiers'
  | 'terms'
  | 'constants'
  | 'predicates'
  | 'names'
  | 'quotes'
  | 'structure'
  | 'parens';

export type PaletteItem = {
  /** Stable id inside its group (connective id, or the text of a structural symbol). */
  readonly id: string;
  readonly token: Token;
  /** The connective is defined by an abbreviation of the logic (¬A ∨ B, ...). */
  readonly abbreviation?: true;
  /** The connective is the negation of atoms of the logic (A^⊥ only on atoms). */
  readonly atomNegation?: true;
  /** A name of the environment: what it denotes (printed with the signature). */
  readonly denotes?: string;
  /** A predicate of the language (`T`), or the opening / closing mark of a quotation. */
  readonly role?: 'predicate' | 'quote-open' | 'quote-close';
};

export type PaletteGroup = { readonly id: PaletteGroupId; readonly items: readonly PaletteItem[] };

export type RuleRole = RuleSchema['role'];
export type PaletteRule = {
  readonly ruleId: string;
  readonly label: string;
  /** Set for the rules with an eigenvariable: the panel says what the kernel will ask. */
  readonly conditions?: readonly Condition[];
};
export type RuleGroup = { readonly role: RuleRole; readonly rules: readonly PaletteRule[] };

export type Palette = {
  readonly groups: readonly PaletteGroup[];
  /** Every rule of the calculus by role (the axiom blocks are in the list too). */
  readonly ruleGroups: readonly RuleGroup[];
  /** Variables a quantifier can bind (first order only). */
  readonly variables: readonly string[];
  /** The rules with no premises, whole: the panel offers them as blocks instead of plain rules. */
  readonly axioms: readonly AxiomBlock[];
};

export const BASE_ATOMS: readonly string[] = ['p', 'q', 'r', 's'];
export const RULE_ROLES: readonly RuleRole[] = ['axiom', 'operational', 'structural'];

const ATOM_NAME = /^[a-z][A-Za-z0-9_'′]*$/;

const SUB = '₀₁₂₃₄₅₆₇₈₉';
const subscript = (n: number): string =>
  [...String(n)].map((d) => SUB.charAt(Number(d))).join('');

/** Is `name` usable as an atom in this signature (lowercase, and not a word symbol)? */
export function isAtomName(name: string, sig: Signature): boolean {
  // a declared name is not an atom: it denotes a formula (V5)
  // nor is a first-order variable or function symbol an atom
  return (
    ATOM_NAME.test(name) &&
    !symbolTable(sig).words.has(name) &&
    !sig.names.has(name) &&
    !isVariable(sig, name) &&
    !sig.functions.has(name)
  );
}

const item = (text: string, kind: Token['kind'] = 'structure'): PaletteItem => ({
  id: text,
  token: { kind, text },
});

/** Structural symbols of a sequent format. */
function structureFor(logic: CompiledLogic): PaletteItem[] {
  const fmt = logic.calculus.format;
  switch (fmt.fmt) {
    case 'two':
      // the turnstile of the format: `⇒` (default), `⊢` (Hilbert, natural deduction) or `|∼` (KLM)
      return [item(fmt.arrow ?? '⇒'), item(',')];
    case 'anti':
      return [item('⇏'), item(',')];
    case 'one':
      return [item('⊢'), item(',')];
    case 'three':
      return [item('|'), item(',')];
    case 'struct': {
      // every structural operator the logic declares, with its glyph
      const ops = [...logic.calculus.signature.structOps.values()].map((o): PaletteItem => ({
        id: o.id,
        token: {
          kind: 'structure',
          text: o.unicode,
          ...(o.fixity === 'postfix' ? { postfix: true as const } : {}),
        },
      }));
      return [item('⇒'), ...ops];
    }
    case 'hyper':
      return [item('‖'), item('⇒'), item(',')];
    case 'labelled':
      return [item('s:', 'label'), item('t:', 'label'), item('⇒'), item(',')];
    case 'meta': {
      const level = Math.max(1, fmt.level ?? 1);
      const arrows: PaletteItem[] = [];
      for (let n = 1; n <= level; n++) arrows.push(item(`⇒${subscript(n)}`));
      return [
        item('[', 'paren'),
        item(';'),
        item(']', 'paren'),
        ...arrows,
        item('⇒'),
        item(','),
      ];
    }
  }
}

/**
 * The palette of a logic. `extraAtoms` are the atoms added by the user or already present in
 * the draft; names that are not valid atoms of the signature are ignored.
 */
export function paletteFor(logic: CompiledLogic, extraAtoms: readonly string[] = []): Palette {
  const sig = logic.calculus.signature;
  const atomNames: string[] = [];
  for (const a of [...BASE_ATOMS, ...extraAtoms]) {
    if (!atomNames.includes(a) && isAtomName(a, sig)) atomNames.push(a);
  }
  const connectives: PaletteItem[] = [];
  const constants: PaletteItem[] = [];
  const quantifiers: PaletteItem[] = [];
  for (const d of sig.connectives.values()) {
    const token = connectiveToken(d.unicode, d.arity, d.fixity);
    const it: PaletteItem = {
      id: d.id,
      token,
      ...(sig.abbreviations.has(d.id) ? { abbreviation: true as const } : {}),
      ...(sig.atomNegation === d.id ? { atomNegation: true as const } : {}),
    };
    if (d.binder === true) {
      quantifiers.push({ ...it, token: { ...token, binder: true } });
    } else (d.arity === 0 ? constants : connectives).push(it);
  }
  const variables = [...sig.variables.names];
  const terms: PaletteItem[] = [
    ...variables.map((v) => item(v, 'atom')),
    ...[...sig.functions.keys()].map((f) => item(f, 'atom')),
  ];
  // quotation marks only make sense for the truth predicates, not for first-order ones
  const quoting = sig.predicates.size > 0 && variables.length === 0;
  // the truth predicate (T, Val), the names declared in the signature and the marks of a quotation:
  // all of them read from the signature, so a logic without a predicate offers none
  const predicates: PaletteItem[] = [...sig.predicates.values()].map((p) => ({
    id: p.id,
    token: { kind: 'connective', text: p.unicode },
    role: 'predicate' as const,
  }));
  const names: PaletteItem[] = [...sig.names].map(([id, den]) => {
    let text: string;
    try {
      text = printFormula(den, sig, 'unicode');
    } catch {
      text = '?';
    }
    return { id, token: { kind: 'constant', text: id }, denotes: text };
  });
  const quotes: PaletteItem[] =
    !quoting
      ? []
      : [
          { id: '⌜', token: { kind: 'paren', text: '⌜' }, role: 'quote-open' as const },
          { id: '⌝', token: { kind: 'paren', text: '⌝' }, role: 'quote-close' as const },
        ];
  const groups: PaletteGroup[] = [
    { id: 'atoms', items: atomNames.map((a) => item(a, 'atom')) },
    { id: 'connectives', items: connectives },
    { id: 'quantifiers', items: quantifiers },
    { id: 'terms', items: terms },
    { id: 'constants', items: constants },
    { id: 'predicates', items: predicates },
    { id: 'names', items: names },
    { id: 'quotes', items: quotes },
    { id: 'structure', items: structureFor(logic) },
    { id: 'parens', items: [item('(', 'paren'), item(')', 'paren')] },
  ];
  const ruleGroups = RULE_ROLES.map((role) => ({
    role,
    rules: [...logic.calculus.rules.values()]
      .filter((r) => r.role === role)
      .map((r) => ({
        ruleId: r.id,
        label: r.label.unicode,
        ...(r.conditions.some((c) => c.kind === 'fresh') ? { conditions: r.conditions } : {}),
      })),
  })).filter((g) => g.rules.length > 0);
  return {
    groups: groups.filter((g) => g.items.length > 0),
    ruleGroups,
    variables,
    axioms: axiomsOf(logic.calculus),
  };
}
