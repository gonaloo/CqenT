// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { parseCondition, parsePremisePat, parseSequentPat } from '../../core/rules/parsePattern';
import type { Calculus, RuleSchema, Subst } from '../../core/rules/types';
import type { Formula } from '../../core/syntax/formula';
import { parseFormula } from '../../core/syntax/parse';
import type { Signature } from '../../core/syntax/signature';
import type { Inf, LItem, Sequent, SequentFormat } from '../../core/sequents/types';

type FVal = Formula | Inf | Sequent;
type CVal = readonly (Formula | LItem | Inf | Sequent)[];

type RuleSpec = {
  id: string;
  premises?: (string | { each: { bind: string; over: string }; seq: string })[];
  conclusion: string;
  when?: string[];
  role?: RuleSchema['role'];
  params?: Record<string, number>;
};

export function mkRule(sig: Signature, spec: RuleSpec): RuleSchema {
  const opts = { vars: true, ...(spec.params ? { params: spec.params } : {}) };
  const premises = (spec.premises ?? []).map((p) => parsePremisePat(p, sig, opts));
  return {
    id: spec.id,
    label: { unicode: spec.id, latex: spec.id },
    premises,
    conclusion: parseSequentPat(spec.conclusion, sig, opts),
    conditions: (spec.when ?? []).map((c) => parseCondition(c, sig, spec.id)),
    role: spec.role ?? (premises.length === 0 ? 'axiom' : 'operational'),
  };
}

export function mkCalculus(
  id: string,
  signature: Signature,
  format: SequentFormat,
  rules: RuleSchema[],
  subcalculi: Calculus[] = [],
): Calculus {
  return {
    id,
    signature,
    format,
    rules: new Map(rules.map((r) => [r.id, r])),
    subcalculi: new Map(subcalculi.map((c) => [c.id, c])),
  };
}

/** Build a substitution from plain records. */
export function subst(
  f: Record<string, FVal> = {},
  c: Record<string, CVal> = {},
  extra: Partial<Subst> = {},
): Subst {
  return { f: new Map(Object.entries(f)), c: new Map(Object.entries(c)), l: new Map(), ...extra };
}

export const fm = (text: string, sig: Signature): Formula => parseFormula(text, sig);
