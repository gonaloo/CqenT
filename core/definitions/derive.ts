// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// `derive.inverses` (P2.3): rules generated from the rules of a logic. For every premise of an operational
// rule, the rule that goes from the conclusion of the original rule to that premise (the "double line"
// reading of [DaRe21 Def. 2.2] and the inverses of [Fre16 p. 121]). The generated rules are never used by
// the proof search (`search: false`); the Constructor and the derivation-from-hypotheses search use them.
// A generated rule is only sound when it loses nothing: each premise holds the same contexts as the
// conclusion (shared contexts), no variable of a premise is missing from the conclusion and every variable
// of the conclusion occurs in some premise (a rule like ∧L₁, which forgets B, is not invertible).

import type { FormulaPat, TermPat } from '../syntax/formula';
import type { Item, RuleSchema, SequentPat } from '../rules/types';
import { DefinitionError } from './types';
import type { DeriveDoc } from './types';

type Counts = Map<string, number>;

function patVars(p: FormulaPat, out: Set<string>): void {
  switch (p.kind) {
    case 'fvar':
      out.add(p.name);
      return;
    case 'app':
      p.args.forEach((a) => patVars(a, out));
      return;
    case 'dual':
      patVars(p.arg, out);
      return;
    case 'pred':
      p.args.forEach((t) => termVars(t, out));
      return;
    case 'den':
      termVars(p.term, out);
      return;
    case 'quant':
    case 'qpat':
      patVars(p.body, out);
      return;
    case 'subst':
      // `A[t/x]`: the term variables of `t` count as names of the pattern, so that an inverse whose
      // conclusion lacks them is not generated
      patVars(p.body, out);
      termVars(p.term, out);
      return;
    default:
      return;
  }
}

function termVars(t: TermPat, out: Set<string>): void {
  if (t.kind === 'tvar') out.add(t.name);
  else if (t.kind === 'quote') patVars(t.body, out);
  else if (t.kind === 'fn') t.args.forEach((a) => termVars(a, out));
}

/** Slots of a sequent pattern with the formula variables and the multiset of context variables of each. */
function slotsOf(p: SequentPat): { names: Set<string>; contexts: Map<string, Counts> } | null {
  const sides: [string, readonly Item<FormulaPat>[]][] =
    p.fmt === 'two' || p.fmt === 'anti'
      ? [
          ['left', p.left],
          ['right', p.right],
        ]
      : p.fmt === 'one'
        ? [['items', p.items]]
        : p.fmt === 'three'
          ? [
              ['zero', p.zero],
              ['half', p.half],
              ['one', p.one],
            ]
          : [];
  if (sides.length === 0) return null;
  const names = new Set<string>();
  const contexts = new Map<string, Counts>();
  for (const [slot, items] of sides) {
    const counts: Counts = new Map();
    for (const it of items) {
      if (it.kind === 'cvar') counts.set(it.name, (counts.get(it.name) ?? 0) + 1);
      else if (it.kind === 'one' || it.kind === 'copies') patVars(it.pat, names);
      else return null; // labelled items
    }
    contexts.set(slot, counts);
  }
  return { names, contexts };
}

const sameCounts = (a: Counts, b: Counts): boolean =>
  a.size === b.size && [...a].every(([k, n]) => b.get(k) === n);

/** Variables of the conclusion that no premise mentions (the rule forgets them): its inverses are unsound. */
function forgotten(rule: RuleSchema): string[] {
  const conc = slotsOf(rule.conclusion);
  if (conc === null) return [];
  const seen = new Set<string>();
  for (const p of rule.premises) {
    if (p.fmt === 'each' || p.fmt === 'svar' || p.fmt === 'labelled' || p.fmt === 'meta') continue;
    slotsOf(p)?.names.forEach((n) => seen.add(n));
  }
  return [...conc.names].filter((n) => !seen.has(n));
}

/** Does a sequent pattern hold a mapped item (`□Δ`)? Its inverse would have to rebuild the list of arguments. */
function hasMapped(p: SequentPat): boolean {
  const sides: readonly (readonly Item<unknown>[])[] =
    p.fmt === 'two' || p.fmt === 'anti'
      ? [p.left, p.right]
      : p.fmt === 'one'
        ? [p.items]
        : p.fmt === 'three'
          ? [p.zero, p.half, p.one]
          : [];
  return sides.some((items) => items.some((it) => it.kind === 'mapped'));
}

/** Why the inverse of premise `premise` of `rule` would be unsound or ill-formed, or null when it is fine. */
function problem(rule: RuleSchema, premise: SequentPat): string | null {
  if (hasMapped(rule.conclusion) || hasMapped(premise)) {
    return 'the rule has a mapped context (□Δ), whose inverse is not generated (it would have to bind the list of arguments from the formulas of the conclusion)';
  }
  const conc = slotsOf(rule.conclusion);
  const prem = slotsOf(premise);
  if (conc === null || prem === null || rule.conclusion.fmt !== premise.fmt) {
    return 'only two-sided, one-sided and three-sided rules have inverses';
  }
  for (const [slot, counts] of conc.contexts) {
    if (!sameCounts(counts, prem.contexts.get(slot) ?? new Map())) {
      return `the contexts of the slot '${slot}' differ between premise and conclusion (split contexts)`;
    }
  }
  const lost = [...prem.names].filter((n) => !conc.names.has(n));
  if (lost.length > 0) return `the premise mentions ${lost.join(', ')}, absent from the conclusion`;
  const gone = forgotten(rule);
  if (gone.length > 0) return `the rule forgets ${gone.join(', ')} of its conclusion`;
  return null;
}

/** The generated rules of `spec` over the rules `rules` of the logic `logicId`. */
export function deriveInverses(
  rules: ReadonlyMap<string, RuleSchema>,
  spec: DeriveDoc,
  logicId: string,
): RuleSchema[] {
  const explicit = spec.inverses === 'all' ? null : spec.inverses;
  const targets: RuleSchema[] = [];
  if (explicit === null) {
    for (const r of rules.values())
      if (r.role === 'operational') targets.push(r);
  } else {
    for (const id of explicit) {
      const r = rules.get(id);
      if (r === undefined) {
        throw new DefinitionError(
          `Logic '${logicId}': derive.inverses names the unknown rule '${id}'`,
        );
      }
      if (r.role !== 'operational') {
        throw new DefinitionError(
          `Logic '${logicId}': derive.inverses: '${id}' is not an operational rule`,
        );
      }
      targets.push(r);
    }
  }
  const out: RuleSchema[] = [];
  for (const r of targets) {
    const single = r.premises.length === 1;
    r.premises.forEach((premise, i) => {
      if (premise.fmt === 'each' || premise.fmt === 'svar' || premise.fmt === 'labelled') {
        if (explicit !== null) {
          throw new DefinitionError(
            `Logic '${logicId}': derive.inverses: '${r.id}' has a variadic or labelled premise`,
          );
        }
        return;
      }
      const bad = problem(r, premise);
      if (bad !== null) {
        if (explicit !== null) {
          throw new DefinitionError(
            `Logic '${logicId}': derive.inverses: the inverse of '${r.id}' is unsound: ${bad}`,
          );
        }
        return;
      }
      const suffix = single ? '' : String(i + 1);
      const source = spec.source ?? r.source;
      out.push({
        id: `${r.id}_up${suffix}`,
        label: {
          unicode: `${r.label.unicode}↑${single ? '' : subscript(i + 1)}`,
          latex: `${r.label.latex}{\\uparrow}${single ? '' : `_{${i + 1}}`}`,
        },
        premises: [r.conclusion],
        conclusion: premise,
        conditions: r.conditions,
        role: 'operational',
        search: false,
        ...(r.connective !== undefined ? { connective: r.connective } : {}),
        ...(source !== undefined ? { source } : {}),
      });
    });
  }
  return out;
}

const SUB = '₀₁₂₃₄₅₆₇₈₉';
const subscript = (n: number): string => [...String(n)].map((d) => SUB[Number(d)] ?? d).join('');
