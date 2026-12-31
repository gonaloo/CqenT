// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Sequent calculi S⁺_{X/Y} (validity) and S⁻_{X/Y} (invalidity) of metainferences of any level,
// generated as data in memory from the level n-1 calculi of X and Y [DP22 Defs. 4.1-4.14;
// PD23 Defs. 8.2.4-8.2.17; forms checked in docs/fichas/metainferencial-calculos.md, annex A.1].
//
// A level-n sequent `[Γ] ⇒ₙ [δ]` is derivable in S⁺_{X/Y} iff it is globally valid in X/Y, and
// `[Γ] ⇏ₙ [δ]` is derivable in S⁻_{X/Y} iff it is globally invalid (SET-MET: one conclusion).
// The rules are the translations of the rules of the calculi of level n-1, each read as a rule
// between level-n sequents:
//   τ⁺(R)  for R in S⁺_Y     τ⁻(R') for R' in S⁻_X          (S⁺_{X/Y})
//   τ⁺⁻(axioms)              τ^{R+}(R) for R in S⁺_X
//   τ^{R-}(R') for R' in S⁻_Y                               (S⁻_{X/Y})
// plus the weakenings of Defs. 8.2.5 and 8.2.10. The calculi are ordinary `Calculus` values: the
// kernel verifies every step (the axioms of S⁻ through `axiomInstances` and `subcalculi`).

import type { Registry } from '../definitions/registry';
import type {
  Calculus,
  Condition,
  Item,
  PremisePat,
  RuleSchema,
  SequentPat,
} from '../rules/types';

// ------------------------------------------------------------------ specifications

export type BaseId = 'st' | 'ts' | 'k3' | 'lp';
/** A logic of the hierarchy: ST, TS, K3 or LP at level 0, or `X/Y` with X, Y of the same level. */
export type SxySpec =
  | { readonly kind: 'base'; readonly id: BaseId }
  | { readonly kind: 'pair'; readonly prem: SxySpec; readonly conc: SxySpec };

export const base = (id: BaseId): SxySpec => ({ kind: 'base', id });
export const pair = (prem: SxySpec, conc: SxySpec): SxySpec => ({ kind: 'pair', prem, conc });

export class SxyError extends Error {}

export function specLevel(s: SxySpec): number {
  if (s.kind === 'base') return 0;
  const a = specLevel(s.prem);
  const b = specLevel(s.conc);
  if (a !== b) throw new SxyError('X and Y of X/Y must have the same level');
  return a + 1;
}

export function specKey(s: SxySpec): string {
  if (s.kind === 'base') return s.id;
  const side = (x: SxySpec): string => (x.kind === 'base' ? x.id : `(${specKey(x)})`);
  return `${side(s.prem)}/${side(s.conc)}`;
}

/** `st/ts` or `(ts/st)/(st/ts)`: an X/Y with X and Y built from the four basic logics. */
export function parseSpec(text: string): SxySpec {
  const t = text.trim().toLowerCase().replace(/\s+/g, '');
  let i = 0;
  const fail = (): never => {
    throw new SxyError(`Cannot parse the logic '${text}'`);
  };
  const term = (): SxySpec => {
    if (t.charAt(i) === '(') {
      i++;
      const s = expr();
      if (t.charAt(i) !== ')') return fail();
      i++;
      return s;
    }
    const m = /^(st|ts|k3|lp)/.exec(t.slice(i));
    if (m === null) return fail();
    i += (m[1] as string).length;
    return base(m[1] as BaseId);
  };
  const expr = (): SxySpec => {
    const a = term();
    if (t.charAt(i) === '/') {
      i++;
      return pair(a, term());
    }
    return a;
  };
  const s = expr();
  if (i < t.length) return fail();
  specLevel(s);
  return s;
}

// ------------------------------------------------------------------ pattern helpers

const one = (pat: SequentPat): Item<SequentPat> => ({ kind: 'one', pat });
const cvar = (name: string): Item<SequentPat> => ({ kind: 'cvar', name });
const svar = (name: string): SequentPat => ({ fmt: 'svar', name });
const meta = (
  level: number,
  anti: boolean,
  premises: readonly Item<SequentPat>[],
  conclusions: readonly Item<SequentPat>[],
): SequentPat => ({ fmt: 'meta', level, anti, premises, conclusions });

/** ∅₀ = (∅ ⇒ ∅), ∅ᵢ₊₁ = (∅ ⇒ᵢ₊₁ ∅ᵢ) [DP22 p. 336; PD23 p. 97]. */
export function emptyPat(level: number): SequentPat {
  if (level === 0) return { fmt: 'two', left: [], right: [] };
  return meta(level, false, [], [one(emptyPat(level - 1))]);
}

/** The same object read as a validity claim: `Γ ⇏ Δ` becomes `Γ ⇒ Δ` (the ° of the sources). */
function flip(p: SequentPat): SequentPat {
  if (p.fmt === 'anti') return { fmt: 'two', left: p.left, right: p.right };
  if (p.fmt === 'meta') return { ...p, anti: false };
  throw new SxyError(`Cannot read a '${p.fmt}' pattern as an antisequent`);
}

function single(r: RuleSchema, p: PremisePat): SequentPat {
  if (p.fmt === 'each') throw new SxyError(`Rule '${r.id}': variadic premises are not lifted`);
  return p;
}

const L = (u: string, l: string): { unicode: string; latex: string } => ({ unicode: u, latex: l });

function tau(
  prefix: string,
  u: string,
  l: string,
  r: RuleSchema,
  premises: readonly PremisePat[],
  conclusion: SequentPat,
  conditions: readonly Condition[],
): [string, RuleSchema] {
  const id = `${prefix}_${r.id}`;
  return [
    id,
    {
      id,
      label: L(`${u}(${r.label.unicode})`, `${l}(${r.label.latex})`),
      premises,
      conclusion,
      conditions,
      role: r.role,
      ...(r.structural !== undefined ? { structural: r.structural } : {}),
      ...(r.source !== undefined ? { source: r.source } : {}),
    },
  ];
}

// ------------------------------------------------------------------ the calculi

export type SxyCalculi = {
  readonly spec: SxySpec;
  readonly level: number;
  /** S⁺: derives `[Γ] ⇒ₙ [δ]` exactly when it is globally valid. */
  readonly plus: Calculus;
  /** S⁻: derives `[Γ] ⇏ₙ [δ]` exactly when it is globally invalid. */
  readonly minus: Calculus;
};

/** Names used by the structural rules and the translations; the tactic builds proofs with them. */
export const RULE = {
  tauPlus: (id: string): string => `tp_${id}`,
  tauMinus: (id: string): string => `tm_${id}`,
  rPlus: (id: string): string => `rp_${id}`,
  rMinus: (id: string): string => `rm_${id}`,
  axiom: (id: string): string => `axpm_${id}`,
  weakenUp: 'wup',
  weakenDown: 'wdown',
  weakenIn: 'win',
  antiWeakenUp: 'awup',
  antiWeakenDown: 'awdown',
} as const;

/** Variable names of level n (so that nested patterns of lower levels never clash). */
export const vars = (n: number): { omega: string; chi: string; xi: string } => ({
  omega: n === 1 ? 'Ω' : `Ω${n}`,
  chi: n === 1 ? 'χ' : `χ${n}`,
  xi: n === 1 ? 'Ξ' : `Ξ${n}`,
});

function mergeSub(...cs: readonly Calculus[]): Map<string, Calculus> {
  const m = new Map<string, Calculus>();
  for (const c of cs) for (const [k, v] of c.subcalculi) m.set(k, v);
  return m;
}

const isAxiom = (r: RuleSchema): boolean => r.role === 'axiom' && r.premises.length === 0;

/**
 * Lift the calculi of X and Y (level n-1) to S⁺_{X/Y} and S⁻_{X/Y} (level n). The result has the
 * context kind of the lower calculi (multisets, [DP22]) for the nested sequents; premises and
 * conclusions of the metasequents are always sets.
 */
export function liftSxy(X: SxyCalculi, Y: SxyCalculi): SxyCalculi {
  if (X.level !== Y.level) throw new SxyError('X and Y must have the same level');
  const n = X.level + 1;
  const spec = pair(X.spec, Y.spec);
  const key = specKey(spec);
  const v = vars(n);
  const ctx = Y.plus.format.ctx;
  const format = { fmt: 'meta', ctx, level: n, maxConclusions: 1 } as const;
  const empty = emptyPat(n - 1);

  // ---- S⁺_{X/Y}
  const plusRules = new Map<string, RuleSchema>();
  for (const r of Y.plus.rules.values()) {
    const [id, rule] = tau(
      'tp',
      'τ⁺',
      '\\tau^{+}',
      r,
      r.premises.map((p) => meta(n, false, [], [one(single(r, p))])),
      meta(n, false, [], [one(r.conclusion)]),
      r.conditions,
    );
    plusRules.set(id, rule);
  }
  for (const r of X.minus.rules.values()) {
    const [id, rule] = tau(
      'tm',
      'τ⁻',
      '\\tau^{-}',
      r,
      r.premises.map((p) => meta(n, false, [one(flip(single(r, p)))], [one(empty)])),
      meta(n, false, [one(flip(r.conclusion))], [one(empty)]),
      r.conditions,
    );
    plusRules.set(id, rule);
  }
  const weak = (
    id: string,
    u: string,
    l: string,
    premise: SequentPat,
    conclusion: SequentPat,
    conditions: readonly Condition[],
  ): RuleSchema => ({
    id,
    label: L(u, l),
    premises: [premise],
    conclusion,
    conditions,
    role: 'structural',
    structural: { kind: 'other' },
    search: false,
    source: { ref: 'PD23', where: 'Defs. 8.2.5, 8.2.13' },
  });
  // Weakening Up: [Γ ⇒ δ] / [Σ, Γ ⇒ δ]
  plusRules.set(
    RULE.weakenUp,
    weak(
      RULE.weakenUp,
      'Deb↑',
      '\\mathrm{W}{\\uparrow}',
      meta(n, false, [cvar('Γ')], [one(svar('δ'))]),
      meta(n, false, [cvar('Σ'), cvar('Γ')], [one(svar('δ'))]),
      [],
    ),
  );
  // Weakening Down: [Γ ⇒ ∅] / [Γ ⇒ π], π ≠ ∅
  plusRules.set(
    RULE.weakenDown,
    weak(
      RULE.weakenDown,
      'Deb↓',
      '\\mathrm{W}{\\downarrow}',
      meta(n, false, [cvar('Γ')], [one(empty)]),
      meta(n, false, [cvar('Γ')], [one(svar('π'))]),
      [{ kind: 'notEmptySequent', svar: 'π' }],
    ),
  );
  const plus: Calculus = {
    id: `s-plus:${key}`,
    signature: Y.plus.signature,
    format,
    rules: plusRules,
    subcalculi: mergeSub(X.minus, Y.plus),
  };

  // ---- S⁻_{X/Y}
  const minusRules = new Map<string, RuleSchema>();
  const instances: Condition = { kind: 'axiomInstances', cvar: v.xi, calculus: X.plus.id };
  for (const r of Y.minus.rules.values()) {
    if (isAxiom(r)) {
      // τ⁺⁻({Aⁱ_{X+}} ⇒ A_{Y-}): any set of axiom instances of S⁺_X against an axiom of S⁻_Y
      const id = `axpm_${r.id}`;
      minusRules.set(id, {
        id,
        label: L(`τ⁺⁻(${r.label.unicode})`, `\\tau^{+-}(${r.label.latex})`),
        premises: [],
        conclusion: meta(n, true, [cvar(v.xi)], [one(flip(r.conclusion))]),
        conditions: [...r.conditions, instances],
        role: 'axiom',
        source: { ref: 'PD23', where: 'Defs. 8.2.7, 8.2.10, 8.2.14, 8.2.17' },
      });
    } else {
      const [id, rule] = tau(
        'rm',
        'τ^{R−}',
        '\\tau^{R-}',
        r,
        r.premises.map((p) => meta(n, true, [cvar(v.omega)], [one(flip(single(r, p)))])),
        meta(n, true, [cvar(v.omega)], [one(flip(r.conclusion))]),
        r.conditions,
      );
      minusRules.set(id, rule);
    }
  }
  for (const r of X.plus.rules.values()) {
    if (isAxiom(r)) continue; // axioms enter through the axiom schema and Weakening Inside
    const [id, rule] = tau(
      'rp',
      'τ^{R+}',
      '\\tau^{R+}',
      r,
      [
        meta(
          n,
          true,
          [...r.premises.map((p) => one(single(r, p))), cvar(v.omega)],
          [one(svar(v.chi))],
        ),
      ],
      meta(n, true, [one(r.conclusion), cvar(v.omega)], [one(svar(v.chi))]),
      r.conditions,
    );
    minusRules.set(id, rule);
  }
  // Weakening Inside: [Γ ⇏ δ] / [Γ, {Aⁱ_{X+}} ⇏ δ]
  minusRules.set(
    RULE.weakenIn,
    weak(
      RULE.weakenIn,
      'Deb↔',
      '\\mathrm{W}{\\leftrightarrow}',
      meta(n, true, [cvar('Γ')], [one(svar('δ'))]),
      meta(n, true, [cvar('Γ'), cvar(v.xi)], [one(svar('δ'))]),
      [instances],
    ),
  );
  // Anti-Weakening Up: [Σ, Γ ⇏ δ] / [Γ ⇏ δ]
  minusRules.set(
    RULE.antiWeakenUp,
    weak(
      RULE.antiWeakenUp,
      'ADeb↑',
      '\\mathrm{AW}{\\uparrow}',
      meta(n, true, [cvar('Σ'), cvar('Γ')], [one(svar('δ'))]),
      meta(n, true, [cvar('Γ')], [one(svar('δ'))]),
      [],
    ),
  );
  // Anti-Weakening Down: [Γ ⇏ π] / [Γ ⇏ ∅], π ≠ ∅
  minusRules.set(
    RULE.antiWeakenDown,
    weak(
      RULE.antiWeakenDown,
      'ADeb↓',
      '\\mathrm{AW}{\\downarrow}',
      meta(n, true, [cvar('Γ')], [one(svar('π'))]),
      meta(n, true, [cvar('Γ')], [one(empty)]),
      [{ kind: 'notEmptySequent', svar: 'π' }],
    ),
  );
  const minus: Calculus = {
    id: `s-minus:${key}`,
    signature: Y.plus.signature,
    format,
    rules: minusRules,
    subcalculi: new Map([...mergeSub(X.plus, Y.minus), [X.plus.id, X.plus]]),
  };
  return { spec, level: n, plus, minus };
}

// ------------------------------------------------------------------ from the registry

const cache = new WeakMap<Registry, Map<string, SxyCalculi>>();

/** S⁺ and S⁻ of `spec`: level 0 from the registry (`s-plus-x`, `s-minus-x`), the rest generated. */
export function sxyCalculi(reg: Registry, spec: SxySpec): SxyCalculi {
  let m = cache.get(reg);
  if (m === undefined) {
    m = new Map();
    cache.set(reg, m);
  }
  const key = specKey(spec);
  const hit = m.get(key);
  if (hit !== undefined) return hit;
  let out: SxyCalculi;
  if (spec.kind === 'base') {
    out = {
      spec,
      level: 0,
      plus: reg.logic(`s-plus-${spec.id}`).calculus,
      minus: reg.logic(`s-minus-${spec.id}`).calculus,
    };
  } else {
    out = liftSxy(sxyCalculi(reg, spec.prem), sxyCalculi(reg, spec.conc));
  }
  m.set(key, out);
  return out;
}
