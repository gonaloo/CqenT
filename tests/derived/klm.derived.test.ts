// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

/**
 * P6.2c: facts marked [D] in docs/fichas/klm.md and properties checked on RANDOM samples of models
 * (a sample is not a proof), for the compiled logics. Source: Kraus, Lehmann and Magidor 1990
 * (KLM90; arXiv cs/0202021, arXiv page numbers). The rules under test are those of logics/klm.yaml.
 */
import fc from 'fast-check';
import { describe, expect } from 'vitest';
import { checkCondition } from '../../core/rules/conditions';
import { instantiate } from '../../core/rules/instantiate';
import type { Calculus } from '../../core/rules/types';
import { refuteKLM } from '../../core/semantics/preferential';
import type { PrefKind, PrefModel } from '../../core/semantics/preferential';
import type { Formula } from '../../core/syntax/formula';
import { derived } from '../helpers/fact';
import { calcOf } from '../helpers/klm-derive';
import { F, classOk, modelArb, modelSatisfies } from '../helpers/klm-eval';
import { reg } from '../helpers/registry';

const FC = { seed: 20261231, numRuns: 60 };
const POOL = ['p', 'q', '¬p', 'p ∧ q', 'p ∨ q', '⊤'].map(F);

type Instance = {
  readonly rule: string;
  readonly premises: (readonly [Formula, Formula])[];
  readonly conclusion: readonly [Formula, Formula];
};

/** Names of the formula metavariables of a rule. */
function metas(x: unknown, out: Set<string>): Set<string> {
  if (Array.isArray(x)) x.forEach((y) => metas(y, out));
  else if (typeof x === 'object' && x !== null) {
    const o = x as { kind?: unknown; name?: unknown };
    if (o.kind === 'fvar' && typeof o.name === 'string') out.add(o.name);
    Object.values(x).forEach((y) => metas(y, out));
  }
  return out;
}

/** Every instance over POOL of the rules of `calc` whose side conditions hold. */
function instances(calc: Calculus): Instance[] {
  const out: Instance[] = [];
  for (const rule of calc.rules.values()) {
    const names = [...metas([rule.premises, rule.conclusion, rule.conditions], new Set())];
    for (let code = 0; code < POOL.length ** names.length; code++) {
      const f = new Map(
        names.map((n, i) => [n, POOL[Math.floor(code / POOL.length ** i) % POOL.length]!] as const),
      );
      const subst = { f, c: new Map(), l: new Map() };
      if (!rule.conditions.every((c) => checkCondition(c, subst, calc))) continue;
      const pair = (pat: unknown): readonly [Formula, Formula] => {
        const s = instantiate(pat as never, subst, calc.signature, 'multiset');
        if (s.fmt !== 'two') throw new Error('not two-sided');
        return [s.left[0] as Formula, s.right[0] as Formula];
      };
      out.push({
        rule: rule.id,
        premises: rule.premises.map(pair),
        conclusion: pair(rule.conclusion),
      });
    }
  }
  return out;
}

/** The first rule instance the relation of `m` does not respect, or null. */
function broken(m: PrefModel, list: readonly Instance[]): string | null {
  const memo = new Map<string, boolean>();
  const holds = ([a, b]: readonly [Formula, Formula]): boolean => {
    const key = `${POOL.indexOf(a)}|${JSON.stringify(a)}|${JSON.stringify(b)}`;
    let v = memo.get(key);
    if (v === undefined) {
      v = modelSatisfies(m, a, b);
      memo.set(key, v);
    }
    return v;
  };
  const bad = list.find((i) => i.premises.every(holds) && !holds(i.conclusion));
  return bad === undefined ? null : `${bad.rule}: ${JSON.stringify(bad)}`;
}

/** Each system is closed under the relations of these classes of models (ficha 5.2, KLM-X-02). */
const CLOSED: readonly (readonly [PrefKind, readonly string[]])[] = [
  ['cumulative', ['klm-c']],
  ['cumulative-ordered', ['klm-c', 'klm-cl']],
  ['preferential', ['klm-c', 'klm-cl', 'klm-p']],
  ['simple-cumulative', ['klm-c', 'klm-cl', 'klm-cm']],
  ['preferential-simple', ['klm-c', 'klm-cl', 'klm-p', 'klm-cm', 'klm-m']],
];

describe('KLM: the rules of each system are sound for its class (sample)', () => {
  const lists = new Map<string, Instance[]>();
  const of = (id: string): Instance[] => {
    let l = lists.get(id);
    if (l === undefined) lists.set(id, (l = instances(calcOf(id))));
    return l;
  };
  const check = (kind: PrefKind, ids: readonly string[]): void => {
    fc.assert(
      fc.property(modelArb(kind, 2, 4), (m) => {
        for (const id of ids) expect(broken(m, of(id)), `${id} on ${kind}`).toBeNull();
      }),
      FC,
    );
  };

  derived(
    'KLM-C-06 (sample)',
    'KLM90 Lema 7, p. 18: la relacion de un modelo acumulativo suave cierra C',
    () => check('cumulative', ['klm-c']),
    60_000,
  );

  derived(
    'KLM-X-02 (sample)',
    'klm.md 6.6 [D]: M ⊂ P ⊂ CL ⊂ C y M ⊂ CM ⊂ CL ⊂ C (cierre por clases de modelos)',
    () => {
      for (const [kind, ids] of CLOSED.slice(1)) check(kind, ids);
    },
    180_000,
  );

  derived(
    'KLM-X-02 (strict)',
    'klm.md 6.6 [D]: las inclusiones son estrictas y P y CM son incomparables',
    () => {
      const spec = (kind: PrefKind) => ({ kind, maxStates: 4, maxAtoms: 3 });
      const A = (a: string, c: string) => ({ ante: F(a), cons: F(c) });
      // a relation of P (preferential) that is not closed under CM: Mono fails
      expect(refuteKLM(spec('preferential'), [A('p', 'q')], A('p ∧ r', 'q'))).not.toBeNull();
      // a relation of CM (simple cumulative) that is not closed under P: Or fails
      expect(
        refuteKLM(spec('simple-cumulative'), [A('p', 'r'), A('q', 'r')], A('p ∨ q', 'r')),
      ).not.toBeNull();
    },
  );

  derived('KLM-CL-04b', 'klm.md 6.2 [D]: Or no es derivable en CL (refutador de klm-cl)', () => {
    const spec = reg.logic('klm-cl').preferential!;
    expect(spec.modelKinds).toContain('simple-cumulative');
    const r = refuteKLM(
      { kind: 'simple-cumulative', maxStates: spec.maxStates, maxAtoms: spec.maxAtoms },
      [
        { ante: F('a'), cons: F('c') },
        { ante: F('b'), cons: F('c') },
      ],
      { ante: F('a ∨ b'), cons: F('c') },
    );
    expect(r).not.toBeNull();
    expect(classOk('cumulative-ordered', r!.model)).toBe(true);
  });

  derived(
    'KLM-C-05 (sample)',
    'KLM90 Lema 1, p. 13: si A |∼ B, A y A ∧ B tienen las mismas consecuencias',
    () => {
      let nonVacuous = 0;
      fc.assert(
        fc.property(modelArb('cumulative', 2, 4), (m) => {
          for (const a of POOL) {
            for (const b of POOL) {
              if (!modelSatisfies(m, a, b)) continue;
              nonVacuous++;
              const ab: Formula = { kind: 'app', op: 'and', args: [a, b] };
              for (const c of POOL) {
                expect(modelSatisfies(m, a, c)).toBe(modelSatisfies(m, ab, c));
              }
            }
          }
        }),
        FC,
      );
      expect(nonVacuous).toBeGreaterThan(100);
    },
  );
});
