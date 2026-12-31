// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// P5.1a: mapped contexts `□Δ` (V23). Signatures and calculi are built in memory.
//
// Why maximal matching loses no proofs. `match` binds Δ of `□Δ` to ALL the box formulas of the
// side that no other item consumes; the rest go to the lateral context (Σ, Θ). A proof that
// would use a smaller Δ' ⊆ Δ (the other boxes in Σ/Θ) is turned into one for Δ by weakening, as
// long as the rule is monotone in Δ, i.e. enlarging Δ only adds formulas to a side of the
// premises. Checked rule by rule (structurally, see the test at the end):
//   K    Δ ⇒ A                    : Δ is plain left context.
//   K4   Δ, □Δ ⇒ A               : Δ enlarges the left side by x and □x.
//   KT   Δ ⇒ A  (+ (□⇒)₀)        : like K.
//   S4   □Δ ⇒ A                  : like K.
//   S5   □Δ ⇒ □Γ, A             : Δ on the left, Γ on the right; both plain context.
// No rule has a side condition on Δ or demands it empty (the S4 restriction Γ = ∅ is a different
// pattern, not a condition). So all the rules are monotone in Δ and in Γ, and the calculi below
// contain weakening (wL, wR), which makes that step go through.

import fc from 'fast-check';
import { describe, expect, it } from 'vitest';
import { assume, infer } from '../../core/kernel';
import type { Proof } from '../../core/kernel';
import { instantiate, InstantiationError } from '../../core/rules/instantiate';
import { MatchError, ruleCandidates } from '../../core/rules/match';
import type { Candidate } from '../../core/rules/match';
import { parseSequentPat } from '../../core/rules/parsePattern';
import { premiseVars } from '../../core/rules/patterns';
import type { Calculus, Item, RuleSchema } from '../../core/rules/types';
import { two } from '../../core/sequents/construct';
import { equalSequent } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import type { ContextKind, Sequent } from '../../core/sequents/types';
import { app, atom } from '../../core/syntax/formula';
import type { Formula, FormulaPat } from '../../core/syntax/formula';
import { makeSignature } from '../../core/syntax/signature';
import { DECLS } from '../helpers/signatures';
import { mkCalculus, mkRule, subst } from '../helpers/calc';

const sig = makeSignature([
  DECLS['neg'] as NonNullable<(typeof DECLS)['neg']>,
  DECLS['and'] as NonNullable<(typeof DECLS)['and']>,
  DECLS['imp'] as NonNullable<(typeof DECLS)['imp']>,
  {
    id: 'box',
    arity: 1,
    fixity: 'prefix',
    prec: 90,
    unicode: '□',
    aliases: ['[]'],
    latex: '\\Box',
  },
]);

type Spec = Parameters<typeof mkRule>[1];

const base: Spec[] = [
  { id: 'ax', conclusion: 'A, Γ ⇒ Δ, A' },
  { id: 'impL', premises: ['Γ ⇒ Δ, A', 'B, Γ ⇒ Δ'], conclusion: 'A ⊃ B, Γ ⇒ Δ' },
  { id: 'negL', premises: ['Γ ⇒ Δ, A'], conclusion: '¬A, Γ ⇒ Δ' },
  { id: 'negR', premises: ['A, Γ ⇒ Δ'], conclusion: 'Γ ⇒ Δ, ¬A' },
  { id: 'wL', premises: ['Γ ⇒ Δ'], conclusion: 'A, Γ ⇒ Δ', role: 'structural' },
  { id: 'wR', premises: ['Γ ⇒ Δ'], conclusion: 'Γ ⇒ Δ, A', role: 'structural' },
];

// Modal rules with lateral context (D4 of R6.2); the source rules are the case Σ = Θ = ∅.
const modal: Record<string, Spec[]> = {
  K: [{ id: 'boxK', premises: ['Δ ⇒ A'], conclusion: 'Σ, □Δ ⇒ □A, Θ' }],
  K4: [{ id: 'boxK4', premises: ['Δ, □Δ ⇒ A'], conclusion: 'Σ, □Δ ⇒ □A, Θ' }],
  S5: [
    { id: 'boxS5', premises: ['□Δ ⇒ □Γ, A'], conclusion: 'Σ, □Δ ⇒ □Γ, Θ, □A' },
    { id: 'boxL', premises: ['A, Δ ⇒ Γ'], conclusion: '□A, Δ ⇒ Γ' },
  ],
};

function calcOf(name: string, ctx: ContextKind = 'multiset'): Calculus {
  const rules = [...base, ...(modal[name] ?? [])].map((s) => mkRule(sig, s));
  return mkCalculus(name, sig, { fmt: 'two', ctx }, rules);
}

const seq = (t: string, ctx: ContextKind = 'multiset'): Sequent => parseSequent(t, sig, ctx);
const rule = (c: Calculus, id: string): RuleSchema => {
  const r = c.rules.get(id);
  if (r === undefined) throw new Error(`no rule ${id}`);
  return r;
};
const cands = (c: Calculus, id: string, goal: Sequent): Candidate[] => [
  ...ruleCandidates(c, rule(c, id), goal),
];

/** One backward step: the candidate of `id` whose premises are exactly `premises`. */
function step(c: Calculus, id: string, goal: string, premises: string[], subs: Proof[]): Proof {
  const g = seq(goal);
  const cand = cands(c, id, g).find(
    (k) =>
      k.premises.length === premises.length &&
      k.premises.every((q, i) => equalSequent(q, seq(premises[i] as string))),
  );
  if (cand === undefined) throw new Error(`no candidate of ${id} for ${goal}`);
  return infer(c, id, cand.subst, subs);
}
const ax = (c: Calculus, goal: string): Proof => step(c, 'ax', goal, [], []);

describe('mapped: syntax', () => {
  const pat = (t: string, vars = true) => parseSequentPat(t, sig, { vars });

  it('parses `□Δ` as mapped and `□A` as a plain item', () => {
    const p = pat('Σ, □Δ ⇒ □A, Θ');
    if (p.fmt !== 'two') throw new Error('format');
    expect(p.left.map((i) => i.kind)).toEqual(['cvar', 'mapped']);
    expect(p.left[1]).toEqual({ kind: 'mapped', op: 'box', name: 'Δ' });
    expect(p.right.map((i) => i.kind)).toEqual(['one', 'cvar']);
  });

  it('accepts aliases, spaces and indices', () => {
    const p = pat('[] Δ1, □Γ′ ⇒ ');
    if (p.fmt !== 'two') throw new Error('format');
    expect(p.left).toEqual([
      { kind: 'mapped', op: 'box', name: 'Δ1' },
      { kind: 'mapped', op: 'box', name: 'Γ′' },
    ]);
  });

  it('is only a pattern: concrete input rejects it; non-unary prefixes are not mapped', () => {
    expect(() => pat('□Δ ⇒ ', false)).toThrow();
    expect(() => pat('∧Δ ⇒ ')).toThrow();
  });

  it('is a context variable for the unbound-variable analysis', () => {
    const r = mkRule(sig, modal['K']?.[0] as Spec);
    const vars = premiseVars(r.premises[0] as NonNullable<(typeof r.premises)[0]>);
    expect([...vars.cvars]).toEqual(['Δ']);
  });
});

describe('mapped: matching is maximal', () => {
  const k = calcOf('K');

  it('binds Δ to every box formula of the side; the rest goes to the lateral context', () => {
    const cs = cands(k, 'boxK', seq('□p, q, □(q ⊃ p) ⇒ □p, r'));
    // the single `□A` picks the only box on the right; the left is matched maximally
    expect(cs).toHaveLength(1);
    const c = cs[0] as Candidate;
    expect((c.subst.c.get('Δ') as Formula[]).map((f) => f.kind)).toEqual(['atom', 'app']);
    expect(c.premises).toHaveLength(1);
    expect(equalSequent(c.premises[0] as Sequent, seq('p, q ⊃ p ⇒ p'))).toBe(true);
    expect(c.subst.c.get('Σ')).toEqual([atom('q')]);
    expect(c.subst.c.get('Θ')).toEqual([atom('r')]);
  });

  it('one candidate per choice of the principal formula (not per sub-multiset of Δ)', () => {
    const cs = cands(k, 'boxK', seq('□p, □q ⇒ □p, □q'));
    expect(cs.map((c) => c.premises[0]).length).toBe(2);
    for (const c of cs) expect(c.subst.c.get('Δ')).toHaveLength(2);
  });

  it('no mapped formula: Δ = ∅', () => {
    const cs = cands(k, 'boxK', seq('q ⇒ □p'));
    expect(cs).toHaveLength(1);
    expect(cs[0]?.subst.c.get('Δ')).toEqual([]);
  });

  it('repeated copies are all taken (multiset)', () => {
    const cs = cands(k, 'boxK', seq('□p, □p ⇒ □p'));
    expect(cs).toHaveLength(1);
    expect(cs[0]?.subst.c.get('Δ')).toEqual([atom('p'), atom('p')]);
  });

  it('a bound name reads the same list: Δ on the right of K4 takes exactly op(x)', () => {
    const r = mkRule(sig, { id: 't', premises: ['Δ ⇒ '], conclusion: '□Δ ⇒ Δ, □Δ' });
    const c = mkCalculus('t', sig, { fmt: 'two', ctx: 'multiset' }, [r]);
    // left maximal: Δ = {p}; the right must hold exactly p and □p
    expect(cands(c, 't', seq('□p ⇒ p, □p'))).toHaveLength(1);
    expect(cands(c, 't', seq('□p ⇒ □p'))).toHaveLength(0);
    expect(cands(c, 't', seq('□p ⇒ p, □p, □p'))).toHaveLength(0);
  });

  it('with no lateral context, leftover formulas make the match fail', () => {
    const r = mkRule(sig, { id: 'strict', premises: ['Δ ⇒ A'], conclusion: '□Δ ⇒ □A' });
    const c = mkCalculus('s', sig, { fmt: 'two', ctx: 'multiset' }, [r]);
    expect(cands(c, 'strict', seq('□p ⇒ □p'))).toHaveLength(1);
    expect(cands(c, 'strict', seq('q, □p ⇒ □p'))).toHaveLength(0);
  });

  it('sequence contexts: the maximal run of box formulas at that position', () => {
    const r = mkRule(sig, { id: 'sq', premises: ['Δ ⇒ A'], conclusion: 'Σ, □Δ, Π ⇒ □A' });
    const c = mkCalculus('sq', sig, { fmt: 'two', ctx: 'sequence' }, [r]);
    const cs = cands(c, 'sq', seq('q, □p, □r, s ⇒ □p', 'sequence'));
    // Σ is unbound before □Δ: every split of the prefix; the run taken after it is maximal
    const runs = cs.map((k) => (k.subst.c.get('Δ') as Formula[]).length).sort();
    expect(runs).toEqual([0, 0, 0, 1, 2]);
  });

  it('set contexts: the contexts may keep the consumed formulas', () => {
    const r = mkRule(sig, { id: 'st', premises: ['Δ ⇒ A'], conclusion: 'Σ, □Δ ⇒ □A, Θ' });
    const c = mkCalculus('st', sig, { fmt: 'two', ctx: 'set' }, [r]);
    const cs = cands(c, 'st', seq('□p, q ⇒ □p', 'set'));
    expect(cs.length).toBeGreaterThan(0);
    for (const k of cs) expect(k.subst.c.get('Δ')).toEqual([atom('p')]);
  });

  it('mapped items are refused outside formula slots', () => {
    const r: RuleSchema = {
      ...mkRule(sig, { id: 'x', conclusion: 'A ⇒ A' }),
      conclusion: {
        fmt: 'meta',
        level: 1,
        anti: false,
        premises: [{ kind: 'mapped', op: 'box', name: 'Δ' }],
        conclusions: [],
      },
    };
    const c = mkCalculus('m', sig, { fmt: 'two', ctx: 'multiset' }, [r]);
    expect(() => [...ruleCandidates(c, r, seq('p ⇒ p'))]).not.toThrow();
    const meta = parseSequent('[] ⇒₁ []', sig, 'multiset');
    expect(() => [...ruleCandidates(c, r, meta)]).toThrow(MatchError);
  });
});

describe('mapped: instantiation does not demand maximality', () => {
  it('emits op(x) for every x of the binding, in any quantity', () => {
    const pat = parseSequentPat('Σ, □Δ ⇒ □A, Θ', sig, { vars: true });
    const s = subst(
      { A: atom('p') },
      { Σ: [atom('q'), app('box', atom('r'))], Δ: [atom('r')], Θ: [] },
    );
    const got = instantiate(pat, s, sig, 'multiset');
    expect(equalSequent(got, seq('q, □r, □r ⇒ □p'))).toBe(true);
  });

  it('rejects an unbound name or a binding that is not a list of formulas', () => {
    const pat = parseSequentPat('□Δ ⇒ ', sig, { vars: true });
    expect(() => instantiate(pat, subst(), sig, 'multiset')).toThrow(InstantiationError);
    expect(() => instantiate(pat, subst({}, { Δ: [seq('p ⇒ q')] }), sig, 'multiset')).toThrow(
      InstantiationError,
    );
  });

  it('the kernel accepts a non-maximal instance of K', () => {
    const k = calcOf('K');
    const prem = ax(k, 'p ⇒ p');
    // Δ = {p}; □q stays in Σ although it is a box formula: allowed, `match` would not propose it
    const s = subst({ A: atom('p') }, { Σ: [app('box', atom('q'))], Δ: [atom('p')], Θ: [] });
    const pr = infer(k, 'boxK', s, [prem]);
    expect(equalSequent(pr.conclusion, seq('□q, □p ⇒ □p'))).toBe(true);
    // and the maximal instance of the same conclusion needs p, q ⇒ p, which holds too
    const [max] = cands(k, 'boxK', seq('□q, □p ⇒ □p'));
    expect(max?.subst.c.get('Δ')).toHaveLength(2);
    infer(k, 'boxK', (max as Candidate).subst, [ax(k, 'q, p ⇒ p')]);
  });

  it('the kernel still checks the premises against the substitution', () => {
    const k = calcOf('K');
    const s = subst({ A: atom('p') }, { Σ: [], Δ: [atom('p'), atom('q')], Θ: [] });
    expect(() => infer(k, 'boxK', s, [ax(k, 'p ⇒ p')])).toThrow();
  });
});

describe('mapped: proofs checked by the kernel', () => {
  it('K: □(p ⊃ q), □p ⇒ □q', () => {
    const k = calcOf('K');
    const pq = 'p ⊃ q, p ⇒ q';
    const inner = step(
      k,
      'impL',
      pq,
      ['p ⇒ q, p', 'q, p ⇒ q'],
      [ax(k, 'p ⇒ q, p'), ax(k, 'q, p ⇒ q')],
    );
    const proof = step(k, 'boxK', '□(p ⊃ q), □p ⇒ □q', [pq], [inner]);
    expect(equalSequent(proof.conclusion, seq('□(p ⊃ q), □p ⇒ □q'))).toBe(true);
  });

  it('K4: □p ⇒ □□p', () => {
    const k4 = calcOf('K4');
    const proof = step(k4, 'boxK4', '□p ⇒ □□p', ['p, □p ⇒ □p'], [ax(k4, 'p, □p ⇒ □p')]);
    expect(equalSequent(proof.conclusion, seq('□p ⇒ □□p'))).toBe(true);
    // K does not prove it with the same step: its premise p ⇒ □p has no proof by `ax`
    expect(() => ax(calcOf('K'), 'p ⇒ □p')).toThrow();
  });

  it('S5: ¬□p ⇒ □¬□p', () => {
    const s5 = calcOf('S5');
    const top = '¬□p ⇒ □¬□p';
    const afterNegL = '⇒ □¬□p, □p';
    const box = '⇒ □p, ¬□p'; // S5 with Γ = {p}, A = ¬□p
    const inner = step(s5, 'negR', box, ['□p ⇒ □p'], [ax(s5, '□p ⇒ □p')]);
    const mid = step(s5, 'boxS5', afterNegL, [box], [inner]);
    const proof = step(s5, 'negL', top, [afterNegL], [mid]);
    expect(equalSequent(proof.conclusion, seq(top))).toBe(true);
  });
});

describe('mapped: round trip match → instantiate → infer (properties)', () => {
  const atoms = ['p', 'q', 'r'].map((n) => atom(n));
  const fmla: fc.Arbitrary<Formula> = fc.letrec<{ f: Formula }>((tie) => ({
    f: fc.oneof(
      { depthSize: 'small', maxDepth: 2 },
      fc.constantFrom(...atoms),
      tie('f').map((x) => app('box', x)),
      tie('f').map((x) => app('neg', x)),
      fc.tuple(tie('f'), tie('f')).map(([a, b]) => app('imp', a, b)),
    ),
  })).f;
  const side = fc.array(fmla, { maxLength: 4 });

  for (const name of ['K', 'K4', 'S5'] as const) {
    it(`${name}: every candidate instantiates back to the goal and passes the kernel`, () => {
      const c = calcOf(name);
      fc.assert(
        fc.property(side, side, (l, r) => {
          const g = parseGoal(l, r);
          for (const rid of c.rules.keys()) {
            if (rid.startsWith('box') === false) continue;
            for (const cand of ruleCandidates(c, rule(c, rid), g)) {
              const concl = instantiate(rule(c, rid).conclusion, cand.subst, sig, 'multiset');
              expect(equalSequent(concl, g)).toBe(true);
              const prems = cand.premises.map((q) => assume(c, q));
              expect(equalSequent(infer(c, rid, cand.subst, prems).conclusion, g)).toBe(true);
            }
          }
        }),
        { numRuns: 150 },
      );
    });
  }

  it('maximality: no box formula is left in the lateral contexts of K, K4, S5(Σ)', () => {
    for (const name of ['K', 'K4', 'S5'] as const) {
      const c = calcOf(name);
      fc.assert(
        fc.property(side, side, (l, r) => {
          const g = parseGoal(l, r);
          for (const cand of ruleCandidates(c, rule(c, `box${name}`), g)) {
            const sigma = cand.subst.c.get('Σ') as Formula[];
            expect(sigma.some((f) => f.kind === 'app' && f.op === 'box')).toBe(false);
          }
        }),
        { numRuns: 150 },
      );
    }
  });
});

function parseGoal(l: readonly Formula[], r: readonly Formula[]): Sequent {
  return two('multiset', l, r);
}

describe('mapped: monotone in Δ (the premise of the maximality argument)', () => {
  // Δ and Γ appear in the premises of the modal rules only as plain items of a side, never in
  // a condition: enlarging them only adds formulas to a side (weakening).
  it('every rule uses its mapped names in the premises only as cvar, mapped or one-formula items', () => {
    for (const name of Object.keys(modal)) {
      const c = calcOf(name);
      for (const r of c.rules.values()) {
        const m = r.conclusion;
        if (m.fmt !== 'two') continue;
        const mapped = [...m.left, ...m.right].filter(
          (i): i is Extract<Item<FormulaPat>, { kind: 'mapped' }> => i.kind === 'mapped',
        );
        if (mapped.length === 0) continue;
        expect(r.conditions).toEqual([]);
        for (const prem of r.premises) {
          if (prem.fmt !== 'two') throw new Error('format');
          for (const it of [...prem.left, ...prem.right]) {
            expect(['cvar', 'mapped', 'one']).toContain(it.kind);
          }
        }
      }
    }
  });
});
