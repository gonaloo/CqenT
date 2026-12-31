// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// P5.2a: core of the `hyper` format (V24): types, parser (`‖`, `||`), printers, equality,
// format check, component matching and JSON. Facts HYP-01 to HYP-03 of docs/fichas/hipersecuentes.md
// (Pao02 Defs. 4.4 and 4.5, pp. 121-125) are built in memory and checked by the kernel.
// The signatures and the rules of the in-memory calculus are fixtures of the test.

import fc from 'fast-check';
import { describe, expect, it } from 'vitest';
import { assume, infer } from '../../core/kernel';
import type { Proof } from '../../core/kernel';
import type { Registry } from '../../core/definitions/registry';
import { fromJSON, toJSON } from '../../core/export/json';
import { instantiate } from '../../core/rules/instantiate';
import { ruleCandidates } from '../../core/rules/match';
import type { Candidate } from '../../core/rules/match';
import { parsePremisePat, parseSequentPat } from '../../core/rules/parsePattern';
import type { Calculus, RuleSchema } from '../../core/rules/types';
import { hyper, two } from '../../core/sequents/construct';
import { equalSequent, sequentKey } from '../../core/sequents/equal';
import { formatViolation } from '../../core/sequents/format';
import { parseSequent } from '../../core/sequents/parse';
import { printSequent } from '../../core/sequents/print';
import type { ContextKind, Sequent } from '../../core/sequents/types';
import { app, atom } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { makeSignature } from '../../core/syntax/signature';
import { DECLS } from '../helpers/signatures';
import { mkCalculus, subst } from '../helpers/calc';

const decl = (id: string) => {
  const d = DECLS[id];
  if (d === undefined) throw new Error(id);
  return d;
};
const sig = makeSignature([decl('neg'), decl('imp'), decl('and'), decl('or')]);

/** A hypersequent (also with one component) from its text. */
const hs = (t: string, ctx: ContextKind = 'multiset'): Sequent =>
  parseSequent(t, sig, ctx, undefined, {});
const ascii = (s: Sequent): string => printSequent(s, sig, 'ascii');

describe('hyper: syntax', () => {
  it('reads both separators and prints them in the three styles', () => {
    const a = hs('p ⇒ q ‖ ⇒ r ‖ s, p ⇒');
    const b = hs('p => q || => r || s, p =>');
    expect(equalSequent(a, b)).toBe(true);
    expect(a.fmt).toBe('hyper');
    expect(printSequent(a, sig, 'unicode')).toContain(' ‖ ');
    expect(ascii(a)).toContain(' || ');
    expect(printSequent(a, sig, 'latex')).toContain('\\parallel');
    expect(ascii(a)).not.toContain('‖');
  });

  it('`|`, `‖` and `||` are not confused', () => {
    // a single bar stays the separator of three-sided sequents
    expect(parseSequent('p | q | r', sig, 'multiset').fmt).toBe('three');
    // ... and is not a hypersequent separator
    expect(() => hs('p | q | r')).toThrow();
    // `||` between non-sequents is not a three-sided sequent with an empty middle
    expect(() => parseSequent('p || q', sig, 'multiset')).toThrow();
    // three-sided components, one-sided components and antisequents are not components
    expect(() => hs('p | q | r ‖ p ⇒ q')).toThrow();
    expect(() => hs('⊢ p ‖ p ⇒ q')).toThrow();
    expect(() => hs('p ⇏ q ‖ p ⇒ q')).toThrow();
    // an empty component is an error
    expect(() => hs('p ⇒ q ‖ ')).toThrow();
    // the arrows `|-` and `|∼` keep their bar
    const klm = parseSequent('p |~ q || r |~ s', sig, 'multiset', '|∼', {});
    expect(klm.fmt === 'hyper' && klm.components.length).toBe(2);
    // a one-sided sequent keeps `|-`
    expect(parseSequent('|- p', sig, 'multiset').fmt).toBe('one');
    // three-sided and hypersequent patterns coexist
    expect(parseSequentPat('Γ | Δ | Π', sig).fmt).toBe('three');
    expect(parseSequentPat('Ξ ‖ Γ ⇒ Δ', sig).fmt).toBe('hyper');
    expect(parseSequentPat('Γ ⇒ Δ', sig).fmt).toBe('two');
  });

  it('without the `hyper` option a single component is a two-sided sequent', () => {
    expect(parseSequent('p ⇒ q', sig, 'multiset').fmt).toBe('two');
    expect(hs('p ⇒ q').fmt).toBe('hyper');
  });

  it('context variables of a hypersequent are recognised by position', () => {
    const p = parseSequentPat('Ξ ‖ Ψ ‖ Ω ‖ Γ, Ξ ⇒ Δ', sig);
    if (p.fmt !== 'hyper') throw new Error('format');
    expect(p.components.map((i) => i.kind)).toEqual(['cvar', 'cvar', 'cvar', 'one']);
    // inside a component `Ξ` is a formula context
    const c = p.components[3];
    if (c?.kind !== 'one') throw new Error('component');
    expect(c.pat.left.map((i) => i.kind)).toEqual(['cvar', 'cvar']);
  });

  it('concrete input rejects variables', () => {
    expect(() => hs('Ξ ‖ p ⇒ q')).toThrow();
  });
});

describe('hyper: equality', () => {
  it('components are a multiset and each component keeps its own contexts as multisets', () => {
    expect(equalSequent(hs('p ⇒ q ‖ r ⇒ s'), hs('r ⇒ s ‖ p ⇒ q'))).toBe(true);
    expect(equalSequent(hs('p, q ⇒ r ‖ ⇒ s'), hs('⇒ s ‖ q, p ⇒ r'))).toBe(true);
    // multiplicity counts in a multiset ...
    expect(equalSequent(hs('p ⇒ q ‖ p ⇒ q'), hs('p ⇒ q'))).toBe(false);
    expect(equalSequent(hs('p, p ⇒ q'), hs('p ⇒ q'))).toBe(false);
    // ... and not in a set
    expect(equalSequent(hs('p ⇒ q ‖ p ⇒ q', 'set'), hs('p ⇒ q', 'set'))).toBe(true);
    // a different multiset of components
    expect(equalSequent(hs('p ⇒ q ‖ r ⇒ s'), hs('p ⇒ s ‖ r ⇒ q'))).toBe(false);
  });

  it('a hypersequent of one component is not the two-sided sequent', () => {
    const h = hs('p ⇒ q');
    const t = parseSequent('p ⇒ q', sig, 'multiset');
    expect(equalSequent(h, t)).toBe(false);
    expect(sequentKey(h)).not.toBe(sequentKey(t));
    // HYP-01: a sequent is a hypersequent of one component
    if (h.fmt !== 'hyper') throw new Error('format');
    expect(equalSequent(h.components[0] as Sequent, t)).toBe(true);
  });

  it('the constructor only accepts two-sided components', () => {
    expect(() => hyper('multiset', [parseSequent('p | q | r', sig, 'multiset')])).toThrow();
  });
});

describe('hyper: format', () => {
  const f = {
    fmt: 'hyper',
    ctx: 'multiset',
    minComponents: 1,
    component: { fmt: 'two', ctx: 'multiset', maxRight: 1 },
  } as const;

  it('checks components and their number', () => {
    expect(formatViolation(hs('p ⇒ q ‖ r ⇒ s'), f)).toBeNull();
    expect(formatViolation(hs('p ⇒ q, r'), f)).toMatch(/component/);
    expect(formatViolation(hyper('multiset', []), f)).toMatch(/fewer/);
    expect(formatViolation(hyper('multiset', []), { ...f, minComponents: 0 })).toBeNull();
    expect(formatViolation(hs('p ⇒ q', 'set'), f)).toMatch(/context/);
    expect(formatViolation(parseSequent('p ⇒ q', sig, 'multiset'), f)).toMatch(/hyper/);
    // the component context is checked against `component.ctx`
    const sets = hs('p ⇒ q', 'set');
    expect(formatViolation(sets, { ...f, ctx: 'set' })).toMatch(/component/);
  });
});

describe('hyper: round trips (properties)', () => {
  const atoms = ['p', 'q', 'r'].map((n) => atom(n));
  const fmla: fc.Arbitrary<Formula> = fc.letrec<{ f: Formula }>((tie) => ({
    f: fc.oneof(
      { depthSize: 'small', maxDepth: 2 },
      fc.constantFrom(...atoms),
      tie('f').map((x) => app('neg', x)),
      fc.tuple(tie('f'), tie('f')).map(([a, b]) => app('imp', a, b)),
    ),
  })).f;
  const comp = fc
    .tuple(fc.array(fmla, { maxLength: 3 }), fc.array(fmla, { maxLength: 3 }))
    .map(([l, r]) => two('multiset', l, r));
  const hyp = fc.array(comp, { minLength: 1, maxLength: 4 }).map((cs) => hyper('multiset', cs));

  it('print → parse is the identity (unicode and ASCII)', () => {
    fc.assert(
      fc.property(hyp, (h) => {
        for (const style of ['unicode', 'ascii'] as const) {
          expect(equalSequent(hs(printSequent(h, sig, style)), h)).toBe(true);
        }
      }),
    );
  });

  it('the order of the components is irrelevant', () => {
    fc.assert(
      fc.property(hyp, (h) => {
        if (h.fmt !== 'hyper') return;
        expect(equalSequent(hyper('multiset', [...h.components].reverse()), h)).toBe(true);
      }),
    );
  });

  it('match → instantiate → infer rebuilds the goal (EC, EW, WL, ∧R-like splitting)', () => {
    const c = calculus();
    fc.assert(
      fc.property(hyp, (g) => {
        for (const id of ['EC', 'WL', 'negR', 'impR']) {
          const r = rule(c, id);
          for (const cand of ruleCandidates(c, r, g)) {
            const concl = instantiate(r.conclusion, cand.subst, sig, 'multiset');
            expect(equalSequent(concl, g)).toBe(true);
            const prems = cand.premises.map((q) => assume(c, q));
            expect(equalSequent(infer(c, id, cand.subst, prems).conclusion, g)).toBe(true);
          }
        }
      }),
      { numRuns: 100 },
    );
  });
});

// ---------------------------------------------------------------- the in-memory calculus (LLuk3′)

type Spec = { id: string; premises?: string[]; conclusion: string };

const specs: Spec[] = [
  { id: 'id', conclusion: 'A ⇒ A' },
  { id: 'EW', premises: ['Ξ'], conclusion: 'Ξ ‖ Γ ⇒ Δ' },
  { id: 'EC', premises: ['Ξ ‖ Γ ⇒ Δ ‖ Γ ⇒ Δ'], conclusion: 'Ξ ‖ Γ ⇒ Δ' },
  {
    id: 'Mx',
    premises: ['Ξ ‖ Γ1, Γ2, Γ3 ⇒ Δ1, Δ2, Δ3', 'Ψ ‖ Π1, Π2, Π3 ⇒ Σ1, Σ2, Σ3'],
    conclusion: 'Ξ ‖ Ψ ‖ Γ1, Π1 ⇒ Δ1, Σ1 ‖ Γ2, Π2 ⇒ Δ2, Σ2 ‖ Γ3, Π3 ⇒ Δ3, Σ3',
  },
  { id: 'WL', premises: ['Ξ ‖ Γ ⇒ Δ'], conclusion: 'Ξ ‖ A, Γ ⇒ Δ' },
  { id: 'negR', premises: ['Ξ ‖ A, Γ ⇒ Δ'], conclusion: 'Ξ ‖ Γ ⇒ Δ, ¬A' },
  { id: 'impR', premises: ['Ξ ‖ A, Γ ⇒ Δ, B'], conclusion: 'Ξ ‖ Γ ⇒ Δ, A ⊃ B' },
  {
    id: 'impL',
    premises: ['Ξ ‖ Γ ⇒ Δ, A', 'Ψ ‖ B, Π ⇒ Σ'],
    conclusion: 'Ξ ‖ Ψ ‖ A ⊃ B, Γ, Π ⇒ Δ, Σ',
  },
];

function calculus(): Calculus {
  const opts = { vars: true, hyper: true } as const;
  const rules: RuleSchema[] = specs.map((s) => ({
    id: s.id,
    label: { unicode: s.id, latex: s.id },
    premises: (s.premises ?? []).map((p) => parsePremisePat(p, sig, opts)),
    conclusion: parseSequentPat(s.conclusion, sig, opts),
    conditions: [],
    role:
      s.premises === undefined
        ? 'axiom'
        : s.id === 'EW' || s.id === 'EC'
          ? 'structural'
          : 'operational',
    ...(s.id === 'EW' || s.id === 'EC'
      ? {
          structural: {
            kind: s.id === 'EW' ? ('weakening' as const) : ('contraction' as const),
            slot: 'components' as const,
          },
        }
      : {}),
  }));
  return mkCalculus(
    'lluk3-core',
    sig,
    { fmt: 'hyper', ctx: 'multiset', component: { fmt: 'two', ctx: 'multiset' } },
    rules,
  );
}
const rule = (c: Calculus, id: string): RuleSchema => {
  const r = c.rules.get(id);
  if (r === undefined) throw new Error(id);
  return r;
};

/** The backward step of `id` on `goal` whose premises are exactly `premises`. */
function step(c: Calculus, id: string, goal: string, premises: string[], subs: Proof[]): Proof {
  const cand: Candidate | undefined = [...ruleCandidates(c, rule(c, id), hs(goal))].find(
    (k) =>
      k.premises.length === premises.length &&
      k.premises.every((q, i) => equalSequent(q, hs(premises[i] as string))),
  );
  if (cand === undefined) throw new Error(`no candidate of ${id} for ${goal}`);
  return infer(c, id, cand.subst, subs);
}

describe('hyper: HYP-01 to HYP-03 (Pao02 Defs. 4.4 and 4.5, pp. 121-125)', () => {
  const c = calculus();

  it('HYP-01 [Pao02 Def. 4.4]: a multiset of sequents; a sequent is one of one component', () => {
    const h = hs('p ⇒ q ‖ p ⇒ q ‖ ⇒ r');
    if (h.fmt !== 'hyper') throw new Error('format');
    expect(h.components).toHaveLength(3);
    expect(formatViolation(h, c.format)).toBeNull();
    expect(formatViolation(hs('p ⇒ q'), c.format)).toBeNull();
  });

  it('HYP-02 [Pao02 Def. 4.5]: structural rules of LLuk3′ act on components (slot: components)', () => {
    for (const id of ['EW', 'EC']) {
      expect(rule(c, id).structural?.slot).toBe('components');
    }
    // EW adds any component to any hypersequent; EC removes one copy
    const ew = step(c, 'EW', 'p ⇒ q ‖ r ⇒ s', ['p ⇒ q'], [assume(c, hs('p ⇒ q'))]);
    expect(equalSequent(ew.conclusion, hs('p ⇒ q ‖ r ⇒ s'))).toBe(true);
    const ec = step(c, 'EC', 'p ⇒ q', ['p ⇒ q ‖ p ⇒ q'], [assume(c, hs('p ⇒ q ‖ p ⇒ q'))]);
    expect(equalSequent(ec.conclusion, hs('p ⇒ q'))).toBe(true);
    // EC always applies backwards: it duplicates a component of the goal
    const dup = [...ruleCandidates(c, rule(c, 'EC'), hs('p ⇒ q ‖ r ⇒ s'))].map(
      (k) => k.premises[0],
    );
    expect(dup.some((q) => q !== undefined && equalSequent(q, hs('p ⇒ q ‖ p ⇒ q ‖ r ⇒ s')))).toBe(
      true,
    );
  });

  const A = 'p';
  const X = `((${A} ⊃ ¬${A}) ⊃ ${A})`;
  const derivation = (): Proof => {
    const id = step(c, 'id', `${A} ⇒ ${A}`, [], []);
    // Mx with the splitting Γ3 = Δ... of the card: ⇒A ‖ ⇒A ‖ A,A ⇒
    const mxSubst = subst(
      {},
      {
        Ξ: [],
        Ψ: [],
        Γ1: [],
        Γ2: [],
        Γ3: [atom(A)],
        Δ1: [atom(A)],
        Δ2: [],
        Δ3: [],
        Π1: [],
        Π2: [],
        Π3: [atom(A)],
        Σ1: [],
        Σ2: [atom(A)],
        Σ3: [],
      },
    );
    const mx = infer(c, 'Mx', mxSubst, [id, id]);
    expect(equalSequent(mx.conclusion, hs(`⇒ ${A} ‖ ⇒ ${A} ‖ ${A}, ${A} ⇒`))).toBe(true);
    const ec = step(c, 'EC', `⇒ ${A} ‖ ${A}, ${A} ⇒`, [`⇒ ${A} ‖ ⇒ ${A} ‖ ${A}, ${A} ⇒`], [mx]);
    const nr = step(c, 'negR', `⇒ ${A} ‖ ${A} ⇒ ¬${A}`, [`⇒ ${A} ‖ ${A}, ${A} ⇒`], [ec]);
    const wl = step(c, 'WL', `${X} ⇒ ${A} ‖ ${A} ⇒ ¬${A}`, [`⇒ ${A} ‖ ${A} ⇒ ¬${A}`], [nr]);
    const ir = step(
      c,
      'impR',
      `${X} ⇒ ${A} ‖ ⇒ ${A} ⊃ ¬${A}`,
      [`${X} ⇒ ${A} ‖ ${A} ⇒ ¬${A}`],
      [wl],
    );
    const il = step(
      c,
      'impL',
      `${X} ⇒ ${A} ‖ ${X} ⇒ ${A}`,
      [`${X} ⇒ ${A} ‖ ⇒ ${A} ⊃ ¬${A}`, `${A} ⇒ ${A}`],
      [ir, id],
    );
    const ec2 = step(c, 'EC', `${X} ⇒ ${A}`, [`${X} ⇒ ${A} ‖ ${X} ⇒ ${A}`], [il]);
    return step(c, 'impR', `⇒ ${X} ⊃ ${A}`, [`${X} ⇒ ${A}`], [ec2]);
  };

  it('HYP-03 [Pao02 p. 125]: ⇒ ((A→¬A)→A)→A is derivable in LLuk3′, checked by the kernel', () => {
    const proof = derivation();
    expect(equalSequent(proof.conclusion, hs(`⇒ ${X} ⊃ ${A}`))).toBe(true);
    expect(proof.hypotheses).toHaveLength(0);
  });

  it('the proof survives the JSON round trip (every step replayed by the kernel)', () => {
    const proof = derivation();
    const reg = {
      hasLogic: (id: string) => id === c.id,
      logic: () => ({ calculus: c }),
    } as unknown as Registry;
    const back = fromJSON(JSON.parse(JSON.stringify(toJSON(proof))), reg);
    expect(equalSequent(back.conclusion, proof.conclusion)).toBe(true);
    expect(back.conclusion.fmt).toBe('hyper');
  });

  it('the kernel rejects a wrong step (EC on a hypersequent with a different component)', () => {
    const id = step(c, 'id', 'p ⇒ p', [], []);
    const bad = subst({}, { Ξ: [], Γ: [atom('p')], Δ: [atom('p')] });
    expect(() => infer(c, 'EC', bad, [id])).toThrow();
  });
});

describe('hyper: instantiation uses the component context', () => {
  it('componentCtx of the pattern decides the context of the instantiated components', () => {
    const pat = parseSequentPat('Ξ ‖ Γ ⇒ Δ', sig, { vars: true, hyper: true });
    if (pat.fmt !== 'hyper') throw new Error('format');
    const s = subst({}, { Ξ: [], Γ: [atom('p')], Δ: [atom('q')] });
    const got = instantiate({ ...pat, componentCtx: 'set' }, s, sig, 'multiset');
    expect(got.fmt === 'hyper' && got.components[0]?.ctx).toBe('set');
    const dflt = instantiate(pat, s, sig, 'multiset');
    expect(dflt.fmt === 'hyper' && dflt.components[0]?.ctx).toBe('multiset');
  });
});
