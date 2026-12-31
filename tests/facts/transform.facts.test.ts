// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Results of the literature on Cut/Mix elimination and on admissible versus derivable rules
// (docs/fichas/eliminacion-corte.md, sec. 6; ids MET-14-xx). Source: [TB25] = Teijeiro and Barrio (eds.),
// Metainferences in Substructural Logics, Synthese Library 528, Springer, 2026.

import { describe, expect } from 'vitest';
import { assume, infer, Proof } from '../../core/kernel';
import type { Subst } from '../../core/rules/types';
import { search, searchLogic } from '../../core/search/backward';
import { deriveFromHypotheses } from '../../core/search/hyp';
import { instantiate, instantiatePremises } from '../../core/rules/instantiate';
import { two } from '../../core/sequents/construct';
import { equalSequent } from '../../core/sequents/equal';
import type { Sequent } from '../../core/sequents/types';
import { app, atom, cst } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import {
  admissibleLK,
  admissibleWith,
  classifyToken,
  derivableLK,
  everyRuleConcludesNonEmpty,
  horizontal,
  horizontalToken,
  substitutions,
  notDerivableByEmptiness,
  provableLK,
  ruleStatus,
} from '../../core/transform/admissible';
import type { RuleScheme, Token } from '../../core/transform/admissible';
import { ruleSchemeStatus, tokenStatus } from '../../core/transform/ruleStatus';
import type { SemLookup } from '../../core/transform/ruleStatus';
import { eliminateCuts, eliminateMix, mixIndex, mixNode, proofLeaf } from '../../core/transform/cutelim';
import { fact } from '../helpers/fact';
import { reg } from '../helpers/registry';
import { ap, cutProofs, lk, lkc, rulesUsed } from '../helpers/transform';

const p = atom('p');
const q = atom('q');
const r = atom('r');
const s = atom('s');
const sq = (l: readonly Formula[], rr: readonly Formula[]): Sequent => two('multiset', l, rr);
const tok = (premises: Sequent[], conclusion: Sequent): Token => ({ premises, conclusion });

// small pool of formulas for the instances of a rule
const pool: Formula[] = [p, q, app('neg', p), app('and', p, q), app('imp', p, q), cst('top')];

// ---------------------------------------------------------------- admissible versus derivable (TB25 sec. 2.3.1)

const cutRule: RuleScheme = {
  name: 'Cut',
  vars: ['A', 'G', 'D'],
  instance: (m) => {
    const a = m.get('A') as Formula;
    const g = m.get('G') as Formula;
    const d = m.get('D') as Formula;
    return tok([sq([g], [d, a]), sq([a, g], [d])], sq([g, g], [d, d]));
  },
};
const contractionRule: RuleScheme = {
  name: 'LC',
  vars: ['A', 'G'],
  instance: (m) => {
    const a = m.get('A') as Formula;
    return tok([sq([a, a, m.get('G') as Formula], [])], sq([a, m.get('G') as Formula], []));
  },
};
const weakeningRule: RuleScheme = {
  name: 'LW',
  vars: ['A', 'G'],
  instance: (m) => tok([sq([m.get('G') as Formula], [])], sq([m.get('A') as Formula, m.get('G') as Formula], [])),
};
const metaMP: RuleScheme = {
  name: 'Meta-MP',
  vars: ['A', 'B'],
  instance: (m) => {
    const a = m.get('A') as Formula;
    const b = m.get('B') as Formula;
    return tok([sq([], [app('imp', a, b)]), sq([], [a])], sq([], [b]));
  },
};
// a rule that is not admissible: from "=> A or B" infer "=> A"
const falseRule: RuleScheme = {
  name: 'false',
  vars: ['A', 'B'],
  instance: (m) => tok([sq([], [app('or', m.get('A') as Formula, m.get('B') as Formula)])], sq([], [m.get('A') as Formula])),
};

describe('Admissible versus derivable in LK (TB25 sec. 2.3.1)', () => {
  fact('MET-14-01', 'TB25 Fact 2.3.8 p. 34: LK is structurally complete (admissible rules are derivable)', () => {
    for (const rule of [cutRule, contractionRule, weakeningRule, metaMP]) {
      const st = ruleStatus(rule, pool);
      expect(st.admissible, rule.name).toBe(true);
      expect(st.derivable, rule.name).toBe(true);
    }
    // a false rule is not admissible, and then it is not derivable either
    expect(ruleStatus(falseRule, pool)).toEqual({ admissible: false, derivable: false });
  });

  fact('MET-14-02', 'TB25 Fact 2.3.9 p. 34: {p => q} / (r => s) is admissible but not derivable', () => {
    const t = tok([sq([p], [q])], sq([r], [s]));
    expect(classifyToken(t)).toEqual({ admissible: true, derivable: false });
  });

  fact('MET-14-03', 'TB25 Def. 2.3.6 and Lemma 2.3.7 p. 33: admissible rules have a provable horizontalisation', () => {
    for (const rule of [cutRule, contractionRule, weakeningRule, metaMP]) {
      const go = (i: number, sub: Map<string, Formula>): void => {
        const name = rule.vars[i];
        if (name === undefined) {
          const t = rule.instance(sub);
          const h = sq(t.premises.map(horizontal), [horizontal(t.conclusion)]);
          expect(provableLK(h), rule.name).toBe(true);
          return;
        }
        for (const f of pool) go(i + 1, new Map(sub).set(name, f));
      };
      go(0, new Map());
    }
  });

  fact('MET-14-04', 'TB25 Fact 2.3.10 p. 35: every derivable token is admissible', () => {
    const sqs: Sequent[] = [];
    for (const l of [[], [p], [q], [p, q]]) for (const rr of [[], [p], [q], [app('neg', p)]]) sqs.push(sq(l, rr));
    for (const a of sqs) {
      for (const b of sqs) {
        for (const c of sqs) {
          const t = tok([a, b], c);
          if (derivableLK(t)) expect(admissibleLK(t)).toBe(true);
        }
      }
    }
  });
});

// ---------------------------------------------------------------- admissibility across calculi (TB25 sec. 3.3.1)

const proves = (id: string) => (x: Sequent): boolean => searchLogic(reg, id, x).status === 'proved';

describe('Admissibility depends only on the theorems (TB25 sec. 3.3.1)', () => {
  const sqs: Sequent[] = [];
  for (const l of [[], [p], [p, q]]) for (const rr of [[], [p], [q], [app('or', p, app('neg', p))]]) sqs.push(sq(l, rr));

  fact('MET-14-10', 'TB25 Fact 3.3.1 p. 72: calculi with the same theorems have the same admissible rules', () => {
    for (const id of ['lk', 'st-lk', 'lk-c-e']) {
      for (const a of sqs) expect(proves(id)(a), `${id}: ${JSON.stringify(a)}`).toBe(provableLK(a));
    }
    for (const a of sqs) {
      for (const b of sqs) {
        const t = tok([a], b);
        const viaLK = admissibleWith(proves('lk'), t);
        expect(admissibleWith(proves('st-lk'), t)).toBe(viaLK);
        expect(admissibleWith(proves('lk-c-e'), t)).toBe(viaLK);
        expect(admissibleLK(t)).toBe(viaLK);
      }
    }
  });

  fact('MET-14-12', 'TB25 Fact 3.3.3 p. 73: Cut is admissible but not derivable in LK^-c and LK^-c+E', () => {
    const t = tok([sq([], [p]), sq([p], [])], sq([], []));
    // admissible: the premises are not provable, in LK nor in the calculi without Cut (Cor. 3.3.2)
    expect(admissibleLK(t)).toBe(true);
    expect(admissibleWith(proves('st-lk'), t)).toBe(true);
    expect(admissibleWith(proves('lk-c-e'), t)).toBe(true);
    // not derivable: no rule concludes the empty sequent
    expect(everyRuleConcludesNonEmpty(reg.logic('st-lk').calculus)).toBe(true);
    expect(everyRuleConcludesNonEmpty(reg.logic('lk-c-e').calculus)).toBe(true);
    expect(notDerivableByEmptiness(reg.logic('st-lk').calculus, t)).toBe(false);
    expect(notDerivableByEmptiness(reg.logic('lk-c-e').calculus, t)).toBe(false);
    // with Cut it is derivable, taking the premises as hypotheses (kernel proof)
    expect(everyRuleConcludesNonEmpty(lk)).toBe(false);
    expect(derivableLK(t)).toBe(true);
    const subst: Subst = {
      f: new Map([['A', p]]),
      c: new Map<string, readonly Formula[]>([['Γ', []], ['Δ', []], ['Π', []], ['Σ', []]]),
      l: new Map(),
    };
    const d = infer(lk, 'cut_split', subst, [assume(lk, sq([], [p])), assume(lk, sq([p], []))]);
    expect(equalSequent(d.conclusion, sq([], []))).toBe(true);
    expect(d.hypotheses.length).toBe(2);
  });
});

// ---------------------------------------------------------------- elimination of Mix and Cut (TB25 sec. 2.4)

/** Mix(p) proof of the example on TB25 p. 49. */
function examplePage49(): { left: Proof; right: Proof } {
  const pp = ap('id', 'p ⇒ p');
  const qq = ap('id', 'q ⇒ q');
  let a = ap('WL', 'q, p ⇒ p', pp);
  for (const c of ['q, p ⇒ p, p', 'q, p ⇒ p, p, p', 'q, p ⇒ p, p, p, p']) a = ap('WR', c, a);
  let b = ap('WL', 'p, q ⇒ q', qq);
  for (const c of ['p, q ⇒ q, p', 'p, q ⇒ q, p, p', 'p, q ⇒ q, p, p, p']) b = ap('WR', c, b);
  const d1 = ap('and_R', 'p, q ⇒ p ∧ q, p, p, p', a, b);
  let n = ap('neg_L', '¬p, p ⇒', pp);
  n = ap('WL', 'p, p, ¬p ⇒', n);
  n = ap('and_L1', 'p ∧ q, p, ¬p ⇒', n);
  const d2 = ap('WL', 'p ∧ q, p, p, ¬p ⇒', n);
  return { left: d1, right: d2 };
}

describe('Elimination of Mix and Cut (TB25 sec. 2.4)', () => {
  fact('MET-14-22', 'TB25 p. 49: rank and index of the Mix(p) example', () => {
    const { left, right } = examplePage49();
    const idx = mixIndex(p, left, right);
    expect(idx.rankLeft).toBe(5);
    expect(idx.rankRight).toBe(4);
    expect(idx.rank).toBe(9);
    expect(idx.grade).toBe(0);
  });

  fact('MET-14-20', 'TB25 Thm. 2.4.3 p. 48: Mix is eliminable (result verified by the kernel)', () => {
    const { left, right } = examplePage49();
    const res = eliminateMix(lk, mixNode(p, proofLeaf(left), proofLeaf(right)));
    expect(res.omitted).toEqual([]);
    expect(res.status).toBe('done');
    const proof = res.proof as Proof;
    expect(Proof.isProof(proof)).toBe(true);
    expect(equalSequent(proof.conclusion, lkc('p, q, p ∧ q, ¬p ⇒ p ∧ q'))).toBe(true);
    expect(rulesUsed(proof)).not.toContain('cut_split');
    expect(res.steps.every((st) => Proof.isProof(st.proof))).toBe(true);
  });

  fact('MET-14-21', 'TB25 Cor. 2.4.8 p. 55: Cut is eliminable in LK', () => {
    for (const { name, proof } of cutProofs()) {
      expect(rulesUsed(proof), name).toContain('cut_split');
      const res = eliminateCuts(lk, proof);
      expect(res.omitted, name).toEqual([]);
      expect(res.status, name).toBe('done');
      const out = res.proof as Proof;
      expect(Proof.isProof(out), name).toBe(true);
      expect(equalSequent(out.conclusion, proof.conclusion), name).toBe(true);
      expect(rulesUsed(out), name).not.toContain('cut_split');
      expect(res.steps[0]?.proof, name).toBe(proof);
      expect(res.steps.every((st) => Proof.isProof(st.proof) && equalSequent(st.proof.conclusion, proof.conclusion)), name).toBe(true);
    }
  });
});

// ---------------------------------------------------------------- status of rules across calculi (P4.4c, R6.1)
// MET-14-24 (Cor. 2.2.20, p. 31) has no test of its own: it quotes that Cut is eliminable in LK, which
// MET-14-01 to 04 and MET-14-21 cover.

const sem: SemLookup = (id, o) => reg.semLogic(id, o);
const statusIn = (logic: string, t: Token) => tokenStatus(reg.logic(logic), t, sem).status;
const schemeIn = (logic: string, rule: RuleScheme, fs: readonly Formula[]) =>
  ruleSchemeStatus(reg.logic(logic), rule, fs, sem).status;
const phiPool: Formula[] = [p, app('neg', p), app('and', p, q), app('imp', p, q)];

/** A hand-written derivation in `calc` of `goal` from the hypotheses (a kernel proof with `hypotheses`). */
function derivesFrom(calcId: string, hyps: Sequent[], goal: Sequent): Proof | null {
  const r = deriveFromHypotheses(reg.logic(calcId).calculus, hyps, goal, { maxDepth: 8 });
  return r.status === 'proved' ? r.proof : null;
}

/** A proof of the sequent found by the calculus' own search (not through the equivalent g3cp: see the report of P4.4c). */
const foundIn = (id: string, g: Sequent): boolean =>
  search(reg.logic(id).calculus, g, { maxDepth: 20, complete: false }).status === 'proved';

describe('Rules of LK^-c, LK^+E-c and LK (TB25 sec. 3.3.1)', () => {
  fact('MET-14-13', 'TB25 Lemma 3.3.4 p. 73: admissible rules of LK^-c and LK^+E-c have a provable horizontalisation, but it does not give derivability', () => {
    const mk = (l: readonly Formula[], rr: readonly Formula[]): Sequent => two('multiset', l, rr);
    const small = [p, app('neg', p)];
    for (const id of ['st-lk', 'lk-c-e']) {
      for (const rule of [cutRule, contractionRule, weakeningRule, metaMP]) {
        for (const sub of substitutions(rule.vars, small)) {
          const t = rule.instance(sub);
          expect(admissibleWith(proves(id), t), `${id} ${rule.name}`).toBe(true);
          const h = horizontalToken(t, mk);
          expect(foundIn(id, h), `${id}: horizontalisation of ${rule.name}`).toBe(true);
        }
      }
    }
    // the step that fails without Cut: the token of Fact 3.3.3 has a provable horizontalisation ...
    const t = tok([sq([], [p]), sq([p], [])], sq([], []));
    for (const id of ['st-lk', 'lk-c-e']) {
      expect(foundIn(id, horizontalToken(t, mk)), id).toBe(true);
      // ... and still the token is admissible and not derivable
      expect(statusIn(id, t), id).toBe('admissible');
      expect(notDerivableByEmptiness(reg.logic(id).calculus, t), id).toBe(false);
    }
    // with Cut the last step goes through (the derivation from the premises, checked by the kernel)
    const d = derivesFrom('lk', [sq([], [p]), sq([p], [])], sq([], []));
    expect(d).not.toBeNull();
    expect(rulesUsed(d as Proof)).toContain('cut_split');
    expect(statusIn('lk', t)).toBe('derivable');
  });

  // the eleven elimination rules of Def. 3.2.3 as schemes over formulas (contexts fixed to one formula each)
  const elimRules = [...reg.logic('lk-c-e').calculus.rules.values()].filter(
    (r) => r.search === false && r.id.includes('_e'),
  );
  const elimScheme = (id: string): RuleScheme => {
    const calc = reg.logic('lk-c-e').calculus;
    const rule = calc.rules.get(id) as NonNullable<ReturnType<typeof calc.rules.get>>;
    return {
      name: id,
      vars: ['A', 'B'],
      instance: (m) => {
        const subst: Subst = {
          f: new Map([['A', m.get('A') as Formula], ['B', m.get('B') as Formula]]),
          c: new Map<string, readonly Formula[]>([['Γ', [r]], ['Δ', [s]]]),
          l: new Map(),
        };
        const premises = instantiatePremises(rule.premises, subst, calc.signature, calc.format.ctx);
        return { premises, conclusion: instantiate(rule.conclusion, subst, calc.signature, calc.format.ctx) };
      },
    };
  };

  fact('MET-14-14', 'TB25 p. 73: LK^+E-c has strictly more derivable rules than LK^-c; its eliminations are admissible in LK^-c and not derivable there', () => {
    expect(elimRules.map((x) => x.id).sort()).toEqual(
      ['and_L_e', 'and_R_e1', 'and_R_e2', 'imp_L_e1', 'imp_L_e2', 'imp_R_e', 'neg_L_e', 'neg_R_e', 'or_L_e1', 'or_L_e2', 'or_R_e'].sort(),
    );
    for (const rule of elimRules) {
      const sch = elimScheme(rule.id);
      expect(schemeIn('lk-c-e', sch, phiPool), `${rule.id} in LK^+E-c`).toBe('derivable');
      expect(schemeIn('st-lk', sch, phiPool), `${rule.id} in LK^-c`).toBe('admissible');
      expect(schemeIn('lk', sch, phiPool), `${rule.id} in LK`).toBe('derivable');
    }
  });

  fact('MET-14-15', 'TB25 Exercise 34 p. 74: (a) in LK^-c, (b) in LK^+E-c, (c) Meta Modus Ponens in LK only', () => {
    const na = (f: Formula): Formula => app('neg', f);
    const ra: RuleScheme = {
      name: 'a',
      vars: ['A'],
      instance: (m) => tok([sq([m.get('A') as Formula], [na(m.get('A') as Formula)])], sq([], [na(m.get('A') as Formula)])),
    };
    const rb: RuleScheme = {
      name: 'b',
      vars: ['A'],
      instance: (m) => tok([sq([na(m.get('A') as Formula)], [m.get('A') as Formula])], sq([], [m.get('A') as Formula])),
    };
    // (a) derivable in LK^-c, hence in LK^+E-c and in LK
    for (const id of ['st-lk', 'lk-c-e', 'lk']) expect(schemeIn(id, ra, phiPool), `(a) ${id}`).toBe('derivable');
    // (b) derivable in LK^+E-c and LK, not in LK^-c (where it is only admissible)
    expect(schemeIn('lk-c-e', rb, phiPool)).toBe('derivable');
    expect(schemeIn('lk', rb, phiPool)).toBe('derivable');
    expect(schemeIn('st-lk', rb, phiPool)).toBe('admissible');
    // (c) MMP is derivable in LK (with Cut, kernel proof) and only admissible in the two calculi without Cut
    expect(schemeIn('lk', metaMP, phiPool)).toBe('derivable');
    expect(schemeIn('lk-c-e', metaMP, phiPool)).toBe('admissible');
    expect(schemeIn('st-lk', metaMP, phiPool)).toBe('admissible');
    const d = derivesFrom('lk', [sq([], [app('imp', p, q)]), sq([], [p])], sq([], [q]));
    expect(d).not.toBeNull();
    expect(Proof.isProof(d as Proof)).toBe(true);
    expect(rulesUsed(d as Proof)).toContain('cut_split');
  });

  fact('MET-14-16', 'TB25 Fact 3.2.2 p. 63: an explicit rule is eliminable iff it is admissible in the calculus without it', () => {
    // R = Cut, S = LK, S - R = LK^-c: admissible in S - R, and eliminable
    expect(['admissible', 'derivable']).toContain(schemeIn('st-lk', cutRule, [p, q, app('neg', p)]));
    const sqs: Sequent[] = [];
    for (const l of [[], [p], [p, q]]) for (const rr of [[], [p], [app('or', p, app('neg', p))]]) sqs.push(sq(l, rr));
    for (const a of sqs) expect(proves('lk')(a), JSON.stringify(a)).toBe(proves('st-lk')(a));
    // R = ¬R, S = LK^-c: not admissible in S - R (witness: p ∧ ¬p ⇒ is provable, ⇒ ¬(p ∧ ¬p) is not) and not eliminable
    const stc = reg.logic('st-lk');
    const without = { ...stc.calculus, rules: new Map([...stc.calculus.rules].filter(([k]) => k !== 'neg_R')) };
    const inWithout = (g: Sequent) => search(without, g, { maxDepth: 12, complete: false }).status;
    const pnp = app('and', p, app('neg', p));
    const premise = sq([pnp], []);
    const concl = sq([], [app('neg', pnp)]);
    expect(inWithout(premise)).toBe('proved');
    expect(inWithout(concl)).not.toBe('proved');
    expect(proves('st-lk')(concl)).toBe(true); // provable with the rule: it is not eliminable
  });

  fact('MET-14-11', 'TB25 Cor. 3.3.2 p. 72: LK, LK^-c and LK^+E-c have the same admissible tokens', () => {
    const sqs: Sequent[] = [];
    for (const l of [[], [p], [q]]) for (const rr of [[], [p], [app('neg', p)], [app('or', p, q)]]) sqs.push(sq(l, rr));
    const ok = (id: string, t: Token): boolean => statusIn(id, t) !== 'neither';
    let n = 0;
    for (const a of sqs) {
      for (const b of sqs) {
        for (const c of sqs) {
          const t = tok([a, b], c);
          const viaLK = ok('lk', t);
          expect(ok('st-lk', t), JSON.stringify(t)).toBe(viaLK);
          expect(ok('lk-c-e', t), JSON.stringify(t)).toBe(viaLK);
          n++;
        }
      }
    }
    expect(n).toBeGreaterThan(100);
  });
});
