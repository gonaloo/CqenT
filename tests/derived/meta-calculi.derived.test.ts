// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Facts deduced by the reader, the architect or the programmer (not stated by the sources):
// completeness of 3SK without Cut on small sequents (doubt D14 of the sheet), G3SKω against the
// local validity of the hierarchies, the admissibility of Cut_st in G3SK without a constant for ½,
// and the calculi S± of level 2. A failure here goes back to the architect.

import fc from 'fast-check';
import { describe, expect } from 'vitest';
import { EncodeError, encodeObject } from '../../core/definitions/encodings';
import { check } from '../../core/meta/validity';
import { parseSpec } from '../../core/meta/sxy';
import type { SxySpec } from '../../core/meta/sxy';
import { searchLogic } from '../../core/search/backward';
import { antiForm, proveSxy } from '../../core/search/tactics/sxy';
import { checkSequentSem } from '../../core/semantics/sequent-sem';
import { pairStd } from '../../core/semantics/standard';
import type { SemLogic } from '../../core/semantics/standard';
import { labelled, meta, recontext } from '../../core/sequents/construct';
import type { Sequent } from '../../core/sequents/types';
import { derived } from '../helpers/fact';
import { FC, inferenceArb, objectArb } from '../helpers/meta';
import { reg, run, seqOf } from '../helpers/registry';

// ---------------------------------------------------------------- 3SK

describe('3SK: completeness without Cut on small sequents (doubt D14)', () => {
  const F = ['p', 'q', '¬p', 'p ∧ q'];
  const subsets = (xs: readonly string[]): string[][] =>
    xs.reduce<string[][]>((acc, x) => acc.flatMap((s) => [s, [...s, x]]), [[]]);

  derived('3SK-cutfree', 'TB25 Def. 4.5.4 + semantics: for every sequent with at most five formulas, derivable without Cut iff valid', () => {
    const l = reg.logic('3sk');
    if (l.seqSem === undefined) throw new Error('3SK has no semantics');
    let checked = 0;
    for (const z of subsets(F)) {
      for (const h of subsets(F)) {
        for (const o of subsets(F)) {
          if (z.length + h.length + o.length > 5) continue;
          const text = `${z.join(', ')} | ${h.join(', ')} | ${o.join(', ')}`;
          const valid = checkSequentSem(l.seqSem, seqOf('3sk', text)).valid;
          const proved = run('3sk', text).status === 'proved';
          // soundness is certain (the kernel checks the proof); completeness is what is tested
          expect(proved, text).toBe(valid);
          checked++;
        }
      }
    }
    expect(checked).toBeGreaterThan(1000);
  });
});

// ---------------------------------------------------------------- no Cut in the G3SK family

describe('G3SK family: no rule declares structural.kind: cut', () => {
  const ids = reg.logicIds().filter((id) => /(^|-)g3sk(-|$)/.test(id));

  derived('G3SK-no-cut-family', 'CTL22 §3.3 (G3SK is cut-free; Cut_st is only admissible on st-sequents) + decision D14: the family never declares Cut', () => {
    // the family and its presentations: g3sk, g3sk-half, g3sk-omega, ts-g3sk-omega, st/ts/lp/k3-g3sk
    for (const id of ['g3sk', 'g3sk-half', 'g3sk-omega', 'ts-g3sk-omega', 'st-g3sk', 'ts-g3sk', 'lp-g3sk', 'k3-g3sk']) {
      expect(ids, id).toContain(id);
    }
    for (const id of ids) {
      // as compiled (the rules that survive the switches) ...
      const compiled = [...reg.logic(id).calculus.rules.values()];
      expect(compiled.length, id).toBeGreaterThan(0);
      for (const r of compiled) expect(r.structural?.kind, `${id}: ${r.id}`).not.toBe('cut');
      // ... and as declared (the logic's own rules and those of the rulesets it includes)
      const doc = reg.logicDoc(id);
      for (const r of doc.rules ?? []) expect('structural' in r ? r.structural?.kind : undefined, `${id}: ${r.id}`).not.toBe('cut');
      for (const rs of doc.include ?? []) {
        for (const r of reg.ruleset(rs).rules) {
          expect('structural' in r ? r.structural?.kind : undefined, `${id}: ruleset ${rs}: ${r.id}`).not.toBe('cut');
        }
      }
    }
  });
});

// ---------------------------------------------------------------- G3SKω

describe('G3SKω against local validity (levels 1 and 2)', () => {
  const sem = (family: string, level: number): SemLogic => reg.semLogic(`${family}:${level}`);

  for (const [id, family] of [
    ['g3sk-omega', 'st-hierarchy'],
    ['ts-g3sk-omega', 'ts-hierarchy'],
  ] as const) {
    derived(`G3SKω-${family}`, 'CTL22 Cor. 6, 7 and decision D22: derivable iff locally valid in the hierarchy (and iff the labelled semantics validates it)', () => {
      for (const level of [1, 2]) {
        fc.assert(
          fc.property(objectArb(level), (o) => {
            const l = reg.logic(id);
            let goal: Sequent;
            try {
              goal = encodeObject(reg, l.encode as NonNullable<typeof l.encode>, o, 'multiset');
            } catch (e) {
              if (e instanceof EncodeError) return true;
              throw e;
            }
            const d = searchLogic(reg, id, goal).status === 'proved';
            const local = check(sem(family, level), o).valid;
            const labelled = l.seqSem !== undefined && checkSequentSem(l.seqSem, goal).valid;
            return d === local && d === labelled;
          }),
          { seed: FC.seed, numRuns: level === 2 ? 20 : 40 },
        );
      }
    });
  }
});

// ---------------------------------------------------------------- Cut_st

describe('G3SK: Cut_st (CTL22 §3.3, p. 1429, note 13)', () => {
  const text = (l: readonly string[], r: readonly string[]): string => `${l.join(', ')} ⇒ ${r.join(', ')}`;
  // the text `⇒` is an inference: the empty labelled sequent is built directly
  const goal = (l: readonly string[], r: readonly string[]): Sequent =>
    l.length + r.length === 0 ? labelled('multiset', [], []) : seqOf('g3sk', text(l, r));
  const proved = (l: readonly string[], r: readonly string[]): boolean =>
    searchLogic(reg, 'g3sk', goal(l, r)).status === 'proved';
  const upTo2 = (xs: readonly string[]): string[][] =>
    xs.reduce<string[][]>((acc, x) => acc.flatMap((s) => [s, [...s, x]]), [[]]).filter((s) => s.length <= 2);
  const drop = (xs: readonly string[], x: string): string[] => xs.filter((y, i) => !(y === x && xs.indexOf(y) === i));

  derived('G3SK-cut-st', 'CTL22 p. 1429: on st-sequents (s on the left, t on the right) Cut_st is admissible without a constant for ½', () => {
    const lefts = upTo2(['s:p', 's:q', 's:¬p']);
    const rights = upTo2(['t:p', 't:q', 't:¬p']);
    const D = lefts.flatMap((l) => rights.filter((r) => proved(l, r)).map((r) => ({ l, r })));
    expect(D.length).toBeGreaterThan(15);
    let composed = 0;
    for (const a of ['p', 'q']) {
      for (const s1 of D.filter((x) => x.r.includes(`t:${a}`))) {
        for (const s2 of D.filter((x) => x.l.includes(`s:${a}`))) {
          const c = { l: [...s1.l, ...drop(s2.l, `s:${a}`)], r: [...drop(s1.r, `t:${a}`), ...s2.r] };
          expect(proved(c.l, c.r), `${text(s1.l, s1.r)} / ${text(s2.l, s2.r)}`).toBe(true);
          composed++;
        }
      }
    }
    expect(composed).toBeGreaterThan(20);
  });

  derived('G3SK-cut-st-unsound', 'PD23 p. 92 ("así se refleja la falta de Cut en ST"): with arbitrary labels Cut_st is not sound: t:p ⇒ t:p and s:p ⇒ s:p give t:p ⇒ s:p', () => {
    expect(proved(['t:p'], ['t:p'])).toBe(true);
    expect(proved(['s:p'], ['s:p'])).toBe(true);
    expect(proved(['t:p'], ['s:p'])).toBe(false);
  });
});

// ---------------------------------------------------------------- S± of level 2

describe('S⁺_{X/Y} and S⁻_{X/Y} of level 2 (PD23 Def. 8.2.18, optional in v1)', () => {
  const sem = (s: SxySpec): SemLogic => {
    const std = (x: SxySpec): ReturnType<typeof pairStd> =>
      x.kind === 'base'
        ? (reg.semLogic(`kleene-basic:${x.id}`).std as ReturnType<typeof pairStd>)
        : pairStd(std(x.prem), std(x.conc));
    return { ...reg.semLogic('kleene-basic:st'), id: 'x', std: std(s) };
  };
  /** Metainferences with exactly one conclusion at every level (SET-MET). */
  const single = (level: number): fc.Arbitrary<Sequent> =>
    level === 0
      ? inferenceArb(false, true)
      : fc
          .tuple(fc.array(single(level - 1), { maxLength: 2 }), single(level - 1))
          .map(([p, c]) => meta(level, false, p, [c]));
  const level2 = single(2);

  for (const text of ['(st/st)/(st/st)', '(ts/st)/(ts/st)', '(k3/lp)/(lp/st)', '(st/lp)/(ts/k3)']) {
    derived(`SXY2-${text}`, 'DP22 Def. 4.14, Thm. 4.15: the tactic derives exactly the globally valid / invalid metainferences of level 2 (recursive global notion = global₂)', () => {
      const spec = parseSpec(text);
      const l = sem(spec);
      fc.assert(
        fc.property(level2, (o) => {
          const g = recontext(o, 'multiset');
          const valid = check(l, o, { kind: 'global2' }).valid;
          const plus = proveSxy(reg, spec, g).status === 'proved';
          const minus = proveSxy(reg, spec, antiForm(g)).status === 'proved';
          return plus === valid && minus === !valid;
        }),
        { seed: FC.seed, numRuns: 15 },
      );
    });
  }
});
