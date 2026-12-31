// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Invalid facts [D] of the bunch logics of Res99 Table 2.4 (docs/fichas/bunches.md §7.2, ids BUN-*),
// each refuted by a ternary frame (docs/fichas/marcos-ternarios.md §7.2-7.3). By soundness (Res99
// Thm. 11.20, p. 251) a frame fit for the structural rules of the logic, plus a valuation and a
// point forcing the antecedent and not the succedent, show that the sequent is NOT derivable.
// The structural rules are written in memory with the names of Table 2.4 (the `bn-*` logics are
// P5.4b). If one fails, report it to the architect (do not edit it away).

import { describe, expect } from 'vitest';
import { searchLogic } from '../../core/search/backward';
import { bunchSeq } from '../helpers/bunch-derive';
import { reg } from '../helpers/registry';
import { refuteByTernaryFrames } from '../../core/search/frame-search';
import {
  evalFormula,
  evalStruct,
  isUpset,
  makeFrame,
  structuralConditions,
  upsets,
  violatedRules,
} from '../../core/semantics/ternary';
import type { TernaryFrame, TernarySpec, Valuation } from '../../core/semantics/ternary';
import { app } from '../../core/syntax/formula';
import type { StructSequent } from '../../core/sequents/types';
import { derived } from '../helpers/fact';
import {
  A,
  B,
  C,
  CATALOGUE,
  FRAMES,
  imp,
  L,
  fuse,
  logicRules,
  rulesOf,
  semi,
  seqFF,
  seqOf,
  SYN,
  T,
} from '../helpers/bunch-frames';

const frameOf = (id: string): TernaryFrame => makeFrame(FRAMES[id] as TernarySpec);
const only = (id: string): typeof CATALOGUE =>
  CATALOGUE.filter((c) => c.id === id);

/**
 * The frame `frameId` is fit for the structural rules of `logic` and refutes `goal` under the
 * valuation `v` (atom -> points) at the point `at`; the refuter finds a refutation (a catalogue
 * frame) and never says «valid».
 */
function refutedBy(
  logic: string,
  goal: StructSequent,
  frameId: string,
  v: Record<string, string[]>,
  at: string,
): void {
  const fr = frameOf(frameId);
  const rules = logicRules(logic);
  const conds = structuralConditions(rules, SYN);
  expect(violatedRules(fr, conds), `${frameId} is fit for ${logic}`).toEqual([]);
  const val: Valuation = new Map(
    Object.entries(v).map(([a, ps]) => [a, fr.names.map((p) => ps.includes(p))] as const),
  );
  for (const [a, ext] of val) expect(isUpset(fr.leq, ext), `[[${a}]] is a proposition`).toBe(true);
  if (goal.right.kind !== 'leaf') throw new Error('leaf expected');
  const x = fr.names.indexOf(at);
  expect(evalStruct(fr, val, SYN, goal.left)[x], `${at} forces the antecedent`).toBe(true);
  expect(evalFormula(fr, val, SYN, goal.right.f)[x], `${at} does not force the succedent`).toBe(false);
  // the refuter, with only this frame: «refuted by soundness»
  const r = refuteByTernaryFrames(rules, SYN, goal, { catalogue: only(frameId), maxPoints: 0 });
  expect(r.status).toBe('refuted');
  if (r.status === 'refuted') {
    expect(r.basis).toBe('soundness-thm-11.20');
    expect(r.counter.frameId).toBe(frameId);
  }
  // and with the whole catalogue
  expect(refuteByTernaryFrames(rules, SYN, goal, { catalogue: CATALOGUE, maxPoints: 0 }).status).toBe('refuted');
}

const AB = imp(A, B);

describe('derived: invalid facts of the bunch logics, by ternary frames (Res99 Thm. 11.20)', () => {
  derived('BUN-BSUB-02', 'Res99 Thm. 11.20 + ficha marcos-ternarios §7.2 [D]: A;(A→B) ⇒ B in BSub, frame F-tres', () => {
    refutedBy('bn-bsub', seqOf(semi(L(A), L(AB)), B), 'F-tres', { A: ['a'], B: [] }, 'c');
  });
  derived('BUN-DBSUB-02', 'ficha marcos-ternarios §7.2 [D]: A→(B→C) ⇒ B→(A→C) in DBSub, frame F-cinco', () => {
    refutedBy('bn-dbsub', seqFF(imp(A, imp(B, C)), imp(B, imp(A, C))), 'F-cinco', { A: ['u'], B: ['y'], C: [] }, 'x');
  });
  derived('BUN-L-02', 'ficha marcos-ternarios §7.2 [D]: A∘B ⇒ B∘A and A ⇒ (A→B)→B in L, frame LZ', () => {
    refutedBy('bn-l', seqFF(fuse(A, B), fuse(B, A)), 'LZ', { A: ['a'], B: ['b'] }, 'a');
    refutedBy('bn-l', seqFF(A, imp(AB, B)), 'LZ', { A: ['a'], B: ['b'] }, 'a');
  });
  derived('BUN-LI-02', 'ficha marcos-ternarios §7.2 [D]: A ⇒ B→A in LI, frame SL (T = {e} on both sides)', () => {
    refutedBy('bn-li', seqFF(A, imp(B, A)), 'SL', { A: ['e'], B: ['a'] }, 'e');
  });
  derived('BUN-TW-02', 'ficha marcos-ternarios §7.2 [D]: A ⇒ (A→B)→B in TW+, T+ and E+, frame NC', () => {
    for (const id of ['bn-tw', 'bn-t', 'bn-e'])
      refutedBy(id, seqFF(A, imp(AB, B)), 'NC', { A: ['e'], B: ['e'] }, 'e');
  });
  derived('BUN-T-02', 'ficha marcos-ternarios §7.2 [D]: A→(A→B) ⇒ A→B in TW+ (no W), frames PM2 and M3', () => {
    const goal = seqFF(imp(A, AB), AB);
    refutedBy('bn-tw', goal, 'PM2', { A: ['a'], B: [] }, 'e');
    refutedBy('bn-tw', goal, 'M3', { A: ['a', '0'], B: ['0'] }, '1');
  });
  derived('BUN-E-03', 'ficha marcos-ternarios §7.2 [D]: in E+, A ⇒ (A→B)→B and A→(B→C) ⇒ B→(A→C), frame NC', () => {
    refutedBy('bn-e', seqFF(A, imp(AB, B)), 'NC', { A: ['e'], B: ['e'] }, 'e');
    refutedBy('bn-e', seqFF(imp(A, imp(B, C)), imp(B, imp(A, C))), 'NC', { A: ['a'], B: ['e'], C: [] }, 'e');
  });
  derived('BUN-R-02', 'ficha marcos-ternarios §7.2 [D]: A ⇒ B→A in R+, frame SL', () => {
    refutedBy('bn-r', seqFF(A, imp(B, A)), 'SL', { A: ['e'], B: ['a'] }, 'e');
  });
  derived('BUN-RM-02', 'ficha marcos-ternarios §7.2 [D]: A ⇒ A→A in R+ (not in RM+), frame NIL (it violates M)', () => {
    refutedBy('bn-r', seqFF(A, imp(A, A)), 'NIL', { A: ['a'] }, 'a');
    // NIL is not fit for RM+ (that is what is wanted: there A ⇒ A→A is valid)
    expect(violatedRules(frameOf('NIL'), structuralConditions(logicRules('bn-rm'), SYN))).toEqual(['M']);
  });
  derived('BUN-MALL-02', 'ficha marcos-ternarios §7.2 [D]: A→(A→B) ⇒ A→B and A ⇒ B→A in MALL+ (= BC), frame PM2', () => {
    refutedBy('bn-mall', seqFF(imp(A, AB), AB), 'PM2', { A: ['a'], B: [] }, 'e');
    refutedBy('bn-mall', seqFF(A, imp(B, A)), 'PM2', { A: ['e'], B: ['a'] }, 'e');
  });
  derived('BUN-BCK-02', 'ficha marcos-ternarios §7.2 [D]: A→(A→B) ⇒ A→B in BCK (no W), frame M3', () => {
    refutedBy('bn-bck', seqFF(imp(A, AB), AB), 'M3', { A: ['a', '0'], B: ['0'] }, '1');
  });
  derived('BUN-J-02', 'ficha marcos-ternarios §7.2 [D]: (A→B)→A ⇒ A (Peirce) in J and in the minimal logic, frame KJ', () => {
    for (const id of ['bn-j', 'bn-min'])
      refutedBy(id, seqFF(imp(AB, A), A), 'KJ', { A: ['p1'], B: [] }, 'p0');
  });
});

describe('derived: CI is not in R+ nor in J (plan Annex R10, point 1; ficha marcos-ternarios §7.3)', () => {
  const goal = seqFF(A, imp(AB, B));
  derived('BUN-R-03', 'Res99 p. 27 + Thm. 11.20 [D]: A ⇒ (A→B)→B is NOT derivable in R+ as printed, frame LZ', () => {
    refutedBy('bn-r', goal, 'LZ', { A: ['a'], B: ['b'] }, 'a');
  });
  derived('BUN-J-01', 'Res99 p. 27 + Thm. 11.20 [D]: A ⇒ (A→B)→B is NOT derivable in J as printed, frame LZ', () => {
    refutedBy('bn-j', goal, 'LZ', { A: ['a'], B: ['b'] }, 'a');
  });
  derived('BUN-R-03b', 'ficha marcos-ternarios §8 [D]: with CI added (R + CI) LZ is no longer fit and nothing refutes it', () => {
    const rci = [...rulesOf('B', 'C', 'W', 'CI')];
    expect(violatedRules(frameOf('LZ'), structuralConditions(rci, SYN))).toEqual(['CI']);
    // soundness: no frame fit for R+CI refutes a derivable sequent (the proof of p. 27 uses CI);
    // the refuter does not say «valid», only «unknown»
    const r = refuteByTernaryFrames(rci, SYN, goal, { catalogue: CATALOGUE, maxPoints: 2, maxNodes: 800 });
    expect(r.status).toBe('unknown');
    // SL is commutative: it is fit and validates the sequent (no valuation refutes it)
    const sl = frameOf('SL');
    expect(violatedRules(sl, structuralConditions(rci, SYN))).toEqual([]);
    for (const a of upsets(sl))
      for (const b of upsets(sl)) {
        const val: Valuation = new Map([
          ['A', a],
          ['B', b],
        ]);
        const l = evalFormula(sl, val, SYN, A);
        const rr = evalFormula(sl, val, SYN, imp(AB, B));
        sl.names.forEach((_, i) => expect(!(l[i] === true) || rr[i] === true).toBe(true));
      }
  });
});

describe('derived: t in E+ (plan Annex R10, point 2; ficha marcos-ternarios §7.3)', () => {
  derived('BUN-E-01b', 'ficha marcos-ternarios §7.3 [D], argument by frames and not from the source: t→A ⇒ A is NOT derivable in E+, frame NC', () => {
    refutedBy('bn-e', seqFF(imp(T, A), A), 'NC', { A: ['e'] }, 'a');
  });
  derived('BUN-E-01a', 'Res99 p. 32 [F] via soundness [D]: A ⇒ t→A is derivable in E+ (rPu), so no fit frame refutes it', () => {
    const rules = logicRules('bn-e');
    const goal = seqFF(A, imp(T, A));
    expect(violatedRules(frameOf('NC'), structuralConditions(rules, SYN))).toEqual([]);
    const r = refuteByTernaryFrames(rules, SYN, goal, { catalogue: CATALOGUE, maxPoints: 2, maxNodes: 800 });
    expect(r.status).toBe('unknown');
  });
  derived('BUN-E-01c', 'Res99 p. 32 [F] via soundness [D]: with Left and Right Pop (K + lPo + rPo) t→A ⇒ A is derivable: no fit frame refutes it', () => {
    const rules = rulesOf('K', 'lPo', 'rPo');
    // NC is not fit (K, rPo); the frames that are fit have the unit on both sides (M3, KJ)
    expect(violatedRules(frameOf('NC'), structuralConditions(rules, SYN))).toEqual(['K', 'rPo']);
    const r = refuteByTernaryFrames(rules, SYN, seqFF(imp(T, A), A), { catalogue: CATALOGUE, maxPoints: 2, maxNodes: 800 });
    expect(r.status).toBe('unknown');
  });
});

describe('derived: what the frames of the chapter cannot refute (ficha marcos-ternarios §7.4) [D]', () => {
  derived('BUN-GEN-05', 'ficha §7.4 [D]: distribution holds in every frame (p. 244), so the refuter answers «unknown», never «not certified valid»', () => {
    const dist = seqFF(app('and', A, app('or', B, C)), app('or', app('and', A, B), app('and', A, C)));
    const r = refuteByTernaryFrames([], SYN, dist, { catalogue: CATALOGUE, maxPoints: 2, maxNodes: 600 });
    expect(r.status).toBe('unknown');
  });
});

describe('derived: LR+ (DR02 sec. 4.9) [D]', () => {
  derived('BUN-LR-03', 'DR02 p. 100 [F] via a bounded search [D]: A;B ⇒ A is not found up to depth d (thinning only with the comma)', () => {
    const depth = 16;
    for (const goal of ['p ; q ⇒ p', 't ⇒ p → (q → p)']) {
      const s = bunchSeq('lr-plus', goal);
      const r = searchLogic(reg, 'lr-plus', s, { maxNodes: 50_000, maxDepth: depth });
      // «not found up to depth d», never «refuted»: the search of lr-plus is incomplete (complete: false)
      expect(r.status, goal).toBe('unknown');
    }
  });
});
