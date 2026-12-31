// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// P5.4d: ternary frames (core/semantics/ternary.ts) and their refuter (core/search/frame-search.ts).
// Sources: Res99 ch. 11 (Defs. 11.4-11.9, 11.17, Table 11.1, Thm. 11.20, 11.43), through
// docs/fichas/marcos-ternarios.md. [F] = statement of the source, [D] = derived (see the ficha).

import { describe, expect, it } from 'vitest';
import { refuteByTernaryFrames } from '../../core/search/frame-search';
import type { RuleSchema, StructPat } from '../../core/rules/types';
import {
  evalFormula,
  evalStruct,
  isFit,
  isPlump,
  makeFrame,
  refuteOnFrame,
  refutingPoint,
  relIndex,
  ruleCondition,
  structuralConditions,
  TernaryError,
  upsets,
  violatedRules,
} from '../../core/semantics/ternary';
import type { TernaryFrame, TernarySpec, Valuation } from '../../core/semantics/ternary';
import { app, cst } from '../../core/syntax/formula';
import {
  A,
  B,
  C,
  CATALOGUE,
  comma,
  FIT_TABLE,
  FRAMES,
  fuse,
  imp,
  L,
  RULES,
  rulesOf,
  semi,
  seqFF,
  seqOf,
  SYN,
  T,
  zero,
} from '../helpers/bunch-frames';

const frame = (id: string): TernaryFrame => makeFrame(FRAMES[id] as TernarySpec);
const val = (fr: TernaryFrame, spec: Record<string, string[]>): Valuation =>
  new Map(Object.entries(spec).map(([a, ps]) => [a, fr.names.map((p) => ps.includes(p))] as const));
const pts = (fr: TernaryFrame, ext: readonly boolean[]): string[] => fr.names.filter((_, i) => ext[i] === true);
const R = (fr: TernaryFrame, x: number, y: number, z: number): boolean =>
  fr.rel[relIndex(fr.n, x, y, z)] === true;
const le = (fr: TernaryFrame, x: number, y: number): boolean => fr.leq[x]?.[y] === true;

describe('Def. 11.9: evaluation [F]', () => {
  const lz = frame('LZ');
  const v = val(lz, { A: ['a'], B: ['b'] });
  it('fusion: in LZ (R x y z iff z = x), [[A∘B]] = {a} and [[B∘A]] = {b} (ficha §7.2, BUN-L-02)', () => {
    expect(pts(lz, evalFormula(lz, v, SYN, fuse(A, B)))).toEqual(['a']);
    expect(pts(lz, evalFormula(lz, v, SYN, fuse(B, A)))).toEqual(['b']);
  });
  it('implication: b ⊩ A→B, a ⊮ (A→B)→B (ficha §7.2, BUN-L-02)', () => {
    expect(pts(lz, evalFormula(lz, v, SYN, imp(A, B)))).toEqual(['b']);
    expect(pts(lz, evalFormula(lz, v, SYN, imp(imp(A, B), B)))).toEqual(['b']);
  });
  it('left implication B←A (p. 243): in LZ it holds everywhere iff [[A]] ⊆ [[B]] [D]', () => {
    expect(pts(lz, evalFormula(lz, v, SYN, app('lpm', B, A)))).toEqual([]);
    const w = val(lz, { A: ['a'], B: ['a', 'b'] });
    expect(pts(lz, evalFormula(lz, w, SYN, app('lpm', B, A)))).toEqual(['a', 'b']);
  });
  it('constants: ⊤ everywhere, ⊥ nowhere, t exactly on T', () => {
    const nc = frame('NC');
    const w = val(nc, {});
    expect(pts(nc, evalFormula(nc, w, SYN, cst('top')))).toEqual(['e', 'a']);
    expect(pts(nc, evalFormula(nc, w, SYN, cst('bot')))).toEqual([]);
    expect(pts(nc, evalFormula(nc, w, SYN, T))).toEqual(['e']);
  });
  it('∧ and ∨ are pointwise; the extensional comma is ∧; 0 is T', () => {
    const nc = frame('NC');
    const w = val(nc, { A: ['e', 'a'], B: ['a'] });
    expect(pts(nc, evalFormula(nc, w, SYN, app('and', A, B)))).toEqual(['a']);
    expect(pts(nc, evalFormula(nc, w, SYN, app('or', A, B)))).toEqual(['e', 'a']);
    expect(pts(nc, evalStruct(nc, w, SYN, comma(L(A), L(B))))).toEqual(['a']);
    expect(pts(nc, evalStruct(nc, w, SYN, zero))).toEqual(['e']);
  });
  it('the intensional comma is the fusion: x ⊩ X;Y iff R y z x with y ⊩ X, z ⊩ Y', () => {
    const nc = frame('NC');
    const w = val(nc, { A: ['e'], B: ['a'] });
    // R e a a: the only way to reach a is through (e, a)
    expect(pts(nc, evalStruct(nc, w, SYN, semi(L(A), L(B))))).toEqual(['a']);
    expect(pts(nc, evalStruct(nc, w, SYN, semi(L(B), L(A))))).toEqual([]);
  });
  it('a sequent holds in a model iff EVERY point forcing the antecedent forces the succedent (Def. 11.11)', () => {
    const nc = frame('NC');
    // 0 ⇒ A fails as soon as some point of T does not force A, whatever happens elsewhere
    const w = val(nc, { A: ['a'] });
    const r = refuteOnFrame(nc, SYN, zero, A);
    expect(r.kind).toBe('found');
    expect(w.get('A')).toEqual([false, true]);
  });
});

describe('heredity and well-formedness of frames (Defs. 11.4, 11.5, 11.7) [F]', () => {
  it('Lemma 11.10: every formula is interpreted by an upset, for all upset valuations of two atoms', () => {
    const formulas = [
      imp(A, B),
      imp(imp(A, B), B),
      fuse(A, B),
      app('lpm', A, B),
      app('or', imp(A, B), fuse(B, A)),
      app('and', A, imp(B, A)),
    ];
    for (const id of Object.keys(FRAMES)) {
      const fr = frame(id);
      const ups = upsets(fr);
      for (const a of ups)
        for (const b of ups) {
          const w: Valuation = new Map([
            ['A', a],
            ['B', b],
          ]);
          for (const f of formulas) {
            const ext = evalFormula(fr, w, SYN, f);
            for (let i = 0; i < fr.n; i++)
              for (let j = 0; j < fr.n; j++)
                if (ext[i] === true && le(fr, i, j)) expect(ext[j]).toBe(true);
          }
        }
    }
  });
  it('the catalogue frames are plump; the number of upsets of the chain M3 is 4', () => {
    for (const id of Object.keys(FRAMES)) expect(isPlump(frame(id))).toBe(true);
    expect(upsets(frame('M3'))).toHaveLength(4);
    expect(upsets(frame('LZ'))).toHaveLength(4); // flat: every subset
  });
  it('rejects a non-plump R, a T that is not an upset, a bad order and unknown points', () => {
    const base: TernarySpec = { points: ['p', 'q'], order: [['p', 'q']], r: [], t: [] };
    expect(() => makeFrame({ ...base, r: [['q', 'q', 'p']] })).toThrow(TernaryError); // z must go up
    expect(() => makeFrame({ ...base, r: [['q', 'q', 'q']] })).toThrow(TernaryError); // x, y must go down
    expect(() => makeFrame({ ...base, t: ['p'] })).toThrow(TernaryError);
    expect(() => makeFrame({ ...base, order: [['p', 'q'], ['q', 'p']] })).toThrow(TernaryError);
    expect(() => makeFrame({ ...base, t: ['zz'] })).toThrow(TernaryError);
    expect(() => makeFrame({ points: [], r: [], t: [] })).toThrow(TernaryError);
    expect(() => makeFrame({ points: ['p', 'p'], r: [], t: [] })).toThrow(TernaryError);
  });
  it('p. 244: no frame of the chapter refutes distribution', () => {
    const dist = seqFF(app('and', A, app('or', B, C)), app('or', app('and', A, B), app('and', A, C)));
    for (const id of Object.keys(FRAMES)) {
      const fr = frame(id);
      expect(refuteOnFrame(fr, SYN, dist.left, dist.right.kind === 'leaf' ? dist.right.f : A, 200_000).kind).toBe(
        'none',
      );
    }
  });
});

// ------------------------------------------------------------------ fitness (Def. 11.17)

describe('fitness of the catalogue frames for the structural rules (ficha §7.1)', () => {
  for (const [id, { fits, fails }] of Object.entries(FIT_TABLE)) {
    it(`${id}: fit for ${fits.join(' ')}; not for ${fails.join(' ') || '(none)'}`, () => {
      const fr = frame(id);
      for (const r of fits) expect(violatedRules(fr, structuralConditions(rulesOf(r), SYN)), `${id} ${r}`).toEqual([]);
      for (const r of fails)
        expect(violatedRules(fr, structuralConditions(rulesOf(r), SYN)), `${id} ${r}`).toEqual([r]);
    });
  }
  it('F-tres and F-cinco are fit for no rule that asks something: F-cinco violates B (R x y z, R z u v, no R y u _)', () => {
    expect(isFit(frame('F-tres'), [])).toBe(true);
    expect(isFit(frame('F-cinco'), [])).toBe(true);
    expect(isFit(frame('F-cinco'), structuralConditions(rulesOf('B'), SYN))).toBe(false);
  });
  it('LZ violates CI: it has R a b a but not R b a a; and refutes A;B ⇒ B∘A at a (ficha §8) [D]', () => {
    const lz = frame('LZ');
    expect(R(lz, 0, 1, 0)).toBe(true);
    expect(R(lz, 1, 0, 0)).toBe(false);
    expect(violatedRules(lz, structuralConditions(rulesOf('CI'), SYN))).toEqual(['CI']);
    // the succedent of a bunch sequent is a formula: the right side `B;A` is read through ∘
    const goal = seqOf(semi(L(A), L(B)), fuse(B, A));
    const r = refuteOnFrame(lz, SYN, goal.left, fuse(B, A));
    expect(r.kind).toBe('found');
    const w = val(lz, { A: ['a'], B: ['b'] });
    expect(refutingPoint(lz, w, SYN, goal.left, fuse(B, A))).toBe(0); // the point a
    expect(pts(lz, evalStruct(lz, w, SYN, goal.left))).toEqual(['a']);
    expect(pts(lz, evalFormula(lz, w, SYN, fuse(B, A)))).toEqual(['b']);
  });
  it('the extensional rules (eB, eCI, eWI, eK) impose no condition on any frame (p. 243, Def. 11.9) [F]', () => {
    const cm = (a: StructPat, b: StructPat): StructPat => ({ kind: 'snode', op: 'comma', args: [a, b] });
    const x: StructPat = { kind: 'svar', name: 'X' };
    const y: StructPat = { kind: 'svar', name: 'Y' };
    const succ: StructPat = { kind: 'sleaf', pat: { kind: 'fvar', name: 'A' } };
    const mk = (id: string, l: StructPat, r: StructPat): RuleSchema => ({
      id,
      label: { unicode: id, latex: id },
      premises: [{ fmt: 'struct', left: { kind: 'ctx', name: 'W', fill: l }, right: succ }],
      conclusion: { fmt: 'struct', left: { kind: 'ctx', name: 'W', fill: r }, right: succ },
      conditions: [],
      role: 'structural',
      structural: { kind: 'other' },
    });
    const eRules = [
      mk('eCI', cm(x, y), cm(y, x)),
      mk('eWI', cm(x, x), x),
      mk('eK', x, cm(x, y)),
      mk('eM', x, cm(x, x)),
    ];
    for (const id of Object.keys(FRAMES)) expect(isFit(frame(id), structuralConditions(eRules, SYN))).toBe(true);
  });
});

describe('Table 11.1 cross-check (a test of agreement, not the implementation) [F]', () => {
  // R(xy)zw := ∃u(Rxyu ∧ Ruzw), Rx(yz)w := ∃u(Ryzu ∧ Rxuw)
  const range = (fr: TernaryFrame): number[] => Array.from({ length: fr.n }, (_, i) => i);
  const lhs = (fr: TernaryFrame, x: number, y: number, z: number, w: number): boolean =>
    range(fr).some((u) => R(fr, x, y, u) && R(fr, u, z, w));
  const rhs = (fr: TernaryFrame, x: number, y: number, z: number, w: number): boolean =>
    range(fr).some((u) => R(fr, y, z, u) && R(fr, x, u, w));
  const table: Record<string, (fr: TernaryFrame) => boolean> = {
    B: (fr) => all4(fr, (x, y, z, w) => !lhs(fr, x, y, z, w) || rhs(fr, x, y, z, w)),
    "B'": (fr) => all4(fr, (x, y, z, w) => !lhs(fr, y, x, z, w) || rhs(fr, x, y, z, w)),
    Bc: (fr) => all4(fr, (x, y, z, w) => !rhs(fr, x, y, z, w) || lhs(fr, x, y, z, w)),
    C: (fr) => all4(fr, (x, y, z, w) => !lhs(fr, x, z, y, w) || lhs(fr, x, y, z, w)),
    CI: (fr) => all3(fr, (x, y, z) => !R(fr, x, y, z) || R(fr, y, x, z)),
    W: (fr) => all3(fr, (x, y, z) => !R(fr, x, y, z) || lhs(fr, x, y, y, z)),
    WI: (fr) => range(fr).every((x) => R(fr, x, x, x)),
    M: (fr) => all3(fr, (x, y) => !(R(fr, x, x, y) && !le(fr, x, y))),
    K: (fr) => all3(fr, (x, y, z) => !R(fr, x, y, z) || le(fr, x, z)),
    "K'": (fr) => all3(fr, (x, y, z) => !R(fr, y, x, z) || le(fr, x, z)),
    // Push and Pop [D, §5.3]: with T(x) the truth set, R(T)xy := ∃w(Tw ∧ Rwxy)
    lPu: (fr) => all3(fr, (x, y, z) => !(fr.t[x] === true && R(fr, x, y, z)) || le(fr, y, z)),
    lPo: (fr) => all3(fr, (x, y, z) => !le(fr, y, z) || range(fr).some((t) => fr.t[t] === true && R(fr, t, y, z))),
    rPu: (fr) => all3(fr, (x, y, z) => !(fr.t[y] === true && R(fr, x, y, z)) || le(fr, x, z)),
    rPo: (fr) => all3(fr, (x, y, z) => !le(fr, x, z) || range(fr).some((t) => fr.t[t] === true && R(fr, x, t, z))),
  };
  function all3(fr: TernaryFrame, f: (x: number, y: number, z: number) => boolean): boolean {
    return range(fr).every((x) => range(fr).every((y) => range(fr).every((z) => f(x, y, z))));
  }
  function all4(fr: TernaryFrame, f: (x: number, y: number, z: number, w: number) => boolean): boolean {
    return range(fr).every((x) => all3(fr, (y, z, w) => f(x, y, z, w)));
  }
  /** All the plump frames with two points (flat and ordered) and every T. */
  function twoPointFrames(): TernaryFrame[] {
    const out: TernaryFrame[] = [];
    const triples: [string, string, string][] = [];
    for (const x of ['p', 'q']) for (const y of ['p', 'q']) for (const z of ['p', 'q']) triples.push([x, y, z]);
    for (const order of [[], [['p', 'q'] as [string, string]]])
      for (const t of [[], ['q'], ['p', 'q'], ...(order.length === 0 ? [['p']] : [])])
        for (let m = 0; m < 256; m++) {
          const r = triples.filter((_, i) => ((m >> i) & 1) === 1);
          try {
            out.push(makeFrame({ points: ['p', 'q'], order, r, t }));
          } catch (e) {
            if (!(e instanceof TernaryError)) throw e;
          }
        }
    return out;
  }
  const allFrames = (): TernaryFrame[] => [...Object.keys(FRAMES).map(frame), ...twoPointFrames()];
  it('the general form (Def. 11.17) agrees with Table 11.1 on the catalogue and on all the plump 2-point frames', () => {
    const frames = allFrames();
    expect(frames.length).toBeGreaterThan(300);
    for (const fr of frames)
      for (const [id, direct] of Object.entries(table)) {
        const general = violatedRules(fr, structuralConditions(rulesOf(id), SYN)).length === 0;
        if (general !== direct(fr)) throw new Error(`${id} disagrees on ${JSON.stringify(fr.rel)} t=${JSON.stringify(fr.t)}`);
      }
  });
  it('Thm. 11.43 [F] / ficha §6.3: a rule holds on a frame iff the sequent it induces holds on it (rules linear in their variables: CI, K, B) [D]', () => {
    const induced: Record<string, ReturnType<typeof seqOf>> = {
      CI: seqOf(semi(L(A), L(B)), fuse(B, A)),
      K: seqOf(semi(L(A), L(B)), A),
      B: seqOf(semi(semi(L(A), L(B)), L(C)), fuse(A, fuse(B, C))),
    };
    for (const fr of allFrames())
      for (const [id, goal] of Object.entries(induced)) {
        if (goal.right.kind !== 'leaf') throw new Error('leaf expected');
        const holds = refuteOnFrame(fr, SYN, goal.left, goal.right.f).kind === 'none';
        const fit = violatedRules(fr, structuralConditions(rulesOf(id), SYN)).length === 0;
        if (holds !== fit) throw new Error(`${id}: sequent ${holds} but fit ${fit} on ${JSON.stringify(fr.rel)}`);
      }
  });
  it('for rules with a repeated variable (M, WI) only the direction «violated condition ⇒ refuted sequent» holds [D]', () => {
    // the converse fails: A;A ⇒ A is refuted on F-tres (A = {a, b}, a;b = c) although M holds there vacuously;
    // the proof of Lemma 11.44 uses a distinct principal upset per variable occurrence
    const induced: Record<string, ReturnType<typeof seqOf>> = {
      M: seqOf(semi(L(A), L(A)), A),
      WI: seqFF(A, fuse(A, A)),
    };
    for (const fr of allFrames())
      for (const [id, goal] of Object.entries(induced)) {
        if (goal.right.kind !== 'leaf') throw new Error('leaf expected');
        const holds = refuteOnFrame(fr, SYN, goal.left, goal.right.f).kind === 'none';
        const fit = violatedRules(fr, structuralConditions(rulesOf(id), SYN)).length === 0;
        if (holds && !fit) throw new Error(`${id} on ${JSON.stringify(fr.rel)}`);
      }
    const ftres = frame('F-tres');
    expect(violatedRules(ftres, structuralConditions(rulesOf('M'), SYN))).toEqual([]);
    expect(refuteOnFrame(ftres, SYN, semi(L(A), L(A)), A).kind).toBe('found');
  });
});

describe('conditions computed from the pattern of the rule', () => {
  it('a rule without context uses the structures of premise and conclusion directly', () => {
    const base = RULES['CI'] as RuleSchema;
    const prem = base.premises[0];
    if (prem?.fmt !== 'struct' || base.conclusion.fmt !== 'struct') throw new Error('shape');
    const strip = (p: StructPat): StructPat => (p.kind === 'ctx' ? p.fill : p);
    const bare: RuleSchema = {
      ...base,
      premises: [{ ...prem, left: strip(prem.left) }],
      conclusion: { ...base.conclusion, left: strip(base.conclusion.left) },
    };
    expect(ruleCondition(bare, SYN).vars).toEqual(ruleCondition(base, SYN).vars);
    expect(violatedRules(frame('LZ'), [ruleCondition(bare, SYN)])).toEqual(['CI']);
  });
  it('identity and cut rules impose nothing; a rule outside the shape throws TernaryError', () => {
    const cut: RuleSchema = { ...(RULES['B'] as RuleSchema), id: 'cut', structural: { kind: 'cut' } };
    expect(structuralConditions([cut], SYN)).toEqual([]);
    const bad: RuleSchema = {
      ...(RULES['B'] as RuleSchema),
      id: 'bad',
      premises: [],
    };
    expect(() => ruleCondition(bad, SYN)).toThrow(TernaryError);
    const rest: StructPat = { kind: 'snode', op: 'comma', args: [{ kind: 'svar', name: 'X' }], rest: 'R' };
    const base = RULES['K'] as RuleSchema;
    if (base.conclusion.fmt !== 'struct') throw new Error('shape');
    const withRest: RuleSchema = {
      ...base,
      id: 'rest',
      conclusion: { ...base.conclusion, left: { kind: 'ctx', name: 'W', fill: rest } },
    };
    expect(() => ruleCondition(withRest, SYN)).toThrow(TernaryError);
  });
});

describe('refuter of frames (core/search/frame-search.ts)', () => {
  const opts = { catalogue: CATALOGUE, maxNodes: 400 };
  it('phase 1 finds a refutation in a fit catalogue frame and labels it by soundness (Thm. 11.20)', () => {
    const goal = seqOf(semi(L(A), L(imp(A, B))), B);
    const r = refuteByTernaryFrames([], SYN, goal, opts);
    expect(r.status).toBe('refuted');
    if (r.status === 'refuted') {
      expect(r.basis).toBe('soundness-thm-11.20');
      expect(r.phase).toBe('catalogue');
    }
  });
  it('phase 2: a 2-point frame is found without a catalogue (BSub, A;(A→B) ⇒ B)', () => {
    const r = refuteByTernaryFrames([], SYN, seqOf(semi(L(A), L(imp(A, B))), B), { maxNodes: 2000 });
    expect(r.status).toBe('refuted');
    if (r.status === 'refuted') {
      expect(r.phase).toBe('search');
      expect(r.counter.frame.points.length).toBeLessThanOrEqual(4);
      // the countermodel is a model: re-evaluate it
      const fr = makeFrame(r.counter.frame);
      const w = val(fr, r.counter.valuation as Record<string, string[]>);
      const x = fr.names.indexOf(r.counter.point);
      expect(evalStruct(fr, w, SYN, semi(L(A), L(imp(A, B))))[x]).toBe(true);
      expect(evalFormula(fr, w, SYN, B)[x]).toBe(false);
    }
  });
  it('T is searched as a subset: 0 ⇒ A needs a point of T, t ⇒ ... needs T = ∅ (both found)', () => {
    const a = refuteByTernaryFrames([], SYN, seqOf(zero, A), { maxNodes: 200 });
    expect(a.status).toBe('refuted');
    if (a.status === 'refuted') expect(a.counter.frame.t.length).toBeGreaterThan(0);
    // A ⇒ t: refuted by a point outside T (T = ∅ or a proper subset)
    const b = refuteByTernaryFrames([], SYN, seqFF(A, T), { maxNodes: 200 });
    expect(b.status).toBe('refuted');
    if (b.status === 'refuted') expect(b.counter.frame.t.length).toBeLessThan(b.counter.frame.points.length);
  });
  it('pruning: the frames found are fit for the rules (R⁺ rules B, C, W on small frames)', () => {
    const rules = rulesOf('B', 'C', 'W');
    // A ⇒ B→A needs no K: refutable by a 2-point frame (SL-like)
    const r = refuteByTernaryFrames(rules, SYN, seqFF(A, imp(B, A)), { maxNodes: 4000, maxPoints: 2 });
    expect(r.status).toBe('refuted');
    if (r.status === 'refuted') expect(isFit(makeFrame(r.counter.frame), structuralConditions(rules, SYN))).toBe(true);
  });
  it('never says «valid»: a derivable sequent gives «unknown» (soundness: no fit frame refutes it)', () => {
    const cases: [string, string[], ReturnType<typeof seqFF>][] = [
      ['A ⇒ A', [], seqFF(A, A)],
      ['(A→B);A ⇒ B (BUN-BSUB-01)', [], seqOf(semi(L(imp(A, B)), L(A)), B)],
      ['A∘(B∘C) ⇒ (A∘B)∘C in L', ['B', 'Bc'], seqFF(fuse(A, fuse(B, C)), fuse(fuse(A, B), C))],
      ['A→(A→B) ⇒ A→B in R⁺ (BUN-R-01)', ['B', 'C', 'W'], seqFF(imp(A, imp(A, B)), imp(A, B))],
      ['A ⇒ B→A in BCK (BUN-BCK-01)', ['B', 'C', 'K'], seqFF(A, imp(B, A))],
      [
        'distribution in DBSub (BUN-DBSUB-01, §7.4: frames cannot refute it)',
        [],
        seqFF(app('and', A, app('or', B, C)), app('or', app('and', A, B), app('and', A, C))),
      ],
    ];
    for (const [label, ids, goal] of cases) {
      const r = refuteByTernaryFrames(rulesOf(...ids), SYN, goal, { catalogue: CATALOGUE, maxPoints: 2, maxNodes: 600 });
      expect(r.status, label).toBe('unknown');
    }
  });
  it('a tiny budget gives «unknown» with reason budget; an exhausted space gives «exhausted»', () => {
    const goal = seqFF(A, A);
    const cut = refuteByTernaryFrames([], SYN, goal, { maxNodes: 2, maxPoints: 3 });
    expect(cut).toEqual({ status: 'unknown', reason: 'budget' });
    const ex = refuteByTernaryFrames([], SYN, goal, { maxPoints: 1, maxNodes: 1000 });
    expect(ex).toEqual({ status: 'unknown', reason: 'exhausted' });
  });
  it('a rule outside the supported shapes gives «unknown / unsupported», never an exception', () => {
    const base = RULES['K'] as RuleSchema;
    const bad: RuleSchema = { ...base, id: 'bad', premises: [] };
    const r = refuteByTernaryFrames([bad], SYN, seqFF(A, A), opts);
    expect(r.status).toBe('unknown');
    if (r.status === 'unknown') expect(r.reason).toBe('unsupported');
  });
  it('a succedent that is not a formula is a TernaryError', () => {
    expect(() => refuteByTernaryFrames([], SYN, { fmt: 'struct', left: L(A), right: zero }, opts)).toThrow(TernaryError);
  });
});
