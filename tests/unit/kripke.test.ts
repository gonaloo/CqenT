// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

/**
 * P5.1c: pure Kripke refuter. The MOD-12/13/14 sequents come from docs/fichas/modal.md (derived
 * countermodels [D]; frame conditions after Wan98 Tables VII and VIII, p. 98). The refuter is an
 * uncertified aid, so one test re-checks the returned model with an independent evaluator.
 */
import { describe, expect, it } from 'vitest';
import { refuteKripke, KripkeError } from '../../core/semantics/kripke';
import type { FrameCond, KripkeModel, KripkeSpec } from '../../core/semantics/kripke';
import { two } from '../../core/sequents/construct';
import { app, atom } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { makeSignature } from '../../core/syntax/signature';
import type { ConnectiveDecl } from '../../core/syntax/signature';

const decl = (id: string, arity: number, unicode: string): ConnectiveDecl => ({
  id,
  arity,
  fixity: arity === 1 ? 'prefix' : 'infixr',
  prec: 50,
  unicode,
  aliases: [],
  latex: id,
});
const sig = makeSignature([
  decl('neg', 1, '¬'),
  decl('box', 1, '□'),
  decl('dia', 1, '◇'),
  decl('and', 2, '∧'),
  decl('or', 2, '∨'),
  decl('imp', 2, '⊃'),
]);

const spec = (frame: FrameCond[], maxWorlds = 3, maxAtoms = 3): KripkeSpec => ({
  box: 'box',
  dia: 'dia',
  frame,
  maxWorlds,
  maxAtoms,
});
const T: FrameCond[] = ['reflexive'];
const K4: FrameCond[] = ['transitive'];
const S4: FrameCond[] = ['reflexive', 'transitive'];
const S5: FrameCond[] = ['reflexive', 'transitive', 'symmetric'];

const A = atom('a');
const box = (f: Formula): Formula => app('box', f);
const neg = (f: Formula): Formula => app('neg', f);
const seq = (l: Formula[], r: Formula[]) => two('multiset', l, r);

// Independent evaluator, written for the test (recursive on the three operators used here).
function holds(m: KripkeModel, w: number, f: Formula): boolean {
  if (f.kind === 'atom') return m.val.get(f.name)?.[w] ?? false;
  if (f.kind !== 'app') throw new Error('unexpected formula');
  const [x, y] = f.args;
  switch (f.op) {
    case 'neg':
      return !holds(m, w, x as Formula);
    case 'and':
      return holds(m, w, x as Formula) && holds(m, w, y as Formula);
    case 'or':
      return holds(m, w, x as Formula) || holds(m, w, y as Formula);
    case 'imp':
      return !holds(m, w, x as Formula) || holds(m, w, y as Formula);
    case 'box':
      return m.rel[w]!.every((r, v) => !r || holds(m, v, x as Formula));
    case 'dia':
      return m.rel[w]!.some((r, v) => r && holds(m, v, x as Formula));
    default:
      throw new Error(`unexpected op ${f.op}`);
  }
}

function frameHas(m: KripkeModel, c: FrameCond): boolean {
  const n = m.worlds;
  const r = (a: number, b: number): boolean => m.rel[a]![b]!;
  const all = Array.from({ length: n }, (_, i) => i);
  return all.every((a) => {
    switch (c) {
      case 'reflexive':
        return r(a, a);
      case 'serial':
        return all.some((b) => r(a, b));
      case 'symmetric':
        return all.every((b) => !r(a, b) || r(b, a));
      case 'transitive':
        return all.every((b) => all.every((d) => !(r(a, b) && r(b, d)) || r(a, d)));
      case 'euclidean':
        return all.every((b) => all.every((d) => !(r(a, b) && r(a, d)) || r(b, d)));
    }
  });
}

describe('refuteKripke: refutations', () => {
  it('box A => A is refuted in K (MOD-12): minimal model is one world with no loop', () => {
    const s = seq([box(A)], [A]);
    const r = refuteKripke(spec([]), s, sig);
    expect(r).not.toBeNull();
    expect(r!.model.worlds).toBe(1);
    expect(r!.model.rel[r!.world]![r!.world]).toBe(false);
  });

  it('box A => A with a serial frame needs the 2-world model of MOD-12', () => {
    const r = refuteKripke(spec(['serial']), seq([box(A)], [A]), sig);
    expect(r).not.toBeNull();
    expect(r!.model.worlds).toBe(2);
    expect(r!.model.rel[r!.world]![r!.world]).toBe(false);
  });

  it('box A => box box A is refuted in K and in T (MOD-13)', () => {
    const s = seq([box(A)], [box(box(A))]);
    expect(refuteKripke(spec([]), s, sig)).not.toBeNull();
    const rt = refuteKripke(spec(T), s, sig);
    expect(rt).not.toBeNull();
    expect(rt!.model.worlds).toBe(3);
  });

  it('box A => A is refuted in K4 (a K4 frame need not be reflexive)', () => {
    expect(refuteKripke(spec(K4), seq([box(A)], [A]), sig)).not.toBeNull();
  });

  it('neg box A => box neg box A is refuted in S4 (MOD-14) but not in S5', () => {
    const s = seq([neg(box(A))], [box(neg(box(A)))]);
    const r = refuteKripke(spec(S4), s, sig);
    expect(r).not.toBeNull();
    expect(r!.model.worlds).toBe(2);
    expect(refuteKripke(spec(S5), s, sig)).toBeNull();
  });

  it('is deterministic and searches from fewer to more worlds', () => {
    const s = seq([box(A)], [box(box(A))]);
    const r1 = refuteKripke(spec(T), s, sig);
    const r2 = refuteKripke(spec(T), s, sig);
    expect(r1).toEqual(r2);
    // no model with fewer worlds exists, so the first hit has the minimal size
    expect(refuteKripke(spec(T, 2), s, sig)).toBeNull();
  });

  it('refutes diamond sequents through the declared dia', () => {
    // A => box dia A fails in K (symmetry is not forced)
    const s = seq([A], [box(app('dia', A))]);
    expect(refuteKripke(spec([]), s, sig)).not.toBeNull();
    expect(refuteKripke(spec(['symmetric']), s, sig)).toBeNull();
  });
});

describe('refuteKripke: no model found', () => {
  it('box A => A is not refuted on reflexive frames up to 3 worlds', () => {
    expect(refuteKripke(spec(T), seq([box(A)], [A]), sig)).toBeNull();
    expect(refuteKripke(spec(S4), seq([box(A)], [A]), sig)).toBeNull();
  });

  it('box A => box box A is not refuted on transitive frames up to 3 worlds', () => {
    expect(refuteKripke(spec(K4), seq([box(A)], [box(box(A))]), sig)).toBeNull();
    expect(refuteKripke(spec(S4), seq([box(A)], [box(box(A))]), sig)).toBeNull();
  });

  it('K distribution is not refuted in K', () => {
    const B = atom('b');
    const s = seq([box(app('imp', A, B)), box(A)], [box(B)]);
    expect(refuteKripke(spec([]), s, sig)).toBeNull();
  });
});

describe('refuteKripke: limits and errors', () => {
  it('too many atoms is an error, not a null', () => {
    const s = seq([atom('a'), atom('b'), atom('c')], [atom('d')]);
    expect(() => refuteKripke(spec([], 3, 3), s, sig)).toThrow(KripkeError);
    try {
      refuteKripke(spec([], 3, 3), s, sig);
    } catch (e) {
      expect((e as KripkeError).reason).toBe('too-many-atoms');
    }
  });

  it('rejects non two-sided sequents and unknown connectives', () => {
    const one = { fmt: 'one', ctx: 'multiset', items: [A] } as const;
    expect(() => refuteKripke(spec([]), one, sig)).toThrow(KripkeError);
    expect(() => refuteKripke(spec([]), seq([app('tensor', A, A)], [A]), sig)).toThrow(KripkeError);
  });

  it('expands dia when it is only an abbreviation of the signature', () => {
    const sig2 = makeSignature([decl('neg', 1, '¬'), decl('box', 1, '□'), decl('dia', 1, '◇')], {
      abbreviations: new Map([
        [
          'dia',
          {
            params: ['A'],
            body: {
              kind: 'app',
              op: 'neg',
              args: [
                {
                  kind: 'app',
                  op: 'box',
                  args: [{ kind: 'app', op: 'neg', args: [{ kind: 'fvar', name: 'A' }] }],
                },
              ],
            },
          },
        ],
      ]),
    });
    const noDia: KripkeSpec = { box: 'box', frame: [], maxWorlds: 3, maxAtoms: 3 };
    const s = seq([A], [box(app('dia', A))]);
    expect(refuteKripke(noDia, s, sig2)).not.toBeNull();
    expect(refuteKripke({ ...noDia, frame: ['symmetric'] }, s, sig2)).toBeNull();
  });
});

describe('refuteKripke: returned countermodels are genuine (independent evaluator)', () => {
  const cases: [string, FrameCond[], Formula[], Formula[]][] = [
    ['MOD-12', [], [box(A)], [A]],
    ['MOD-13 (K)', [], [box(A)], [box(box(A))]],
    ['MOD-13 (T)', T, [box(A)], [box(box(A))]],
    ['MOD-14 (S4)', S4, [neg(box(A))], [box(neg(box(A)))]],
    ['dia', [], [app('dia', A)], [box(A)]],
    ['serial', ['serial'], [box(A)], []],
  ];
  for (const [name, frame, l, r] of cases) {
    it(name, () => {
      const res = refuteKripke(spec(frame), seq(l, r), sig);
      expect(res).not.toBeNull();
      const { model, world } = res!;
      expect(model.worlds).toBeLessThanOrEqual(3);
      for (const c of frame) expect(frameHas(model, c)).toBe(true);
      for (const f of l) expect(holds(model, world, f)).toBe(true);
      for (const f of r) expect(holds(model, world, f)).toBe(false);
    });
  }
});
