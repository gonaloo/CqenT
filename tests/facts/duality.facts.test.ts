// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Duality between ST and TS [TB25 §4.3.2; DARMD] and Scambler's canonical/twist logics
// [Sca20a Defs. 11, 15, 16, 18]. IDs: MET-07-*, MET-06-3*, MET-18-24 (docs/fichas/dualidad.md,
// docs/fichas/scambler.md). Where the reader marked a fact [D], it lives in tests/derived/.
// The polarised objects (`⇒⁺`, `⇒⁻`) live in core/transform/dual.ts; plain inferences go
// through the validity checker of core/meta.

import fc from 'fast-check';
import { describe, expect } from 'vitest';
import { atLevel, hierarchy, omega } from '../../core/meta/levels';
import { check } from '../../core/meta/validity';
import { two } from '../../core/sequents/construct';
import type { Sequent } from '../../core/sequents/types';
import { pairStd } from '../../core/semantics/standard';
import type { SemLogic, Std, Valuation } from '../../core/semantics/standard';
import {
  antivalidXY,
  dualByTranslation,
  globalValid,
  globalValidDef13,
  localCounterexample,
  localValid,
  metaDual,
  negationDual,
  polInf,
  polMeta,
  refinedDual,
  refinedMap,
  satisfiesAnti,
  satisfiesNegative,
  satisfiesPositive,
  structuralDual,
  valuationsOf,
} from '../../core/transform/dual';
import type { PolInference, PolMetainference } from '../../core/transform/dual';
import { app, atom, cst } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { fact } from '../helpers/fact';
import { CL, FC, basic, formulaArb, hier, inferenceArb, objectArb, val } from '../helpers/meta';

const std0 = (l: SemLogic): Std => atLevel(l.std, 0);
const ST = basic('st');
const TS = basic('ts');
const LP = basic('lp');
const K3 = basic('k3');
const p = atom('p');
const q = atom('q');

/** The standard with the constants ⊤ (1), λ (½) and ⊥ (0) added to every leaf (DARMD §5). */
function withConsts(s: Std): Std {
  if (s.kind === 'pair') return pairStd(withConsts(s.prem), withConsts(s.conc));
  const constants = new Map(s.matrix.constants);
  constants.set('bot', 0);
  constants.set('half', 1);
  constants.set('top', 2);
  return { ...s, matrix: { ...s.matrix, constants } };
}

const sides = (s: Sequent): { left: readonly Formula[]; right: readonly Formula[] } => {
  if (s.fmt !== 'two') throw new Error('two-sided inference expected');
  return { left: s.left, right: s.right };
};
const valid = (l: SemLogic, left: readonly Formula[], right: readonly Formula[]): boolean =>
  check(l, two('set', left, right)).valid;

/** All valuations of the atoms of `fs` over a standard. */
const allV = (fs: readonly Formula[], std: Std): Valuation[] => [...valuationsOf(fs, std)];

// ---------------------------------------------------------------- inferences, anti-inferences, negatives

describe('MET-07: satisfaction of anti-inferences and negative inferences', () => {
  fact(
    'MET-07-01',
    'TB25 Fact 4.3.6, p. 127: ts-valid anti-inference iff classically valid',
    () => {
      const ts = std0(TS);
      const cl = std0(CL);
      fc.assert(
        fc.property(inferenceArb(), (s) => {
          const { left, right } = sides(s);
          const fs = [...left, ...right];
          const inTS = allV(fs, ts).every((v) => satisfiesAnti(v, left, right, ts));
          const inCL = allV(fs, cl).every((v) => satisfiesAnti(v, left, right, cl));
          expect(inTS).toBe(inCL);
        }),
        FC,
      );
    },
  );

  fact(
    'MET-07-02',
    'TB25 Def. 4.3.5, n. 7, p. 124: `p ∨ ¬p ⇏ p ∧ ¬p` is a classically valid anti-inference (no counter-valuation)',
    () => {
      const left = [app('or', p, app('neg', p))];
      const right = [app('and', p, app('neg', p))];
      const cl = std0(CL);
      // valid anti-inference: every valuation satisfies it (= falsifies the inference)
      expect(allV([...left, ...right], cl).every((v) => satisfiesAnti(v, left, right, cl))).toBe(
        true,
      );
      // consistent with Fact 4.3.6 (ts-valid iff classically valid) [TB25 p. 127]
      const ts = std0(TS);
      expect(allV([...left, ...right], ts).every((v) => satisfiesAnti(v, left, right, ts))).toBe(
        true,
      );
    },
  );

  fact('MET-07-03', 'TB25 Def. 4.3.11, p. 129: negative inferences in ST and TS over SK', () => {
    const st = std0(ST);
    const ts = std0(TS);
    for (const a of [0, 1, 2]) {
      for (const b of [0, 1, 2]) {
        const v: Valuation = new Map([
          ['p', a],
          ['q', b],
        ]);
        expect(satisfiesNegative(v, [p], [q], st), `ST ${a},${b}`).toBe(a >= 1 && b <= 1);
        expect(satisfiesNegative(v, [p], [q], ts), `TS ${a},${b}`).toBe(a === 2 && b === 0);
      }
    }
  });

  fact('MET-07-04', 'TB25 Ex. 68; DARMD p. 13: all atoms ½', () => {
    const half: Valuation = new Map([
      ['p', 1],
      ['q', 1],
    ]);
    const st = std0(ST);
    const ts = std0(TS);
    expect(satisfiesPositive(half, [p], [q], st)).toBe(true);
    expect(satisfiesNegative(half, [p], [q], st)).toBe(true);
    expect(satisfiesPositive(half, [p], [q], ts)).toBe(false);
    expect(satisfiesNegative(half, [p], [q], ts)).toBe(false);
  });

  fact(
    'MET-07-05',
    'TB25 Ex. 69, p. 135: positive failing in ST = negative holding in TS (and conversely)',
    () => {
      const st = std0(ST);
      const ts = std0(TS);
      fc.assert(
        fc.property(inferenceArb(), (s) => {
          const { left, right } = sides(s);
          for (const v of allV([...left, ...right], st)) {
            expect(!satisfiesPositive(v, left, right, st)).toBe(
              satisfiesNegative(v, left, right, ts),
            );
            expect(!satisfiesNegative(v, left, right, st)).toBe(
              satisfiesPositive(v, left, right, ts),
            );
            expect(!satisfiesPositive(v, left, right, ts)).toBe(
              satisfiesNegative(v, left, right, st),
            );
            expect(!satisfiesNegative(v, left, right, ts)).toBe(
              satisfiesPositive(v, left, right, st),
            );
          }
        }),
        FC,
      );
    },
  );

  fact(
    'MET-07-06',
    'TB25 p. 129: anti-inference = negative inference in CL, K3 and LP, not in ST or TS',
    () => {
      const agree = (l: SemLogic): boolean => {
        const s = std0(l);
        return allV([p, q], s).every(
          (v) => satisfiesAnti(v, [p], [q], s) === satisfiesNegative(v, [p], [q], s),
        );
      };
      expect(agree(CL)).toBe(true);
      expect(agree(K3)).toBe(true);
      expect(agree(LP)).toBe(true);
      expect(agree(ST)).toBe(false);
      expect(agree(TS)).toBe(false);
      // witness: every atom ½
      const half: Valuation = new Map([
        ['p', 1],
        ['q', 1],
      ]);
      expect(satisfiesAnti(half, [p], [q], std0(ST))).toBe(false);
      expect(satisfiesNegative(half, [p], [q], std0(ST))).toBe(true);
    },
  );
});

// ---------------------------------------------------------------- duality by negation

describe('MET-07: duality by negation', () => {
  const dualOf = (s: Sequent): Sequent => {
    const { left, right } = sides(s);
    const d = negationDual(left, right);
    return two('set', d.left, d.right);
  };

  fact(
    'MET-07-10',
    'TB25 Fact 4.3.10, p. 128; DARMD Fact 6: ST and TS are self-dual by negation',
    () => {
      fc.assert(
        fc.property(inferenceArb(), (s) => {
          expect(check(ST, s).valid).toBe(check(ST, dualOf(s)).valid);
          expect(check(TS, s).valid).toBe(check(TS, dualOf(s)).valid);
        }),
        FC,
      );
      // the dual of ¬p ∧ p ⇒ q is ¬q ⇒ ¬(¬p ∧ p) and both are valid in ST
      expect(valid(ST, [app('and', app('neg', p), p)], [q])).toBe(true);
    },
  );

  fact(
    'MET-07-11',
    'TB25 Ex. 67, p. 135; DARMD p. 8: CL self-dual, K3 and LP dual to each other',
    () => {
      fc.assert(
        fc.property(inferenceArb(), (s) => {
          expect(check(CL, s).valid).toBe(check(CL, dualOf(s)).valid);
          expect(check(K3, s).valid).toBe(check(LP, dualOf(s)).valid);
          expect(check(LP, s).valid).toBe(check(K3, dualOf(s)).valid);
        }),
        FC,
      );
      // explosion is valid in LP... no: in K3; its exact dual is valid in LP but is not itself explosion
      const explosion = { left: [app('and', p, app('neg', p))], right: [q] };
      const d = negationDual(explosion.left, explosion.right);
      expect(d.left).toEqual([app('neg', q)]);
      expect(d.right).toEqual([app('neg', app('and', p, app('neg', p)))]);
      expect(valid(K3, explosion.left, explosion.right)).toBe(true);
      expect(valid(LP, d.left, d.right)).toBe(true);
      expect(valid(LP, explosion.left, explosion.right)).toBe(false);
    },
  );
});

// ---------------------------------------------------------------- metainferential duality

const ineqArb = (consts: boolean): fc.Arbitrary<PolInference> => {
  const f = formulaArb(1, consts);
  return fc
    .tuple(
      fc.constantFrom('+', '-' as const),
      fc.array(f, { maxLength: 2 }),
      fc.array(f, { maxLength: 2 }),
    )
    .map(([pol, l, r]) => polInf(pol, l, r));
};
const metaArb = (consts: boolean): fc.Arbitrary<PolMetainference> =>
  fc
    .tuple(fc.array(ineqArb(consts), { maxLength: 2 }), fc.array(ineqArb(consts), { maxLength: 2 }))
    .map(([a, b]) => polMeta(a, b));

describe('MET-07: metainferential duality', () => {
  fact(
    'MET-07-20',
    'TB25 Fact 4.3.15, p. 130; DARMD Thm. 12: ST and TS are dual (local validity)',
    () => {
      const st = std0(ST);
      const ts = std0(TS);
      fc.assert(
        fc.property(metaArb(false), (m) => {
          expect(localValid(m, st)).toBe(localValid(metaDual(m), ts));
          expect(localValid(m, ts)).toBe(localValid(metaDual(m), st));
        }),
        FC,
      );
    },
  );

  fact('MET-07-21', 'TB25 p. 131; DARMD p. 15: CL is metainferentially self-dual', () => {
    const cl = std0(CL);
    fc.assert(
      fc.property(metaArb(false), (m) => {
        expect(localValid(m, cl)).toBe(localValid(metaDual(m), cl));
      }),
      FC,
    );
  });

  fact('MET-07-24', 'TB25 Fact 4.3.16, p. 132: K3 and LP are not metainferentially dual', () => {
    const phi = app('and', p, app('neg', p));
    const psi = app('and', q, app('neg', q));
    // (a) {φ∧¬φ ⇒⁻} ⇒ (ψ∧¬ψ ⇒⁺)   (a-bar) {ψ∧¬ψ ⇒⁻} ⇒ (φ∧¬φ ⇒⁺)
    const a = polMeta([polInf('-', [phi], [])], [polInf('+', [psi], [])]);
    const abar = metaDual(a);
    expect(abar).toEqual(polMeta([polInf('-', [psi], [])], [polInf('+', [phi], [])]));
    expect(localValid(a, std0(K3))).toBe(true);
    expect(localValid(abar, std0(LP))).toBe(false);
    const v = localCounterexample(abar, std0(LP));
    expect(v).toEqual(val({ p: '½', q: '½' }));
  });
});

// ---------------------------------------------------------------- structural and refined duality

describe('MET-07: structural and refined duality', () => {
  // antivalidity of the swapped inference in a logic (Def. 4.3.17)
  const anti = (l: SemLogic, left: readonly Formula[], right: readonly Formula[]): boolean =>
    antivalidXY(left, right, std0(l));

  fact('MET-07-30', 'TB25 Def. 4.3.17, Fact 4.3.19, p. 133: structural duals', () => {
    fc.assert(
      fc.property(inferenceArb(), (s) => {
        const { left, right } = sides(s);
        const d = structuralDual(left, right);
        for (const l of [CL, LP, K3]) {
          expect(valid(l, left, right), l.id).toBe(anti(l, d.left, d.right));
        }
        expect(valid(ST, left, right)).toBe(anti(TS, d.left, d.right));
        expect(valid(TS, left, right)).toBe(anti(ST, d.left, d.right));
      }),
      FC,
    );
  });

  fact('MET-07-31', 'TB25 Fact 4.3.22, p. 134: duals by refined negation (with ⊤ and ⊥)', () => {
    const k3 = basic('k3', '+⊤⊥');
    const lp = basic('lp', '+⊤⊥');
    const st = basic('st', '+⊤⊥');
    const ts = basic('ts', '+⊤⊥');
    fc.assert(
      fc.property(inferenceArb(false, true), (s) => {
        const { left, right } = sides(s);
        const d = refinedDual(left, right);
        expect(valid(k3, left, right)).toBe(valid(lp, d.left, d.right));
        expect(valid(lp, left, right)).toBe(valid(k3, d.left, d.right));
        expect(valid(st, left, right)).toBe(valid(st, d.left, d.right));
        expect(valid(ts, left, right)).toBe(valid(ts, d.left, d.right));
      }),
      FC,
    );
  });

  fact('MET-07-32', 'TB25 Fact 4.3.23, p. 134: structural + refined duality (no side swap)', () => {
    const k3 = basic('k3', '+⊤⊥');
    const lp = basic('lp', '+⊤⊥');
    const st = basic('st', '+⊤⊥');
    const ts = basic('ts', '+⊤⊥');
    fc.assert(
      fc.property(inferenceArb(false, true), (s) => {
        const { left, right } = sides(s);
        const d = refinedMap(left, right);
        expect(valid(k3, left, right)).toBe(anti(lp, d.left, d.right));
        expect(valid(lp, left, right)).toBe(anti(k3, d.left, d.right));
        expect(valid(st, left, right)).toBe(anti(ts, d.left, d.right));
        expect(valid(ts, left, right)).toBe(anti(st, d.left, d.right));
      }),
      FC,
    );
  });

  fact('MET-07-33', 'TB25 Fact 4.3.25, p. 135: structural + negation (no side swap)', () => {
    const negAll = (fs: readonly Formula[]): Formula[] => fs.map((f) => app('neg', f));
    fc.assert(
      fc.property(inferenceArb(), (s) => {
        const { left, right } = sides(s);
        const l = negAll(left);
        const r = negAll(right);
        expect(valid(K3, left, right)).toBe(anti(LP, l, r));
        expect(valid(LP, left, right)).toBe(anti(K3, l, r));
        expect(valid(ST, left, right)).toBe(anti(TS, l, r));
        expect(valid(TS, left, right)).toBe(anti(ST, l, r));
      }),
      FC,
    );
  });
});

// ---------------------------------------------------------------- global validity

describe('MET-07: global validity with constants', () => {
  const top = cst('top');
  const lam = cst('half');

  fact(
    'MET-07-41',
    'DARMD p. 17: global counterexamples with ⊤ and λ; local invalidity of the schema',
    () => {
      const st = withConsts(std0(ST));
      const ts = withConsts(std0(TS));
      // TS: `⇒⁺ φ / ψ ⇒⁺ ψ` with φ = ⊤, ψ = p: premise valid, conclusion not
      const tsTok = polMeta([polInf('+', [], [top])], [polInf('+', [p], [p])]);
      expect(globalValid(tsTok, ts)).toBe(false);
      // the schema is locally invalid in TS already with atoms: [p=1, q=½]
      const tsLocal = polMeta([polInf('+', [], [p])], [polInf('+', [q], [q])]);
      expect(localCounterexample(tsLocal, ts)).toEqual(val({ p: '1', q: '½' }));
      // ST: `{⇒⁺ φ ; φ ⇒⁺} / ⇒⁺` with φ = λ
      const stTok = polMeta(
        [polInf('+', [], [lam]), polInf('+', [lam], [])],
        [polInf('+', [], [])],
      );
      expect(globalValid(stTok, st)).toBe(false);
    },
  );

  // ---- MET-07-40 (DARMD Thm. 15, p. 18): the theorem is about SCHEMES, not tokens.
  // A scheme is globally valid iff all its instances are (Def. 14); we can only enumerate a finite
  // pool of instances. A pool REFUTES a scheme with certainty (one globally invalid instance), but
  // a pool without refutation does NOT prove the scheme valid: those verdicts are only samples.
  const pool: Formula[] = [p, q, top, lam, cst('bot'), app('neg', p), app('or', p, app('neg', p))];
  const stC = withConsts(std0(ST));
  const tsC = withConsts(std0(TS));
  type Scheme = (phi: Formula, psi: Formula) => PolMetainference;
  const schemes: Record<string, Scheme> = {
    cut: (phi) => polMeta([polInf('+', [], [phi]), polInf('+', [phi], [])], [polInf('+', [], [])]),
    metaIdentity: (_phi, psi) => polMeta([], [polInf('+', [psi], [psi])]),
    tsScheme: (phi, psi) => polMeta([polInf('+', [], [phi])], [polInf('+', [psi], [psi])]),
  };
  /** First pool instance of the scheme that is globally invalid in `std`, if any. */
  const refutation = (s: Scheme, std: Std): string | null => {
    for (const phi of pool) {
      for (const psi of pool) {
        if (!globalValid(s(phi, psi), std)) return `${JSON.stringify(phi)} ; ${JSON.stringify(psi)}`;
      }
    }
    return null;
  };

  fact(
    'MET-07-40',
    'DARMD Thm. 15, p. 18 (schemes, pool with ⊤, λ, ⊥): a scheme is refuted in TS iff its dual is refuted in ST (pool refutations only)',
    () => {
      for (const [name, s] of Object.entries(schemes)) {
        const d: Scheme = (phi, psi) => metaDual(s(phi, psi));
        expect(refutation(d, stC) !== null, `${name}: TS vs dual in ST`).toBe(
          refutation(s, tsC) !== null,
        );
        expect(refutation(d, tsC) !== null, `${name}: ST vs dual in TS`).toBe(
          refutation(s, stC) !== null,
        );
      }
    },
  );

  // DARMD p. 16: the classically locally valid scheme `{} / {⇒⁺φ ; φ⇒⁺}` (every valuation satisfies
  // one of the two conclusions) is invalidated by Def. 13 (no single conclusion holds everywhere)
  // but not by Def. 14.
  fact('MET-07-43', 'DARMD p. 16: Def. 14 keeps what Def. 13 loses (CL, φ = p)', () => {
    const cl = std0(CL);
    const m = polMeta([], [polInf('+', [], [p]), polInf('+', [p], [])]);
    expect(localValid(m, cl)).toBe(true);
    expect(globalValidDef13(m, cl)).toBe(false);
    expect(globalValid(m, cl)).toBe(true);
  });

  fact('MET-07-44', 'DARMD p. 17: locally valid implies globally valid (Def. 14), by property', () => {
    fc.assert(
      fc.property(metaArb(false), (m) => {
        for (const l of [ST, TS, CL, LP, K3]) {
          const s = std0(l);
          if (localValid(m, s)) expect(globalValid(m, s), l.id).toBe(true);
        }
      }),
      FC,
    );
  });

  fact(
    'MET-07-42',
    'DARMD pp. 18-19: vacuous tokens; the ST counterexample does not dualise, a truth constant is needed',
    () => {
      const em = app('or', p, app('neg', p));
      const bot = cst('bot');
      // ST: `⇒⁺ φ / ⇒⁺ ψ` is invalid; instance `⇒⁺ p∨¬p / ⇒⁺ q` is a global counterexample
      const stTok = polMeta([polInf('+', [], [em])], [polInf('+', [], [q])]);
      expect(globalValid(stTok, stC)).toBe(false);
      // its dual `⇒⁻ q / ⇒⁻ p∨¬p` is globally valid in TS only vacuously (premise fails)
      const dual = metaDual(stTok);
      expect(dual).toEqual(polMeta([polInf('-', [], [q])], [polInf('-', [], [em])]));
      expect(globalValid(dual, tsC)).toBe(true);
      // with a constant: `⇒⁻ ⊥ / ⇒⁻ p` is a global counterexample in TS (premise holds everywhere)
      const tsTok = polMeta([polInf('-', [], [bot])], [polInf('-', [], [p])]);
      expect(globalValid(tsTok, tsC)).toBe(false);
    },
  );
});

// ---------------------------------------------------------------- dual by translation

describe('MET-06: dual by translation (DARMD §6)', () => {
  fact(
    'MET-06-32',
    'DARMD Thm. 21, p. 21: valid in ST iff the dual by translation is valid in TS',
    () => {
      const st = std0(ST);
      const ts = std0(TS);
      const seqArb = fc
        .tuple(fc.array(formulaArb(1), { maxLength: 2 }), fc.array(formulaArb(1), { maxLength: 1 }))
        .map(([left, right]) => ({ left, right }));
      fc.assert(
        fc.property(fc.array(seqArb, { minLength: 1, maxLength: 2 }), seqArb, (prem, conc) => {
          const original = polMeta(
            prem.map((s) => polInf('+', s.left, s.right)),
            [polInf('+', conc.left, conc.right)],
          );
          const dual = dualByTranslation(prem, conc);
          expect(localValid(original, st)).toBe(localValid(dual, ts));
          expect(localValid(original, ts)).toBe(localValid(dual, st));
        }),
        FC,
      );
    },
  );
});

// ---------------------------------------------------------------- Scambler: canonical = ST_{n-1}

/** Structural equality of standards: same shape and the same designated sets in the leaves. */
function sameStd(a: Std, b: Std): boolean {
  if (a.kind === 'leaf' && b.kind === 'leaf') {
    return (
      a.designated.size === b.designated.size && [...a.designated].every((x) => b.designated.has(x))
    );
  }
  if (a.kind === 'pair' && b.kind === 'pair')
    return sameStd(a.prem, b.prem) && sameStd(a.conc, b.conc);
  return false;
}

/** `S` and `T` of [Sca20a p. 355] over a base logic: strict (premise side of ST) and tolerant. */
function scambler(base: SemLogic) {
  const root = std0(base);
  if (root.kind !== 'pair') throw new Error('base logic must be level 0');
  const S = root.prem;
  const T = root.conc;
  // [Sca20a Def. 11]: T₀ = T, S₀ = S, Tₙ₊₁ = Sₙ/Tₙ, Sₙ₊₁ = Tₙ/Sₙ
  const Tn = (n: number): Std => (n === 0 ? T : pairStd(Sn(n - 1), Tn(n - 1)));
  const Sn = (n: number): Std => (n === 0 ? S : pairStd(Tn(n - 1), Sn(n - 1)));
  // [Sca20a Def. 15]: V↑⁰ = V, V↑ⁿ⁺¹ = V↑ⁿ / V↑ⁿ
  const up = (v: Std, k: number): Std => (k === 0 ? v : pairStd(up(v, k - 1), up(v, k - 1)));
  // [Sca20a Def. 16]: canonical logic over X_n: X_k for k <= n, (X_n)↑^{k-n} beyond
  const canonicalT = (n: number, k: number): Std => (k <= n ? Tn(k) : up(Tn(n), k - n));
  const canonicalS = (n: number, k: number): Std => (k <= n ? Sn(k) : up(Sn(n), k - n));
  return { Tn, Sn, canonicalT, canonicalS };
}

describe('MET-18: Scambler canonical logics and twist logics in the project', () => {
  fact('MET-18-24', 'Sca20a Defs. 11, 16, 18 (D): Tₙᶜ = STₙ₋₁, 𝔗 = ST_ω, 𝔖 = TS_ω', () => {
    const sc = scambler(ST);
    for (let n = 1; n <= 3; n++) {
      const stN = hier('st', n - 1);
      for (let k = 1; k <= 5; k++) {
        // an object of order k is an object of level k-1
        expect(sameStd(sc.canonicalT(n, k), atLevel(stN.std, k - 1)), `T^c_${n} order ${k}`).toBe(
          true,
        );
      }
    }
    for (let n = 1; n <= 3; n++) {
      const tsN = hier('ts', n - 1);
      for (let k = 1; k <= 5; k++) {
        expect(sameStd(sc.canonicalS(n, k), atLevel(tsN.std, k - 1)), `S^c_${n} order ${k}`).toBe(
          true,
        );
      }
    }
    // twist: order k is judged by T_k (resp. S_k), i.e. ST_{k-1} (resp. TS_{k-1})
    const twistT = omega(hierarchy(std0(ST), undefined));
    const twistS = omega(hierarchy(std0(TS), undefined));
    for (let k = 1; k <= 5; k++) {
      expect(sameStd(sc.Tn(k), atLevel(twistT, k - 1)), `twist T order ${k}`).toBe(true);
      expect(sameStd(sc.Sn(k), atLevel(twistS, k - 1)), `twist S order ${k}`).toBe(true);
    }
    // the registered ω logic is the same object
    const w = hier('st', 'omega');
    for (let k = 1; k <= 4; k++) expect(sameStd(sc.Tn(k), atLevel(w.std, k - 1))).toBe(true);
  });

  fact('MET-18-24', 'Sca20a Def. 16 (D): same verdicts as STₙ₋₁ on sampled objects', () => {
    const sc = scambler(ST);
    for (let n = 1; n <= 2; n++) {
      const real = hier('st', n - 1);
      const own: SemLogic = { ...real, std: omega((m) => sc.canonicalT(n, m + 1)) };
      for (const level of [0, 1, 2]) {
        fc.assert(
          fc.property(objectArb(level), (o) => check(own, o).valid === check(real, o).valid),
          { ...FC, numRuns: 30 },
        );
      }
    }
  });
});
