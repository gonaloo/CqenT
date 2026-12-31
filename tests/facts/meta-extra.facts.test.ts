// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// P4.3b: the facts of docs/fichas/french22.md (MET-20, the metasequent calculi M, M_R and M_T of Fre22),
// docs/fichas/hst.md (MET-21, HST of Fje22), docs/fichas/estabilidad.md (MET-24, the bare calculus BC and the
// local, global and schematic notions of Tei21), docs/fichas/golan.md (MET-GOL-02 and the ones that stay in
// docs/golan-cm.md) and the classification of formulas of BP21. Every derivation is checked by the kernel.
// The reconstructions are marked [D]. The ones with no test are `todo` with their reason.

import { describe, expect, it } from 'vitest';
import { check } from '../../core/meta/validity';
import { classifyFormula } from '../../core/meta/classify';
import { atLevel, objectLevel } from '../../core/meta/levels';
import { satisfies } from '../../core/meta/satisfy';
import { satisfiesLabelled } from '../../core/semantics/sequent-sem';
import { evalFormula } from '../../core/semantics/evaluate';
import { equalSequent } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import type { Valuation } from '../../core/semantics/standard';
import { parseFormula } from '../../core/syntax/parse';
import { fact, factTodo } from '../helpers/fact';
import { basic, CL, satisfiedBy, val } from '../helpers/meta';
import { reg, run, seqOf } from '../helpers/registry';
import { query, stepIn } from '../helpers/truth';

// ------------------------------------------------------------------ Fre22 (MET-20)

const ATOMS = ['p', 'q', 'r'] as const;
/** The values of the matrix `fde`, in its order: N (none), F (false), T (true), B (both). */
const IX = { N: 0, F: 1, T: 2, B: 3 } as const;
type V4 = keyof typeof IX;
const v4 = (o: Record<string, V4>): Valuation => new Map(Object.entries(o).map(([k, x]) => [k, IX[x]]));


const semMemo = new Map<string, ReturnType<typeof reg.semLogic>>();
const sem = (id: string): ReturnType<typeof reg.semLogic> => {
  let l = semMemo.get(id);
  if (l === undefined) {
    l = reg.semLogic(id);
    semMemo.set(id, l);
  }
  return l;
};
const parseMemo = new Map<string, ReturnType<typeof parseSequent>>();
function holds(id: string, text: string, v: Valuation): boolean {
  const l = sem(id);
  let o = parseMemo.get(`${id}|${text}`);
  if (o === undefined) {
    o = parseSequent(text, l.signature, 'set');
    parseMemo.set(`${id}|${text}`, o);
  }
  return satisfies(v, o, atLevel(l.std, objectLevel(o)));
}
const semValid = (id: string, text: string): boolean => {
  const l = sem(id);
  return check(l, parseSequent(text, l.signature, 'set')).valid;
};
/** All valuations of p q r over the four values (the logics `fre22-mr` and `fre22-mt` skip the ones their atoms forbid). */
const FOUR: readonly V4[] = ['N', 'F', 'T', 'B'];

describe('MET-20: the metasequent calculi M, M_R and M_T of French [Fre22]', () => {
  const M = query('fre22-m');
  const MR = query('fre22-mr');
  const MT = query('fre22-mt');

  fact('MET-20-04', 'Fre22 p. 1462 (figures): [≻ A∧B] ⇒ [≻ A] is derivable in M (here by (∧R)p from the identity and (DIL)); the kernel checks it', () => {
    const id = stepIn(M, 'id_ext', '[⇒ p] ⇒₁ [⇒ p]', []);
    const dil = stepIn(M, 'dil_ext', '[⇒ p ; ⇒ q] ⇒₁ [⇒ p]', [id]);
    const end = stepIn(M, 'and_R_p', '[⇒ p ∧ q] ⇒₁ [⇒ p]', [dil]);
    expect(equalSequent(end.conclusion, M.seq('[⇒ p ∧ q] ⇒₁ [⇒ p]'))).toBe(true);
    expect(end.hypotheses).toEqual([]);
    // and the semantics agrees (Thm. 7)
    expect(M.validSeq('[⇒ p ∧ q] ⇒₁ [⇒ p]').valid).toBe(true);
  });

  fact('MET-20-04b', 'Fre22 p. 1462 [D]: ∧ introduced in the conclusion, [≻A], [≻B] ⇒ [≻ A∧B], by (∧R)c from the identity and (DIL)', () => {
    const a = stepIn(M, 'dil_ext', '[⇒ p ; ⇒ q] ⇒₁ [⇒ p]', [stepIn(M, 'id_ext', '[⇒ p] ⇒₁ [⇒ p]', [])]);
    const b = stepIn(M, 'dil_ext', '[⇒ p ; ⇒ q] ⇒₁ [⇒ q]', [stepIn(M, 'id_ext', '[⇒ q] ⇒₁ [⇒ q]', [])]);
    const end = stepIn(M, 'and_R_c', '[⇒ p ; ⇒ q] ⇒₁ [⇒ p ∧ q]', [a, b]);
    expect(end.hypotheses).toEqual([]);
    expect(M.validSeq('[⇒ p ; ⇒ q] ⇒₁ [⇒ p ∧ q]').valid).toBe(true);
  });

  fact('MET-20-05', 'Fre22 p. 1456 (figure): with premise weakening on both sides of a sequent (not only CASES) every metasequent [X′ ≻ Y′] ⇒ [X ≻ Y] is derivable', () => {
    const trivial = reg.compileDoc({
      ...reg.logicDoc('fre22-m'),
      id: 'fre22-trivial',
      extends: 'fre22-m',
      rules: [
        {
          id: 'wk_prem',
          role: 'structural',
          label: { unicode: "Deb", latex: "\\mathrm{W}" },
          premises: ['[Ξ ; Γ ⇒ Δ] ⇒₁ [σ]'],
          conclusion: '[Ξ ; Γ, Γ′ ⇒ Δ, Δ′] ⇒₁ [σ]',
        },
      ],
    });
    const q = query(trivial);
    const e = stepIn(q, 'id_ext', '[⇒] ⇒₁ [⇒]', []);
    const d = stepIn(q, 'dil_int', '[⇒] ⇒₁ [p ⇒ q]', [e]);
    const w = stepIn(q, 'wk_prem', '[r ⇒ s] ⇒₁ [p ⇒ q]', [d]);
    expect(w.hypotheses).toEqual([]);
    // it is NOT semantically valid: r = N holds [r ≻ s] and p = T, q = F refutes [p ≻ q]
    expect(holds('fre22-m', '[r ⇒ s] ⇒₁ [p ⇒ q]', v4({ r: 'N', s: 'N', p: 'T', q: 'F' }))).toBe(false);
    expect(M.validSeq('[r ⇒ s] ⇒₁ [p ⇒ q]').valid).toBe(false);
  });

  fact('MET-20-06', 'Fre22 Defs. 1, 3, 4 [D]: [p ≻ q] is refuted by p = T, q = F; [p ≻ p] only by p = B; [≻ p∨¬p] and [p∧¬p ≻] only by p = B (and their duals)', () => {
    const inf = (t: string, v: Record<string, V4>): boolean => holds('fre22-m', t, v4(v));
    expect(inf('p ⇒ q', { p: 'T', q: 'F' })).toBe(false);
    for (const x of FOUR) expect(inf('p ⇒ p', { p: x }), `p = ${x}`).toBe(x !== 'B');
    for (const x of FOUR) expect(inf('⇒ p ∨ ¬p', { p: x }), `p = ${x}`).toBe(x !== 'B');
    for (const x of FOUR) expect(inf('p ∧ ¬p ⇒', { p: x }), `p = ${x}`).toBe(x !== 'B');
    // as a whole: p ⇒ p is invalid in M and MT (a glut refutes it) and valid in MR (no glut)
    expect(M.valid('p ⇒ p').valid).toBe(false);
    expect(MT.valid('p ⇒ p').valid).toBe(false);
    expect(MR.valid('p ⇒ p').valid).toBe(true);
  });

  fact('MET-20-07', 'Fre22 Prop. 1, p. 1463: the exact counterexample v_a of a = [Γ ≻ Δ] refutes [Γ′ ≻ Δ′] iff [Γ′ ≻ Δ′] ⊑ [Γ ≻ Δ] (sets of atoms)', () => {
    const subsets = (xs: readonly string[]): string[][] =>
      xs.reduce<string[][]>((acc, x) => acc.concat(acc.map((s) => [...s, x])), [[]]);
    const text = (l: readonly string[], r: readonly string[]): string => `${l.join(', ')} ⇒ ${r.join(', ')}`;
    for (const g of subsets(ATOMS)) {
      for (const d of subsets(ATOMS)) {
        // v_a: T in Γ∖Δ, F in Δ∖Γ, B in Γ∩Δ, N outside
        const v: Valuation = new Map(
          ATOMS.map((x) => [x, g.includes(x) ? (d.includes(x) ? IX.B : IX.T) : d.includes(x) ? IX.F : IX.N]),
        );
        for (const g2 of subsets(ATOMS)) {
          for (const d2 of subsets(ATOMS)) {
            const refutes = !holds('fre22-m', text(g2, d2), v);
            const included = g2.every((x) => g.includes(x)) && d2.every((x) => d.includes(x));
            expect(refutes, `${text(g2, d2)} against ${text(g, d)}`).toBe(included);
          }
        }
      }
    }
  });

  fact('MET-20-08', 'Fre22 Def. 4, p. 1464: the internal (Id) [A ≻ A] holds in every reflexive tetravaluation, the internal (Cut) in every transitive one; the rules exist only in M_R and M_T', () => {
    // M_R: the internal Id is an axiom and valid; not valid in M or M_T
    const idInt = stepIn(MR, 'id_int', '[] ⇒₁ [p ⇒ p]', []);
    expect(idInt.hypotheses).toEqual([]);
    expect(MR.validSeq('[] ⇒₁ [p ⇒ p]').valid).toBe(true);
    expect(M.validSeq('[] ⇒₁ [p ⇒ p]').valid).toBe(false);
    expect(MT.validSeq('[] ⇒₁ [p ⇒ p]').valid).toBe(false);
    expect(M.calc.rules.has('id_int')).toBe(false);
    // M_T: the internal Cut, from the identity on both sides, gives [≻ p], [p ≻] ⇒ [≻]
    const a = stepIn(MT, 'id_ext', '[⇒ p] ⇒₁ [⇒ p]', []);
    const b = stepIn(MT, 'id_ext', '[p ⇒] ⇒₁ [p ⇒]', []);
    const cut = stepIn(MT, 'cut_int', '[⇒ p ; p ⇒] ⇒₁ [⇒]', [a, b], { A: parseFormula('p', MT.calc.signature) });
    expect(cut.hypotheses).toEqual([]);
    expect(MT.validSeq('[⇒ p ; p ⇒] ⇒₁ [⇒]').valid).toBe(true);
    // invalid in M and M_R: a gap (p = N) holds both sequents and the empty one never holds
    expect(M.validSeq('[⇒ p ; p ⇒] ⇒₁ [⇒]').valid).toBe(false);
    expect(MR.validSeq('[⇒ p ; p ⇒] ⇒₁ [⇒]').valid).toBe(false);
    expect(M.calc.rules.has('cut_int')).toBe(false);
  });

  fact(
    'MET-20-09',
    'Fre22 Thm. 7, p. 1465 (soundness): every metasequent that the search derives in M, M_R, M_T is valid in its tetravaluations',
    () => {
      const goals = [
        '[⇒ p] ⇒₁ [⇒ ¬¬p]',
        '[⇒ ¬¬p] ⇒₁ [⇒ p]',
        '[⇒ p] ⇒₁ [⇒ p ∨ q]',
        '[⇒ p ∧ q] ⇒₁ [⇒ p]',
        '[⇒ p] ⇒₁ [⇒ q]',
        '[⇒ ¬(p ∧ q)] ⇒₁ [⇒ ¬p ∨ ¬q]',
        '[p ⇒] ⇒₁ [⇒ ¬p]',
      ];
      let proved = 0;
      for (const [id, Q] of [['fre22-m', M], ['fre22-mr', MR], ['fre22-mt', MT]] as const) {
        for (const text of goals) {
          if (Q.prove(text).status === 'proved') {
            proved++;
            expect(semValid(id, text), `${id}: ${text}`).toBe(true);
          }
        }
      }
      expect(proved).toBeGreaterThan(0);
    },
    120000,
  );

  /** τ of Fre22 p. 1470 for a sequent with formulas on both sides. */
  const tau = (l: readonly string[], r: readonly string[]): string => {
    const conj = (x: readonly string[]): string => `(${x.join(' ∧ ')})`;
    const disj = (x: readonly string[]): string => `(${x.join(' ∨ ')})`;
    if (l.length === 0) return disj(r);
    if (r.length === 0) return `¬${conj(l)}`;
    return `¬${conj(l)} ∨ ${disj(r)}`;
  };
  const pool = ['p', '¬p', 'q', 'p ∧ q', 'p ∨ q', '¬(p ∧ q)', '¬p ∨ ¬q', '¬¬p', 'p ∧ ¬p'];

  const agree = (id: string, target: ReturnType<typeof basic> | ReturnType<typeof reg.semLogic>): void => {
    const lg = sem(id);
    for (const a of pool) {
      for (const b of ['', ...pool]) {
        for (const c of pool) {
          const prem = b === '' ? [a] : [a, b];
          const meta = `[${prem.map((x) => `⇒ ${x}`).join(' ; ')}] ⇒₁ [⇒ ${c}]`;
          const base = `${prem.join(', ')} ⇒ ${c}`;
          const m = check(lg, parseSequent(meta, lg.signature, 'set')).valid;
          const i = check(target, parseSequent(base, target.signature, 'set')).valid;
          expect(m, `${id}: ${meta} against ${base}`).toBe(i);
        }
      }
    }
  };

  fact('MET-20-13', 'Fre22 Thms. 11-13, pp. 1472-1474: [≻A₁], …, [≻Aₙ] ⇒ [≻B] is valid in M iff A₁…Aₙ ⊢ B in FDE (n ≤ 2, a pool of nine formulas)', () => {
    agree('fre22-m', sem('fde'));
  });

  fact('MET-20-13b', 'Fre22 Thms. 11-13: the same for M_R and LP, and for M_T and K3', () => {
    agree('fre22-mr', basic('lp'));
    agree('fre22-mt', basic('k3'));
  });

  fact('MET-20-13c', 'Fre22 Thm. 11, p. 1472 (τ, p. 1470): with sequents of formulas on both sides, valid in M_T (K3), M_R (LP), M iff τ(σ₁)…τ(σₙ) ⊢ τ(σ)', () => {
    const cases: [string[], string[]][] = [
      [['p'], ['q']],
      [['p', 'q'], ['q']],
      [[], ['p', 'q']],
      [['p ∧ q'], []],
      [['p'], ['p', 'q']],
    ];
    const targets: [string, ReturnType<typeof basic>][] = [
      ['fre22-mr', basic('lp')],
      ['fre22-mt', basic('k3')],
      ['fre22-m', sem('fde')],
    ];
    for (const [id, target] of targets) {
      const lg = sem(id);
      for (const [l1, r1] of cases) {
        for (const [l2, r2] of cases) {
          const sq = (l: string[], r: string[]): string => `${l.join(', ')} ⇒ ${r.join(', ')}`;
          const meta = `[${sq(l1, r1)}] ⇒₁ [${sq(l2, r2)}]`;
          const base = `${tau(l1, r1)} ⇒ ${tau(l2, r2)}`;
          const m = check(lg, parseSequent(meta, lg.signature, 'set')).valid;
          const i = check(target, parseSequent(base, target.signature, 'set')).valid;
          expect(m, `${id}: ${meta} against ${base}`).toBe(i);
        }
      }
    }
  });

  fact('MET-20-14', 'Fre22 p. 1474: M_R is essentially ST and M_T essentially TS, so ST and LP (and TS and K3) have the same metainferential consequence on the translations of the pool', () => {
    // the consequences of ST and LP agree on [⇒A]…⇒[⇒B]; so do TS and K3
    for (const a of pool) {
      for (const c of pool) {
        const inf = `${a} ⇒ ${c}`;
        const meta = `[⇒ ${a}] ⇒₁ [⇒ ${c}]`;
        const asInf = (id: string, text: string): boolean => {
          const l = sem(id);
          return check(l, parseSequent(text, l.signature, 'set')).valid;
        };
        expect(asInf('fre22-mr', meta), meta).toBe(check(basic('lp'), parseSequent(inf, basic('lp').signature, 'set')).valid);
        expect(asInf('fre22-mt', meta), meta).toBe(check(basic('k3'), parseSequent(inf, basic('k3').signature, 'set')).valid);
      }
    }
  });

  factTodo('MET-20-01', 'Fre22 Thm. 1, p. 1458: the internal contractions are derivable. Contexts are sets (D15): [A, A] is [A], so there is nothing to derive (scope of fre22-m)');
  factTodo('MET-20-02', 'Fre22 Thm. 2, p. 1459: (ID) on atoms suffices. (ID) is a rule of fre22-m for every σ; the result is not a limitation of this calculus');
  factTodo('MET-20-03', 'Fre22 Thms. 3-6, pp. 1460-1461: the elimination rules (pE, cE) are not in the calculus (scope.omitted of fre22-m)');
  factTodo('MET-20-10', 'Fre22 Thm. 8, p. 1466 (completeness of M*+): the search does not use (DIL), (Dil) or (CASES), so it is not complete for M*+; the decision procedure of the proof (open branch to exact counterexample) is not implemented');
  factTodo('MET-20-11', 'Fre22 Thms. 9-10, p. 1469: admissibility of CUT and CASES in M*+ is a statement on all derivations; no decision procedure in the project');
  factTodo('MET-20-12', 'Fre22 Prop. 2, p. 1469: it needs the elimination rules (pE, cE), which are not in the calculus');
  factTodo('MET-20-15', 'Fre22 Lemma 1, p. 1471: it belongs to S_FDE (§4), which is not in the project (scope.omitted)');
  factTodo('MET-20-16', 'Fre22 n. 5, p. 1462: the modus ponens metarule is written with →, which the language does not have; with → as ¬A∨B it is left unproved (decision R5)');
  factTodo('MET-20-17', 'Fre22 Def. 7, p. 1465: the global notion has a damaged text in the source and is not claimed (decision R5: local only)');
});

// ------------------------------------------------------------------ Fje22 (MET-21)

describe('MET-21: HST of Fjellstad [Fje22]', () => {
  const derivable = (t: string): boolean => run('hst', t).status === 'proved';
  const refuted = (t: string): boolean => run('hst', t).status === 'refuted';
  const falsifies = (text: string, v: Valuation): boolean => {
    const l = reg.logic('hst');
    if (l.seqSem?.kind !== 'labelled') throw new Error('no labelled semantics');
    return !satisfiesLabelled(l.seqSem, seqOf('hst', text), v);
  };

  fact('MET-21-01', 'Fje22 Thm. 3.10 and Cor. 3.11, pp. 1333-1334: ⇒ xy:[Γ ⇒ Δ] is derivable iff it holds in every SK valuation (Def. 3.9), for the four labels, over a pool with λ', () => {
    const infs = ['p ⇒ p', 'p ⇒ q', '⇒ p ∨ ¬p', 'p, ¬p ⇒ q', 'λ ⇒', '⇒ λ', 'p ⇒ p ∨ q', '¬¬p ⇒ p', 'λ ⇒ ¬λ', 'p ∨ q ⇒ p, q'];
    const l = reg.logic('hst');
    if (l.seqSem?.kind !== 'labelled') throw new Error('no labelled semantics');
    const sem = l.seqSem;
    const all: Valuation[] = [];
    for (const a of [0, 1, 2]) for (const b of [0, 1, 2]) all.push(new Map([['p', a], ['q', b]]));
    for (const lab of ['ss', 'st', 'ts', 'tt']) {
      for (const inf of infs) {
        const t = `⇒ ${lab}:(${inf})`;
        const holdsEverywhere = all.every((v) => satisfiesLabelled(sem, seqOf('hst', t), v));
        expect(derivable(t), t).toBe(holdsEverywhere);
      }
    }
  });

  fact('MET-21-04', 'Fje22 Lemma 3.12, p. 1334: ⇒ xy:[ ⇒ ] is not derivable for any label xy', () => {
    for (const lab of ['ss', 'st', 'ts', 'tt']) expect(refuted(`⇒ ${lab}:(⇒)`), lab).toBe(true);
  });

  fact('MET-21-05', 'Fje22 Lemma 3.13, p. 1334: st is inconsistent: ⇒ st:[ ⇒ λ] and ⇒ st:[λ ⇒ ] are derivable', () => {
    expect(derivable('⇒ st:(⇒ λ)')).toBe(true);
    expect(derivable('⇒ st:(λ ⇒)')).toBe(true);
  });

  fact('MET-21-06', 'Fje22 Prop. 3.14, p. 1334: st is not transitive: st:[⇒λ], st:[λ⇒] ⇒ st:[⇒] is not derivable; V(λ) = ½ refutes it', () => {
    const t = 'st:(⇒ λ), st:(λ ⇒) ⇒ st:(⇒)';
    expect(refuted(t)).toBe(true);
    expect(falsifies(t, new Map())).toBe(true);
  });

  fact('MET-21-07', 'Fje22 p. 1334: the ordinary steps of ST are derivable under st (identity, ¬L, ¬R, ∨L, ∨R)', () => {
    for (const t of [
      '⇒ st:(p, q ⇒ r, p)',
      'st:(q ⇒ r, p) ⇒ st:(¬p, q ⇒ r)',
      'st:(p, q ⇒ r) ⇒ st:(q ⇒ r, ¬p)',
      'st:(p, q ⇒ r), st:(s, q ⇒ r) ⇒ st:(p ∨ s, q ⇒ r)',
      'st:(q ⇒ r, p, s) ⇒ st:(q ⇒ r, p ∨ s)',
    ]) {
      expect(derivable(t), t).toBe(true);
    }
  });

  fact('MET-21-08', 'Fje22 pp. 1334-1335: transitivity of st and reflexivity of ts are interderivable (and neither is derivable)', () => {
    const refl = 'ts:(p ⇒ p)';
    const trans = '(st)(st):((⇒ p), (p ⇒) ⇒)';
    expect(derivable(`${refl} ⇒ ${trans}`)).toBe(true);
    expect(derivable(`${trans} ⇒ ${refl}`)).toBe(true);
    expect(refuted(`⇒ ${refl}`)).toBe(true);
    expect(refuted(`⇒ ${trans}`)).toBe(true);
  });

  fact('MET-21-09', 'Fje22 Cor. 3.16, p. 1336: ts:X ⇒ tt:X, ts:X ⇒ ss:X, tt:X ⇒ st:X and ss:X ⇒ st:X are derivable', () => {
    for (const t of ['ts:(p ⇒ q) ⇒ tt:(p ⇒ q)', 'ts:(p ⇒ q) ⇒ ss:(p ⇒ q)', 'tt:(p ⇒ q) ⇒ st:(p ⇒ q)', 'ss:(p ⇒ q) ⇒ st:(p ⇒ q)']) {
      expect(derivable(t), t).toBe(true);
    }
    expect(refuted('st:(p ⇒ q) ⇒ ts:(p ⇒ q)')).toBe(true);
  });

  fact('MET-21-10', 'Fje22 Cor. 3.17, p. 1336: st:[Γ ⇒ Δ] and t:¬⋀Γ∨⋁Δ are interderivable, and ts:[Γ ⇒ Δ] with s:…', () => {
    for (const t of [
      'st:(p, q ⇒ r) ⇒ t:(¬p ∨ ¬q ∨ r)',
      't:(¬p ∨ ¬q ∨ r) ⇒ st:(p, q ⇒ r)',
      'ts:(p, q ⇒ r) ⇒ s:(¬p ∨ ¬q ∨ r)',
      's:(¬p ∨ ¬q ∨ r) ⇒ ts:(p, q ⇒ r)',
    ]) {
      expect(derivable(t), t).toBe(true);
    }
  });

  fact('MET-21-12', 'Fje22 Prop. 4.2, p. 1337: Cut is a tsst-valid metainference', () => {
    expect(derivable('⇒ (ts)(st):((p ⇒ q, r), (r, s ⇒ t) ⇒ (p, s ⇒ q, t))')).toBe(true);
  });

  fact('MET-21-13', 'Fje22 Prop. 4.4, p. 1338: every stage is reflexive: ⇒ xy:[X ⇒ X] for xy = ST₀, ST₁, ST₂', () => {
    expect(derivable('⇒ st:(p ⇒ p)')).toBe(true);
    expect(derivable('⇒ (ts)(st):((p ⇒ q) ⇒ (p ⇒ q))')).toBe(true);
    expect(derivable('⇒ ((st)(ts))((ts)(st)):(((p ⇒ q) ⇒ (p ⇒ q)) ⇒ ((p ⇒ q) ⇒ (p ⇒ q)))')).toBe(true);
  });

  fact('MET-21-14', 'Fje22 Prop. 4.5, p. 1338: the stage tsst concerns a transitive logic: [Γ⇒Δ,X], [X,Γ⇒Δ] ⇒ [Γ⇒Δ] under tsst', () => {
    expect(derivable('⇒ (ts)(st):((q ⇒ q, p), (p, q ⇒ q) ⇒ (q ⇒ q))')).toBe(true);
  });

  fact('MET-21-15', 'Fje22 Lemma 4.6 and Prop. 4.7, pp. 1338-1339: st is inconsistent with X = λ, hence tsst with X = [⇒ λ] (both forms of Dudas 5)', () => {
    expect(derivable('⇒ (ts)(st):(⇒ (⇒ λ))')).toBe(true);
    expect(derivable('⇒ (ts)(st):((⇒ λ) ⇒)')).toBe(true);
  });

  fact('MET-21-18', 'Fje22 Prop. 5.11 and the example of p. 1341: tsst:[[p⇒q],[r⇒s] ⇒ [a⇒b]] and st:[p⊃q, r⊃s ⇒ a⊃b] are interderivable (⊃ as ¬∨)', () => {
    const a = '(ts)(st):((p ⇒ q), (r ⇒ s) ⇒ (a ⇒ b))';
    const b = 'st:(¬p ∨ q, ¬r ∨ s ⇒ ¬a ∨ b)';
    expect(derivable(`${a} ⇒ ${b}`)).toBe(true);
    expect(derivable(`${b} ⇒ ${a}`)).toBe(true);
  });

  it('hst is data: the same rules as g3sk-omega and the two axioms of λ, restricted to ¬, ∨ and λ [D]', () => {
    const l = reg.logic('hst');
    expect([...l.calculus.rules.keys()].filter((r) => r.startsWith('and_') || r.startsWith('imp_'))).toEqual([]);
    expect(l.calculus.rules.has('half_L')).toBe(true);
    expect(l.calculus.rules.has('arrow_L')).toBe(true);
    expect(reg.logicDoc('hst').scope?.en).toContain('not claimed by Fje22');
  });

  factTodo('MET-21-02', 'Fje22 Thm. 3.10: it is the soundness and completeness of the calculus; MET-21-01 checks it on a pool, not on every sequent');
  factTodo('MET-21-03', 'Fje22 Thm. 3.8, Lemmas 3.4-3.5: admissibility of Cut, weakening and contraction and the invertibility are statements on all derivations; the search is invertible by design, no test of admissibility here');
  factTodo('MET-21-11', 'Fje22 Props. 3.18-3.19: they need the translation of BRT15 and DP22 as a rule of double bar; covered for inferences by the bridges of P4.1b');
  factTodo('MET-21-16', 'Fje22 Prop. 4.8, p. 1339: the second sequent of the proposition is read ambiguously (Dudas 5); MET-21-15 checks both forms for λ');
  factTodo('MET-21-17', 'Fje22 Prop. 5.8, p. 1341: it is about EHST (the label ω), which is not registered (decision R5)');
  factTodo('MET-21-19', 'Fje22 Thm. 5.13, p. 1342: it is about EHST (ω), which is not registered (decision R5)');
  factTodo('MET-21-20', 'Fje22 p. 1341 (example): covered by MET-21-18, its base case');
});

// ------------------------------------------------------------------ Tei21 (MET-24)

describe('MET-24: strength and stability [Tei21]', () => {
  const mi = (id: string | ReturnType<typeof basic>, text: string, notion?: Parameters<typeof check>[2]): boolean => {
    const l = typeof id === 'string' ? sem(id) : id;
    return check(l, parseSequent(text, l.signature, 'set'), notion).valid;
  };
  const GLOBAL = { kind: 'global' } as const;
  const LOCAL = { kind: 'local' } as const;
  const logics = { CL, ST: basic('st'), LP: basic('lp'), K3: basic('k3') };

  fact('MET-24-01', 'Tei21 p. 340: every locally valid metainference-case is globally valid, and not conversely', () => {
    const infs = ['p ⇒ q', 'p ⇒ p', '⇒ p', 'p ⇒', '⇒ p ∨ ¬p', 'p ∧ q ⇒ p'];
    for (const [name, l] of Object.entries(logics)) {
      for (const a of infs) {
        for (const b of infs) {
          const t = `[${a}] ⇒₁ [${b}]`;
          if (mi(l, t, LOCAL)) expect(mi(l, t, GLOBAL), `${name}: ${t}`).toBe(true);
        }
      }
      // the converse fails: ⇒p / ⇒q is global (⇒p is not valid) and not local
      expect(mi(l, '[⇒ p] ⇒₁ [⇒ q]', GLOBAL), name).toBe(true);
      expect(mi(l, '[⇒ p] ⇒₁ [⇒ q]', LOCAL), name).toBe(false);
    }
  });

  fact('MET-24-02', 'Tei21 p. 341 (case 1): ⇒p / ⇒q is globally valid where ⇒p is not valid, not locally valid; in ST, p = 1 and q = 0 confirm the premise and not the conclusion', () => {
    const st = basic('st');
    expect(satisfiedBy(st, '[⇒ p] ⇒₁ [⇒ q]', val({ p: '1', q: '0' }))).toBe(false);
    expect(satisfiedBy(st, '⇒ p', val({ p: '1', q: '0' }))).toBe(true);
    expect(satisfiedBy(st, '⇒ q', val({ p: '1', q: '0' }))).toBe(false);
  });

  fact('MET-24-04', 'Tei21 p. 342 (figure): in CL the schema ⇒A / ⇒B is not globally valid: ⇒ p∨¬p / ⇒ q has a valid premise and an invalid conclusion', () => {
    expect(mi(CL, '[⇒ p ∨ ¬p] ⇒₁ [⇒ q]', GLOBAL)).toBe(false);
    expect(mi(CL, '[⇒ p] ⇒₁ [⇒ q]', GLOBAL)).toBe(true);
  });

  fact('MET-24-10', 'Tei21 Fact 4.1, p. 345 (the instance of the proof): with constants for the three values a counterexample of the schema ⇒A / ⇒B is turned into a globally invalid instance, ⇒⊤ / ⇒⊥', () => {
    const l = basic('st', '+⊤⊥');
    expect(mi(l, '[⇒ p] ⇒₁ [⇒ q]', LOCAL)).toBe(false); // v(p) = 1, v(q) = 0
    expect(mi(l, '[⇒ ⊤] ⇒₁ [⇒ ⊥]', GLOBAL)).toBe(false);
    expect(mi(l, '[⇒ ⊤] ⇒₁ [⇒ ⊥]', LOCAL)).toBe(false);
  });

  // The bare calculus
  const F = ['p', 'q', 'p ∧ q', '¬p'];
  const sides: string[][] = [[]];
  for (let i = 0; i < F.length; i++) {
    sides.push([F[i] as string]);
    for (let j = i + 1; j < F.length; j++) sides.push([F[i] as string, F[j] as string]);
  }
  const shares = (l: readonly string[], r: readonly string[]): boolean => l.some((x) => r.includes(x));
  const txt = (l: readonly string[], r: readonly string[]): string => `${l.join(', ')} ⇒ ${r.join(', ')}`;

  fact('MET-24-06', 'Tei21 pp. 343-344 (Swap, after Rip18): BC proves exactly the sequents with a formula on both sides, Swap is admissible in BC and is not valid in CL (A∧B ⇒ A is, A ⇒ A∧B is not)', () => {
    let derived = 0;
    for (const l of sides) {
      for (const r of sides) {
        const got = run('bc', txt(l, r)).status === 'proved';
        expect(got, txt(l, r)).toBe(shares(l, r));
        if (got) {
          derived++;
          // Swap is admissible: the swapped sequent is derivable too
          expect(run('bc', txt(r, l)).status, `${txt(r, l)} (Swap)`).toBe('proved');
        }
      }
    }
    expect(derived).toBeGreaterThan(0);
    // BC does not prove A∧B ⇒ A, which CL does
    expect(run('bc', 'p ∧ q ⇒ p').status).toBe('refuted');
    expect(mi(CL, 'p ∧ q ⇒ p')).toBe(true);
    // Swap is not valid: A ⇒ A∧B has v(A) = 1, v(B) = 0 as counterexample
    const v = check(CL, parseSequent('p ⇒ p ∧ q', CL.signature, 'set'));
    expect(v.valid).toBe(false);
    if (!v.valid && v.counterexample.kind === 'valuation') {
      expect(v.counterexample.v.get('p')).toBe(1);
      expect(v.counterexample.v.get('q')).toBe(0);
    }
  });

  // S-valuationism, with spaces of classical points (a point is a valuation of the atoms)
  const cl2 = reg.matrix('cl2');
  const names = ['p', 'q', 'l'];
  const points: Valuation[] = [];
  for (let m = 0; m < 1 << names.length; m++) points.push(new Map(names.map((n, i) => [n, (m >> i) & 1])));
  const spaces: Valuation[][] = [];
  for (let m = 1; m < 1 << points.length; m++) {
    const s = points.filter((_, i) => (m >> i) & 1);
    if (s.length <= 3) spaces.push(s);
  }
  const f = (t: string) => parseFormula(t, CL.signature);
  const at = (t: string, w: Valuation): boolean => evalFormula(cl2, f(t), w) === 1;
  const subFalse = (t: string, s: readonly Valuation[]): boolean => s.some((w) => !at(t, w));
  const superTrue = (t: string, s: readonly Valuation[]): boolean => s.every((w) => at(t, w));
  const superFalse = (t: string, s: readonly Valuation[]): boolean => s.every((w) => !at(t, w));
  const subTrue = (t: string, s: readonly Valuation[]): boolean => s.some((w) => at(t, w));
  /** Supervaluationist (Set-For, several conclusions): confirmed iff a premise is subfalse or a conclusion superverdadera. */
  const confirmsSup = (s: readonly Valuation[], prem: readonly string[], conc: readonly string[]): boolean =>
    prem.some((a) => subFalse(a, s)) || conc.some((c) => superTrue(c, s));
  /** Subvaluationist (For-Set): confirmed iff the premise is superfalse or a conclusion is subverdadera. */
  const confirmsSub = (s: readonly Valuation[], prem: string, conc: readonly string[]): boolean =>
    superFalse(prem, s) || conc.some((c) => subTrue(c, s));
  /** λ is a constant that is sub-true and sub-false in every space [Tei21 p. 346]: in these spaces `l` varies. */
  const lambdaSpaces = spaces.filter((s) => subTrue('l', s) && subFalse('l', s));

  fact('MET-24-12', 'Tei21 pp. 346-347: the instances p⇒q ; ¬p⇒q / p∨¬p⇒q of (∨L) (supervaluationism) and q⇒p ; q⇒¬p / q⇒p∧¬p of (∧R) (subvaluationism) have local countermodels in a space of two points', () => {
    const sup = [{ p: 0, q: 0 }, { p: 1, q: 0 }].map((o) => new Map(Object.entries(o)));
    expect(confirmsSup(sup, ['p'], ['q'])).toBe(true);
    expect(confirmsSup(sup, ['¬p'], ['q'])).toBe(true);
    expect(confirmsSup(sup, ['p ∨ ¬p'], ['q'])).toBe(false);
    const sub = [{ p: 0, q: 1 }, { p: 1, q: 1 }].map((o) => new Map(Object.entries(o)));
    expect(confirmsSub(sub, 'q', ['p'])).toBe(true);
    expect(confirmsSub(sub, 'q', ['¬p'])).toBe(true);
    expect(confirmsSub(sub, 'q', ['p ∧ ¬p'])).toBe(false);
    // and they stay globally valid: the instances are valid in CL as metainferences
    expect(mi(CL, '[p ⇒ q ; ¬p ⇒ q] ⇒₁ [p ∨ ¬p ⇒ q]', GLOBAL)).toBe(true);
    expect(mi(CL, '[q ⇒ p ; q ⇒ ¬p] ⇒₁ [q ⇒ p ∧ ¬p]', GLOBAL)).toBe(true);
  });

  fact('MET-24-13', 'Tei21 p. 346: supervaluationism (Set-For) and subvaluationism (For-Set) have the same valid inferences as CL (spaces of at most 3 points over p, q)', () => {
    const fs = ['p', 'q', '¬p', 'p ∧ q', 'p ∨ q', '¬(p ∧ q)'];
    for (const a of fs) {
      for (const b of fs) {
        const cl = mi(CL, `${a} ⇒ ${b}`);
        expect(spaces.every((s) => confirmsSup(s, [a], [b])), `sup ${a} ⇒ ${b}`).toBe(cl);
        expect(spaces.every((s) => confirmsSub(s, a, [b])), `sub ${a} ⇒ ${b}`).toBe(cl);
      }
    }
  });

  fact('MET-24-14', 'Tei21 pp. 347-348: with the constant λ (sub-true and sub-false) the instances λ⇒p ; ¬λ⇒p / λ∨¬λ⇒p and p⇒λ ; p⇒¬λ / p⇒λ∧¬λ are globally invalid; so are the multi-conclusion ones p⇒p ; ¬p⇒¬p / p∨¬p ⇒ p,¬p', () => {
    // supervaluationism, with λ read as `l`: premises confirmed by every space with λ varying, conclusion not
    expect(lambdaSpaces.length).toBeGreaterThan(0);
    expect(lambdaSpaces.every((s) => confirmsSup(s, ['l'], ['p']))).toBe(true);
    expect(lambdaSpaces.every((s) => confirmsSup(s, ['¬l'], ['p']))).toBe(true);
    expect(lambdaSpaces.some((s) => !confirmsSup(s, ['l ∨ ¬l'], ['p']))).toBe(true);
    // subvaluationism
    expect(lambdaSpaces.every((s) => confirmsSub(s, 'p', ['l']))).toBe(true);
    expect(lambdaSpaces.every((s) => confirmsSub(s, 'p', ['¬l']))).toBe(true);
    expect(lambdaSpaces.some((s) => !confirmsSub(s, 'p', ['l ∧ ¬l']))).toBe(true);
    // several conclusions (supervaluationism)
    expect(spaces.every((s) => confirmsSup(s, ['p'], ['p']))).toBe(true);
    expect(spaces.every((s) => confirmsSup(s, ['¬p'], ['¬p']))).toBe(true);
    expect(spaces.some((s) => !confirmsSup(s, ['p ∨ ¬p'], ['p', '¬p']))).toBe(true);
  });

  factTodo('MET-24-03', 'Tei21 p. 341: uniform substitution is only globally valid; the instance of the case (1) is MET-24-02');
  factTodo('MET-24-05', 'Tei21 Fact 3.1, p. 343: a theorem on every sound and complete calculus; no decision procedure of admissibility in the project');
  factTodo('MET-24-07', 'Tei21 p. 344: an argument (a merely admissible rule is not stable), not a fact to compute');
  factTodo('MET-24-08', 'Tei21 p. 344: it is attributed to Humberstone 1996, which is not in the folder');
  factTodo('MET-24-09', 'Tei21 p. 345: attributed to Rip18, which is not in the folder; the argument is the monotony of ⊆ on classes of models');
  factTodo('MET-24-11', 'Tei21 p. 346: Nec needs the modal operators ◇ and □, which the signature of the project does not have for the meta level');
  factTodo('MET-24-15', 'Tei21 p. 346: a remark on sufficient conditions, with no result to compute');
});

// ------------------------------------------------------------------ Gol (MET-GOL) and BP21

describe('MET-GOL: what stays outside the calculi of S± [Golan 2022; docs/golan-cm.md]', () => {
  fact('MET-GOL-02', 'G23 PDF p. 6: v satisfies Γ ⇒ Δ in TS iff some γ has value 0 or some δ has value 1 (SK valuations)', () => {
    const ts = basic('ts');
    const sk = reg.matrix('sk');
    const infs = ['p ⇒ q', 'p ⇒ p', '⇒ p', 'p ⇒', 'p, q ⇒ p ∧ q', '¬p ⇒ q', 'p ∨ q ⇒ q'];
    for (const t of infs) {
      const [l, r] = t.split('⇒').map((s) => s.split(',').map((x) => x.trim()).filter((x) => x !== ''));
      for (const a of ['0', '½', '1'] as const) {
        for (const b of ['0', '½', '1'] as const) {
          const v = val({ p: a, q: b });
          const num = (x: string): number => evalFormula(sk, parseFormula(x, ts.signature), v);
          const expected = (l ?? []).some((x) => num(x) === 0) || (r ?? []).some((x) => num(x) === 2);
          expect(satisfiedBy(ts, t, v), `${t} at p = ${a}, q = ${b}`).toBe(expected);
        }
      }
    }
  });

  factTodo('MET-GOL-06', 'G23 Thms. 6, 8, 9, pp. 11-12: the calculi CL^∞, ST^∞ and L_m^∞ are not in the project (V34: docs/golan-cm.md); the semantics they are complete for is the one of st-hierarchy and ts-hierarchy');
  factTodo('MET-GOL-07', 'G23 Thm. 10, p. 16: admissibility of Tran in L_n^∞ is a statement on the calculi, which are not in the project (V34)');
  factTodo('MET-GOL-08', 'G23 p. 16: the properties of lower are cited from [1, 14], not proved in G23; the project tests the lowering of BPS20 in MET-23-03');
  factTodo('MET-GOL-09', 'G23 Lemma 11 and Cors. 12-13, p. 19: statements on CM_ω as a calculus (V34, docs only); VER-G23-11 tests its semantic side');
  factTodo('MET-GOL-10', 'G23 Thm. 14, p. 20: soundness and completeness of the calculus CM_ω (V34, docs only)');
  factTodo('MET-GOL-13', 'G23 p. 12: Sub is derivable from Tran but weaker; a statement on the calculi of G23 (V34, docs only)');
});

describe('BP21: classification of a formula by a logic [Barrio and Pailos 2021, p. 267; inventory G3-25]', () => {
  const p = parseFormula('p', CL.signature);
  const cases: [string, string, Parameters<typeof classifyFormula>[0], ReturnType<typeof classifyFormula>][] = [
    ['p ∧ ¬p', 'CL', CL, 'falsity'],
    ['p ∧ ¬p', 'LP', basic('lp'), 'contingency'],
    ['p ∧ ¬p', 'ST', basic('st'), 'falsity'],
    ['p ∨ ¬p', 'CL', CL, 'tautology'],
    ['p ∨ ¬p', 'K3', basic('k3'), 'contingency'],
    ['p ∨ ¬p', 'LP', basic('lp'), 'tautology'],
    ['p ∨ ¬p', 'ST', basic('st'), 'tautology'],
    ['p ∨ ¬p', 'TS', basic('ts'), 'contingency'],
  ];
  for (const [text, name, logic, expected] of cases) {
    fact(`BP21-${name}-${text.replace(/\s/g, '')}`, `BP21 p. 267 [D]: ${text} is a ${expected} in ${name}`, () => {
      expect(classifyFormula(logic, parseFormula(text, CL.signature))).toBe(expected);
    });
  }
  it('an atom is a contingency in every logic of the pool', () => {
    for (const l of [CL, basic('lp'), basic('k3'), basic('st'), basic('ts')]) {
      expect(classifyFormula(l, p)).toBe('contingency');
    }
  });
});
