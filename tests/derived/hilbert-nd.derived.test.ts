// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Deductions of the reader and cross-checks of the Hilbert systems and natural deduction of P1.5
// (docs/fichas/hilbert-nd.md, facts marked [D]; plan V3). Includes the hand-written derivations that
// the sheet marks as verified, replayed with `infer`, and the comparison of the axioms with the
// sequent calculi cited by the sources (Pao02 Prop. 2.49, Gen35 sec. V, Tro92 Thms. 6.4 and 7.8) on
// pools of instances.

import { describe, expect } from 'vitest';
import { searchLogic } from '../../core/search/backward';
import { app, atom } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { formulaKey } from '../../core/syntax/formulas';
import { designated, evalNeg } from '../helpers/dc74';
import { derived } from '../helpers/fact';
import {
  assignments,
  axiomFormula,
  axiomVars,
  expectDerivation,
  fml,
  inSignature,
  mapOps,
  reg,
  seq,
  theoremGoal,
} from '../helpers/hilbert';
import type { Step } from '../helpers/hilbert';

const axiomsOf = (id: string): string[] =>
  [...reg.logic(id).calculus.rules.values()]
    .filter((r) => r.premises.length === 0 && r.conclusion.fmt === 'two' && r.conclusion.left.length === 0)
    .map((r) => r.id);

// ================================================================ hand-written derivations [D]

describe('derivations of the sheet (HIL-DR, HIL-AB, HIL-DC, HIL-GE)', () => {
  derived('HIL-DR-02', 'DR02 sec. 1.3, p. 8 (the equivalence (4) ↔ (4′), Thm. 1): Assertion in R→ from (1) and (4)', () => {
    expectDerivation(
      'r-imp',
      [
        { r: 'S1', f: { A: 'p → q' } },
        { r: 'S4', f: { A: 'p → q', B: 'p', C: 'q' } },
        { mp: [0, 1] },
      ],
      '⊢ p → ((p → q) → q)',
    );
  });

  derived('HIL-DR-03', 'DR02 sec. 1.3, p. 8 (Thm. 1): Suffixing in R→ from Prefixing (2) and Permutation (4)', () => {
    expectDerivation(
      'r-imp',
      [
        { r: 'S2', f: { A: 'q', B: 'r', C: 'p' } },
        { r: 'S4', f: { A: 'q → r', B: 'p → q', C: 'p → r' } },
        { mp: [0, 1] },
      ],
      '⊢ (p → q) → ((q → r) → (p → r))',
    );
  });

  derived('HIL-DR-05', 'DR02 sec. 1.3, p. 9: Specialised Assertion ((A→A)→B)→B in R→ (from (1), (4)) and in E→ (from (1), (4″))', () => {
    expectDerivation(
      'r-imp',
      [
        { r: 'S1', f: { A: '(p → p) → q' } },
        { r: 'S4', f: { A: '(p → p) → q', B: 'p → p', C: 'q' } },
        { mp: [0, 1] },
        { r: 'S1', f: { A: 'p' } },
        { mp: [3, 2] },
      ],
      '⊢ ((p → p) → q) → q',
    );
    expectDerivation(
      'e-imp',
      [{ r: 'S1', f: { A: 'p' } }, { r: 'S4pp', f: { A: 'p', B: 'p', C: 'q' } }, { mp: [0, 1] }],
      '⊢ ((p → p) → q) → q',
    );
  });

  // Permutation from Suffixing and Assertion (the system R of AB92 has no Permutation axiom)
  const perm = (X: string, Y: string, Z: string, at: number): Step[] => {
    const M = `((${Y}) → (${Z})) → (${Z})`;
    const N = `(${X}) → (${Z})`;
    const T = `(${X}) → ((${Y}) → (${Z}))`;
    return [
      { r: 'R3', f: { A: Y, B: Z } }, // Y → ((Y→Z)→Z)
      { r: 'R2', f: { A: X, B: `(${Y}) → (${Z})`, C: Z } }, // T → (M → N)
      { r: 'R2', f: { A: Y, B: M, C: N } }, // (Y→M) → ((M→N) → (Y→N))
      { mp: [at, at + 2] }, // (M→N) → (Y→N)
      { r: 'R2', f: { A: T, B: `(${M}) → (${N})`, C: `(${Y}) → (${N})` } },
      { mp: [at + 1, at + 4] },
      { mp: [at + 3, at + 5] }, // T → (Y → N)
    ];
  };

  derived('HIL-AB-04', 'DR02 note 2, p. 9: Prefixing is derivable in R (AB92 R1-R4: Suffixing, Assertion, Contraction)', () => {
    expectDerivation(
      'ab-r',
      [
        { r: 'R2', f: { A: 'p', B: 'q', C: 'r' } }, // (p→q)→((q→r)→(p→r))
        ...perm('p → q', 'q → r', 'p → r', 1),
        { mp: [0, 7] },
      ],
      '⊢ (q → r) → ((p → q) → (p → r))',
    );
  });

  derived('HIL-DC-01', 'dC74 p. 498: C1 proves A ⊃ A from (1) and (2) with modus ponens', () => {
    const steps: Step[] = [
      { r: 'P1', f: { A: 'p', B: 'p' } },
      { r: 'P2', f: { A: 'p', B: 'p ⊃ p', C: 'p' } },
      { mp: [0, 1] },
      { r: 'P1', f: { A: 'p', B: 'p ⊃ p' } },
      { mp: [3, 2] },
    ];
    for (const id of ['c1', 'c2', 'c3', 'c-omega']) expectDerivation(id, steps, '⊢ p ⊃ p');
  });

  derived('HIL-GE-01', 'Gen35 sec. V.2, p. 419: LHJ proves A ⊃ ¬¬A', () => {
    expectDerivation(
      'lhj',
      [
        { r: 'G2_12', f: { A: 'p', B: '¬p' } },
        { r: 'G2_41', f: { A: '¬p', B: 'p' } },
        { r: 'G2_15', f: { A: 'p', B: '¬p ⊃ p', C: '(¬p ⊃ ¬p) ⊃ ¬¬p' } },
        { mp: [0, 2] },
        { mp: [1, 3] },
        { r: 'G2_14', f: { A: 'p', B: '¬p ⊃ ¬p', C: '¬¬p' } },
        { mp: [4, 5] },
        { r: 'G2_11', f: { A: '¬p' } },
        { mp: [7, 6] },
      ],
      '⊢ p ⊃ ¬¬p',
    );
  });

  derived('HIL-GE-02', 'Gen35 sec. V.2, p. 420: LHK proves ¬¬A ⊃ A', () => {
    expectDerivation(
      'lhk',
      [
        { r: 'G2_12', f: { A: 'p', B: '¬¬p' } },
        { r: 'G2_42', f: { A: '¬p', B: 'p' } },
        { r: 'G2_14', f: { A: '¬¬p', B: '¬p', C: 'p' } },
        { mp: [1, 2] },
        { r: 'G2_33', f: { A: 'p', B: '¬p', C: '¬¬p ⊃ p' } },
        { mp: [0, 4] },
        { mp: [3, 5] },
        { r: 'G_lem', f: { A: 'p' } },
        { mp: [7, 6] },
      ],
      '⊢ ¬¬p ⊃ p',
    );
  });
});

// ================================================================ the matrix of dC74 Thm. 2

describe('the matrix of dC74 Thm. 2 is a model of C1, C2, C3 and C_omega (HIL-DC-03, HIL-DC-04)', () => {
  const atoms3 = [1, 2, 3];
  const valuations = (names: readonly string[]): Record<string, number>[] => {
    let out: Record<string, number>[] = [{}];
    for (const n of names) out = out.flatMap((o) => atoms3.map((v) => ({ ...o, [n]: v })));
    return out;
  };

  for (const id of ['c1', 'c2', 'c3', 'c-omega']) {
    derived(`HIL-DC-03 ${id}`, 'dC74 p. 499: every postulate of the system takes a designated value (1 or 2) under every valuation', () => {
      for (const rule of axiomsOf(id)) {
        const names = axiomVars(id, rule);
        const vars = Object.fromEntries(names.map((n) => [n, atom(n.toLowerCase())]));
        const f = axiomFormula(id, rule, vars);
        for (const v of valuations(names.map((n) => n.toLowerCase()))) {
          expect(designated(evalNeg(f, v)), `${id} ${rule} ${JSON.stringify(v)}`).toBe(true);
        }
      }
    });
  }

  derived('HIL-DC-03b', 'dC74 p. 499: modus ponens preserves designated values in the matrix', () => {
    const imp = fml('c1', 'p ⊃ q');
    for (const v of valuations(['p', 'q'])) {
      if (designated(evalNeg(fml('c1', 'p'), v)) && designated(evalNeg(imp, v))) {
        expect(designated(evalNeg(fml('c1', 'q'), v))).toBe(true);
      }
    }
  });
});

// ================================================================ closure of a Hilbert system

/** Theorems of an implicational Hilbert system by forward closure, with variables of the axioms in a bounded pool. */
function closure(id: string, atoms: readonly string[], maxVarDepth: (rule: string) => number): Map<string, Formula> {
  const levels: Formula[][] = [atoms.map((a) => atom(a))];
  for (let d = 1; d <= 3; d++) {
    const prev = levels[d - 1] as Formula[];
    const next = new Map<string, Formula>();
    for (const a of prev) next.set(formulaKey(a), a);
    for (const a of prev) for (const b of prev) next.set(formulaKey(app('imp', a, b)), app('imp', a, b));
    levels.push([...next.values()]);
  }
  const theorems = new Map<string, Formula>();
  for (const rule of axiomsOf(id)) {
    const names = axiomVars(id, rule);
    const pool = levels[maxVarDepth(rule)] as Formula[];
    for (const a of assignments(names, pool)) {
      const f = axiomFormula(id, rule, a);
      theorems.set(formulaKey(f), f);
    }
  }
  let grew = true;
  while (grew) {
    grew = false;
    for (const t of [...theorems.values()]) {
      if (t.kind === 'app' && t.op === 'imp') {
        const [x, y] = t.args as [Formula, Formula];
        if (theorems.has(formulaKey(x)) && !theorems.has(formulaKey(y))) {
          theorems.set(formulaKey(y), y);
          grew = true;
        }
      }
    }
  }
  return theorems;
}

describe('forward closure of the implicational systems (bounded)', () => {
  const depthFor = (rule: string): number => (rule === 'S1' ? 3 : 1);

  derived('HIL-DR-08', 'DR02 p. 10 (Martin and Meyer 1982, cited without proof): in TW→, A→B and B→A are both theorems only if A = B; checked on the bounded closure', () => {
    const th = closure('tw-imp', ['p', 'q'], depthFor);
    expect(th.size).toBeGreaterThan(100);
    let both = 0;
    for (const f of th.values()) {
      if (f.kind !== 'app' || f.op !== 'imp') continue;
      const [x, y] = f.args as [Formula, Formula];
      if (th.has(formulaKey(app('imp', y, x)))) {
        expect(formulaKey(x)).toBe(formulaKey(y));
        both++;
      }
    }
    expect(both).toBeGreaterThan(0); // A→A is there: the check is not vacuous
  });

  derived('HIL-DR-02b', 'DR02 sec. 1.3, p. 8: Assertion A→((A→B)→B) is in the bounded closure of R→ (axioms (1)-(4) and modus ponens)', () => {
    const th = closure('r-imp', ['p', 'q'], depthFor);
    expect(th.has(formulaKey(fml('r-imp', 'p → ((p → q) → q)')))).toBe(true);
  });
});

// ================================================================ distribution

describe('distribution: each source keeps its form (AB92 restricted, Pao02 F28)', () => {
  // On ∧∨-terms, A → B is the lattice order, decided by 2-valued evaluation (a free distributive
  // lattice is generated by {0, 1}); the three forms hold in it, so they do not clash in a pool.
  const val = (f: Formula, v: Record<string, boolean>): boolean => {
    if (f.kind === 'atom') return v[f.name] as boolean;
    if (f.kind !== 'app') throw new Error('unexpected');
    const [a, b] = f.args.map((x) => val(x, v)) as [boolean, boolean];
    return f.op === 'and' ? a && b : a || b;
  };
  const sub = [atom('p'), atom('q'), app('or', atom('p'), atom('q')), app('and', atom('p'), atom('q'))];
  const leq = (x: Formula, y: Formula): boolean =>
    [false, true].every((p) => [false, true].every((q) => !val(x, { p, q }) || val(y, { p, q })));

  derived('HIL-DIST-01', 'AB92 p. xxiv (R11) and Pao02 Def. 2.24 (F28′, F28″): the three distribution schemas are lattice-valid on a pool of instances', () => {
    let n = 0;
    for (const a of assignments(['A', 'B', 'C'], sub)) {
      const r11 = axiomFormula('ab-r', 'dist', a);
      const f28p = axiomFormula('hr', 'F28p', a);
      const f28pp = axiomFormula('hr', 'F28pp', a);
      for (const f of [r11, f28p, f28pp]) {
        const [x, y] = (f as Extract<Formula, { kind: 'app' }>).args as [Formula, Formula];
        expect(leq(x, y), formulaKey(f)).toBe(true);
        n++;
      }
    }
    expect(n).toBe(3 * 64);
  });

  derived('HIL-DIST-02', 'AB92 p. xxiv vs Pao02 p. 69: the two forms are different schemas (the project keeps each source form)', () => {
    const a = assignments(['A', 'B', 'C'], [atom('p'), atom('q'), atom('r')])[5] as Record<string, Formula>;
    expect(formulaKey(axiomFormula('ab-r', 'dist', a))).not.toBe(formulaKey(axiomFormula('hr', 'F28p', a)));
  });
});

// ================================================================ the axioms against the sequent calculi

describe('Pao02 Prop. 2.49: the axioms of HS are derivable in the corresponding LS (and the contrary is refuted)', () => {
  const atoms = [atom('p'), atom('q')];
  const pairs: [string, string][] = [
    ['hl', 'll'],
    ['hl-b', 'll'],
    ['ha', 'la'],
    ['hr-nd', 'lrnd'],
    ['hk', 'lk'],
    // HC/LC and HG/LG are not compared: the search of lc and lg does not use the rule BC (unknown, not refuted)
    ['hrm-nd', 'lrm-nd'],
    ['hpl2', 'lpl-2'],
    ['hpl3', 'lpl-3'],
  ];
  for (const [h, s] of pairs) {
    derived(`HIL-PA-10 ${h}/${s}`, 'Pao02 Prop. 2.49, p. 83: each axiom schema of HS (instances over p, q) gives a theorem ⇒ A of LS', () => {
      let checked = 0;
      for (const rule of axiomsOf(h)) {
        const names = axiomVars(h, rule);
        for (const a of assignments(names, atoms)) {
          const f = axiomFormula(h, rule, a);
          if (!inSignature(s, f)) continue;
          const r = searchLogic(reg, s, theoremGoal(s, f));
          expect(r.status, `${h}/${s}: ${rule} ${formulaKey(f)}`).toBe('proved');
          checked++;
        }
      }
      expect(checked).toBeGreaterThan(10);
    });
  }

  derived('HIL-PA-10b', 'Pao02 Prop. 2.49: F14, F15, F16 and F28 are not theorems of HL (their instances are refuted in LL, exhaustive search)', () => {
    for (const [h, rule] of [['hr-nd', 'F14'], ['ha', 'F15'], ['hrm-nd', 'F16'], ['hrw', 'F28p']] as const) {
      const f = axiomFormula(h, rule, { A: atom('p'), B: atom('q'), C: atom('r') });
      const r = searchLogic(reg, 'll', theoremGoal('ll', f));
      expect(r.status, `${rule}`).toBe('refuted');
    }
  });

  derived('HIL-PA-10c', 'Pao02 Prop. 2.49 with the equivalence of the registry: hl and ha refute by equivalence what LL and LA refute', () => {
    const contraction = '⊢ (p → (p → q)) → (p → q)';
    for (const id of ['hl', 'hl-b', 'ha']) {
      const r = searchLogic(reg, id, seq(id, contraction));
      expect(r.status, id).toBe('refuted');
      if (r.status === 'refuted') expect(r.basis).toBe('equivalence');
    }
    // while hk and hr-nd have F14 as an axiom
    expect(searchLogic(reg, 'hk', seq('hk', contraction)).status).toBe('proved');
    expect(searchLogic(reg, 'hr-nd', seq('hr-nd', contraction)).status).toBe('proved');
    // the weakening instance F15 is refuted in HL but is an axiom of HA
    expect(searchLogic(reg, 'hl', seq('hl', '⊢ p → (q → p)')).status).toBe('refuted');
    expect(searchLogic(reg, 'ha', seq('ha', '⊢ p → (q → p)')).status).toBe('proved');
  });

  derived('HIL-PA-10d', 'Pao02 Prop. 2.49 and Prop. 2.39: a sequent Γ ⊢ A of HL is refuted when LL refutes Γ ⇒ A', () => {
    const r = searchLogic(reg, 'hl', seq('hl', 'p, q ⊢ p'));
    expect(r.status).toBe('refuted');
    // a valid sequent is never refuted; the search cannot prove it (modus ponens has a free variable)
    expect(searchLogic(reg, 'hl', seq('hl', 'p, p → q ⊢ q')).status).toBe('unknown');
  });
});

describe('Gen35 sec. V (LHJ ≡ NJ ≡ LJ, LHK ≡ NK ≡ LK, Hauptsatz of equivalence)', () => {
  derived('HIL-GE-04', 'Gen35 sec. V, pp. 428-429: the axioms of LHJ (LHK) are derivable in G3ip (G3cp) as sequents ⇒ A', () => {
    const pool = [atom('p'), atom('q')];
    for (const [h, s] of [['lhj', 'g3ip'], ['lhk', 'g3cp']] as const) {
      for (const rule of axiomsOf(h)) {
        for (const a of assignments(axiomVars(h, rule), pool)) {
          const f = axiomFormula(h, rule, a);
          const r = searchLogic(reg, s, theoremGoal(s, f));
          expect(r.status, `${h}: ${rule} ${formulaKey(f)}`).toBe('proved');
        }
      }
    }
  });

  derived('HIL-GE-05', 'Gen35 sec. V (EQ-1): ¬¬A ⊃ A is not a theorem of LHJ (refuted by equivalence with G3ip); A ∨ ¬A and ¬¬A ⊃ A are theorems of LHK (G3cp proves them)', () => {
    const r = searchLogic(reg, 'lhj', seq('lhj', '⊢ ¬¬p ⊃ p'));
    expect(r.status).toBe('refuted');
    if (r.status === 'refuted') expect(r.basis).toBe('equivalence');
    expect(searchLogic(reg, 'g3cp', theoremGoal('g3cp', fml('g3cp', '¬¬p ⊃ p'))).status).toBe('proved');
    expect(searchLogic(reg, 'lhk', seq('lhk', '⊢ p ∨ ¬p')).status).toBe('proved');
  });

  derived('HIL-NV-07', 'NvP01 Thm. 8.1.4: the sequents derived in NJ and NK (HIL-NV-01..05) are derivable in G3ip and G3cp', () => {
    for (const t of ['p ⊃ p', 'p ⊃ (q ⊃ p)', '(p ⊃ (p ⊃ q)) ⊃ (p ⊃ q)']) {
      expect(searchLogic(reg, 'g3ip', theoremGoal('g3ip', fml('g3ip', t))).status, t).toBe('proved');
    }
    expect(searchLogic(reg, 'g3cp', theoremGoal('g3cp', fml('g3cp', 'p ∨ ¬p'))).status).toBe('proved');
    // and A ∨ ¬A is not intuitionistic: no NJ derivation exists (HIL-NV-05, Gen35 pp. 407-408)
    expect(searchLogic(reg, 'g3ip', theoremGoal('g3ip', fml('g3ip', 'p ∨ ¬p'))).status).toBe('refuted');
  });
});

describe('Tro92 Thms. 6.4 and 7.8, Lemma 7.2: the linear systems against LL', () => {
  // ⊸ is →, ∩ is ∧ and ∪ is ∨ for the calculus ll (additives without exponentials)
  const toLL = { lolli: 'imp', with: 'and', plus: 'or' };
  const atoms = [atom('p'), atom('q')];

  for (const h of ['h-ill', 'h-cll']) {
    derived(`HIL-TR-01 ${h}`, 'Tro92 Lemma 7.2, p. 65: the axioms of Table 9 without exponentials are provable in LL (and in ILL, but (4) only in CLL)', () => {
      let n = 0;
      for (const rule of axiomsOf(h)) {
        if (['T17', 'T18', 'T19', 'T20', 'T21'].includes(rule)) continue;
        for (const a of assignments(axiomVars(h, rule), atoms)) {
          const f = mapOps(axiomFormula(h, rule, a), toLL);
          const r = searchLogic(reg, 'll', theoremGoal('ll', f));
          expect(r.status, `${rule} ${formulaKey(f)}`).toBe('proved');
          n++;
        }
      }
      expect(n).toBeGreaterThan(20);
    });
  }

  derived('HIL-TR-06', 'Tro92 Thms. 6.4 and 7.8: the sequents derived in N-ILLe (HIL-TR-04) are derivable in LL', () => {
    const goals = ['⇒ p → ((p → q) → q)', 'p ⊗ q ⇒ q ⊗ p'];
    for (const g of goals) {
      const s = seq('ll', g);
      expect(searchLogic(reg, 'll', s).status, g).toBe('proved');
    }
  });

  derived('HIL-TR-07', 'Tro92 p. 64: K = A ⊸ (B ⊸ A) is refuted in LL, so it is not a theorem of H-ILL or H-CLL (BCI logic)', () => {
    expect(searchLogic(reg, 'll', seq('ll', '⇒ p → (q → p)')).status).toBe('refuted');
  });
});
