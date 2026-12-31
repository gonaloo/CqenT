// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

/**
 * Independent re-check of KLM models for the tests of P6.2a. It is written on purpose without any
 * reuse of `core/semantics/preferential.ts` or `classical-valid.ts`: plain lists, one loop per
 * definition (Defs. 2-9, 13, 16, 20, 22 of KLM 1990), so the enumerator is not judged by itself.
 */
import fc from 'fast-check';
import type { PrefKind, PrefModel } from '../../core/semantics/preferential';
import { parseFormula } from '../../core/syntax/parse';
import { app } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { makeSignature } from '../../core/syntax/signature';
import type { ConnectiveDecl } from '../../core/syntax/signature';

const decl = (id: string, arity: number, unicode: string): ConnectiveDecl => ({
  id,
  arity,
  fixity: arity === 1 ? 'prefix' : 'infixr',
  prec: arity === 1 ? 90 : id === 'and' ? 40 : id === 'or' ? 30 : 20,
  unicode,
  aliases: [],
  latex: id,
});

export const klmSig = makeSignature([
  decl('neg', 1, '¬'),
  decl('and', 2, '∧'),
  decl('or', 2, '∨'),
  decl('imp', 2, '⊃'),
  { ...decl('top', 0, '⊤'), fixity: 'prefix', prec: 0 },
  { ...decl('bot', 0, '⊥'), fixity: 'prefix', prec: 0 },
]);

/** Parse a formula with `¬ ∧ ∨ ⊃ ⊤ ⊥` and lower-case atoms. */
export const F = (text: string): Formula => parseFormula(text, klmSig);

/** Truth of `f` at world `w` of a model over `atoms` (bit i of w is atoms[i]). */
export function holdsAt(f: Formula, w: number, atoms: readonly string[]): boolean {
  switch (f.kind) {
    case 'atom': {
      const i = atoms.indexOf(f.name);
      return i >= 0 && ((w >> i) & 1) === 1;
    }
    case 'const':
      return f.id === 'top';
    case 'pred':
    case 'quant':
      throw new Error('predicates are not classical');
    case 'app': {
      const [a, b] = f.args as [Formula, Formula];
      if (f.op === 'neg') return !holdsAt(a, w, atoms);
      if (f.op === 'and') return holdsAt(a, w, atoms) && holdsAt(b, w, atoms);
      if (f.op === 'or') return holdsAt(a, w, atoms) || holdsAt(b, w, atoms);
      if (f.op === 'imp') return !holdsAt(a, w, atoms) || holdsAt(b, w, atoms);
      throw new Error(`unknown connective ${f.op}`);
    }
  }
}

/** Def. 6: state s forces f iff every world of its label satisfies f. */
export const forces = (m: PrefModel, s: number, f: Formula): boolean =>
  (m.states[s]?.worlds ?? []).every((w) => holdsAt(f, w, m.atoms));

/** Def. 8: every minimal state of Â forces b. */
export function modelSatisfies(m: PrefModel, a: Formula, b: Formula): boolean {
  const inA = m.states.map((_, s) => forces(m, s, a));
  return m.states.every((_, s) => {
    if (!inA[s]) return true;
    const minimal = !m.prec.some(([x, t]) => t === s && inA[x] === true);
    return !minimal || forces(m, s, b);
  });
}

/** Defs. 4 and 7 checked against every set of worlds. */
export function smoothIndep(m: PrefModel): boolean {
  const before = (x: number, y: number): boolean => m.prec.some(([p, q]) => p === x && q === y);
  for (let x = 0; x < 2 ** m.worlds; x++) {
    const inP = m.states
      .map((st, i) => [st, i] as const)
      .filter(([st]) => st.worlds.every((w) => ((x >> w) & 1) === 1))
      .map(([, i]) => i);
    const minimal = (t: number): boolean => !inP.some((s) => before(s, t));
    for (const t of inP) {
      if (!minimal(t) && !inP.some((s) => minimal(s) && before(s, t))) return false;
    }
  }
  return true;
}

/** Do all the conditions of the class hold? Written from the definitions, not from `checkModel`. */
export function classOk(kind: PrefKind, m: PrefModel): boolean {
  if (m.worlds !== 2 ** m.atoms.length || m.states.length === 0) return false;
  if (m.states.some((s) => s.worlds.length === 0)) return false;
  if (m.states.some((s) => s.worlds.some((w) => w < 0 || w >= m.worlds))) return false;
  const single = kind === 'preferential' || kind === 'preferential-simple';
  if (single && m.states.some((s) => s.worlds.length !== 1)) return false;
  const empty = kind === 'simple-cumulative' || kind === 'preferential-simple';
  if (empty && m.prec.length !== 0) return false;
  const r = (x: number, y: number): boolean => m.prec.some(([p, q]) => p === x && q === y);
  if (kind === 'preferential' || kind === 'cumulative-ordered') {
    const n = m.states.length;
    for (let x = 0; x < n; x++) {
      if (r(x, x)) return false;
      for (let y = 0; y < n; y++) {
        for (let z = 0; z < n; z++) if (r(x, y) && r(y, z) && !r(x, z)) return false;
      }
    }
  }
  return smoothIndep(m);
}

export const neg = (a: Formula): Formula => app('neg', a);
export const and = (a: Formula, b: Formula): Formula => app('and', a, b);
export const or = (a: Formula, b: Formula): Formula => app('or', a, b);

// ------------------------------------------------------------------ generators

/** Formulas over `names` with ¬ ∧ ∨ ⊃, depth at most `depth`. */
export function formulaArb(names: readonly string[], depth: number): fc.Arbitrary<Formula> {
  const leaf = fc.constantFrom(...names).map((n): Formula => ({ kind: 'atom', name: n }));
  if (depth === 0) return leaf;
  const sub = formulaArb(names, depth - 1);
  return fc.oneof(
    leaf,
    sub.map((a) => neg(a)),
    fc.tuple(sub, sub).map(([a, b]) => and(a, b)),
    fc.tuple(sub, sub).map(([a, b]) => or(a, b)),
    fc.tuple(sub, sub).map(([a, b]) => app('imp', a, b)),
  );
}

const ATOM_NAMES = ['p', 'q', 'r'] as const;

/**
 * Random models of class `kind` over the first `k` atoms of p q r with 1..`maxStates` states.
 * Orders are strict partial orders (rank-increasing pairs, transitively closed), except for
 * 'cumulative', where any relation is drawn and non-smooth ones are discarded. The other classes
 * are NOT filtered, so a test can check that their models are smooth.
 */
export function modelArb(
  kind: PrefKind,
  over: number | readonly string[],
  maxStates: number,
): fc.Arbitrary<PrefModel> {
  const atoms = typeof over === 'number' ? ATOM_NAMES.slice(0, over) : over;
  const worlds = 2 ** atoms.length;
  const single = kind === 'preferential' || kind === 'preferential-simple';
  const label = single
    ? fc.integer({ min: 0, max: worlds - 1 }).map((w) => [w])
    : fc
        .uniqueArray(fc.integer({ min: 0, max: worlds - 1 }), { minLength: 1, maxLength: worlds })
        .map((ws) => [...ws].sort((a, b) => a - b));
  const empty = kind === 'simple-cumulative' || kind === 'preferential-simple';
  return fc
    .integer({ min: 1, max: maxStates })
    .chain((n) =>
      fc.tuple(
        fc.array(label, { minLength: n, maxLength: n }),
        fc.array(fc.integer({ min: 0, max: 2 }), { minLength: n, maxLength: n }),
        fc.array(fc.boolean(), { minLength: n * n, maxLength: n * n }),
      ),
    )
    .map(([labels, rank, flags]): PrefModel => {
      const n = labels.length;
      const rel = Array.from({ length: n }, () => Array.from({ length: n }, () => false));
      for (let s = 0; s < n; s++) {
        for (let t = 0; t < n; t++) {
          const row = rel[s];
          if (row === undefined || empty) continue;
          const free = kind === 'cumulative' && s !== t;
          row[t] = flags[s * n + t] === true && (free || (rank[s] ?? 0) < (rank[t] ?? 0));
        }
      }
      if (kind !== 'cumulative') {
        for (let m = 0; m < n; m++) {
          for (let s = 0; s < n; s++) {
            for (let t = 0; t < n; t++) {
              if (rel[s]?.[m] === true && rel[m]?.[t] === true) {
                const row = rel[s];
                if (row !== undefined) row[t] = true;
              }
            }
          }
        }
      }
      const prec: [number, number][] = [];
      for (let s = 0; s < n; s++) {
        for (let t = 0; t < n; t++) if (rel[s]?.[t] === true) prec.push([s, t]);
      }
      return { atoms, worlds, states: labels.map((ws) => ({ worlds: ws })), prec };
    })
    .filter((m) => kind !== 'cumulative' || smoothIndep(m));
}
