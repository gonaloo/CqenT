// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Deductions of the reader or the architect (not stated by the book as such) and cross-checks of
// the schema validity method of decision D21. If one fails, it goes back to the architect.

import fc from 'fast-check';
import { describe, expect } from 'vitest';
import { atLevel } from '../../core/meta/levels';
import { objectAtoms, satisfies } from '../../core/meta/satisfy';
import { checkSchema, exactForLocal, randomInstances } from '../../core/meta/schemas';
import { check } from '../../core/meta/validity';
import { printSequent } from '../../core/sequents/print';
import type { SemLogic } from '../../core/semantics/standard';
import { derived } from '../helpers/fact';
import { CL, FC, hier, isValid, mixed, obj, objectArb, reg, val } from '../helpers/meta';

const SCHEMAS = reg.schemas().filter((s) => s.level === 1);
const XY = ['st', 'ts', 'lp', 'k3'] as const;
const LOGICS: SemLogic[] = [];
for (const x of XY) for (const y of XY) LOGICS.push(mixed(x, y));
for (const x of XY) for (const y of XY) if (x !== y) LOGICS.push(mixed(`${x}w`, y), mixed(x, `${y}w`));

describe('derived: decision D21 (schema validity by generic instances)', () => {
  derived('D21-cross', 'architect, D21: generic verdict "valid" survives 300 random instances', () => {
    for (const l of LOGICS) {
      for (const s of SCHEMAS) {
        const v = checkSchema(l, s.pattern, { randomInstances: 0 });
        if (!v.valid) continue;
        // the generic verdict says valid: no random instance (with logical vocabulary) may refute it,
        // unless the logic is not exact (hybrid schemes), which is what `exact` reports
        const bad = randomInstances(l, s.pattern, 300).find((i) => !check(l, i).valid);
        if (exactForLocal(l, s.level)) {
          expect(bad === undefined ? '' : printSequent(bad, l.signature), `${l.id} ${s.id}`).toBe('');
        }
      }
    }
  });

  derived('D21-exact', 'architect, D21: exactness holds exactly for the single-scheme logics', () => {
    expect(exactForLocal(mixed('ts', 'st'), 1)).toBe(true);
    expect(exactForLocal(mixed('tsw', 'stw'), 1)).toBe(true);
    expect(exactForLocal(mixed('tsw', 'st'), 1)).toBe(false);
    expect(exactForLocal(CL, 1)).toBe(true);
  });

  derived('SEM-H-36-vocabulary', 'contraejemplo propio (architect/programmer): with logical vocabulary the hybrids lose structural properties', () => {
    // Cut holds in LPw/ST over letters (SEM-H-36) but not over this instance with ∧, ∨, ¬.
    const l = mixed('lpw', 'st');
    const t = '[r, q ∧ q ⇒ q ; r ∨ ¬r ⇒ q ∧ q, q ∧ (p ∨ q)] ⇒₁ [r, r ∨ ¬r ⇒ q, q ∧ (p ∨ q)]';
    const o = obj(l, t);
    expect(check(l, o).valid).toBe(false);
    const v = val({ p: '½', q: '0', r: '1' });
    expect(satisfies(v, o, atLevel(l.std, 1))).toBe(false);
    // the premises are satisfied (weak premise standard) and the conclusion is not (strong ST)
    const cut = SCHEMAS.find((s) => s.id === 'cut');
    expect(checkSchema(l, cut?.pattern ?? '', { scope: 'atomic' }).valid).toBe(true);
  });

  derived('SEM-degenerate', 'own deduction: the empty inference is never satisfied, so [⇒] ⇒₁ [] is vacuously valid', () => {
    expect(isValid(mixed('stw', 'tsw'), '[⇒] ⇒₁ []')).toBe(true);
    expect(isValid(hier('ts', 1), '[⇒] ⇒₁ []')).toBe(true);
  });
});

describe('derived: notions of validity', () => {
  derived('SEM-H-2.2.15', 'PD23 Hecho 2.2.15, p. 21 (a corollary, tested by brute force): local = absolutely global over the powerset (k <= 2)', () => {
    const abs = { kind: 'absGlobal', family: 'powerset' } as const;
    for (const l of [mixed('ts', 'st'), mixed('lp', 'k3'), mixed('st', 'ts')]) {
      fc.assert(
        fc.property(
          objectArb(1).filter((o) => objectAtoms(o).length <= 2),
          (o) => check(l, o).valid === check(l, o, abs).valid,
        ),
        { ...FC, numRuns: 40 },
      );
    }
  });

  derived('SEM-H-2.2.15-theorem', 'above two atoms the verdict is given by the theorem (local)', () => {
    const l = mixed('ts', 'st');
    const o = objectArb(1).filter((x) => objectAtoms(x).length === 3);
    fc.assert(
      fc.property(o, (x) => {
        const r = check(l, x, { kind: 'absGlobal', family: 'powerset' });
        expect(r.valid).toBe(check(l, x).valid);
        if (r.valid) expect(r.method).toMatchObject({ theorem: { ref: 'PD23' } });
      }),
      { ...FC, numRuns: 20 },
    );
  });

  derived('SEM-H-43', 'PD23 Hechos 7.1.2-7.1.3, p. 82 (for schemas, with ⊤ ⊥): CL, TS/ST, LP/ST, K3/ST agree under global2 and global', () => {
    const ls = [CL, mixed('ts', 'st', '+⊤⊥'), mixed('lp', 'st', '+⊤⊥'), mixed('k3', 'st', '+⊤⊥')];
    for (const kind of ['global2', 'global'] as const) {
      for (const s of SCHEMAS) {
        const verdicts = ls.map((l) => checkSchema(l, s.pattern, { notion: { kind } }).valid);
        expect(new Set(verdicts).size, `${kind} ${s.id}: ${verdicts.join(',')}`).toBe(1);
      }
    }
  });
});
