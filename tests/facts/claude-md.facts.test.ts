// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The list of facts of CLAUDE.md ("Tests de resultados de la literatura"), restated with the same
// verifiers as meta-semantics.facts.test.ts and citing the result of [PD23] that backs each one.

import fc from 'fast-check';
import { describe, expect } from 'vitest';
import { atLevel, objectLevel } from '../../core/meta/levels';
import { objectAtoms, satisfies } from '../../core/meta/satisfy';
import { checkSchema } from '../../core/meta/schemas';
import { check } from '../../core/meta/validity';
import type { Sequent } from '../../core/sequents/types';
import { fact } from '../helpers/fact';
import { CL, FC, basic, hier, inferenceArb, mixed, objectArb, reg } from '../helpers/meta';

const cut = reg.schemas().find((s) => s.id === 'cut')?.pattern ?? '';
const allHalf = (o: Sequent) => new Map(objectAtoms(o).map((a) => [a, 1]));

describe('CLAUDE.md facts', () => {
  fact('CLAUDE-1', 'PD23 Hecho 3.1.7, p. 32: TS has no valid inference', () => {
    fc.assert(fc.property(inferenceArb(), (s) => !check(basic('ts'), s).valid), FC);
  });

  fact('CLAUDE-2', 'PD23 Hecho 3.1.8, p. 32 (p. 33): ST and CL validate exactly the same inferences (no ½ constant)', () => {
    fc.assert(
      fc.property(inferenceArb(), (s) => check(basic('st'), s).valid === check(CL, s).valid),
      FC,
    );
  });

  fact('CLAUDE-3', 'PD23 Hechos 3.2.10, 3.2.13, 3.2.16, pp. 39-41: Cut is invalid in LP/K3, K3/LP and ST/LP', () => {
    for (const [x, y] of [['lp', 'k3'], ['k3', 'lp'], ['st', 'lp']] as const) {
      expect(checkSchema(mixed(x, y), cut).valid, `${x}/${y}`).toBe(false);
    }
  });

  fact('CLAUDE-4', 'PD23 Hecho 3.2.8, p. 38: ST/TS validates no metainference (level 1)', () => {
    const l = mixed('st', 'ts');
    fc.assert(
      fc.property(objectArb(1, true), (o) => {
        expect(check(l, o).valid).toBe(false);
        expect(satisfies(allHalf(o), o, atLevel(l.std, objectLevel(o)))).toBe(false);
      }),
      FC,
    );
  });

  fact('CLAUDE-5', 'PD23 Hechos 4.2.2-4.2.3, pp. 55-56: every level of the TS hierarchy is empty at its metainferential level', () => {
    for (const n of [1, 2, 3]) {
      fc.assert(fc.property(objectArb(n, true), (o) => !check(hier('ts', n), o).valid), {
        ...FC,
        numRuns: 40,
      });
    }
  });

  fact('CLAUDE-6', 'PD23 Hecho 5.2.2, p. 66: STw/TSw validates no metainference (level 1)', () => {
    fc.assert(fc.property(objectArb(1, true), (o) => !check(mixed('stw', 'tsw'), o).valid), FC);
  });

  // CLAUDE-7 (every derivation of CLNW has at most two formulas) is now the fact SUB2-CLNW-01 in tests/facts/substructural2.facts.test.ts (v1.1 P1.3a)
});
