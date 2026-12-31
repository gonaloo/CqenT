// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { describe, expect, it } from 'vitest';
import { compileMatrix } from '../../core/definitions/compile';
import { hierarchy, LevelError, atLevel, elevate, lower, star } from '../../core/meta/levels';
import { checkSchema, exactForLocal } from '../../core/meta/schemas';
import { check } from '../../core/meta/validity';
import { legalValuations } from '../../core/semantics/nmatrix';
import type { SemLogic, Std } from '../../core/semantics/standard';
import { commonDomain, stdDepth, stdLevel, stdLeaves } from '../../core/semantics/standard';
import { parseSequent } from '../../core/sequents/parse';
import { printSequent } from '../../core/sequents/print';
import { app, atom } from '../../core/syntax/formula';
import { LoadError, parseDefinitions, registryFromTexts } from '../../loader/load';
import { loadRegistry, readDefinitionTexts } from '../../loader/fs';
import { basic, hier, isValid, mixed, obj, reg } from '../helpers/meta';

const sd = (l: SemLogic): Std => {
  if (l.std.kind === 'omega') throw new Error('omega');
  return l.std;
};

describe('standards of any level', () => {
  it('star swaps premises and conclusions and keeps the schemes of the leaves', () => {
    const tsw = sd(basic('ts', 'w'));
    const s = star(tsw);
    expect(s.kind === 'pair' && tsw.kind === 'pair' && s.prem === tsw.conc && s.conc === tsw.prem).toBe(true);
    expect(stdLeaves(sd(mixed('tsw', 'st'))).map((l) => l.matrix.id)).toEqual(
      expect.arrayContaining(['wk', 'sk']),
    );
  });

  it('atLevel elevates with pair(L, L), lowers with the conclusion and uses omega', () => {
    const st = sd(basic('st'));
    expect(stdLevel(st)).toBe(0);
    const up = atLevel(st, 2);
    expect(stdLevel(up)).toBe(2);
    expect(up).toEqual(elevate(elevate(st)));
    const ts_st = sd(mixed('ts', 'st'));
    expect(atLevel(ts_st, 0)).toBe(lower(ts_st));
    expect(() => atLevel(st, -1)).toThrow(LevelError);
    expect(() => lower(st)).toThrow(LevelError);
    const w = hier('st', 'omega').std;
    expect(w.kind).toBe('omega');
    expect(stdLevel(atLevel(w, 3))).toBe(3);
  });

  it('the hierarchy is L_n = L_{n-1}* / L_{n-1}, with an optional level 1', () => {
    const h = hierarchy(sd(basic('st')));
    expect(stdDepth(h(0))).toBe(1);
    expect(stdDepth(h(4))).toBe(5);
    // ST_1 = TS/ST and ST_2 = (ST/TS)/(TS/ST)
    expect(h(1)).toEqual(sd(mixed('ts', 'st')));
    const h2 = h(2);
    expect(h2.kind === 'pair' && h2.prem).toEqual(sd(mixed('st', 'ts')));
    expect(h(2)).toBe(h(2)); // memoised
    // level 1 replaced (ST^ws_1 = TSw/ST)
    const hw = hierarchy(sd(basic('st')), sd(mixed('tsw', 'st')));
    expect(hw(1)).toBe(sd(mixed('tsw', 'st')));
  });

  it('every logic of a family shares one domain', () => {
    for (const l of reg.familyLogics()) {
      expect(commonDomain(atLevel(l.std, 1)), l.id).toEqual(['0', '½', '1']);
    }
  });
});

describe('families from data', () => {
  it('generates every family quickly and with the expected sizes', () => {
    const fresh = loadRegistry('logics');
    const t0 = performance.now();
    const all = fresh.familyLogics();
    expect(performance.now() - t0).toBeLessThan(1000);
    const count = (f: string): number => all.filter((l) => l.family === f).length;
    expect(count('kleene-basic')).toBe(8 * 3);
    expect(count('kleene-mixed')).toBe(64 * 3);
    for (const f of ['st', 'ts', 'stw', 'tsw', 'stws', 'stsw']) {
      expect(count(`${f}-hierarchy`), f).toBe(7 + 1); // levels 0-6 and omega
    }
  });

  it('names are automatic and aliases SS, TT resolve to K3, LP', () => {
    expect(mixed('tsw', 'st').name.en).toBe('TSw/ST');
    expect(reg.semLogic('kleene-mixed:ts/st+⊤⊥').name.en).toBe('TS/ST+⊤⊥');
    expect(hier('st', 2).name.en).toBe('ST_2');
    expect(hier('stws', 'omega').name.en).toBe('ST^ws_ω');
    expect(() => reg.semLogic('kleene-mixed:ss/tt')).toThrow(/Unknown semantic logic/);
    const doc = `cqent: 1\nkind: family\nid: aliased\ngenerator: product\nbase: kleene\nparams: { X: [SS, TT], scheme: [strong] }\nstandard: { std: "{X}", scheme: "{scheme}" }\n`;
    const r = registryFromTexts({ ...readDefinitionTexts('logics'), 'extra.yaml': doc });
    const ids = r.familyLogics().filter((l) => l.family === 'aliased').map((l) => l.id);
    expect(ids).toEqual(['aliased:k3', 'aliased:lp']);
    expect(r.semLogic('aliased:k3').std).toEqual(r.semLogic('kleene-basic:k3').std);
  });

  it('the maximum level can be raised', () => {
    const r = loadRegistry('logics');
    const ids = r.familyLogics({ maxLevel: 8 }).filter((l) => l.family === 'st-hierarchy');
    expect(ids.map((l) => l.level)).toContain(8);
  });

  it('the language of a Kleene logic has no constants, ⊃ abbreviates ¬A ∨ B', () => {
    const l = mixed('ts', 'st');
    expect(l.signature.connectives.has('top')).toBe(false);
    expect(printSequent(obj(l, '⇒ p ⊃ q'), l.signature, 'unicode')).toBe('⇒ ¬p ∨ q');
    expect(mixed('ts', 'st', '+⊤⊥').signature.connectives.has('top')).toBe(true);
  });

  it('rejects ill-formed family documents', () => {
    const bad = (body: string): string => {
      try {
        parseDefinitions(`cqent: 1\n${body}`, 'bad.yaml');
      } catch (e) {
        expect(e).toBeInstanceOf(LoadError);
        return (e as Error).message;
      }
      throw new Error('expected a LoadError');
    };
    expect(bad('kind: family\nid: x\ngenerator: product\nbase: kleene\n')).toMatch(/params|standard/);
    expect(bad('kind: family\nid: x\ngenerator: spiral\nbase: kleene\n')).toMatch(/generator/);
    expect(bad('kind: family\nid: x\ngenerator: star-hierarchy\nbase: kleene\n')).toMatch(/level0|max_level/);
    expect(bad('kind: schemas\nid: x\nschemas: [{ id: a, level: 0, pattern: p }]\n')).toMatch(/name|level/);
  });
});

describe('meta-sequent syntax and checks', () => {
  it('parses and prints a level-2 metainference and a level-3 one', () => {
    const l = mixed('ts', 'st');
    for (const t of [
      '[[p ⇒ q] ⇒₁ [q ⇒ r]] ⇒₂ [[p ⇒ r] ⇒₁ []]',
      '[[[] ⇒₁ [p ⇒ p]] ⇒₂ []] ⇒₃ [[] ⇒₂ [[] ⇒₁ [q ⇒ q]]]',
    ]) {
      const s = parseSequent(t, l.signature, 'set');
      expect(printSequent(s, l.signature, 'unicode')).toBe(t);
    }
  });

  it('checks a level-2 metainference with 3 atoms in under 200 ms', () => {
    const l = hier('st', 2);
    const o = obj(l, '[[p ⇒ q] ⇒₁ [q ⇒ r] ; [r ⇒ p] ⇒₁ [p ⇒ r]] ⇒₂ [[p ⇒ q ; q ⇒ r] ⇒₁ [p ⇒ r]]');
    const t0 = performance.now();
    check(l, o);
    expect(performance.now() - t0).toBeLessThan(200);
  });

  it('uses the right standard for each notion and reports counter-models', () => {
    const st = basic('st');
    const o = obj(st, '[⇒ p] ⇒₁ [⇒ q]');
    // globally valid (the premise is not ST-valid) but locally invalid
    expect(check(st, o).valid).toBe(false);
    expect(check(st, o, { kind: 'global' }).valid).toBe(true);
    expect(check(st, o, { kind: 'global2' }).valid).toBe(true);
    const r = check(st, obj(st, '[⇒ p ; p ⇒] ⇒₁ [⇒ q]'), { kind: 'global' });
    expect(r.valid).toBe(true);
    const bad = check(st, obj(st, '[p ⇒ p] ⇒₁ [⇒ q]'), { kind: 'global' });
    expect(bad.valid).toBe(false);
    if (!bad.valid) expect(bad.counterexample.kind).toBe('global');
  });

  it('accepts an explicit family for absolute global validity', () => {
    const st = basic('st');
    const o = obj(st, '[⇒ p] ⇒₁ [⇒ q]');
    const v = (p: number, q: number) => new Map([['p', p], ['q', q]]);
    expect(check(st, o, { kind: 'absGlobal', family: [[v(2, 0)]] }).valid).toBe(false);
    expect(check(st, o, { kind: 'absGlobal', family: [[v(0, 0)], [v(2, 2)]] }).valid).toBe(true);
  });

  it('refuses to enumerate too many atoms', () => {
    const st = basic('st');
    const names = Array.from({ length: 15 }, (_, i) => `x${i}`);
    expect(() => check(st, obj(st, `${names.join(', ')} ⇒`))).toThrow(/Too many atoms/);
    expect(isValid(st, 'p ⇒ p')).toBe(true);
  });
});

describe('schemas', () => {
  it('is exact for single-matrix logics with up-closed designated sets', () => {
    const cut = reg.schemas().find((s) => s.id === 'cut');
    const v = checkSchema(mixed('ts', 'st'), cut?.pattern ?? '');
    expect(v).toMatchObject({ valid: true, exact: true });
    expect(v.instances).toBeGreaterThan(0);
    expect(exactForLocal(mixed('tsw', 'st'), 1)).toBe(false);
    expect(checkSchema(mixed('tsw', 'st'), cut?.pattern ?? '').exact).toBe(false);
  });

  it('rejects non-metainferential patterns', () => {
    expect(() => checkSchema(mixed('ts', 'st'), 'Γ ⇒ Δ')).toThrow(/metainference/);
  });
});

describe('non-deterministic matrices: legal valuations', () => {
  // a toy Nmatrix: ¬0 = {1}, ¬1 = {0, 1}
  const m = compileMatrix({
    cqent: 1,
    kind: 'matrix',
    id: 'toy',
    domain: ['0', '1'],
    nondeterministic: true,
    ops: { neg: [[1], [0, 1]], and: [[[0], [0]], [[0], [1]]] },
  });

  it('enumerates the valuations of the subformulas that respect the tables', () => {
    const p = atom('p');
    const vs = [...legalValuations(m, [app('neg', p)])];
    expect(vs).toHaveLength(3); // p = 0: ¬p = 1; p = 1: ¬p in {0, 1}
    const keys = [...vs[0]?.keys() ?? []];
    expect(keys).toHaveLength(2);
  });

  it('counts valuations of a compound formula and respects deterministic cells', () => {
    const p = atom('p');
    const q = atom('q');
    // (p ∧ q): deterministic; ¬(p ∧ q): non-deterministic when p ∧ q = 1
    const vs = [...legalValuations(m, [app('neg', app('and', p, q))])];
    expect(vs).toHaveLength(5); // 4 valuations of (p, q): three give p ∧ q = 0 (¬ = 1), one gives 1 (¬ in {0, 1})
  });
});
