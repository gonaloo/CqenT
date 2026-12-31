// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The engine of the table «¿en qué lógicas vale?».

import { describe, expect, it } from 'vitest';
import { missingSymbols, objectSymbols, whereValid } from '../../core/search/compare';
import type { Row } from '../../core/search/compare';
import { recontext } from '../../core/sequents/construct';
import { parseSequent } from '../../core/sequents/parse';
import type { Sequent } from '../../core/sequents/types';
import { reg } from '../helpers/registry';

const sigOf = (id: string) => reg.logic(id).calculus.signature;
const parseIn = (id: string, text: string, ctx: 'set' | 'multiset' = 'set'): Sequent =>
  parseSequent(text, sigOf(id), ctx);
const row = (rows: readonly Row[], logicId: string, kind: Row['kind']): Row | undefined =>
  rows.find((r) => r.logicId === logicId && r.kind === kind);
const isValid = (r: Row | undefined): boolean | undefined =>
  r === undefined || !('valid' in r.outcome) ? undefined : r.outcome.valid;
const isStatus = (r: Row | undefined): string | undefined =>
  r === undefined || !('status' in r.outcome) ? undefined : r.outcome.status;

describe('symbols of an object', () => {
  it('collects connectives and constants, nested sequents included', () => {
    const o = parseIn('ll', '⊤ ⊗ p ⇒ q ⅋ 1');
    expect([...objectSymbols(o)].sort()).toEqual(['one', 'par', 'tensor', 'top']);
    expect(missingSymbols(o, sigOf('lk'))).toEqual(['one', 'par', 'tensor']);
    const m = parseSequent('[p ⇒ ½] ⇒₁ [¬p ⇒ q]', sigOf('s-plus-st'), 'multiset');
    expect([...objectSymbols(m)].sort()).toEqual(['half', 'neg']);
  });
});

describe('whereValid: an inference', () => {
  const rows = whereValid(reg, parseIn('s-plus-st', 'p ⇒ p'));

  it('shows ST valid and TS invalid, by semantics and by calculus', () => {
    expect(isValid(row(rows, 'kleene-basic:st', 'semantic'))).toBe(true);
    expect(isValid(row(rows, 'kleene-basic:ts', 'semantic'))).toBe(false);
    expect(isStatus(row(rows, 's-plus-st', 'calculus'))).toBe('proved');
    expect(isStatus(row(rows, 's-plus-ts', 'calculus'))).toBe('refuted');
    expect(isStatus(row(rows, 'lk', 'calculus'))).toBe('proved');
    // the calculi that are presentations of a family are not listed twice as semantic rows
    expect(row(rows, 's-plus-st', 'semantic')).toBeUndefined();
  });

  it('translates the object for the calculi of other formats', () => {
    const st3 = row(rows, 'st-3sk', 'calculus');
    expect(st3?.encodedAs?.fmt).toBe('three');
    expect(isStatus(st3)).toBe('proved');
    expect(isStatus(row(rows, 'ts-3sk', 'calculus'))).not.toBe('proved');
    const g = row(rows, 'st-g3sk', 'calculus');
    expect(g?.encodedAs?.fmt).toBe('labelled');
    expect(isStatus(g)).toBe('proved');
    expect(isStatus(row(rows, 'ts-g3sk', 'calculus'))).toBe('refuted');
    expect(isStatus(row(rows, 'g3sk-omega', 'calculus'))).toBe('proved');
    expect(isStatus(row(rows, 'ts-g3sk-omega', 'calculus'))).toBe('refuted');
  });

  it('a fold reading never says valid, it only refutes', () => {
    // LL proves p ⇒ p, but its Ł3 reading does not claim it: there is no semantic row
    expect(row(rows, 'll', 'semantic')).toBeUndefined();
    expect(isStatus(row(rows, 'll', 'calculus'))).toBe('proved');
    const bad = whereValid(reg, parseIn('ll', 'p ⇒ q'));
    const sem = row(bad, 'la', 'semantic');
    expect(isValid(sem)).toBe(false);
    expect(sem?.outcome).toMatchObject({ counterexample: { kind: 'valuation' } });
    for (const r of bad) {
      if (r.kind === 'semantic' && (r.logicId === 'll' || r.logicId === 'la')) {
        expect(isValid(r)).not.toBe(true);
      }
    }
  });
});

describe('whereValid: out of language', () => {
  it('a missing connective is «out of language», not «invalid»', () => {
    const rows = whereValid(reg, parseIn('ll', 'p ⊗ q ⇒ p ⊗ q'));
    const lk = row(rows, 'lk', 'calculus');
    expect(lk?.outcome).toEqual({ status: 'out-of-language', missing: ['tensor'] });
    expect(isStatus(row(rows, 'll', 'calculus'))).toBe('proved');
    // semantic logics of the families too
    expect(row(rows, 'kleene-basic:st', 'semantic')?.outcome).toEqual({
      status: 'out-of-language',
      missing: ['tensor'],
    });
  });

  it('a constant outside the signature is out of language; the variants with it answer', () => {
    const rows = whereValid(reg, parseIn('s-plus-st', '½ ⇒ ½'));
    expect(row(rows, 'kleene-basic:st', 'semantic')?.outcome).toEqual({
      status: 'out-of-language',
      missing: ['half'],
    });
    expect(isValid(row(rows, 'kleene-basic:st+½', 'semantic'))).toBe(true);
    expect(row(rows, 'lk', 'calculus')?.outcome).toEqual({ status: 'out-of-language', missing: ['half'] });
  });
});

describe('whereValid: a metainference', () => {
  const o = parseIn('s-plus-st', '[p ⇒ q] ⇒₁ [p ⇒ q]');

  it('hybrid logics answer over all instances, with the note D16', () => {
    const rows = whereValid(reg, o);
    expect(row(rows, 'kleene-mixed:ts/stw', 'semantic')?.note).toBe('D16');
    expect(row(rows, 'kleene-mixed:tsw/st', 'semantic')?.note).toBe('D16');
    expect(row(rows, 'kleene-mixed:ts/st', 'semantic')?.note).toBeUndefined();
    expect(row(rows, 'kleene-mixed:lp/lp', 'semantic')?.notion).toBe('local');
    // G3SKω answers too (local validity)
    expect(isStatus(row(rows, 'g3sk-omega', 'calculus'))).toBeDefined();
  });

  it('with the global notion the calculi S± of level 1 are listed, one per X/Y', () => {
    const rows = whereValid(reg, o, { notion: { kind: 'global' } });
    const sxy = rows.filter((r) => r.logicId.startsWith('s-plus:'));
    expect(sxy).toHaveLength(16);
    expect(isStatus(row(rows, 's-plus:st/st', 'calculus'))).toBe('proved');
    expect(row(rows, 'kleene-mixed:st/st', 'semantic')?.notion).toBe('global');
    for (const r of sxy) {
      const sem = row(rows, `kleene-mixed:${r.logicId.slice('s-plus:'.length)}`, 'semantic');
      expect(isStatus(r) === 'proved', r.logicId).toBe(isValid(sem));
    }
    // not listed under another notion
    expect(whereValid(reg, o).some((r) => r.logicId.startsWith('s-plus:'))).toBe(false);
  });

  it('the tags restrict the logics', () => {
    const rows = whereValid(reg, parseIn('s-plus-st', 'p ⇒ p'), { tags: ['three-sided'] });
    expect(rows.length).toBeGreaterThan(0);
    // the list of three-sided logics comes from the registry, not from ids written here
    const tagged = (id: string): boolean => {
      const l = reg.logicIds().includes(id) ? reg.logic(id) : undefined;
      return l !== undefined && l.tags.includes('three-sided');
    };
    for (const r of rows) {
      expect(tagged(r.logicId) || reg.familyLogics().some((f) => f.id === r.logicId && f.tags.includes('three-sided')), r.logicId).toBe(true);
    }
  });

  it('every calculus of three-sided sequents carries the tag three-sided', () => {
    const three = reg.logicIds().filter((id) => reg.logic(id).calculus.format.fmt === 'three');
    expect(three.length).toBeGreaterThan(0);
    for (const id of three) expect(reg.logic(id).tags, id).toContain('three-sided');
  });

  it('nested sequents are re-read with the contexts of each calculus', () => {
    const m = recontext(o, 'multiset');
    expect(whereValid(reg, m, { notion: { kind: 'global' } }).length).toBeGreaterThan(16);
  });
});
