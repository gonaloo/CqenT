// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// `kind: translation` and `bridges` (P4.1b): the library compiles, and incoherent documents are a
// DefinitionError (or a LoadError when the schema already rejects them).

import { describe, expect, it } from 'vitest';
import { DefinitionError } from '../../core/definitions/types';
import { two } from '../../core/sequents/construct';
import { atom, app } from '../../core/syntax/formula';
import { bridgeImage } from '../../core/transform/bridge';
import { parseTerm, TranslateError, applyTranslation } from '../../core/transform/translate';
import { readDefinitionTexts } from '../../loader/fs';
import { LoadError, parseDefinitions, registryFromTexts } from '../../loader/load';
import { reg } from '../helpers/registry';

const base = readDefinitionTexts('logics');
const head = 'cqent: 1\nkind: translation\nname: { es: x, en: x }\n';

/** The library plus one extra file; a translation compiles lazily, so the error shows on use. */
function use(text: string, id = 'bad'): void {
  registryFromTexts({ ...base, 'extra.yaml': text }).translation(id);
}

const girardOk = (extra: string): string => `${head}id: bad\ntype: maps\nfrom: lk\nto: cll\nmaps: [pos]\n${extra}`;
const clauses = (c: Record<string, string>): string =>
  'clauses:\n' + Object.entries(c).map(([k, v]) => `  - { map: pos, connective: ${k}, image: "${v}" }`).join('\n') + '\n';
const full = clauses({ neg: 'lneg(pos#0)', and: 'with(pos#0, pos#1)', or: 'par(pos#0, pos#1)', imp: 'plus(pos#0, pos#1)' });
const seq = 'sequent: { left: { map: pos }, right: { map: pos }, negation: lneg }\n';

describe('kind: translation', () => {
  it('the library documents compile', () => {
    const ids = reg.translationDocs().map((d) => d.id);
    expect(ids).toEqual(['girard-lk-cll', 'tau-tb25', 'lower-bps20', 'lower-ctl22', 't-brt15', 'correlate-darmd']);
    for (const id of ids) expect(reg.translation(id).id).toBe(id);
    expect(reg.translation('girard-lk-cll').target?.fmt).toBe('one');
    expect(() => reg.translation('nope')).toThrow(DefinitionError);
  });

  it('a coherent maps document compiles', () => {
    expect(() => use(girardOk(full + seq))).not.toThrow();
  });

  it.each([
    ['unknown source logic', girardOk(full + seq).replace('from: lk', 'from: nope')],
    ['missing from', girardOk(full + seq).replace('from: lk\n', '')],
    ['map with no clause for a connective', girardOk(clauses({ neg: 'lneg(pos#0)' }) + seq)],
    ['unknown map in an image', girardOk(full.replace('par(pos#0, pos#1)', 'par(zzz#0, pos#1)') + seq)],
    ['argument out of range', girardOk(full.replace('lneg(pos#0)', 'lneg(pos#1)') + seq)],
    ['connective outside the target', girardOk(full.replace('lneg(pos#0)', 'nothing(pos#0)') + seq)],
    ['wrong arity in an image', girardOk(full.replace('with(pos#0, pos#1)', 'with(pos#0)') + seq)],
    ['malformed term', girardOk(full.replace('lneg(pos#0)', 'lneg(pos#0') + seq)],
    ['duplicate clause', girardOk(full + '  - { map: pos, connective: neg, image: "lneg(pos#0)" }\n' + seq)],
    ['clause for a connective of another language', girardOk(full + '  - { map: pos, connective: tensor, image: "lneg(pos#0)" }\n' + seq)],
    ['no sequent', girardOk(full)],
    ['sequent names an unknown map', girardOk(full + seq.replace('map: pos }, right', 'map: zzz }, right'))],
    ['wrap is not unary', girardOk(full + 'sequent: { left: { map: pos, wrap: with }, right: { map: pos }, negation: lneg }\n')],
    ['one-sided target without negation', girardOk(full + 'sequent: { left: { map: pos }, right: { map: pos } }\n')],
    ['a field of another type', girardOk(full + seq + 'steps: 1\n')],
  ])('DefinitionError: %s', (_name, text) => {
    expect(() => use(text)).toThrow(DefinitionError);
  });

  it.each([
    ['descent without fold', `${head}id: bad\ntype: descent\nsteps: 1\n`],
    ['descent with a field of maps', `${head}id: bad\ntype: descent\nfold: { empty: negate }\nsteps: 1\nmaps: [a]\n`],
    ['descent with an unknown logic', `${head}id: bad\ntype: descent\nfold: { empty: negate }\nsteps: 1\nto: nope\n`],
    ['correlate with a fold', `${head}id: bad\ntype: correlate\nfold: { empty: negate }\n`],
  ])('DefinitionError: %s', (_name, text) => {
    expect(() => use(text)).toThrow(DefinitionError);
  });

  it('the schema rejects what it can see', () => {
    expect(() => parseDefinitions(`${head}id: a\ntype: magic\n`)).toThrow(LoadError);
    expect(() => parseDefinitions(`${head}id: a\ntype: descent\nfold: { empty: sometimes }\nsteps: 1\n`)).toThrow(LoadError);
    expect(() => parseDefinitions(`${head}id: a\ntype: descent\nfold: { empty: negate }\nsteps: 0\n`)).toThrow(LoadError);
    expect(() => parseDefinitions(`${head}id: a\ntype: descent\nfold: { empty: negate }\nsteps: many\n`)).toThrow(LoadError);
    expect(() => parseDefinitions(`${head}id: a\ntype: correlate\nextra: 1\n`)).toThrow(LoadError);
    expect(() => parseDefinitions(`${head}type: correlate\n`)).toThrow(LoadError);
    expect(() => parseDefinitions(`${head}id: a\ntype: descent\nfold: { empty: negate }\nsteps: full\n`)).not.toThrow();
  });

  it('terms: the grammar of images', () => {
    expect(parseTerm('with(whynot(pos#0), neg#1)')).toEqual({
      t: 'op',
      op: 'with',
      args: [
        { t: 'op', op: 'whynot', args: [{ t: 'map', map: 'pos', i: 0 }] },
        { t: 'map', map: 'neg', i: 1 },
      ],
    });
    expect(parseTerm('#0')).toEqual({ t: 'arg', i: 0 });
    expect(parseTerm('top')).toEqual({ t: 'const', id: 'top' });
    for (const bad of ['', 'f(', 'f(#)', 'f(a,)', 'f(a) b', '#x']) {
      expect(() => parseTerm(bad), bad).toThrow(TranslateError);
    }
  });

  it('applying a translation outside its domain is a TranslateError', () => {
    const girard = reg.translation('girard-lk-cll');
    expect(() => applyTranslation(girard.spec, two('multiset', [atom('p')], [app('top')]), girard.target)).toThrow(TranslateError);
    expect(() => applyTranslation(girard.spec, two('multiset', [atom('p')], [atom('p')]))).toThrow(TranslateError);
  });
});

describe('bridges', () => {
  it('lk and g3c-omega declare theirs; the others have none', () => {
    expect(reg.logic('lk').bridges.map((b) => [b.translation, b.target])).toEqual([['girard-lk-cll', 'cll']]);
    expect(reg.logic('g3c-omega').bridges.map((b) => [b.translation, b.target])).toEqual([['lower-ctl22', 'g3cp']]);
    expect(reg.logic('cll').bridges).toEqual([]);
    expect(reg.logic('lj').bridges).toEqual([]); // not inherited through extends
    expect(() => bridgeImage(reg, 'cll', 0, two('multiset', [], []))).toThrow(DefinitionError);
  });

  const withBridge = (b: string): string =>
    `${head.replace('translation', 'logic')}id: bad-logic\nextends: lk\nbridges:\n  - ${b}\n`;
  it.each([
    ['unknown translation', '{ translation: nope, target: cll }'],
    ['unknown target', '{ translation: girard-lk-cll, target: nope }'],
    ['target other than the one of the translation', '{ translation: girard-lk-cll, target: g3cp }'],
  ])('DefinitionError: %s', (_name, b) => {
    expect(() => registryFromTexts({ ...base, 'extra.yaml': withBridge(b) }).logic('bad-logic')).toThrow(DefinitionError);
  });

  it('a translation out of another logic is refused when the bridge is used', () => {
    const text = withBridge('{ translation: girard-lk-cll, target: cll }').replace('extends: lk', 'extends: g3cp');
    const r = registryFromTexts({ ...base, 'extra.yaml': text });
    expect(r.logic('bad-logic').bridges.length).toBe(1);
    expect(() => bridgeImage(r, 'bad-logic', 0, two('multiset', [atom('p')], [atom('p')]))).toThrow(DefinitionError);
  });
});
