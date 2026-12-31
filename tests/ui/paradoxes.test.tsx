// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// @vitest-environment jsdom

// The tab «Paradojas» (P3.2): the systems of sentences of the library (tagged `sentence-system`),
// the method, the values of the parameters, the result of `analyseSentences` and the labels with
// their definition and source. Sources of the facts: Kripke 1975 (pp. 706-711), RRM13 (Defs. 3-4),
// GB93 (OCR) 5D.15 and 5D.20, and decisions R5(1)-(3) and R8 of docs/plan-v1.1.md.

import { beforeEach, describe, expect, it } from 'vitest';
import { analyseSentences } from '../../core/definitions/sentences';
import { DefinitionError } from '../../core/definitions/types';
import type { SchemeResult } from '../../core/definitions/sentences';
import { classifyNames, showValuation } from '../../core/semantics/sentences';
import type { Valuation } from '../../core/semantics/sentences';
import { DICTIONARIES } from '../../ui/i18n';
import { isSentenceSystem, sentenceSystemDocs } from '../../ui/lib/paradoxes';
import { reg } from '../helpers/registry';
import { renderApp, screen, within } from './helpers';

type User = ReturnType<typeof renderApp>['user'];

beforeEach(() => localStorage.clear());

const page = (): HTMLElement => document.querySelector('.paradoxes-page') as HTMLElement;

async function open(user: User): Promise<void> {
  await user.click(screen.getByRole('button', { name: 'Paradojas' }));
}
async function pick(user: User, system: string, method: string): Promise<void> {
  await user.selectOptions(within(page()).getByRole('combobox', { name: 'Sistema' }), system);
  await user.selectOptions(within(page()).getByRole('combobox', { name: 'Método' }), method);
}
const q = (sel: string): HTMLElement | null => page().querySelector<HTMLElement>(sel);

const keys = (vs: readonly Valuation[]): string[] => vs.map(showValuation).sort();
const shownKeys = (el: Element | null): string[] =>
  (el?.getAttribute('data-valuations') ?? '')
    .split(',')
    .filter((x) => x !== '')
    .sort();

const direct = (system: string, method: string, values: Record<string, 0 | 1> = {}): SchemeResult =>
  analyseSentences(reg.sentenceSystem(system, values), reg.truthScheme(method));

describe('the tagged tables', () => {
  it('the 17 tables of sentence-systems.yaml carry the tag, and only those', () => {
    const tagged = reg
      .namesDocs()
      .filter(isSentenceSystem)
      .map((d) => d.id);
    expect(tagged).toHaveLength(17);
    expect(tagged).toContain('gb-star-gap');
    expect(tagged).not.toContain('curry');
    expect(tagged).not.toContain('liar');
  });

  it('the tab also offers the untagged tables the core reads as systems (Annex R8.1)', () => {
    const ids = sentenceSystemDocs(reg).map((d) => d.id);
    expect(
      ids.slice(0, 17).every((id) =>
        reg
          .namesDocs()
          .find((d) => d.id === id)
          ?.tags?.includes('sentence-system'),
      ),
    ).toBe(true);
    expect(ids).toContain('liar');
    expect(ids).toContain('truth-teller');
  });

  it('the tab lists the tagged systems and every method of the library', async () => {
    const { user } = renderApp();
    await open(user);
    const sys = within(page()).getByRole('combobox', { name: 'Sistema' });
    const meth = within(page()).getByRole('combobox', { name: 'Método' });
    expect(sys.querySelectorAll('option')).toHaveLength(sentenceSystemDocs(reg).length);
    expect(meth.querySelectorAll('option')).toHaveLength(reg.truthSchemes().length);
  });

  it('the names panel hides them but keeps the other tables (R8.1)', async () => {
    const { user } = renderApp();
    await user.selectOptions(screen.getByRole('combobox', { name: 'Lógica' }), 'st-t');
    const panel = [...document.querySelectorAll<HTMLElement>('.names-panel')].find(
      (e) => e.closest('[hidden]') === null,
    ) as HTMLElement;
    const options = [
      ...within(panel)
        .getByRole('combobox', { name: 'Tabla de la biblioteca' })
        .querySelectorAll('option'),
    ].map((o) => o.getAttribute('value'));
    expect(options).toContain('curry');
    expect(options).not.toContain('truth-teller-pair');
    expect(options).not.toContain('gb-star-gap');
  });
});

describe('the labels', () => {
  it('the liar with its excluded middle is paradoxical under strong Kleene (Kri75 p. 708)', async () => {
    const { user } = renderApp();
    await open(user);
    await pick(user, 'liar-excluded-middle', 'acceptable');
    expect(q('[data-acceptable-kind]')?.getAttribute('data-acceptable-kind')).toBe('paradoxical');
    expect(q('[data-system-kind]')?.getAttribute('data-system-kind')).toBe('paradoxical');
    expect(q('tr[data-name="l"]')?.getAttribute('data-paradoxical')).toBe('true');
    expect(q('tr[data-name="l"]')?.getAttribute('data-grounded')).toBe('false');
  });

  it('a pair of truth-tellers is hypodoxical (RRM13 Defs. 3-4)', async () => {
    const { user } = renderApp();
    await open(user);
    await pick(user, 'truth-teller-pair', 'acceptable');
    expect(q('[data-acceptable-kind]')?.getAttribute('data-acceptable-kind')).toBe('hypodoxical');
    expect(q('[data-system-kind]')?.getAttribute('data-system-kind')).toBe('hypodoxical');
    expect(q('[data-valuations]')?.getAttribute('data-valuations')).toBe('00,11');
  });

  it('every label has its definition and its source', async () => {
    const { user } = renderApp();
    await open(user);
    const defs = [...page().querySelectorAll<HTMLElement>('[data-definition]')];
    expect(defs.map((d) => d.getAttribute('data-definition'))).toEqual([
      'grounded',
      'paradoxical',
      'truth-teller',
      'hypodoxical',
      'determined',
      'acceptable-paradoxical',
      'revision',
    ]);
    for (const d of defs) {
      const text = d.querySelector('dd')?.textContent ?? '';
      expect(text.length).toBeGreaterThan(40);
      expect(text).toMatch(/\((Kripke 1975, p\. \d+|GB93 \(OCR\), [^)]+|RRM13, Defs\. 3-4[^)]*)\)/);
    }
  });
});

describe('exactness (R5, R8.4)', () => {
  it('S* is an approximation and S# is exact on the gap system (GB93 5D.20, derived)', async () => {
    const { user } = renderApp();
    await open(user);
    await pick(user, 'gb-star-gap', 'revision-star');
    expect(q('[data-exactness]')?.getAttribute('data-exactness')).toBe('star');
    expect(q('[data-exactness-note]')?.textContent).toContain(
      'aproximación finita, segura para refutar, completitud no probada',
    );
    expect(shownKeys(q('[data-valuation-list="hypotheses"] [data-valuations]'))).toEqual([
      '00',
      '01',
      '10',
      '11',
    ]);
    await pick(user, 'gb-star-gap', 'revision-sharp');
    expect(q('[data-exactness]')?.getAttribute('data-exactness')).toBe('exact');
    expect(q('[data-exactness-note]')?.textContent).toContain('exacto');
    expect(q('[data-exactness-note]')?.textContent).not.toContain('aproximación');
    expect(shownKeys(q('[data-valuation-list="hypotheses"] [data-valuations]'))).toEqual([
      '01',
      '10',
    ]);
  });

  it('the variants (b) and (c) of Kripke are relative to the system, (a) is exact', async () => {
    const { user } = renderApp();
    await open(user);
    for (const m of ['supervaluation-b', 'supervaluation-c']) {
      await pick(user, 'kripke-12', m);
      expect(q('[data-exactness]')?.getAttribute('data-exactness')).toBe('relative');
      expect(q('[data-exactness-note]')?.textContent).toContain('relativa al sistema, no exacta');
    }
    await pick(user, 'kripke-12', 'supervaluation-a');
    expect(q('[data-exactness]')?.getAttribute('data-exactness')).toBe('exact');
  });

  it('a variant that needs neg_of on a system without it is an error in words, and the tab survives', async () => {
    const { user } = renderApp();
    await open(user);
    await pick(user, 'truth-teller-pair', 'supervaluation-b');
    expect(q('[data-paradox-error]')?.textContent).toContain('neg_of');
    await pick(user, 'truth-teller-pair', 'acceptable');
    expect(q('[data-paradox-error]')).toBeNull();
    expect(q('[data-valuations]')).not.toBeNull();
  });
});

describe('the parameters', () => {
  it('a parameter without a value is a readable error, and with a value gives the result', async () => {
    const { user } = renderApp();
    await open(user);
    await pick(user, 'gb-5a3', 'acceptable');
    expect(q('[data-paradox-error]')?.textContent).toContain('Falta el valor del parámetro P');
    await user.selectOptions(within(page()).getByRole('combobox', { name: 'Parámetro P' }), '1');
    expect(q('[data-paradox-error]')).toBeNull();
    const expected = direct('gb-5a3', 'acceptable', { P: 1 });
    if (expected.method !== 'acceptable') throw new Error('unexpected');
    expect(shownKeys(q('[data-valuations]'))).toEqual(keys(expected.assignments));
  });
});

describe('the interface is the core', () => {
  const LISTS: Record<string, (r: SchemeResult) => readonly Valuation[][]> = {
    acceptable: (r) => (r.method === 'acceptable' ? [[...r.assignments]] : []),
    'kripke-least': (r) => (r.method === 'kripke-least' ? [[r.valuation]] : []),
    'kripke-all': (r) => (r.method === 'kripke-all' ? [[...r.fixedPoints]] : []),
    'kripke-maximal': (r) => (r.method === 'kripke-maximal' ? [[...r.maximal]] : []),
    'kripke-intrinsic': (r) =>
      r.method === 'kripke-intrinsic' ? [[...r.intrinsic], [r.greatest]] : [],
    supervaluation: (r) => (r.method === 'supervaluation' ? [[r.least], [...r.fixedPoints]] : []),
    revision: (r) =>
      r.method === 'revision-n' || r.method === 'revision-sharp' || r.method === 'revision-star'
        ? [[...r.hypotheses]]
        : [],
  };

  it('agrees with analyseSentences on 4 systems and every method', async () => {
    const { user } = renderApp();
    await open(user);
    for (const system of ['cycle-4', 'kripke-12', 'gb-5d16', 'gb-star-gap']) {
      const sys = reg.sentenceSystem(system);
      for (const scheme of reg.truthSchemes()) {
        await pick(user, system, scheme.id);
        let r: SchemeResult;
        try {
          r = direct(system, scheme.id);
        } catch (e) {
          // the core refuses (a variant without `neg_of`): the tab says so and shows no result
          expect(e).toBeInstanceOf(DefinitionError);
          expect(q('[data-paradox-error]'), `${system} / ${scheme.id}`).not.toBeNull();
          expect(q('.paradox-result')).toBeNull();
          continue;
        }
        expect(q('[data-paradox-error]')).toBeNull();
        const kinds = scheme.method.startsWith('revision') ? 'revision' : scheme.method;
        const expected = LISTS[kinds]?.(r) ?? [];
        const shown = [...page().querySelectorAll('.paradox-result [data-valuations]')].map(
          shownKeys,
        );
        // a list with no element has no `data-valuations`: compare only the lists that are shown
        expect(shown, `${system} / ${scheme.id}`).toEqual(
          expected.filter((l) => l.length > 0).map(keys),
        );
        expect(q('.paradox-result')?.getAttribute('data-method')).toBe(r.method);
      }
      // the labels are classifyNames
      const labels = classifyNames(sys);
      for (const n of sys.names) {
        const row = q(`.paradox-labels tr[data-name="${n}"]`);
        const l = labels.names.get(n);
        expect(row?.getAttribute('data-grounded')).toBe(String(l?.grounded));
        expect(row?.getAttribute('data-paradoxical')).toBe(String(l?.paradoxical));
        expect(row?.getAttribute('data-truth-teller')).toBe(String(l?.truthTeller));
      }
      expect(q('[data-system-kind]')?.getAttribute('data-system-kind')).toBe(labels.acceptable);
    }
  }, 60_000);

  it("the revision classification of S# is the core's on the Curry sentence of the sheet", async () => {
    const { user } = renderApp();
    await open(user);
    await pick(user, 'gb-5d16', 'revision-sharp');
    const r = direct('gb-5d16', 'revision-sharp');
    if (r.method !== 'revision-sharp') throw new Error('unexpected');
    for (const [n, l] of r.classification) {
      expect(
        q(`[data-revision-classification] tr[data-name="${n}"]`)?.getAttribute(
          'data-revision-label',
        ),
      ).toBe(l.kind);
    }
  });
});

describe('the texts', () => {
  it('es and en have the same paradox keys', () => {
    const keys = (l: 'es' | 'en') =>
      Object.keys(DICTIONARIES[l])
        .filter((k) => k.startsWith('paradox.') || k === 'nav.paradoxes')
        .sort();
    expect(keys('es')).toEqual(keys('en'));
    expect(keys('es').length).toBeGreaterThan(60);
  });

  it('the English interface speaks English', async () => {
    const { user } = renderApp('en');
    await user.click(screen.getByRole('button', { name: 'Paradoxes' }));
    await user.selectOptions(
      within(page()).getByRole('combobox', { name: 'System' }),
      'gb-star-gap',
    );
    await user.selectOptions(
      within(page()).getByRole('combobox', { name: 'Method' }),
      'revision-star',
    );
    expect(q('[data-exactness-note]')?.textContent).toContain(
      'finite approximation, safe for refuting, completeness not proved',
    );
  });
});
