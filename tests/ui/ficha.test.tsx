// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// @vitest-environment jsdom

// The card of a logic (v1.1 P1.6): sources, scope, what is left out, the sources that were not
// consulted, the cited theorem about derivability, and a link to the errata. Everything comes from the
// data of the logic. The card is the same on every page that has a logic selector, in both languages.

import { readFileSync } from 'node:fs';
import { beforeEach, describe, expect, it } from 'vitest';
import pkg from '../../package.json';
import { ATTRIBUTION, LOGO } from '../../ui/attribution';
import { reg } from '../helpers/registry';
import { renderApp, screen } from './helpers';

type User = ReturnType<typeof renderApp>['user'];

beforeEach(() => localStorage.clear());

async function choose(user: User, id: string, label = 'Lógica') {
  await user.selectOptions(screen.getByRole('combobox', { name: label }), id);
}

const card = (): HTMLElement => document.querySelector('.logic-card') as HTMLElement;
const section = (name: string): HTMLElement | null =>
  card().querySelector<HTMLElement>(`[data-card="${name}"]`);

describe('the version', () => {
  it('is the same everywhere and the About window shows it next to the untouched attribution', async () => {
    const v = pkg.version;
    expect(v).toMatch(/^\d+\.\d+\.\d+$/);
    const tauri = JSON.parse(readFileSync('src-tauri/tauri.conf.json', 'utf8')) as {
      version: string;
    };
    expect(tauri.version).toBe(v);
    expect(
      new RegExp(`^version = "${v.replace(/\./g, '\\.')}"$`, 'm').test(
        readFileSync('src-tauri/Cargo.toml', 'utf8'),
      ),
    ).toBe(true);
    const { user } = renderApp('es');
    await user.click(screen.getByRole('button', { name: 'Acerca de' }));
    const dialog = screen.getByRole('dialog');
    expect(dialog.textContent).toContain(`Versión ${v}`);
    expect(dialog.textContent).toContain(LOGO);
    expect(screen.getByTestId('attribution').textContent).toBe(ATTRIBUTION);
  });
});

describe('the card of a logic', () => {
  it('shows the sources of the definition', async () => {
    const { user } = renderApp('es');
    await choose(user, 'ab-r');
    const sources = section('sources');
    for (const s of reg.logic('ab-r').sources) {
      expect(sources?.textContent).toContain(s.ref);
      expect(sources?.textContent).toContain(s.where);
    }
  });

  it('shows the scope, marks a fragment and lists what is left out', async () => {
    const { user } = renderApp('es');
    await choose(user, 'ab-r');
    const scope = reg.logic('ab-r').scope;
    expect(scope).toBeDefined();
    expect(section('scope')?.textContent).toContain(scope?.es ?? '?');
    expect(card().querySelector('.card-badge')?.getAttribute('data-fragment')).toBe('true');
    const omitted = [...(section('omitted')?.querySelectorAll('li') ?? [])].map(
      (e) => e.textContent,
    );
    expect(omitted).toEqual(scope?.omitted);
    expect(omitted.length).toBeGreaterThan(0);
  });

  it('lists the sources that were not consulted', async () => {
    const { user } = renderApp('es');
    await choose(user, 'ln3');
    const missing = [...(section('missing-sources')?.querySelectorAll('li') ?? [])].map(
      (e) => e.textContent,
    );
    expect(missing).toEqual(['Prijatelj 1996']);
    expect(section('missing-sources')?.textContent).toContain('Fuentes no consultadas');
  });

  it('a scope that is not a fragment says so, and has no list of omissions when there is none', async () => {
    const { user } = renderApp('es');
    await choose(user, 'clnw');
    expect(card().querySelector('.card-badge')?.getAttribute('data-fragment')).toBe('false');
    expect(section('omitted')).toBeNull();
  });

  it('a logic that declares no scope says that, and does not invent one', async () => {
    const { user } = renderApp('es');
    // LK declares no scope in its definition
    expect(reg.logic('lk').scope).toBeUndefined();
    await choose(user, 'lk');
    expect(section('scope')?.textContent).toContain('no declara su alcance');
    expect(card().querySelector('.card-badge')).toBeNull();
  });

  it('shows the cited theorem of a logic with rule_derivability', async () => {
    const { user } = renderApp('es');
    await choose(user, 'lk-c-e');
    const rd = section('rule-derivability');
    expect(rd).not.toBeNull();
    expect(rd?.textContent).toContain('st-lk');
    expect(rd?.textContent).toContain('Thm. 3.3.31');
    expect(rd?.textContent).toContain('local');
    // a logic without one has no such section
    await choose(user, 'lj');
    expect(section('rule-derivability')).toBeNull();
  });

  it('links the errata mentioned by the scope, and shows them in the application', async () => {
    const { user } = renderApp('es');
    await choose(user, 'ab-r');
    const link = section('errata')?.querySelector('button') as HTMLButtonElement;
    expect(link.textContent).toBe('errata-hilbert.md');
    expect(card().querySelector('.errata-text')).toBeNull();
    await user.click(link);
    expect(card().querySelector('.errata-text')?.textContent).toContain('Tro92');
    await user.click(link);
    expect(card().querySelector('.errata-text')).toBeNull();
    // the other logics that point to an erratum
    await choose(user, 'clnw');
    expect(section('errata')?.textContent).toContain('errata-gentzen.md');
    await choose(user, 'lj');
    expect(section('errata')).toBeNull();
  });

  it('the English interface has its own texts and the English scope', async () => {
    const { user } = renderApp('en');
    await choose(user, 'ln3', 'Logic');
    expect(card().textContent).toContain('Logic card');
    expect(section('scope')?.textContent).toContain(reg.logic('ln3').scope?.en ?? '?');
    expect(section('missing-sources')?.textContent).toContain('Sources not consulted');
    expect(section('omitted')?.textContent).toContain('Left out');
  });

  it('the Constructor shows the same card', async () => {
    const { user } = renderApp('es');
    await user.click(screen.getByRole('button', { name: 'Constructor' }));
    await choose(user, 'lk-c-e');
    expect(section('rule-derivability')?.textContent).toContain('st-lk');
  });
});
