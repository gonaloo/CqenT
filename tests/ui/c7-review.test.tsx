// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// @vitest-environment jsdom

// C7 (review of the interface): typing hypersequents and struct sequents in the Constructor from
// end to end (R12.1.4), the focus of the keyboard user, the empty states, the warning before an
// enumeration, the sort of a typed goal (R12.1.2), the scope of a rule status (R8.3) and the link to
// the limitations in «Acerca de».

import { waitFor } from '@testing-library/react';
import { beforeEach, describe, expect, it } from 'vitest';
import { renderApp, screen, within } from './helpers';

type User = ReturnType<typeof renderApp>['user'];

const VERIFIED = 'Prueba verificada por el núcleo';

beforeEach(() => localStorage.clear());

async function chooseLogic(user: User, id: string) {
  await user.selectOptions(screen.getByRole('combobox', { name: 'Lógica' }), id);
}

async function openBuilder(user: User, id: string) {
  await user.click(screen.getByRole('button', { name: 'Constructor' }));
  await chooseLogic(user, id);
}

const field = (n: number): HTMLInputElement =>
  screen.getByRole('textbox', { name: `Secuente ${n}` });

async function type(user: User, n: number, text: string) {
  await user.click(field(n));
  await user.keyboard(`${text}{Enter}`);
}

async function rule(user: User, n: number, id: string) {
  await user.selectOptions(screen.getByRole('combobox', { name: `Regla del paso ${n}` }), id);
}

describe('typing the new formats in the Constructor (R12.1.4)', () => {
  it('a hypersequent: identity and external weakening, verified', async () => {
    const { user } = renderApp('es');
    await openBuilder(user, 'hyper-glc');
    await type(user, 1, 'p ⇒ p ‖ q ⇒ r');
    await user.click(screen.getByRole('button', { name: 'Añadir premisa al paso 1' }));
    // the new premise takes the focus
    await waitFor(() => expect(document.activeElement).toBe(field(2)));
    await user.keyboard('p ⇒ p{Enter}');
    await rule(user, 2, 'id');
    await rule(user, 1, 'EW');
    expect(screen.getByText(VERIFIED)).toBeTruthy();
  });

  it('a struct sequent: structural operators are typed and read back', async () => {
    const { user } = renderApp('es');
    await openBuilder(user, 'dk');
    await type(user, 1, '*p ⇒ *p');
    await user.click(screen.getByRole('button', { name: 'Añadir premisa al paso 1' }));
    await type(user, 2, 'p ⇒ p');
    await rule(user, 2, 'id');
    await rule(user, 1, 'dp3:1>2');
    expect(screen.getByText(VERIFIED)).toBeTruthy();
    // the palette offers the operators of the signature, not only «,»
    const structure = [...document.querySelectorAll('.palette-group[data-group="structure"] .palette-item')].map(
      (e) => e.textContent,
    );
    expect(structure).toEqual(['⇒', 'I', '∘', '*', '•']);
  });

  it('removing a step leaves the focus on the step below', async () => {
    const { user } = renderApp('es');
    await openBuilder(user, 'dk');
    await user.click(screen.getByRole('button', { name: 'Añadir premisa al paso 1' }));
    await user.click(screen.getByRole('button', { name: 'Quitar el paso 2 y lo que está sobre él' }));
    await waitFor(() => expect(document.activeElement).toBe(field(1)));
  });
});

describe('empty states, errors and warnings', () => {
  it('the prover gives an example of the format, and a mistyped sort is explained', async () => {
    const { user } = renderApp('es');
    await chooseLogic(user, 'dl-lr');
    const empty = document.querySelector('[data-empty-state="goal"]');
    expect(empty?.textContent).toContain('⇒ p');
    await user.type(screen.getByRole('textbox', { name: 'Objetivo' }), 'p ⇒ q , r');
    await user.click(screen.getByRole('button', { name: 'Comenzar' }));
    expect(screen.getByRole('alert').textContent).toContain('no puede estar en el consecuente');
  });

  it('the table warns about the atoms before anything is computed', async () => {
    const { user } = renderApp('es');
    await user.click(screen.getByRole('button', { name: '¿En qué lógicas vale?' }));
    expect(document.querySelector('[data-empty-state="table"]')).not.toBeNull();
    const input = screen.getByRole('textbox', { name: 'Inferencia o metainferencia' });
    await user.type(input, 'a, b, c, d, e, f, g, h, i, j ⇒ k');
    expect(document.querySelector('[data-warning="atoms"]')?.textContent).toContain('11 átomos');
  });

  it('a rule status says it holds for the instance only', async () => {
    const { user } = renderApp('es');
    await user.click(screen.getAllByText('Ficha de la lógica')[0]!);
    const card = within(document.querySelector<HTMLElement>('[data-card="rule-status"]')!);
    await user.type(card.getByRole('textbox', { name: 'Conclusión' }), 'p ⇒ p');
    await user.click(card.getByRole('button', { name: 'Clasificar' }));
    expect(document.querySelector('[data-rule-scope="instance"]')).not.toBeNull();
  });

  it('«Acerca de» keeps the attribution and links the limitations', async () => {
    const { user } = renderApp('es');
    await user.click(screen.getByRole('button', { name: 'Acerca de' }));
    const about = within(screen.getByRole('dialog'));
    expect(about.getByTestId('attribution').textContent).toContain('Gonzalo Pablo Figueroa De la Fuente');
    await user.click(about.getByRole('button', { name: /[Ll]imitaciones|no cubre/ }));
    expect(document.querySelector('pre.limitations')?.textContent?.length ?? 0).toBeGreaterThan(100);
  });
});
