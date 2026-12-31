// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// @vitest-environment jsdom

// Quantifier rules applied by hand in the Demostrador: they ask for a term (L∀) or a new variable
// (R∀), and the kernel judges the step [NvP01 p. 67].

import { fireEvent, screen } from '@testing-library/react';
import { describe, expect, it } from 'vitest';
import { renderApp } from './helpers';

async function open(goal: string) {
  const { user } = renderApp('es');
  await user.selectOptions(screen.getByRole('combobox', { name: 'Lógica' }), 'fo-g3c');
  fireEvent.change(screen.getByRole('textbox', { name: 'Objetivo' }), {
    target: { value: goal },
  });
  await user.click(screen.getByRole('button', { name: 'Comenzar' }));
  await user.click(screen.getByRole('button', { name: /Ver todas las reglas/ }));
  const rule = async (id: string, field: string, value: string) => {
    await user.click(document.querySelector(`[data-rule="${id}"]`) as HTMLElement);
    const input = screen.getByRole('textbox', { name: field });
    await user.clear(input);
    await user.type(input, value);
    await user.click(screen.getByRole('button', { name: 'Aplicar' }));
  };
  return { user, rule };
}

describe('quantifier rules by hand', () => {
  it('L∀ asks for a term and the step is applied', async () => {
    const { rule } = await open('∀x P(x) ⇒ P(a)');
    await rule('forall_L', 't (término)', 'a');
    expect(document.querySelector('.count')?.textContent).toContain('1');
    expect(screen.queryByRole('alert')).toBeNull();
  });

  it('R∀ asks for a new variable: a free one is rejected, a fresh one passes', async () => {
    const { rule } = await open('P(y) ⇒ ∀x P(x)');
    await rule('forall_R', 'y (variable nueva)', 'y');
    expect(screen.getByRole('alert')).toBeTruthy();
    await rule('forall_R', 'y (variable nueva)', 'z');
    expect(document.querySelector('.tree-scroll')?.textContent).toContain('P(z)');
  });
});
