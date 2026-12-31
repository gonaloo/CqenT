// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// @vitest-environment jsdom

// The interface: attribution, languages, the table «¿en qué lógicas vale?», the interactive
// prover with its three honest states, export, the switch editor and the YAML editor.

import { fireEvent, waitFor } from '@testing-library/react';
import { describe, expect, it } from 'vitest';
import { AUTHOR, ATTRIBUTION, LOGO } from '../../ui/attribution';
import { renderApp, screen, within } from './helpers';

const rowOf = (logic: string, kind: string): HTMLElement | null =>
  document.querySelector<HTMLElement>(`tr.where-row[data-logic="${logic}"][data-kind="${kind}"]`);

async function openPage(user: ReturnType<typeof renderApp>['user'], name: RegExp) {
  await user.click(screen.getByRole('button', { name }));
}

describe('attribution (CLAUDE.md rule 1)', () => {
  it('the author constant is the one of the notice', () => {
    expect(AUTHOR).toBe('Gonzalo Pablo Figueroa De la Fuente');
    expect(ATTRIBUTION).toBe(`CqenT — creado originalmente por ${AUTHOR}`);
  });

  for (const lang of ['es', 'en'] as const) {
    it(`the About window shows the logo and the notice (${lang})`, async () => {
      const { user } = renderApp(lang);
      await user.click(screen.getByRole('button', { name: lang === 'es' ? 'Acerca de' : 'About' }));
      const dialog = screen.getByRole('dialog');
      expect(dialog.textContent).toContain('Cqen⊢');
      expect(dialog.textContent).toContain(LOGO);
      expect(within(dialog).getByTestId('attribution').textContent).toBe(
        'CqenT — creado originalmente por Gonzalo Pablo Figueroa De la Fuente',
      );
      expect(dialog.textContent).toContain('GPL-3.0-or-later');
    });
  }

  it('the notice is also in the footer and the About button is always in the header', () => {
    renderApp('es');
    expect(screen.getByTestId('footer-attribution').textContent).toContain(
      'CqenT — creado originalmente por',
    );
    expect(screen.getByRole('button', { name: 'Acerca de' })).toBeTruthy();
  });

  it('the bibliography can be opened from the About window', async () => {
    const { user } = renderApp('es');
    await user.click(screen.getByRole('button', { name: 'Acerca de' }));
    await user.click(screen.getByRole('button', { name: 'Bibliografía' }));
    expect(document.querySelector('pre.bibliography')?.textContent?.length ?? 0).toBeGreaterThan(
      100,
    );
  });
});

describe('languages', () => {
  it('switches between Spanish and English', async () => {
    const { user } = renderApp('es');
    expect(screen.getByRole('button', { name: 'Demostrador' })).toBeTruthy();
    await user.click(screen.getByRole('button', { name: 'EN' }));
    expect(screen.getByRole('button', { name: 'Prover' })).toBeTruthy();
    expect(screen.getByRole('button', { name: 'Where is it valid?' })).toBeTruthy();
    await user.click(screen.getByRole('button', { name: 'ES' }));
    expect(screen.getByRole('button', { name: 'Demostrador' })).toBeTruthy();
  });
});

describe('the table «¿en qué lógicas vale?»', () => {
  it('p ⇒ p: ST valid and TS invalid, by semantics', async () => {
    const { user } = renderApp('es');
    await openPage(user, /¿En qué lógicas vale\?/);
    await user.type(screen.getByRole('textbox', { name: 'Inferencia o metainferencia' }), 'p ⇒ p');
    await user.click(screen.getByRole('button', { name: 'Calcular' }));
    await waitFor(() => expect(rowOf('kleene-basic:st', 'semantic')).not.toBeNull());
    expect(rowOf('kleene-basic:st', 'semantic')?.dataset['status']).toBe('valid');
    expect(rowOf('kleene-basic:ts', 'semantic')?.dataset['status']).toBe('invalid');
    expect(rowOf('lk', 'calculus')?.dataset['status']).toBe('derivable');
    expect(rowOf('s-plus-ts', 'calculus')?.dataset['status']).toBe('not-derivable');
  });

  it('shows the counter-model of an invalid cell and marks refute-only readings', async () => {
    const { user } = renderApp('es');
    await openPage(user, /¿En qué lógicas vale\?/);
    await user.type(screen.getByRole('textbox', { name: 'Inferencia o metainferencia' }), 'p ⇒ q');
    await user.click(screen.getByRole('button', { name: 'Calcular' }));
    await waitFor(() => expect(rowOf('la', 'semantic')).not.toBeNull());
    const la = rowOf('la', 'semantic') as HTMLElement;
    expect(la.dataset['status']).toBe('invalid');
    await user.click(within(la).getByRole('button'));
    const details = document.querySelector('.details-row');
    expect(details?.textContent).toContain('Valuación');
    expect(details?.textContent).toContain('solo refuta');
  });

  it('«fuera del lenguaje» is not «inválido»', async () => {
    const { user } = renderApp('es');
    await openPage(user, /¿En qué lógicas vale\?/);
    // the language of the input: LL
    await user.selectOptions(
      screen.getByRole('combobox', { name: 'Lenguaje de la entrada' }),
      'll',
    );
    await user.type(
      screen.getByRole('textbox', { name: 'Inferencia o metainferencia' }),
      'p ⊗ q ⇒ p ⊗ q',
    );
    await user.click(screen.getByRole('button', { name: 'Calcular' }));
    await waitFor(() => expect(rowOf('lk', 'calculus')).not.toBeNull());
    expect(rowOf('lk', 'calculus')?.dataset['status']).toBe('out-of-language');
    expect(rowOf('ll', 'calculus')?.dataset['status']).toBe('derivable');
    await user.click(within(rowOf('lk', 'calculus') as HTMLElement).getByRole('button'));
    expect(document.querySelector('.details-row')?.textContent).toContain('⊗');
  });

  it('hybrid rows carry the D16 note, translated', async () => {
    const { user } = renderApp('en');
    await openPage(user, /Where is it valid\?/);
    await user.type(
      screen.getByRole('textbox', { name: 'Inference or metainference' }),
      '[[p ⇒ q] ⇒₁ [[p ⇒ q]',
    );
    await user.click(screen.getByRole('button', { name: 'Compute' }));
    await waitFor(() => expect(rowOf('kleene-mixed:tsw/st', 'semantic')).not.toBeNull());
    const row = rowOf('kleene-mixed:tsw/st', 'semantic') as HTMLElement;
    expect(row.querySelector('.d16-mark')).not.toBeNull();
    expect(document.body.textContent).toContain('Hybrid logic');
  });
});

describe('the prover', () => {
  async function startGoal(user: ReturnType<typeof renderApp>['user'], goal: string) {
    await user.type(screen.getByRole('textbox', { name: 'Objetivo' }), goal);
    await user.click(screen.getByRole('button', { name: 'Comenzar' }));
  }
  const pick = async (user: ReturnType<typeof renderApp>['user'], slot: string, i = 0) => {
    const btns = document.querySelectorAll<HTMLElement>(
      `.pt-goal.open button.formula[data-slot="${slot}"]`,
    );
    await user.click(btns[i] as HTMLElement);
  };
  const rule = async (user: ReturnType<typeof renderApp>['user'], id: string) => {
    await user.click(
      document.querySelector(`button.rule-option[data-rule="${id}"]`) as HTMLElement,
    );
  };

  it('completes ⇒ p ∨ ¬p in LK by clicking and shows the kernel badge', async () => {
    const { user } = renderApp('es');
    await startGoal(user, '⇒ p ∨ ¬p');
    expect(screen.queryByText('Prueba verificada por el núcleo')).toBeNull();
    await pick(user, 'right');
    await rule(user, 'CR');
    await pick(user, 'right', 0);
    await rule(user, 'or_R2');
    await pick(user, 'right', 0);
    await rule(user, 'neg_R');
    await pick(user, 'right', 0);
    await rule(user, 'or_R1');
    expect(screen.queryByText('Prueba verificada por el núcleo')).toBeNull();
    await user.click(screen.getByRole('button', { name: 'Ver todas las reglas del objetivo' }));
    await rule(user, 'id');
    expect(screen.getByText('Prueba verificada por el núcleo')).toBeTruthy();
    // export: LaTeX in both styles and JSON
    await user.click(screen.getByRole('button', { name: 'LaTeX (bussproofs)' }));
    const tex = (screen.getByRole('textbox', { name: 'LaTeX (bussproofs)' }) as HTMLTextAreaElement)
      .value;
    expect(tex).toContain('\\begin{prooftree}');
    expect(tex).toContain('\\usepackage{bussproofs}');
    await user.click(screen.getByRole('button', { name: 'LaTeX (ebproof)' }));
    expect(
      (screen.getByRole('textbox', { name: 'LaTeX (ebproof)' }) as HTMLTextAreaElement).value,
    ).toContain('\\infer');
    await user.click(screen.getByRole('button', { name: 'JSON' }));
    const json = (screen.getByRole('textbox', { name: 'JSON' }) as HTMLTextAreaElement).value;
    expect(JSON.parse(json)).toMatchObject({ cqent: 1, kind: 'proof', logic: 'lk' });
  });

  it('undo takes a step back', async () => {
    const { user } = renderApp('es');
    await startGoal(user, 'p ∧ q ⇒ p');
    await pick(user, 'left');
    await rule(user, 'and_L1');
    expect(document.querySelectorAll('.pt-goal').length).toBe(2);
    await user.click(screen.getByRole('button', { name: 'Deshacer' }));
    expect(document.querySelectorAll('.pt-goal').length).toBe(1);
  });

  it('asks for the cut formula when the rule leaves it unbound', async () => {
    const { user } = renderApp('es');
    await startGoal(user, 'p ⇒ p');
    await user.click(screen.getByRole('button', { name: 'Ver todas las reglas del objetivo' }));
    await rule(user, 'cut_split');
    await user.type(screen.getByRole('textbox', { name: 'A' }), 'p');
    await user.click(screen.getByRole('button', { name: 'Aplicar' }));
    expect(document.querySelectorAll('.pt-goal.open').length).toBe(2);
  });

  it('search fills the tree with a proof that the kernel replays', async () => {
    const { user } = renderApp('es');
    await startGoal(user, 'p ∧ q ⇒ q ∧ p');
    await user.click(screen.getByRole('button', { name: 'Buscar prueba' }));
    await waitFor(() => expect(screen.getByText('Prueba verificada por el núcleo')).toBeTruthy());
  });

  it('shows the semantic verdict apart from the proof state', async () => {
    const { user } = renderApp('es');
    await startGoal(user, 'p ⇒ q');
    expect(document.querySelector('[data-semantic="invalid"]')?.textContent).toContain(
      'Contramodelo',
    );
    expect(screen.queryByText('Prueba verificada por el núcleo')).toBeNull();
  });

  it('«No derivable» comes with its origin', async () => {
    const { user } = renderApp('es');
    await startGoal(user, '⇒ p');
    await user.click(screen.getByRole('button', { name: 'Buscar prueba' }));
    await waitFor(() =>
      expect(document.querySelector('[data-state="not-derivable"]')).not.toBeNull(),
    );
    const box = document.querySelector('[data-state="not-derivable"]') as HTMLElement;
    expect(box.textContent).toContain('No derivable');
    expect(box.textContent).toContain('equivalencia con g3cp');
    expect(box.textContent).toContain('NvP01');
  });

  it('«Desconocido» shows why, is not styled as negative and is never «No derivable»', async () => {
    const { user } = renderApp('es');
    await user.selectOptions(screen.getByRole('combobox', { name: 'Lógica' }), 'st-3sk');
    await startGoal(user, 'p ⇒ q');
    await user.click(screen.getByRole('button', { name: 'Buscar prueba' }));
    await waitFor(() => expect(document.querySelector('[data-state="unknown"]')).not.toBeNull());
    const box = document.querySelector('[data-state="unknown"]') as HTMLElement;
    expect(box.textContent).toContain('Desconocido (límite de búsqueda)');
    expect(box.textContent).toContain('teorema de completitud');
    expect(box.textContent).toContain('R12');
    expect(box.querySelector('[data-reason="no-completeness-theorem"]')).not.toBeNull();
    expect(box.className).toContain('notice-unknown');
    expect(box.className).not.toContain('negative');
    expect(document.querySelector('[data-state="not-derivable"]')).toBeNull();
  });

  it('an empty goal «⇒» in a labelled calculus is built as an empty labelled sequent', async () => {
    const { user } = renderApp('es');
    await user.selectOptions(screen.getByRole('combobox', { name: 'Lógica' }), 'g3sk');
    await startGoal(user, '⇒');
    expect(document.querySelector('.pt-goal')).not.toBeNull();
    expect(document.querySelector('[role="alert"]')).toBeNull();
  });

  it('a goal of the wrong format is reported, not crashed on', async () => {
    const { user } = renderApp('es');
    await user.selectOptions(screen.getByRole('combobox', { name: 'Lógica' }), 'cll');
    await startGoal(user, 'p ⇒ p');
    expect(screen.getByRole('alert').textContent).toContain('formato');
  });

  it('imports a JSON proof only through the kernel', async () => {
    const { user } = renderApp('es');
    await startGoal(user, 'p ⇒ p');
    await user.click(screen.getByRole('button', { name: 'Ver todas las reglas del objetivo' }));
    await rule(user, 'id');
    await user.click(screen.getByRole('button', { name: 'JSON' }));
    const json = (screen.getByRole('textbox', { name: 'JSON' }) as HTMLTextAreaElement).value;
    // tampered: the kernel rejects it
    const bad = JSON.stringify({
      ...JSON.parse(json),
      proof: { ...JSON.parse(json).proof, rule: 'cut_split' },
    });
    await user.click(screen.getByText('Importar JSON'));
    const area = screen.getAllByRole('textbox', {
      name: 'Importar JSON',
    })[0] as HTMLTextAreaElement;
    fireEvent.change(area, { target: { value: bad } });
    await user.click(screen.getByRole('button', { name: 'Importar' }));
    expect(document.querySelector('.import-panel [role="alert"]')).not.toBeNull();
    fireEvent.change(area, { target: { value: json } });
    await user.click(screen.getByRole('button', { name: 'Importar' }));
    expect(document.querySelector('.import-panel [role="alert"]')).toBeNull();
    expect(screen.getByText('Prueba verificada por el núcleo')).toBeTruthy();
  });
});

describe('the switch editor', () => {
  it('recognizes LK without Cut as ST', async () => {
    const { user } = renderApp('es');
    await openPage(user, /^Interruptores$/);
    await user.selectOptions(screen.getByRole('combobox', { name: 'Cut' }), 'off');
    expect(screen.getByTestId('recognized').textContent).toContain('ST (LK sin Cut)');
  });

  it('lets the user try sequents in the assembled logic', async () => {
    const { user } = renderApp('es');
    await openPage(user, /^Interruptores$/);
    await user.click(screen.getByRole('button', { name: 'Probar secuentes' }));
    const panel = document.querySelector('.switches .prover') as HTMLElement;
    expect(panel.dataset['logic']).toBe('custom-switches');
  });
});

describe('the YAML editor', () => {
  it('registers a definition and offers it in the selector', async () => {
    const { user } = renderApp('es');
    await openPage(user, /^Editor YAML$/);
    await user.click(screen.getByRole('button', { name: 'Validar' }));
    expect(screen.getByRole('status').textContent).toContain('mi-logica');
    await user.click(screen.getByRole('button', { name: 'Registrar en la sesión' }));
    await openPage(user, /^Demostrador$/);
    const select = screen.getByRole('combobox', { name: 'Lógica' }) as HTMLSelectElement;
    expect([...select.options].map((o) => o.value)).toContain('mi-logica');
  });

  it('shows readable errors for an invalid definition', async () => {
    const { user } = renderApp('es');
    await openPage(user, /^Editor YAML$/);
    const area = screen.getByRole('textbox', { name: 'Definición YAML' });
    fireEvent.change(area, { target: { value: 'cqent: 1\nkind: logic\nid: x\nbogus: 1\n' } });
    await user.click(screen.getByRole('button', { name: 'Validar' }));
    expect(screen.getByRole('alert').textContent).toContain('bogus');
  });
});

describe('known limitations link', () => {
  for (const lang of ['es', 'en'] as const) {
    it(`About shows the limitations link and the attribution stays intact (${lang})`, async () => {
      const { user } = renderApp(lang);
      await user.click(screen.getByRole('button', { name: lang === 'es' ? 'Acerca de' : 'About' }));
      expect(screen.getByTestId('attribution').textContent).toContain(
        'CqenT — creado originalmente por',
      );
      const name = lang === 'es' ? 'Limitaciones conocidas' : 'Known limitations';
      await user.click(screen.getByRole('button', { name }));
      expect(document.querySelector('pre.limitations')?.textContent ?? '').toContain(
        lang === 'es' ? 'Para v1.2 o después' : 'For v1.2 or later',
      );
      expect(screen.getByTestId('attribution').textContent).toContain(
        'Gonzalo Pablo Figueroa De la Fuente',
      );
    });
  }
});
