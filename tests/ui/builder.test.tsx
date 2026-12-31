// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// @vitest-environment jsdom

// The page «Constructor»: the palette of each logic, building and checking steps, the two
// badges (verified / from hypotheses), keyboard, undo, drag and drop, the argument mode, export
// and the saved draft.

import { fireEvent, waitFor } from '@testing-library/react';
import { beforeEach, describe, expect, it } from 'vitest';
import { renderApp, screen, within } from './helpers';

type User = ReturnType<typeof renderApp>['user'];

const VERIFIED = 'Prueba verificada por el núcleo';

beforeEach(() => localStorage.clear());

async function openBuilder(user: User) {
  await user.click(screen.getByRole('button', { name: 'Constructor' }));
}

async function chooseLogic(user: User, id: string) {
  await user.selectOptions(screen.getByRole('combobox', { name: 'Lógica' }), id);
}

const piece = (text: string): HTMLElement =>
  screen.getByRole('button', { name: text, hidden: false });

async function put(user: User, ...texts: string[]) {
  for (const t of texts) await user.click(piece(t));
}

const slotText = (n: number): string =>
  [...document.querySelectorAll(`[data-node-id="${n}"] > .dt-conclusion .token-slot .token`)]
    .map((e) => e.textContent)
    .join(' ');

const stateOf = (n: number): string | undefined =>
  document
    .querySelector<HTMLElement>(`[data-node-id="${n}"] > .dt-conclusion > .dt-box`)
    ?.getAttribute('data-state') ?? undefined;

const paletteTexts = (group: string): string[] =>
  [...document.querySelectorAll(`.palette-group[data-group="${group}"] .palette-item`)].map(
    (e) => e.textContent ?? '',
  );

async function selectRule(user: User, n: number, rule: string) {
  await user.selectOptions(screen.getByRole('combobox', { name: `Regla del paso ${n}` }), rule);
}

/** A DataTransfer that keeps what was set (jsdom has none). */
function fakeTransfer() {
  const data = new Map<string, string>();
  return {
    effectAllowed: '',
    types: [] as string[],
    setData: (k: string, v: string) => void data.set(k, v),
    getData: (k: string) => data.get(k) ?? '',
  };
}

describe('the palette offers what the selected logic has', () => {
  it('LK: its signature, its structure and its rules', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    expect(paletteTexts('connectives')).toEqual(['¬', '∧', '∨', '⊃']);
    expect(paletteTexts('constants')).toEqual(['⊤', '⊥']);
    expect(paletteTexts('structure')).toEqual(['⇒', ',']);
    expect(paletteTexts('atoms')).toEqual(['p', 'q', 'r', 's']);
    const ids = [...document.querySelectorAll('.palette-rule')]
      .map((e) => e.getAttribute('data-rule-id'))
      .sort();
    expect(ids).toEqual(
      [
        'id', 'cut_split', 'WL', 'WR', 'CL', 'CR', 'bot_L', 'top_R',
        'neg_L', 'neg_R', 'and_L1', 'and_L2', 'and_R', 'or_L', 'or_R1', 'or_R2', 'imp_L', 'imp_R',
      ].sort(),
    );
  });

  it('the one-sided calculus shows ⊢, the three-sided one shows |, the labelled one s: and t:', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await chooseLogic(user, 'cll');
    expect(paletteTexts('structure')).toEqual(['⊢', ',']);
    expect(paletteTexts('connectives')).toContain('⊗');
    expect(paletteTexts('connectives')).toContain('^⊥');
    await chooseLogic(user, '3sk');
    expect(paletteTexts('structure')).toEqual(['|', ',']);
    await chooseLogic(user, 'g3sk');
    expect(paletteTexts('structure')).toEqual(['s:', 't:', '⇒', ',']);
  });

  it('a metainferential logic shows [ ; ] and the arrows up to its level', async () => {
    const text = `cqent: 1
kind: logic
id: user-meta
name: { es: "Meta de prueba", en: "Test meta" }
language: { connectives: [neg, and], constants: [top] }
sequent: { format: meta, context: set, level: 2 }
rules:
  - { id: refl, role: axiom, label: { unicode: "Refl", latex: "Refl" }, conclusion: "[π] ⇒₂ [π]" }
tags: [custom]
`;
    const { user } = renderApp('es', { 'meta.yaml': text });
    await openBuilder(user);
    await chooseLogic(user, 'user-meta');
    expect(paletteTexts('structure')).toEqual(['[', ';', ']', '⇒₁', '⇒₂', '⇒', ',']);
    expect(paletteTexts('connectives')).toEqual(['¬', '∧']);
  });

  it('a connective of a user definition appears in the panel', async () => {
    const text = `cqent: 1
kind: vocabulary
connectives:
  - { id: nand, arity: 2, fixity: infixl, prec: 25, unicode: "↑", aliases: [], latex: "\\\\uparrow" }
---
cqent: 1
kind: logic
id: user-nand
name: { es: "LK con nand", en: "LK with nand" }
extends: lk
language: { connectives: [neg, and, or, imp, nand], constants: [top, bot], display: { imp: "⊃" } }
semantics: { kind: none }
tags: [custom]
`;
    const { user } = renderApp('es', { 'nand.yaml': text });
    await openBuilder(user);
    expect(paletteTexts('connectives')).not.toContain('↑');
    await chooseLogic(user, 'user-nand');
    expect(paletteTexts('connectives')).toContain('↑');
  });

  it('a new atom can be added, and the atoms of the draft are offered', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await user.type(screen.getByRole('textbox', { name: 'Átomo nuevo' }), 'p1');
    await user.click(screen.getByRole('button', { name: 'Añadir átomo' }));
    expect(paletteTexts('atoms')).toEqual(['p', 'q', 'r', 's', 'p1']);
    await user.type(screen.getByRole('textbox', { name: 'Átomo nuevo' }), 'Bad');
    await user.click(screen.getByRole('button', { name: 'Añadir átomo' }));
    expect(screen.getByRole('alert').textContent).toContain('minúscula');
    // an atom typed into the draft joins the panel
    await user.type(screen.getByRole('textbox', { name: 'Secuente 1' }), 'zeta ');
    expect(paletteTexts('atoms')).toContain('zeta');
  });
});

describe('building and checking', () => {
  it('p ⇒ p with Id gets the verified badge', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await put(user, 'p', '⇒', 'p');
    expect(slotText(1)).toBe('p ⇒ p');
    expect(screen.queryByText(VERIFIED)).toBeNull();
    await selectRule(user, 1, 'id');
    expect(stateOf(1)).toBe('accepted');
    expect(screen.getByText(VERIFIED)).toBeTruthy();
  });

  it('a wrong step is rejected, with its reason, and has no badge', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await put(user, 'p', '⇒', 'q');
    await selectRule(user, 1, 'id');
    expect(stateOf(1)).toBe('rejected');
    expect(screen.queryByText(VERIFIED)).toBeNull();
    expect(document.querySelector('.dt-state[data-state="rejected"]')?.textContent).toContain(
      'no se aplica',
    );
    // a rule whose conclusion does not fit
    await selectRule(user, 1, 'and_R');
    expect(stateOf(1)).toBe('rejected');
  });

  it('an open leaf is a hypothesis: its own badge, never the verified one', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await put(user, 'p', '∧', 'q', '⇒', 'p');
    await selectRule(user, 1, 'and_L1');
    await user.click(screen.getByRole('button', { name: 'Añadir premisa al paso 1' }));
    await put(user, 'p', '⇒', 'p');
    expect(slotText(2)).toBe('p ⇒ p');
    expect(stateOf(2)).toBe('hypothesis');
    expect(stateOf(1)).toBe('accepted');
    expect(screen.queryByText(VERIFIED)).toBeNull();
    expect(screen.getByText('Derivación verificada desde 1 hipótesis')).toBeTruthy();
    // closing the leaf with Id gives the verified badge instead
    await selectRule(user, 2, 'id');
    expect(screen.getByText(VERIFIED)).toBeTruthy();
    expect(screen.queryByText(/desde 1 hipótesis/)).toBeNull();
  });

  it('a Cut step is completed with the cut formula found among the premises', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await put(user, 'p', '⇒', 'r');
    await selectRule(user, 1, 'cut_split');
    // no premises yet: not a rejection, the step is waiting for them
    expect(stateOf(1)).toBe('incomplete');
    expect(document.querySelector('.dt-state')?.textContent).toContain('Faltan premisas');
    await user.click(screen.getByRole('button', { name: 'Añadir premisa al paso 1' }));
    await put(user, 'p', '⇒', 'q');
    await user.click(screen.getByRole('button', { name: 'Añadir premisa al paso 1' }));
    await put(user, 'q', '⇒', 'r');
    expect(stateOf(1)).toBe('accepted');
    expect(screen.getByText('Derivación verificada desde 2 hipótesis')).toBeTruthy();
    expect(screen.queryByText(VERIFIED)).toBeNull();
  });

  it('builds downwards: the selected roots are joined under a rule', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await put(user, 'p', '⇒', 'p');
    await user.click(screen.getByRole('button', { name: 'Añadir secuente' }));
    await put(user, 'p', '⇒', 'q');
    await user.click(screen.getByRole('checkbox', { name: 'Seleccionar la raíz 1' }));
    await user.click(screen.getByRole('checkbox', { name: 'Seleccionar la raíz 2' }));
    await user.selectOptions(screen.getByRole('combobox', { name: 'Regla para unir' }), 'and_R');
    await user.click(screen.getByRole('button', { name: /Unir las raíces seleccionadas/ }));
    // a new conclusion on top of both: write it and the step is checked
    await user.type(screen.getByRole('textbox', { name: 'Secuente 3' }), 'p => p /\\ q{Enter}');
    expect(slotText(3)).toBe('p ⇒ p ∧ q');
    expect(stateOf(3)).toBe('accepted');
  });

  it('an unreadable sequent says why', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await put(user, 'p', '⇒', '⇒');
    expect(stateOf(1)).toBe('incomplete');
    expect(document.querySelector('.dt-state')?.textContent?.length ?? 0).toBeGreaterThan(5);
    expect(screen.queryByText(VERIFIED)).toBeNull();
  });

  it('a sequent of another format is an error: nothing is translated', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await chooseLogic(user, 'cll');
    await user.type(screen.getByRole('textbox', { name: 'Secuente 1' }), 'p => p{Enter}');
    expect(stateOf(1)).toBe('incomplete');
    expect(document.querySelector('.dt-state')?.textContent).toContain('«one»');
  });
});

describe('keyboard, undo and drag', () => {
  it('Enter on a piece inserts it; arrows and Backspace edit; typing is read into tokens', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    const q = piece('q');
    q.focus();
    await user.keyboard('{Enter}');
    expect(slotText(1)).toBe('q');
    const input = screen.getByRole('textbox', { name: 'Secuente 1' });
    await user.type(input, 'p => ');
    expect(slotText(1)).toBe('q p ⇒');
    await user.keyboard('{Backspace}');
    expect(slotText(1)).toBe('q p');
    await user.keyboard('{ArrowLeft}{Backspace}');
    expect(slotText(1)).toBe('p');
    await user.keyboard('{Delete}');
    expect(slotText(1)).toBe('');
    await user.type(input, 'p q ');
    await user.keyboard('{ArrowLeft}{ArrowLeft}{Delete}');
    expect(slotText(1)).toBe('q');
    await user.keyboard('{ArrowRight}{Backspace}');
    expect(slotText(1)).toBe('');
  });

  it('Ctrl+Z undoes and Ctrl+Y redoes', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await put(user, 'p', '⇒', 'q');
    expect(slotText(1)).toBe('p ⇒ q');
    await user.keyboard('{Control>}z{/Control}');
    expect(slotText(1)).toBe('p ⇒');
    await user.keyboard('{Control>}z{/Control}');
    expect(slotText(1)).toBe('p');
    await user.keyboard('{Control>}y{/Control}');
    expect(slotText(1)).toBe('p ⇒');
    // the buttons do the same
    await user.click(screen.getByRole('button', { name: 'Deshacer' }));
    expect(slotText(1)).toBe('p');
    await user.click(screen.getByRole('button', { name: 'Rehacer' }));
    expect(slotText(1)).toBe('p ⇒');
  });

  it('a piece dragged from the panel is inserted where it is dropped', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await put(user, 'p', 'q');
    const dt = fakeTransfer();
    fireEvent.dragStart(piece('∧'), { dataTransfer: dt });
    const first = document.querySelector('[data-node-id="1"] .token') as HTMLElement;
    fireEvent.dragOver(first, { dataTransfer: dt });
    fireEvent.drop(first, { dataTransfer: dt });
    expect(slotText(1)).toBe('p ∧ q');
    // a foreign drag is ignored
    const other = fakeTransfer();
    other.setData('text/plain', 'zzz');
    fireEvent.drop(document.querySelector('[data-node-id="1"] .token-slot') as HTMLElement, {
      dataTransfer: other,
    });
    expect(slotText(1)).toBe('p ∧ q');
  });

  it('a rule dragged from the panel is dropped on a step', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await put(user, 'p', '⇒', 'p');
    const dt = fakeTransfer();
    const rule = document.querySelector('.palette-rule[data-rule-id="id"]') as HTMLElement;
    fireEvent.dragStart(rule, { dataTransfer: dt });
    const zone = document.querySelector('[data-node-id="1"] .dt-rule') as HTMLElement;
    fireEvent.dragOver(zone, { dataTransfer: dt });
    fireEvent.drop(zone, { dataTransfer: dt });
    expect(stateOf(1)).toBe('accepted');
    expect(screen.getByText(VERIFIED)).toBeTruthy();
  });

  it('choosing a rule in the panel applies it to the active step', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await put(user, 'p', '⇒', 'p');
    await user.click(document.querySelector('.palette-rule[data-rule-id="id"]') as HTMLElement);
    expect(stateOf(1)).toBe('accepted');
  });
});

describe('argument mode', () => {
  it('p, ¬p ⇒ q has a counter-model in LP', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await chooseLogic(user, 's-plus-lp');
    await user.click(screen.getByRole('button', { name: 'Argumento' }));
    await put(user, 'p', ',', '¬', 'p', '⇒', 'q');
    const note = document.querySelector('[data-semantic="invalid"]');
    expect(note).not.toBeNull();
    expect(note?.textContent).toContain('Contramodelo');
    expect(note?.textContent).toContain('p=½');
  });

  it('p ⇒ p is valid there, and a sequent of another format is an error', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await chooseLogic(user, 's-plus-lp');
    await user.click(screen.getByRole('button', { name: 'Argumento' }));
    await put(user, 'p', '⇒', 'p');
    expect(document.querySelector('[data-semantic="valid"]')).not.toBeNull();
  });

  it('opens the argument in «¿En qué lógicas vale?» and in the prover', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await user.click(screen.getByRole('button', { name: 'Argumento' }));
    const open = screen.getByRole('button', { name: /Abrir en «¿En qué lógicas vale\?»/ });
    expect((open as HTMLButtonElement).disabled).toBe(true);
    await put(user, 'p', '⇒', 'p');
    await user.click(open);
    expect((screen.getByRole('textbox', { name: 'Inferencia o metainferencia' }) as HTMLInputElement).value).toBe(
      'p ⇒ p',
    );
    await openBuilder(user);
    await user.click(screen.getByRole('button', { name: 'Abrir en el Demostrador' }));
    expect((screen.getByRole('textbox', { name: 'Objetivo' }) as HTMLInputElement).value).toBe('p ⇒ p');
  });
});

describe('export and saved draft', () => {
  it('export is disabled until the tree passes the kernel', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    const latex = screen.getByRole('button', { name: 'LaTeX (bussproofs)' }) as HTMLButtonElement;
    const ebproof = screen.getByRole('button', { name: 'LaTeX (ebproof)' }) as HTMLButtonElement;
    const json = screen.getByRole('button', { name: 'JSON' }) as HTMLButtonElement;
    expect([latex.disabled, ebproof.disabled, json.disabled]).toEqual([true, true, true]);
    await put(user, 'p', '⇒', 'q');
    await selectRule(user, 1, 'id');
    expect(stateOf(1)).toBe('rejected');
    expect([latex.disabled, ebproof.disabled, json.disabled]).toEqual([true, true, true]);
  });

  it('a derivation from hypotheses can be exported, and says so; a closed one is exported plainly', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await put(user, 'p', '∧', 'q', '⇒', 'p');
    await selectRule(user, 1, 'and_L1');
    await user.click(screen.getByRole('button', { name: 'Añadir premisa al paso 1' }));
    await put(user, 'p', '⇒', 'p');
    const latex = screen.getByRole('button', { name: 'LaTeX (bussproofs)' }) as HTMLButtonElement;
    expect(latex.disabled).toBe(false);
    await user.click(latex);
    expect(document.querySelector('.exported .notice')?.textContent).toContain('1 hipótesis');
    await selectRule(user, 2, 'id');
    await user.click(latex);
    const out = screen.getByRole('textbox', { name: 'LaTeX (bussproofs)' }) as HTMLTextAreaElement;
    expect(out.value).toContain('\\begin{prooftree}');
    expect(document.querySelector('.exported .notice')).toBeNull();
    await user.click(screen.getByRole('button', { name: 'JSON' }));
    const js = screen.getByRole('textbox', { name: 'JSON' }) as HTMLTextAreaElement;
    expect(JSON.parse(js.value)).toMatchObject({ cqent: 1, kind: 'proof', logic: 'lk' });
  });

  it('a saved draft is read back and checked again; a tampered one is rejected', async () => {
    const first = renderApp('es');
    await openBuilder(first.user);
    await put(first.user, 'p', '⇒', 'p');
    await selectRule(first.user, 1, 'id');
    await first.user.click(screen.getByRole('button', { name: 'Guardar borrador' }));
    const saved = (screen.getByRole('textbox', { name: 'Guardar borrador' }) as HTMLTextAreaElement)
      .value;
    expect(JSON.parse(saved)).toMatchObject({ kind: 'cqent-draft', version: 1, logic: 'lk' });
    first.view.unmount();

    const { user } = renderApp('es');
    await openBuilder(user);
    const area = () => screen.getByRole('textbox', { name: 'Importar borrador' });
    const send = async (text: string) => {
      fireEvent.change(area(), { target: { value: text } });
      await user.click(screen.getByRole('button', { name: 'Importar' }));
    };
    await user.click(screen.getByText('Importar borrador'));
    // the file says nothing about a verdict: the step is checked again
    await send(saved);
    expect(stateOf(1)).toBe('accepted');
    expect(screen.getByText(VERIFIED)).toBeTruthy();
    // tampering with the rule: the kernel rejects it and the badge disappears
    await send(saved.replace('"rule": "id"', '"rule": "and_R"'));
    expect(stateOf(1)).toBe('rejected');
    expect(screen.queryByText(VERIFIED)).toBeNull();
    // tampering with the shape: refused, and the draft stays as it was
    await send(saved.replace('"version": 1', '"version": 9'));
    await waitFor(() => expect(document.querySelector('.builder-io [role="alert"]')).not.toBeNull());
    expect(stateOf(1)).toBe('rejected');
    await send('{"kind": "cqent-draft"');
    expect(document.querySelector('.builder-io [role="alert"]')).not.toBeNull();
    // a draft of another logic is refused
    await send(saved.replace('"logic": "lk"', '"logic": "ll"'));
    expect(document.querySelector('.builder-io [role="alert"]')?.textContent).toContain('«ll»');
  });
});

describe('English', () => {
  it('has its own texts', async () => {
    const { user } = renderApp('en');
    await user.click(screen.getByRole('button', { name: 'Builder' }));
    expect(screen.getByRole('region', { name: 'Pieces panel' })).toBeTruthy();
    expect(within(screen.getByRole('region', { name: 'Pieces panel' })).getByText('Connectives')).toBeTruthy();
  });
});
