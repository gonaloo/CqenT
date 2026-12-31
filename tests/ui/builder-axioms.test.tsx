// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// @vitest-environment jsdom

// Axiom blocks in the «Constructor»: the panel offers each rule with no premises whole; a block
// dropped (or chosen) writes the sequent with holes and sets the rule in one step of the history,
// or sets the rule on a leaf that is already written when the kernel's check accepts it. The
// verified badge only ever comes from a kernel proof without hypotheses.

import { fireEvent } from '@testing-library/react';
import { beforeEach, describe, expect, it } from 'vitest';
import { reg } from '../helpers/registry';
import { renderApp, screen } from './helpers';

type User = ReturnType<typeof renderApp>['user'];

const VERIFIED = 'Prueba verificada por el núcleo';

beforeEach(() => localStorage.clear());

async function openBuilder(user: User) {
  await user.click(screen.getByRole('button', { name: 'Constructor' }));
}

async function chooseLogic(user: User, id: string) {
  await user.selectOptions(screen.getByRole('combobox', { name: 'Lógica' }), id);
}

const piece = (text: string): HTMLElement => screen.getByRole('button', { name: text });
const block = (rule: string): HTMLElement =>
  document.querySelector(`.palette-axiom[data-rule-id="${rule}"]`) as HTMLElement;

async function put(user: User, ...texts: string[]) {
  for (const t of texts) await user.click(piece(t));
}

const slotText = (n: number): string =>
  [...document.querySelectorAll(`[data-node-id="${n}"] > .dt-conclusion .token-slot .token`)]
    .map((e) => e.textContent)
    .join(' ');

const box = (n: number): HTMLElement =>
  document.querySelector(`[data-node-id="${n}"] > .dt-conclusion > .dt-box`) as HTMLElement;
const stateOf = (n: number): string | null => box(n).getAttribute('data-state');
const ruleOf = (n: number): string | null => box(n).getAttribute('data-rule');
const input = (n: number): HTMLElement => screen.getByRole('textbox', { name: `Secuente ${n}` });
const selectedHole = (): string | undefined =>
  document.querySelector('.token-hole[data-selected="true"]')?.textContent ?? undefined;
const rejection = (): HTMLElement | null =>
  document.querySelector('.builder-announce [data-drop-rejected]');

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

const ruleIdsWithoutPremises = (id: string): string[] =>
  [...reg.logic(id).calculus.rules.values()].filter((r) => r.premises.length === 0).map((r) => r.id);

describe('the panel offers the rules with no premises as blocks', () => {
  it('LK and 3SK: exactly their rules without premises, and no rule twice', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    for (const id of ['lk', '3sk']) {
      await chooseLogic(user, id);
      const blocks = [...document.querySelectorAll('.palette-axiom')].map((e) =>
        e.getAttribute('data-rule-id'),
      );
      expect(blocks.sort()).toEqual(ruleIdsWithoutPremises(id).sort());
      const all = [...document.querySelectorAll('.palette-rule')].map((e) =>
        e.getAttribute('data-rule-id'),
      );
      expect(new Set(all).size).toBe(all.length);
      expect(all.sort()).toEqual([...reg.logic(id).calculus.rules.keys()].sort());
    }
  });

  it('shows the schema, and the conditions of the rule in words', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    expect(block('id').textContent).toContain('A ⇒ A');
    await chooseLogic(user, 'g3sk');
    expect(block('init_same').textContent).toContain('x: P, Γ ⇒ Δ, x: P');
    expect(document.querySelector('[data-conditions="init_same"]')?.textContent).toContain(
      'P debe ser un átomo',
    );
  });

  it('English has its own texts', async () => {
    const { user } = renderApp('en');
    await user.click(screen.getByRole('button', { name: 'Builder' }));
    expect(screen.getByText('Axioms (blocks)')).toBeTruthy();
  });
});

describe('a block on a step that is already written', () => {
  it('Id on p ⇒ p is accepted by the kernel and gets the verified badge', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await put(user, 'p', '⇒', 'p');
    await user.click(block('id'));
    expect(stateOf(1)).toBe('accepted');
    expect(ruleOf(1)).toBe('id');
    expect(screen.getByText(VERIFIED)).toBeTruthy();
    expect(rejection()).toBeNull();
  });

  it('Id on p ⇒ q: the draft does not change and the reason is announced', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await put(user, 'p', '⇒', 'q');
    const undoable = (screen.getByRole('button', { name: 'Deshacer' }) as HTMLButtonElement).disabled;
    await user.click(block('id'));
    expect(slotText(1)).toBe('p ⇒ q');
    expect(ruleOf(1)).toBe('');
    expect(stateOf(1)).not.toBe('accepted');
    expect(screen.queryByText(VERIFIED)).toBeNull();
    const why = rejection();
    expect(why?.textContent).toContain('no se aplica');
    expect(why?.closest('[aria-live="polite"]')).not.toBeNull();
    // the history did not take a step
    expect((screen.getByRole('button', { name: 'Deshacer' }) as HTMLButtonElement).disabled).toBe(undoable);
    // the announcement goes away with the next edit
    await put(user, 'q');
    expect(rejection()).toBeNull();
  });

  it('a step with holes or with premises refuses the block, with its reason', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await user.click(block('id'));
    await user.click(block('top_R'));
    expect(rejection()?.getAttribute('data-drop-rejected')).toBe('holes');
    expect(slotText(1)).toBe('A ⇒ A');
    await user.click(screen.getByRole('button', { name: 'Añadir premisa al paso 1' }));
    // the new premise is the active step; go back to step 1, which now has a premise
    await user.click(input(1));
    await user.click(block('id'));
    expect(rejection()?.getAttribute('data-drop-rejected')).toBe('premises');
  });
});

describe('a block on an empty step or on a free space', () => {
  it('writes the schema with holes and sets the rule in one step; nothing is verified yet', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await user.click(block('id'));
    expect(slotText(1)).toBe('A ⇒ A');
    expect(ruleOf(1)).toBe('id');
    expect(stateOf(1)).toBe('incomplete');
    expect(document.querySelector('.dt-state')?.textContent).toContain('huecos');
    expect(screen.queryByText(VERIFIED)).toBeNull();
    expect(selectedHole()).toBe('A');
    // one undo reverts both the tokens and the rule
    await user.click(screen.getByRole('button', { name: 'Deshacer' }));
    expect(slotText(1)).toBe('');
    expect(ruleOf(1)).toBe('');
  });

  it('typing p ∧ q and Enter fills the bound holes; the kernel accepts the step', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await user.click(block('id'));
    await user.type(input(1), 'p ∧ q{Enter}');
    expect(slotText(1)).toBe('( p ∧ q ) ⇒ ( p ∧ q )');
    expect(stateOf(1)).toBe('accepted');
    expect(screen.getByText(VERIFIED)).toBeTruthy();
  });

  it('a piece of the panel fills the selected hole', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await user.click(block('id'));
    await user.click(piece('p'));
    expect(slotText(1)).toBe('p ⇒ p');
    expect(screen.getByText(VERIFIED)).toBeTruthy();
  });

  it('a wrong filling is rejected by the kernel and never gets the badge', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await chooseLogic(user, 'g3sk');
    await user.click(block('init_same'));
    // x: P, Γ ⇒ Δ, x: P with P not an atom: the rule asks for an atom
    expect(slotText(1)).toBe('x: P , Γ ⇒ Δ , x: P');
    await user.type(input(1), 's:{Enter}');
    await user.type(input(1), 'p ∧ q{Enter}');
    await user.type(input(1), 's: q{Enter}');
    expect(stateOf(1)).toBe('incomplete'); // Δ is still open
    await user.type(input(1), 't: r{Enter}');
    expect(stateOf(1)).toBe('rejected');
    expect(screen.queryByText(VERIFIED)).toBeNull();
  });

  it('Tab and Shift+Tab walk the holes, typing fills one, Delete empties a context hole', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await user.click(block('bot_L'));
    expect(slotText(1)).toBe('⊥ , Γ ⇒ Δ');
    expect(selectedHole()).toBe('Γ');
    input(1).focus();
    await user.keyboard('{Tab}');
    expect(selectedHole()).toBe('Δ');
    await user.keyboard('{Shift>}{Tab}{/Shift}');
    expect(selectedHole()).toBe('Γ');
    await user.keyboard('p, q{Enter}');
    expect(slotText(1)).toBe('⊥ , p , q ⇒ Δ');
    expect(selectedHole()).toBe('Δ');
    // Backspace on the selected context hole empties it
    await user.keyboard('{Backspace}');
    expect(slotText(1)).toBe('⊥ , p , q ⇒');
    expect(stateOf(1)).toBe('accepted');
  });

  it('deleting the first context hole removes its comma', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await user.click(block('top_R'));
    expect(slotText(1)).toBe('Γ ⇒ Δ , ⊤');
    input(1).focus();
    await user.keyboard('{Backspace}');
    expect(slotText(1)).toBe('⇒ Δ , ⊤');
    await user.keyboard('{ArrowRight}{ArrowRight}{Backspace}');
    expect(slotText(1)).toBe('⇒ ⊤');
    expect(stateOf(1)).toBe('accepted');
  });

  it('a block dragged to an empty step, to a free space, or to the rule line', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    const dt = fakeTransfer();
    fireEvent.dragStart(block('id'), { dataTransfer: dt });
    // on the empty step
    fireEvent.dragOver(box(1), { dataTransfer: dt });
    fireEvent.drop(box(1), { dataTransfer: dt });
    expect(slotText(1)).toBe('A ⇒ A');
    expect(ruleOf(1)).toBe('id');
    // on a free space: a new tree
    fireEvent.drop(document.querySelector('.builder-main') as HTMLElement, { dataTransfer: dt });
    expect(slotText(2)).toBe('A ⇒ A');
    expect(ruleOf(2)).toBe('id');
    // a payload that is not a rule of this logic is ignored
    const forged = fakeTransfer();
    forged.setData('application/x-cqent-axiom', 'no-such-rule');
    fireEvent.drop(document.querySelector('.builder-main') as HTMLElement, { dataTransfer: forged });
    expect(document.querySelectorAll('.dt-node').length).toBe(2);
    // dropped on the rule line it only sets the rule, as a plain rule does
    await user.click(screen.getByRole('button', { name: 'Añadir secuente' }));
    await put(user, 'p', '⇒', 'q');
    const rt = fakeTransfer();
    fireEvent.dragStart(block('id'), { dataTransfer: rt });
    fireEvent.drop(document.querySelector('[data-node-id="3"] .dt-rule') as HTMLElement, {
      dataTransfer: rt,
    });
    expect(ruleOf(3)).toBe('id');
    expect(stateOf(3)).toBe('rejected');
    expect(screen.queryByText(VERIFIED)).toBeNull();
  });

  it('a block dragged on a written leaf is checked first', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await put(user, 'p', '⇒', 'q');
    const dt = fakeTransfer();
    fireEvent.dragStart(block('id'), { dataTransfer: dt });
    fireEvent.drop(box(1), { dataTransfer: dt });
    expect(ruleOf(1)).toBe('');
    expect(slotText(1)).toBe('p ⇒ q');
    expect(rejection()).not.toBeNull();
    // the same leaf with p ⇒ p
    await user.click(screen.getByRole('button', { name: 'Deshacer' }));
    expect(slotText(1)).toBe('p ⇒');
    await put(user, 'p');
    fireEvent.drop(box(1), { dataTransfer: dt });
    expect(ruleOf(1)).toBe('id');
    expect(screen.getByText(VERIFIED)).toBeTruthy();
  });
});

describe('argument mode', () => {
  it('a block only inserts its tokens: no rule, no step, no verdict', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await user.click(screen.getByRole('button', { name: 'Argumento' }));
    await user.click(block('id'));
    const toks = [...document.querySelectorAll('.arg-mode .token')].map((e) => e.textContent);
    expect(toks).toEqual(['A', '⇒', 'A']);
    expect(document.querySelector('.arg-mode .token-hole')).not.toBeNull();
    expect(screen.queryByText(VERIFIED)).toBeNull();
    expect(document.querySelector('.arg-mode .notice-info')?.textContent).toContain('huecos');
    // the argument can be completed and evaluated
    await user.type(screen.getByRole('textbox', { name: 'Argumento' }), 'p{Enter}');
    expect([...document.querySelectorAll('.arg-mode .token')].map((e) => e.textContent)).toEqual([
      'p',
      '⇒',
      'p',
    ]);
  });
});
