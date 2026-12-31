// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// @vitest-environment jsdom

// Axiom blocks of the Hilbert systems (v1.1 P1.6): a calculus whose sequents are `⊢ A` (format
// `arrow: ⊢`) offers each axiom whole, the page reads what is written with that turnstile, and a block
// filled in passes through the kernel like any other step. The same for the turnstile `|∼` of a user
// definition. Nothing here knows a logic: the arrow comes from the data of the calculus.

import { fireEvent } from '@testing-library/react';
import { beforeEach, describe, expect, it } from 'vitest';
import { printSequent } from '../../core/sequents/print';
import { paletteFor } from '../../ui/builder/palette';
import { readSequent } from '../../ui/builder/check';
import { tokenize } from '../../ui/builder/tokens';
import { buildRegistry } from '../../ui/registry';
import { parseGoal } from '../../ui/prover/goal';
import { reg } from '../helpers/registry';
import { renderApp, screen } from './helpers';

type User = ReturnType<typeof renderApp>['user'];

const VERIFIED = 'Prueba verificada por el núcleo';

beforeEach(() => localStorage.clear());

const openBuilder = (user: User) => user.click(screen.getByRole('button', { name: 'Constructor' }));
const chooseLogic = (user: User, id: string) =>
  user.selectOptions(screen.getByRole('combobox', { name: 'Lógica' }), id);
const block = (rule: string): HTMLElement =>
  document.querySelector(`.palette-axiom[data-rule-id="${rule}"]`) as HTMLElement;
const slotText = (n: number): string =>
  [...document.querySelectorAll(`[data-node-id="${n}"] > .dt-conclusion .token-slot .token`)]
    .map((e) => e.textContent)
    .join(' ');
const box = (n: number): HTMLElement =>
  document.querySelector(`[data-node-id="${n}"] > .dt-conclusion > .dt-box`) as HTMLElement;
const stateOf = (n: number): string | null => box(n).getAttribute('data-state');
const input = (n: number): HTMLElement => screen.getByRole('textbox', { name: `Secuente ${n}` });
const rejection = (): HTMLElement | null =>
  document.querySelector('.builder-announce [data-drop-rejected]');
const structureItems = (): string[] =>
  [...document.querySelectorAll('.palette-group[data-group="structure"] .palette-item')].map(
    (e) => e.textContent ?? '',
  );

describe('the palette of a calculus of theorems', () => {
  it('offers its own turnstile and not ⇒', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await chooseLogic(user, 'lhj');
    expect(structureItems()).toContain('⊢');
    expect(structureItems()).not.toContain('⇒');
    // a calculus with the usual arrow keeps it
    await chooseLogic(user, 'lk');
    expect(structureItems()).toContain('⇒');
  });

  it('offers every axiom as a block with its schema written with ⊢', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await chooseLogic(user, 'lhj');
    const blocks = [...document.querySelectorAll('.palette-axiom')].map((e) =>
      e.getAttribute('data-rule-id'),
    );
    const axioms = [...reg.logic('lhj').calculus.rules.values()].filter((r) => r.premises.length === 0);
    expect(blocks.sort()).toEqual(axioms.map((r) => r.id).sort());
    // ⊃ is right-associative: the schema A ⊃ (B ⊃ A) is written without the parentheses
    expect(block('G2_12').textContent).toContain('⊢ A ⊃ B ⊃ A');
    for (const b of document.querySelectorAll('.palette-axiom')) {
      expect(b.textContent).toContain('⊢');
      expect(b.textContent).not.toContain('⇒');
    }
  });

  it('every Hilbert and natural-deduction logic offers ⊢ and all its axioms whole', () => {
    const ids = reg
      .logicIds()
      .filter((id) => reg.logic(id).calculus.format.arrow === '⊢' && reg.logic(id).calculus.rules.size > 0);
    expect(ids.length).toBeGreaterThan(30);
    for (const id of ids) {
      const l = reg.logic(id);
      const p = paletteFor(l);
      const structure = p.groups.find((g) => g.id === 'structure')?.items.map((i) => i.token.text);
      expect(structure, id).toContain('⊢');
      for (const a of p.axioms) {
        if (a.tokens === null) continue; // a schema that cannot be written with pieces
        const read = readSequent(reg, l, a.tokens.map((t) => (t.kind === 'hole' ? { kind: 'atom' as const, text: 'p' } : t)));
        expect(read.kind, `${id}:${a.ruleId}`).not.toBe('error');
      }
    }
  });
});

describe('an axiom block of a Hilbert system', () => {
  it('written with ⊢ and filled in, it is read and accepted by the kernel', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await chooseLogic(user, 'lhj');
    await user.click(block('G2_12'));
    expect(slotText(1)).toBe('⊢ A ⊃ B ⊃ A');
    expect(stateOf(1)).toBe('incomplete');
    expect(screen.queryByText(VERIFIED)).toBeNull();
    await user.type(input(1), 'p{Enter}');
    await user.type(input(1), 'q{Enter}');
    expect(slotText(1)).toBe('⊢ p ⊃ q ⊃ p');
    expect(stateOf(1)).toBe('accepted');
    expect(screen.getByText(VERIFIED)).toBeTruthy();
  });

  it('a compound filling is parenthesised and read with the turnstile', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await chooseLogic(user, 'lhj');
    await user.click(block('G2_11'));
    await user.type(input(1), 'p ∧ q{Enter}');
    // LHJ writes the conjunction as &
    expect(slotText(1)).toBe('⊢ ( p & q ) ⊃ ( p & q )');
    expect(stateOf(1)).toBe('accepted');
    expect(screen.getByText(VERIFIED)).toBeTruthy();
  });

  it('a step typed with |- and a block dropped on it: checked first, never given the badge if wrong', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await chooseLogic(user, 'lhj');
    await user.type(input(1), '|- p ⊃ (q ⊃ q){Enter}');
    expect(slotText(1)).toBe('⊢ p ⊃ ( q ⊃ q )');
    await user.click(block('G2_12'));
    expect(rejection()).not.toBeNull();
    expect(screen.queryByText(VERIFIED)).toBeNull();
    // the right instance of the same block
    await user.click(input(1));
    await user.clear(input(1));
    for (let i = 0; i < 8; i++) await user.keyboard('{Backspace}');
    await user.type(input(1), '⊢ p ⊃ (q ⊃ p){Enter}');
    await user.click(block('G2_12'));
    expect(stateOf(1)).toBe('accepted');
    expect(screen.getByText(VERIFIED)).toBeTruthy();
  });

  it('a block dragged to a free space', async () => {
    const { user } = renderApp('es');
    await openBuilder(user);
    await chooseLogic(user, 'lhj');
    const data = new Map<string, string>();
    const dt = {
      effectAllowed: '',
      types: [] as string[],
      setData: (k: string, v: string) => void data.set(k, v),
      getData: (k: string) => data.get(k) ?? '',
    };
    fireEvent.dragStart(block('G2_12'), { dataTransfer: dt });
    fireEvent.drop(box(1), { dataTransfer: dt });
    expect(slotText(1)).toBe('⊢ A ⊃ B ⊃ A');
    await user.type(input(1), 'p{Enter}');
    await user.type(input(1), 'r ∨ s{Enter}');
    expect(slotText(1)).toBe('⊢ p ⊃ ( r ∨ s ) ⊃ p');
    expect(stateOf(1)).toBe('accepted');
  });
});

describe('the turnstile of the calculus in the rest of the interface', () => {
  it('the prover reads a goal with ⊢, shows it with ⊢ and closes it with an axiom', async () => {
    const { user } = renderApp('es');
    await chooseLogic(user, 'lhj');
    await user.type(screen.getByRole('textbox', { name: 'Objetivo' }), '⊢ p ⊃ (q ⊃ p)');
    await user.click(screen.getByRole('button', { name: 'Comenzar' }));
    expect(document.querySelector('[role="alert"]')).toBeNull();
    const arrow = document.querySelector('.proof-tree .sequent .arrow');
    expect(arrow?.textContent).toContain('⊢');
    expect(arrow?.textContent).not.toContain('⇒');
    await user.click(screen.getByRole('button', { name: 'Ver todas las reglas del objetivo' }));
    await user.click(document.querySelector('.rule-option[data-rule="G2_12"]') as HTMLElement);
    expect(screen.getByText(VERIFIED)).toBeTruthy();
  });

  it('the goal is also read with the ASCII turnstile and with ⇒', () => {
    const l = reg.logic('lhj');
    const a = parseGoal(reg, l, '⊢ p ⊃ q').goal;
    expect(parseGoal(reg, l, '|- p ⊃ q').goal).toEqual(a);
    expect(parseGoal(reg, l, '⇒ p ⊃ q').goal).toEqual(a);
    expect(a.fmt).toBe('two');
    expect(printSequent(a, l.calculus.signature, 'unicode', l.calculus.format.arrow)).toBe('⊢ p ⊃ q');
  });

  it('a calculus without ⊢ keeps reading ⊢ as the one-sided sequent', () => {
    const lk = reg.logic('lk');
    expect(() => parseGoal(reg, lk, '⊢ p')).toThrow(/sequent, got 'one'/);
  });
});

// ------------------------------------------------------------------ the turnstile |∼

const KLM = `cqent: 1
kind: logic
id: klm-test
name: { es: "LK con |∼", en: "LK with |∼" }
extends: lk
sequent: { format: two-sided, context: multiset, arrow: "|∼" }
semantics: { kind: none }
tags: [custom]
`;

describe('the turnstile |∼ of a definition', () => {
  const mine = buildRegistry({ 'klm.yaml': KLM });
  const l = mine.logic('klm-test');

  it('is read from |∼ and from |~, and typed as one structural piece', () => {
    expect(l.calculus.format.arrow).toBe('|∼');
    const a = parseGoal(mine, l, 'p |∼ q').goal;
    expect(parseGoal(mine, l, 'p |~ q').goal).toEqual(a);
    expect(printSequent(a, l.calculus.signature, 'unicode', '|∼')).toBe('p |∼ q');
    const toks = tokenize('p |~ q', l.calculus.signature, '|∼').map((t) => t.text);
    expect(toks).toEqual(['p', '|∼', 'q']);
    // without the arrow of the logic, `|` is a separator and `~` a negation
    expect(tokenize('p |~ q', l.calculus.signature).map((t) => t.text)).toEqual(['p', '|', '¬', 'q']);
  });

  it('is offered by the palette and read by the builder', () => {
    const items = paletteFor(l).groups.find((g) => g.id === 'structure')?.items.map((i) => i.token.text);
    expect(items).toContain('|∼');
    expect(items).not.toContain('⇒');
    const r = readSequent(mine, l, tokenize('p, q |~ p', l.calculus.signature, '|∼'));
    expect(r.kind).toBe('ok');
  });

  it('the Constructor writes the block with it and the kernel accepts the filled block', async () => {
    const { user } = renderApp('es', { 'klm.yaml': KLM });
    await openBuilder(user);
    await chooseLogic(user, 'klm-test');
    await user.click(block('id'));
    expect(slotText(1)).toBe('A |∼ A');
    await user.type(input(1), 'p{Enter}');
    expect(slotText(1)).toBe('p |∼ p');
    expect(stateOf(1)).toBe('accepted');
    expect(screen.getByText(VERIFIED)).toBeTruthy();
  });

  it('the prover shows the turnstile of the calculus', async () => {
    const { user } = renderApp('es', { 'klm.yaml': KLM });
    await chooseLogic(user, 'klm-test');
    await user.type(screen.getByRole('textbox', { name: 'Objetivo' }), 'p |~ p');
    await user.click(screen.getByRole('button', { name: 'Comenzar' }));
    expect(document.querySelector('.proof-tree .sequent .arrow')?.textContent).toContain('|');
    expect(document.querySelector('.proof-tree .sequent .arrow')?.textContent).not.toContain('⇒');
  });
});
