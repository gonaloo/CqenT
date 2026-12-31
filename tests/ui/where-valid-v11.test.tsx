// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// @vitest-environment jsdom

// «¿En qué lógicas vale?» and the semantic verdicts after the data of v1.1 (P1.6): the state «por
// teorema citado», semantics that only refute, exact folds with their citation, valuations of
// non-deterministic matrices written as formulas, sequents with `⊢`, and the filter by tags.

import { waitFor } from '@testing-library/react';
import { beforeEach, describe, expect, it } from 'vitest';
import { formulaOfKey, printValuation, semanticView } from '../../ui/lib/describe';
import { reg, seqOf } from '../helpers/registry';
import { renderApp, screen, within } from './helpers';

type User = ReturnType<typeof renderApp>['user'];

beforeEach(() => localStorage.clear());

const rowOf = (logic: string, kind: string): HTMLElement | null =>
  document.querySelector<HTMLElement>(`tr.where-row[data-logic="${logic}"][data-kind="${kind}"]`);

async function ask(user: User, text: string, language?: string) {
  await user.click(screen.getByRole('button', { name: /¿En qué lógicas vale\?/ }));
  if (language !== undefined) {
    await user.selectOptions(screen.getByRole('combobox', { name: 'Lenguaje de la entrada' }), language);
  }
  await user.type(screen.getByRole('textbox', { name: 'Inferencia o metainferencia' }), text);
  await user.click(screen.getByRole('button', { name: 'Calcular' }));
  await waitFor(() => expect(document.querySelector('.table-result')).not.toBeNull(), {
    timeout: 30000,
  });
}

const detailsOf = async (user: User, row: HTMLElement): Promise<HTMLElement> => {
  await user.click(within(row).getByRole('button'));
  return document.querySelector('.details-row') as HTMLElement;
};

describe('the state «por teorema citado»', () => {
  it('a calculus that cites a theorem gets a row of its own, never «verified by the kernel»', async () => {
    const { user } = renderApp('es');
    await ask(user, 'p ⇒ p');
    const row = rowOf('lk-c-e', 'theorem');
    expect(row).not.toBeNull();
    expect(row?.dataset['status']).toBe('derivable');
    expect(row?.textContent).toContain('Derivable (teorema citado)');
    const details = await detailsOf(user, row as HTMLElement);
    expect(details.textContent).toContain('st-lk');
    expect(details.textContent).toContain('Thm. 3.3.31');
    expect(details.textContent).toContain('No hay una prueba construida');
    expect(details.querySelector('.badge-verified')).toBeNull();
    expect(details.querySelector('.proof-tree')).toBeNull();
    // the search of the same calculus is still its own row
    expect(rowOf('lk-c-e', 'calculus')).not.toBeNull();
  });

  it('what the semantics refutes is «no derivable (teorema citado)», with its counter-model', async () => {
    const { user } = renderApp('es');
    await ask(user, 'p ⇒ q');
    const row = rowOf('lk-c-e', 'theorem');
    expect(row?.dataset['status']).toBe('not-derivable');
    expect(row?.textContent).toContain('No derivable (teorema citado)');
    const details = await detailsOf(user, row as HTMLElement);
    expect(details.textContent).toContain('Valuación');
    expect(details.querySelector('.badge-verified')).toBeNull();
  });

  it('only the logics that declare rule_derivability have such a row', async () => {
    const { user } = renderApp('es');
    await ask(user, 'p ⇒ p');
    const rows = [...document.querySelectorAll<HTMLElement>('tr.where-row[data-kind="theorem"]')];
    expect(rows.length).toBeGreaterThan(0);
    for (const r of rows) {
      expect(reg.logic(r.dataset['logic'] ?? '').ruleDerivability, r.dataset['logic']).toBeDefined();
    }
  });
});

describe('sequents with ⊢', () => {
  it('the input is read with the turnstile of the language and shown with it', async () => {
    const { user } = renderApp('es');
    await ask(user, '⊢ ¬(p ∧ ¬p)', 'lhj');
    const parsed = document.querySelector('.table-result code')?.textContent ?? '';
    expect(parsed.startsWith('⊢')).toBe(true);
    // a Hilbert calculus of theorems is asked as `⊢ A`; the classical calculus answers too
    expect(rowOf('lhj', 'calculus')).not.toBeNull();
    expect(rowOf('lk', 'calculus')?.dataset['status']).toBe('derivable');
  });

  it('a semantics that only refutes is labelled so, and never says «válido»', async () => {
    const { user } = renderApp('es');
    await ask(user, '⊢ ¬(p ∧ ¬p)', 'lhj');
    const row = rowOf('c1-matrix', 'semantic');
    expect(row?.dataset['status']).toBe('invalid');
    expect((await detailsOf(user, row as HTMLElement)).textContent).toContain('solo refuta');
  });

  it('a schema the refuter validates gets no row of «valid»', async () => {
    const { user } = renderApp('es');
    await ask(user, '⊢ p ∨ ¬p', 'lhj');
    expect(rowOf('c1-matrix', 'semantic')).toBeNull();
  });
});

describe('semantic verdicts of a goal', () => {
  it('a standard that only refutes: counter-model labelled, no counter-model is not «valid»', () => {
    const c1 = reg.logic('c1-matrix');
    expect(c1.sem?.soundOnly).toBe(true);
    const bad = semanticView(c1, seqOf('c1-matrix', '⇒ ¬(p ∧ ¬p)'));
    expect(bad).toMatchObject({ kind: 'invalid', refuteOnly: true });
    expect(semanticView(c1, seqOf('c1-matrix', '⇒ p ∨ ¬p'))).toEqual({ kind: 'noCounter' });
    // an ordinary standard still says «valid»
    expect(semanticView(reg.logic('lk'), seqOf('lk', 'p ⇒ p'))).toEqual({ kind: 'valid' });
  });

  it('an exact fold says «valid» and quotes why it can', () => {
    const ln3 = reg.logic('ln3');
    expect(ln3.fold?.soundOnly).toBe(false);
    expect(semanticView(ln3, seqOf('ln3', 'p ⇒ p'))).toEqual({
      kind: 'valid',
      citation: 'TB25, Def. 5.3.1',
    });
    // and it refutes with a counter-model that is not labelled as a mere refuter
    const bad = semanticView(ln3, seqOf('ln3', 'p ⇒ q'));
    expect(bad).toMatchObject({ kind: 'invalid', refuteOnly: false });
  });

  it('a sound-only fold (Pao02) is still labelled a refuter and says nothing when it finds none', () => {
    const ll = reg.logic('ll');
    expect(semanticView(ll, seqOf('ll', 'p ⇒ q'))).toMatchObject({ kind: 'invalid', refuteOnly: true });
    expect(semanticView(ll, seqOf('ll', 'p ⇒ p'))).toEqual({ kind: 'none' });
  });

  it('the table says «por teorema» with the citation for an exact fold', async () => {
    const { user } = renderApp('es');
    await ask(user, 'p ⇒ p');
    const row = rowOf('ln3', 'semantic');
    expect(row?.dataset['status']).toBe('valid');
    expect((await detailsOf(user, row as HTMLElement)).textContent).toContain('TB25, Def. 5.3.1');
  });

  it('the prover shows the exact fold as valid, with its citation', async () => {
    const { user } = renderApp('es');
    await user.selectOptions(screen.getByRole('combobox', { name: 'Lógica' }), 'ln3');
    await user.type(screen.getByRole('textbox', { name: 'Objetivo' }), 'p ⇒ p');
    await user.click(screen.getByRole('button', { name: 'Comenzar' }));
    const note = document.querySelector('[data-semantic="valid"]');
    expect(note?.textContent).toContain('Válido (semántica)');
    expect(note?.textContent).toContain('Def. 5.3.1');
  });
});

describe('valuations of non-deterministic matrices', () => {
  it('reads the key of a compound entry back as a formula', () => {
    const sig = reg.logic('lrn-r3').calculus.signature;
    const f = formulaOfKey('neg("p")');
    expect(f).not.toBeNull();
    expect(formulaOfKey('and("p",neg("q"))')).toMatchObject({ kind: 'app', op: 'and' });
    expect(formulaOfKey('#top')).toEqual({ kind: 'const', id: 'top' });
    for (const junk of ['p', 'neg(', 'neg("p"', '"p', 'and("p")x', '#', '']) {
      expect(formulaOfKey(junk), junk).toBeNull();
    }
    expect(printValuation(new Map([['p', 1]]), ['0', '½', '1'], sig)).toBe('p=½');
  });

  it('writes the entries per subformula as ¬p = …, atoms first and then from the inside out', () => {
    const lrn = reg.logic('lrn-r3');
    const v = semanticView(lrn, seqOf('lrn-r3', '⇒ ¬(p ∧ ¬p)'));
    expect(v.kind).toBe('invalid');
    const text = v.kind === 'invalid' && v.model.kind === 'valuation' ? v.model.text : '';
    expect(text).toMatch(/^p=\d/);
    expect(text).toContain('¬p=');
    expect(text).toContain('p ∧ ¬p=');
    expect(text).not.toMatch(/neg\(|and\(|"/);
    // from the inside out: p, ¬p, p ∧ ¬p, ¬(p ∧ ¬p)
    const names = text.split(', ').map((e) => e.slice(0, e.lastIndexOf('=')));
    expect(names).toEqual(['p', '¬p', 'p ∧ ¬p', '¬(p ∧ ¬p)']);
  });

  it('a plain valuation of the atoms is written as before', () => {
    const v = semanticView(reg.logic('la'), seqOf('la', 'p ⇒ q'));
    expect(v).toMatchObject({ kind: 'invalid', model: { kind: 'valuation', text: 'p=½, q=0' } });
    expect(printValuation(new Map(), ['0', '1'])).toBe('∅');
  });

  it('the table shows them in the details of the row', async () => {
    const { user } = renderApp('es');
    await ask(user, 'p ⇒ ¬¬p');
    const row = rowOf('lrn-r3', 'semantic');
    expect(row?.dataset['status']).toBe('invalid');
    const details = await detailsOf(user, row as HTMLElement);
    expect(details.textContent).toContain('¬¬p=');
    expect(details.textContent).not.toContain('neg(');
  });
});

describe('the filter by tags', () => {
  const counts = (): { n: number; total: number } => {
    const m = /(\d+) de (\d+)/.exec(
      document.querySelector('[data-testid="table-count"]')?.textContent ?? '',
    );
    return { n: Number(m?.[1]), total: Number(m?.[2]) };
  };
  const choice = (tag: string): HTMLInputElement =>
    [...document.querySelectorAll<HTMLLabelElement>('.tag-choice')]
      .find((l) => l.textContent?.trim().startsWith(`${tag} `))
      ?.querySelector('input') as HTMLInputElement;
  const visibleLogics = (): string[] =>
    [...document.querySelectorAll<HTMLElement>('tr.where-row')].map((r) => r.dataset['logic'] ?? '');

  it('offers the tags of the rows, with their counts, and keeps only the chosen ones', async () => {
    const { user } = renderApp('es');
    await ask(user, '⊢ p ∨ ¬p', 'lhj');
    const { n: all, total } = counts();
    expect(all).toBe(total);
    expect(total).toBeGreaterThan(100);
    expect(choice('hilbert')).toBeTruthy();
    await user.click(choice('hilbert'));
    const after = counts();
    expect(after.total).toBe(total);
    expect(after.n).toBeGreaterThan(0);
    expect(after.n).toBeLessThan(total);
    const shown = visibleLogics();
    expect(shown.length).toBe(after.n);
    for (const id of shown) expect(reg.logic(id).tags, id).toContain('hilbert');
    // a second tag widens the filter (a row stays when it has one of them)
    await user.click(choice('matrix'));
    expect(counts().n).toBeGreaterThan(after.n);
    for (const id of visibleLogics()) {
      const tags = reg.logic(id).tags;
      expect(tags.includes('hilbert') || tags.includes('matrix'), id).toBe(true);
    }
    await user.click(screen.getByRole('button', { name: 'Quitar el filtro de etiquetas' }));
    expect(counts().n).toBe(total);
  });

  it('works together with the groups filter', async () => {
    const { user } = renderApp('es');
    await ask(user, '⊢ p ∨ ¬p', 'lhj');
    await user.click(choice('hilbert'));
    const n = counts().n;
    // most Hilbert systems are in «Otras»
    await user.click(screen.getByRole('checkbox', { name: /Otras/ }));
    expect(counts().n).toBeLessThan(n);
    expect(counts().n).toBeGreaterThan(0);
  });

  it('English labels', async () => {
    const { user } = renderApp('en');
    await user.click(screen.getByRole('button', { name: /Where is it valid\?/ }));
    await user.type(screen.getByRole('textbox', { name: 'Inference or metainference' }), 'p ⇒ p');
    await user.click(screen.getByRole('button', { name: 'Compute' }));
    await waitFor(() => expect(document.querySelector('.tag-filter')).not.toBeNull(), {
      timeout: 30000,
    });
    expect(document.querySelector('.tag-filter summary')?.textContent).toBe('Tags');
    expect(document.querySelector('[data-testid="table-count"]')?.textContent).toMatch(/Rows shown: \d+ of \d+/);
  });
});
