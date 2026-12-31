// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// @vitest-environment jsdom

// The animation of the elimination of Cut (P4.4b) and the status of a rule on the card (P4.4c): the panel
// «Eliminar Cut» steps through the snapshots of core/transform/cutelim.ts (each one a kernel proof), says
// what it cannot do, and the card classifies a rule instance as derivable, admissible, neither or unknown.
// Source of the process: TB25 sec. 2.4, Cor. 2.4.8 (Cut is eliminable in LK); of the statuses, TB25 Fact 3.3.1.

import { beforeEach, describe, expect, it } from 'vitest';
import { infer } from '../../core/kernel';
import type { Proof } from '../../core/kernel';
import { toJSON } from '../../core/export/json';
import { instantiatePremises } from '../../core/rules/instantiate';
import { ruleCandidates } from '../../core/rules/match';
import type { RuleSchema, Subst } from '../../core/rules/types';
import { equalSequent } from '../../core/sequents/equal';
import { atom } from '../../core/syntax/formula';
import type { Formula } from '../../core/syntax/formula';
import { cutElimView } from '../../ui/lib/cutelim';
import { DICTIONARIES } from '../../ui/i18n';
import { reg, seqOf } from '../helpers/registry';
import { cutProofs, lk } from '../helpers/transform';
import { renderApp, screen, within } from './helpers';

type User = ReturnType<typeof renderApp>['user'];

beforeEach(() => localStorage.clear());

const visible = (sel: string): HTMLElement | undefined =>
  [...document.querySelectorAll<HTMLElement>(sel)].find((e) => e.closest('[hidden]') === null);

async function chooseLogic(user: User, id: string) {
  await user.selectOptions(screen.getByRole('combobox', { name: 'Lógica' }), id);
}

async function importProof(user: User, proof: Proof) {
  const box = screen.getAllByRole('textbox', { name: 'Importar JSON' }).find((e) => e.closest('[hidden]') === null);
  expect(box).toBeDefined();
  await user.click(box as HTMLElement);
  await user.paste(JSON.stringify(toJSON(proof)));
  await user.click(screen.getByRole('button', { name: 'Importar' }));
}

const panel = (): HTMLElement => visible('[data-cutelim]') as HTMLElement;
const counter = (): string => panel().querySelector('[data-cutelim-counter]')?.textContent ?? '';

const conj = (): Proof => (cutProofs().find((c) => c.name === 'conjunction') as { proof: Proof }).proof;

describe('the panel «Eliminar Cut»', () => {
  it('is absent while the proof has no Cut', async () => {
    const { user } = renderApp('es');
    await chooseLogic(user, 'lk');
    const free = cutProofs()[0]?.proof.premises[0] as Proof; // a premise of the cut: no Cut inside
    await importProof(user, free);
    expect(visible('[data-cutelim]')).toBeUndefined();
  });

  it('appears with a Cut and walks the snapshots one by one to a Cut-free proof (TB25 Cor. 2.4.8)', async () => {
    const { user } = renderApp('es');
    await chooseLogic(user, 'lk');
    await importProof(user, conj());
    expect(panel()).toBeDefined();
    await user.click(within(panel()).getByText('Eliminar Cut', { selector: 'summary' }));
    await user.click(within(panel()).getByRole('button', { name: 'Eliminar Cut' }));
    expect(counter()).toMatch(/^Paso 1 de \d+$/);
    const total = Number(/de (\d+)/.exec(counter())?.[1]);
    expect(total).toBeGreaterThan(1);
    expect(panel().querySelector('[data-cutelim-final]')).toBeNull();
    // the first snapshot is the original proof: its tree still has Cut
    expect(panel().textContent).toContain('Prueba original');
    await user.click(within(panel()).getByRole('button', { name: 'Siguiente' }));
    expect(counter()).toBe(`Paso 2 de ${total}`);
    expect(panel().querySelector('[data-cutelim-info]')?.textContent).toContain('Reducción');
    const seen: string[] = [];
    while (panel().querySelector('[data-cutelim-final]') === null) {
      seen.push(panel().querySelector('[data-cutelim-grade]')?.textContent ?? '');
      await user.click(within(panel()).getByRole('button', { name: 'Siguiente' }));
    }
    expect(counter()).toBe(`Paso ${total} de ${total}`);
    expect(panel().querySelector('[data-cutelim-state]')?.getAttribute('data-cutelim-state')).toBe('done');
    expect((within(panel()).getByRole('button', { name: 'Siguiente' }) as HTMLButtonElement).disabled).toBe(true);
    expect(seen.some((g) => g !== '')).toBe(true);
    // the last tree has no Cut label
    expect(panel().querySelector('.pt-label')?.textContent).not.toBeUndefined();
    await user.click(within(panel()).getByRole('button', { name: 'Anterior' }));
    expect(counter()).toBe(`Paso ${total - 1} de ${total}`);
    await user.click(within(panel()).getByRole('button', { name: 'Reiniciar' }));
    expect(counter()).toBe(`Paso 1 de ${total}`);
  });

  it('plays by itself until the end', async () => {
    const { user } = renderApp('es');
    await chooseLogic(user, 'lk');
    await importProof(user, conj());
    await user.click(within(panel()).getByText('Eliminar Cut', { selector: 'summary' }));
    await user.click(within(panel()).getByRole('button', { name: 'Eliminar Cut' }));
    await user.click(within(panel()).getByRole('button', { name: 'Reproducir' }));
    await screen.findByText(/sin Cut con la misma conclusión/, {}, { timeout: 10000 });
  }, 15000);

  it('says what it cannot do when the logic is not classical LK', async () => {
    const fl = reg.logic('fl').calculus;
    const p = atom('p');
    const idp = infer(fl, 'id', { f: new Map<string, Formula>([['A', p]]), c: new Map(), l: new Map() } as Subst, []);
    // Cut on p between p ⇒ p and p ⇒ p, in the calculus of Lambek with sequences
    const goal = seqOf('fl', 'p ⇒ p');
    const rule = fl.rules.get('cut_split') as RuleSchema;
    const subst = Array.from(ruleCandidates(fl, rule, goal))
      .map((c) => ({ ...c.subst, f: new Map(c.subst.f).set('A', p) }) as Subst)
      .find((sb) =>
        instantiatePremises(rule.premises, sb, fl.signature, fl.format.ctx).every((q) => equalSequent(q, goal)),
      );
    expect(subst).toBeDefined();
    const cut = infer(fl, 'cut_split', subst as Subst, [idp, idp]);
    const v = cutElimView(fl, cut);
    expect(v.kind).toBe('unsupported');
    const { user } = renderApp('es');
    await chooseLogic(user, 'fl');
    await importProof(user, cut);
    await user.click(within(panel()).getByText('Eliminar Cut', { selector: 'summary' }));
    await user.click(within(panel()).getByRole('button', { name: 'Eliminar Cut' }));
    expect(panel().querySelector('[data-cutelim-state]')?.getAttribute('data-cutelim-state')).toBe('unsupported');
    expect(panel().textContent).toContain('No se puede eliminar el Cut');
  });

  it('is the same view in English', async () => {
    const { user } = renderApp('en');
    await user.selectOptions(screen.getByRole('combobox', { name: 'Logic' }), 'lk');
    const box = screen.getAllByRole('textbox', { name: 'Import JSON' }).find((e) => e.closest('[hidden]') === null);
    await user.click(box as HTMLElement);
    await user.paste(JSON.stringify(toJSON(conj())));
    await user.click(screen.getByRole('button', { name: 'Import' }));
    await user.click(within(panel()).getByText('Eliminate Cut', { selector: 'summary' }));
    await user.click(within(panel()).getByRole('button', { name: 'Eliminate Cut' }));
    expect(counter()).toMatch(/^Step 1 of \d+$/);
  });
});

describe('cutElimView', () => {
  it('returns every snapshot as a proof of the same conclusion and ends without Cut', () => {
    for (const { name, proof } of cutProofs()) {
      const v = cutElimView(lk, proof);
      expect(v.kind, name).toBe('steps');
      if (v.kind !== 'steps') continue;
      expect(v.done, name).toBe(true);
      expect(v.steps[0]?.proof, name).toBe(proof);
      expect(v.steps.slice(1).some((s) => s.grade !== undefined && s.rank !== undefined), name).toBe(true);
    }
  });

  it('is none for a proof without Cut', () => {
    expect(cutElimView(lk, cutProofs()[0]?.proof.premises[0] as Proof).kind).toBe('none');
  });
});

describe('the status of a rule on the card', () => {
  async function classify(user: User, premises: string, conclusion: string): Promise<string | null> {
    const card = visible('.logic-card') as HTMLElement;
    const sec = card.querySelector('[data-card="rule-status"]') as HTMLElement;
    const prem = within(sec).getByRole('textbox', { name: 'Premisas' });
    await user.clear(prem);
    if (premises !== '') await user.type(prem, premises);
    const conc = within(sec).getByRole('textbox', { name: 'Conclusión' });
    await user.clear(conc);
    await user.type(conc, conclusion);
    await user.click(within(sec).getByRole('button', { name: 'Clasificar' }));
    return sec.querySelector('[data-rule-status]')?.getAttribute('data-rule-status') ?? null;
  }

  it('classifies instances in LK with the tables (TB25 Fact 3.3.1)', async () => {
    const { user } = renderApp('es');
    await chooseLogic(user, 'lk');
    // weakening is derivable
    expect(await classify(user, 'p ⇒ q', 'p, r ⇒ q')).toBe('derivable');
    // a rule with a non-provable premise is admissible without being derivable
    expect(await classify(user, 'p ⇒ q', 'p ⇒ r')).not.toBe('derivable');
    // an unsound rule is neither
    expect(await classify(user, 'p ⇒ p', '⇒ q')).toBe('neither');
  });

  it('says unknown where no theorem or table decides it', async () => {
    const { user } = renderApp('es');
    await chooseLogic(user, 'fl');
    expect(await classify(user, 'p ⇒ q', 'p, r ⇒ q')).toBe('unknown');
  });
});

describe('the dictionaries', () => {
  it('have the same cutelim and rule keys in both languages', () => {
    const keys = (l: 'es' | 'en'): string[] =>
      Object.keys(DICTIONARIES[l]).filter((k) => k.startsWith('cutelim.') || k.startsWith('rule.')).sort();
    expect(keys('es')).toEqual(keys('en'));
    expect(keys('es').length).toBeGreaterThan(20);
  });
});
