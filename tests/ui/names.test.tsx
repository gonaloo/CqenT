// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// @vitest-environment jsdom

// The interface of the truth predicate (P2.4): the panel «Nombres» (tables of the library with a
// parameter, names of the user, their denotation, the errors of the core explained), the palette
// of the builder, the state «vacuo», the counter-models with the value of `T n`, the labels
// «global (sustitucional)» and «válido (inexacto)», and the derivability from hypotheses, which
// says «no se encontró» and never «no derivable».

import { waitFor } from '@testing-library/react';
import { beforeEach, describe, expect, it } from 'vitest';
import { fromJSON, toJSON } from '../../core/export/json';
import { searchLogic } from '../../core/search/backward';
import { equalSequent } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import { DICTIONARIES } from '../../ui/i18n';
import { formulaOfKey } from '../../ui/lib/describe';
import { explainNames, namedRegistry, signatureFor, NO_NAMES } from '../../ui/lib/names';
import type { NamesEnv } from '../../ui/lib/names';
import { compute } from '../../ui/worker/compute';
import type { TableView } from '../../ui/worker/protocol';
import { reg } from '../helpers/registry';
import { renderApp, screen, within } from './helpers';

type User = ReturnType<typeof renderApp>['user'];

beforeEach(() => localStorage.clear());

const visible = (sel: string): HTMLElement | undefined =>
  [...document.querySelectorAll<HTMLElement>(sel)].find((e) => e.closest('[hidden]') === null);

const panel = (): HTMLElement => visible('.names-panel') as HTMLElement;

async function chooseLogic(user: User, id: string) {
  await user.selectOptions(screen.getByRole('combobox', { name: 'Lógica' }), id);
}

async function openPanel(user: User) {
  const p = panel();
  expect(p).toBeDefined();
  await user.click(within(p).getByText('Nombres', { selector: 'summary', exact: false }));
  return p;
}

async function addTable(user: User, id: string) {
  const p = panel();
  await user.selectOptions(within(p).getByRole('combobox', { name: 'Tabla de la biblioteca' }), id);
  await user.click(within(p).getByRole('button', { name: 'Agregar tabla' }));
}

async function addOwn(user: User, name: string, den: string) {
  const p = panel();
  await user.type(within(p).getByRole('textbox', { name: 'Nombre' }), name);
  await user.type(within(p).getByRole('textbox', { name: 'Denotación' }), den);
  await user.click(within(p).getByRole('button', { name: 'Agregar nombre' }));
}

const denotations = (): string => (panel().querySelector('[data-names-denotations]')?.textContent ?? '');
const namesError = (): HTMLElement | null => panel().querySelector('[data-names-error]');

describe('the panel «Nombres»', () => {
  it('is offered only by a logic that has a truth predicate', async () => {
    const { user } = renderApp('es');
    expect(visible('.names-panel')).toBeUndefined();
    await chooseLogic(user, 'st-t');
    expect(visible('.names-panel')).toBeDefined();
    await chooseLogic(user, 'lk');
    expect(visible('.names-panel')).toBeUndefined();
  });

  it('picks a table of the library and shows what each name denotes', async () => {
    const { user } = renderApp('es');
    await chooseLogic(user, 'st-t');
    await openPanel(user);
    expect(denotations()).toContain('Sin nombres declarados');
    await addTable(user, 'liar');
    expect(denotations()).toContain('λ ↦ ¬T λ');
    expect(namesError()).toBeNull();
    // two tables at once, with their names
    await addTable(user, 'truth-teller');
    expect(denotations()).toContain('t ↦ T t');
    expect(denotations()).toContain('λ ↦ ¬T λ');
  });

  it('a table with a parameter asks for its formula, and says so when it is missing', async () => {
    const { user } = renderApp('es');
    await chooseLogic(user, 'st-t');
    await openPanel(user);
    await addTable(user, 'curry');
    const field = within(panel()).getByRole('textbox', { name: 'Fórmula para B' });
    // st-t has no ⊥, so the parameter starts as the letter p
    expect((field as HTMLInputElement).value).toBe('p');
    expect(denotations()).toContain('c ↦ T c ⊃ p');
    await user.clear(field);
    expect(namesError()?.dataset['namesError']).toBe('names.err.missingParam');
    expect(namesError()?.textContent).toContain('Falta la fórmula del parámetro B');
    await user.type(field, '¬q');
    expect(namesError()).toBeNull();
    expect(denotations()).toContain('c ↦ T c ⊃ ¬q');
  });

  it('the errors of the core are explained: a cycle, a repeated name, an undeclared name, an empty denotation', async () => {
    const { user } = renderApp('es');
    await chooseLogic(user, 'st-t');
    await openPanel(user);
    await addOwn(user, 'μ', '¬μ');
    expect(namesError()?.dataset['namesError']).toBe('names.err.cycle');
    expect(namesError()?.textContent).toContain('escribe T delante del nombre');
    await user.click(within(panel()).getByRole('button', { name: 'Quitar el nombre μ' }));
    expect(namesError()).toBeNull();
    // a name that nobody declared cannot even be read inside a denotation
    await addOwn(user, 'μ', '¬T ν');
    expect(namesError()?.dataset['namesError']).toBe('names.err.denotation');
    await user.click(within(panel()).getByRole('button', { name: 'Quitar el nombre μ' }));
    await addTable(user, 'liar');
    await addOwn(user, 'λ', '¬T λ');
    expect(namesError()?.dataset['namesError']).toBe('names.err.twice');
    await user.click(within(panel()).getByRole('button', { name: 'Quitar el nombre λ' }));
    await addOwn(user, 'κ', '¬T κ');
    expect(namesError()).toBeNull();
    expect(denotations()).toContain('κ ↦ ¬T κ');
    await user.click(within(panel()).getByRole('button', { name: 'Quitar todos los nombres' }));
    expect(panel().textContent).toContain('Sin nombres declarados');
  });

  it('every message of the core that the panel can meet has its explanation', () => {
    const keys = [
      "Names 'curry': missing the parameter 'B'",
      "Names 'curry': parameter 'B': bad",
      "Name 'a' is declared twice",
      "Names 'x': 'a' -> 'b' -> 'a': a name cannot abbreviate itself",
      "The denotation of 'a' mentions the undeclared name 'b'",
      "Name 'T' collides with the symbol of predicate 'tr'",
      "Name 'x' collides with the primary glyph '∧' of connective 'and'",
      "Invalid name 'a b'",
      "Names 'custom': denotation of 'a': is empty",
      "Names 'custom': denotation of 'a': Unexpected token at position 3",
      "Unknown table of names 'zz'",
      'something else',
    ].map((m) => explainNames(m).key);
    expect(keys).toEqual([
      'names.err.missingParam',
      'names.err.param',
      'names.err.twice',
      'names.err.cycle',
      'names.err.undeclared',
      'names.err.predicate',
      'names.err.glyph',
      'names.err.invalid',
      'names.err.empty',
      'names.err.denotation',
      'names.err.unknownTable',
      'names.err.other',
    ]);
  });
});

describe('the names reach the parser, the search and the proof', () => {
  it('the prover reads the goal with the names and the search proof is replayed by the kernel', async () => {
    const { user } = renderApp('es');
    await chooseLogic(user, 'st-t');
    await openPanel(user);
    await addTable(user, 'liar');
    await user.type(screen.getByRole('textbox', { name: 'Objetivo' }), 'T λ ⇒ ¬T λ');
    await user.click(screen.getByRole('button', { name: 'Comenzar' }));
    // the formulas are typeset (KaTeX): the text of the tree has `T` and `λ` together
    expect(visible('.prover .tree-scroll')?.textContent).toContain('Tλ');
    await user.click(screen.getByRole('button', { name: 'Buscar prueba' }));
    await waitFor(() => expect(document.querySelector('.badge-verified')).not.toBeNull(), { timeout: 30000 });
    expect(visible('.prover .tree-scroll')?.textContent).toContain('Tλ');
  });

  it('changing the names drops the proof in progress', async () => {
    const { user } = renderApp('es');
    await chooseLogic(user, 'st-t');
    await openPanel(user);
    await addTable(user, 'liar');
    await user.type(screen.getByRole('textbox', { name: 'Objetivo' }), 'T λ ⇒ ¬T λ');
    await user.click(screen.getByRole('button', { name: 'Comenzar' }));
    expect(visible('.prover .tree-scroll')).toBeDefined();
    await user.click(within(panel()).getByRole('button', { name: 'Quitar la tabla liar' }));
    expect(visible('.prover .tree-scroll')).toBeUndefined();
  });

  it('a goal with a name that is not declared is a parse error, not a silent atom', async () => {
    const { user } = renderApp('es');
    await chooseLogic(user, 'st-t');
    await user.type(screen.getByRole('textbox', { name: 'Objetivo' }), 'T ζ ⇒ p');
    await user.click(screen.getByRole('button', { name: 'Comenzar' }));
    expect(screen.getByRole('alert').textContent).toMatch(/ζ|name|nombre|position/i);
  });
});

describe('the palette of the builder', () => {
  const group = (g: string): string[] =>
    [...(visible('.builder')?.querySelectorAll(`.palette-group[data-group="${g}"] .palette-item`) ?? [])].map(
      (e) => e.textContent ?? '',
    );

  it('offers T, the names of the table and the marks of a quotation, and builds the text', async () => {
    const { user } = renderApp('es');
    await chooseLogic(user, 'st-t');
    await user.click(screen.getByRole('button', { name: 'Constructor' }));
    expect(group('predicates')).toEqual(['T']);
    expect(group('quotes')).toEqual(['⌜', '⌝']);
    expect(group('names')).toEqual([]);
    await openPanel(user);
    await addTable(user, 'liar');
    expect(group('names')).toEqual(['λ']);
    const btn = (name: string) =>
      [...(visible('.builder')?.querySelectorAll<HTMLElement>('.palette-item') ?? [])].find(
        (e) => e.textContent === name,
      ) as HTMLElement;
    expect(btn('λ').title).toContain('¬T λ');
    await user.click(btn('T'));
    await user.click(btn('λ'));
    await user.click(btn('⇒'));
    await user.click(btn('T'));
    await user.click(btn('⌜'));
    await user.click(btn('p'));
    await user.click(btn('⌝'));
    const text = [...(visible('.builder')?.querySelectorAll('[data-node-id="1"] > .dt-conclusion .token-slot .token') ?? [])]
      .map((e) => e.textContent)
      .join(' ');
    expect(text).toBe('T λ ⇒ T ⌜ p ⌝');
  });

  it('a logic without a predicate offers none of it, and no atom is a declared name', async () => {
    const { user } = renderApp('es');
    await chooseLogic(user, 'lk');
    await user.click(screen.getByRole('button', { name: 'Constructor' }));
    expect(group('predicates')).toEqual([]);
    expect(group('names')).toEqual([]);
    expect(group('quotes')).toEqual([]);
    // with the names of a table, `s` is a name and stops being an atom of the palette
    await user.click(screen.getByRole('button', { name: 'Demostrador' }));
    await chooseLogic(user, 'st-t');
    await openPanel(user);
    await addTable(user, 'simple-liar');
    await user.click(screen.getByRole('button', { name: 'Constructor' }));
    expect(group('atoms')).not.toContain('s');
    expect(group('names')).toEqual(['s', 'm']);
  });
});

const names = (...ids: string[]): NamesEnv => ({ tables: ids.map((id) => ({ id, args: {} })), custom: [] });

function table(text: string, language: string, env: NamesEnv, extras: Record<string, string> = {}, notion = 'default'): TableView {
  const r = compute({
    kind: 'table',
    extras,
    names: env,
    text,
    language,
    notion: notion as 'default',
    maxLevel: 2,
  });
  if (r.kind !== 'table') throw new Error(JSON.stringify(r));
  return r.table;
}

describe('the table with names', () => {
  it('the logics whose language lacks the predicate say «fuera del lenguaje», never invalid', () => {
    const t = table('λ ⇒ ¬λ', 'st-t', names('liar'));
    const out = t.rows.filter((r) => r.logicId === 'lk');
    expect(out.length).toBeGreaterThan(0);
    for (const r of out) {
      expect(r.status).toBe('out-of-language');
      expect(r.missing).toContain('T');
    }
    // the logics that do have the predicate answer, each with the table read in its own signature
    expect(t.rows.find((r) => r.logicId === 'st-t' && r.kind === 'semantic')?.status).toBe('valid');
    expect(t.rows.find((r) => r.logicId === 'st-t' && r.kind === 'calculus')?.status).toBe('derivable');
  });

  it('the lógicas without a semantics of their own do not break the table', () => {
    const t = table('λ ⇒ ¬λ', 'st-t', names('liar'));
    for (const id of ['lkr', 'lkr-plus', 'lkr-val', 'sttv']) {
      const rows = t.rows.filter((r) => r.logicId === id);
      expect(rows.length, id).toBeGreaterThan(0);
      expect(rows.every((r) => r.kind === 'calculus'), id).toBe(true);
    }
  });

  it('a counter-model gives the value of T n', () => {
    const t = table('p ⇒ λ', 'st-t', names('liar'));
    const bad = t.rows.find((r) => r.status === 'invalid' && r.model?.kind === 'valuation');
    expect(bad).toBeDefined();
    expect(bad?.model?.kind === 'valuation' ? bad.model.text : '').toMatch(/T λ=/);
  });

  it('a space of valuations with no member is «vacuo», never valid and never counted as valid', () => {
    const user = `cqent: 1
kind: logic
id: cl2-t
name: { es: "CL con T (dos valores)", en: "CL with T (two values)" }
extends: st-t
semantics:
  kind: standard
  matrix: cl2
  standard: { prem: { values: ["1"] }, conc: { values: ["1"] } }
  valuations: { base: atoms, fixpoint: tr }
`;
    for (const text of ['p ⇒ p', 'p ⇒ q', '⇒']) {
      const t = table(text, 'cl2-t', names('liar'), { 'u.yaml': user });
      const row = t.rows.find((r) => r.logicId === 'cl2-t' && r.kind === 'semantic');
      expect(row?.status, text).toBe('vacuous');
      expect(row?.model?.kind).toBe('vacuous');
    }
  });

  it('the page shows «Vacuo» with its explanation, and the tag marks it as such', async () => {
    const user0 = `cqent: 1
kind: logic
id: cl2-t
name: { es: "CL con T (dos valores)", en: "CL with T (two values)" }
extends: st-t
semantics:
  kind: standard
  matrix: cl2
  standard: { prem: { values: ["1"] }, conc: { values: ["1"] } }
  valuations: { base: atoms, fixpoint: tr }
`;
    const { user } = renderApp('es', { 'u.yaml': user0 });
    await user.click(screen.getByRole('button', { name: /¿En qué lógicas vale\?/ }));
    await user.selectOptions(screen.getByRole('combobox', { name: 'Lenguaje de la entrada' }), 'cl2-t');
    const p = panel();
    await user.click(within(p).getByText('Nombres', { selector: 'summary', exact: false }));
    await user.selectOptions(within(p).getByRole('combobox', { name: 'Tabla de la biblioteca' }), 'liar');
    await user.click(within(p).getByRole('button', { name: 'Agregar tabla' }));
    await user.type(screen.getByRole('textbox', { name: 'Inferencia o metainferencia' }), 'p ⇒ p');
    await user.click(screen.getByRole('button', { name: 'Calcular' }));
    await waitFor(() => expect(document.querySelector('.table-result')).not.toBeNull(), { timeout: 30000 });
    const row = document.querySelector<HTMLElement>('tr.where-row[data-logic="cl2-t"][data-kind="semantic"]');
    expect(row?.dataset['status']).toBe('vacuous');
    expect(row?.textContent).toContain('Vacuo');
    await user.click(within(row as HTMLElement).getByRole('button'));
    const details = document.querySelector('.details-row') as HTMLElement;
    expect(details.textContent).toContain('nunca cuenta como válido');
    expect(details.textContent).not.toContain('Verificado sobre todas las valuaciones');
  });

  it('a name that the language cannot read is an error that is explained, not a silent atom', () => {
    const r = compute({
      kind: 'table',
      extras: {},
      names: names('curry'),
      text: 'c ⇒ c',
      language: 'st-t',
      notion: 'default',
      maxLevel: 2,
    });
    expect(r.kind).toBe('error');
    if (r.kind === 'error') {
      expect(r.error.kind).toBe('names');
      expect(explainNames(r.error.message).key).toBe('names.err.missingParam');
    }
  });
});

describe('global-substitutional validity of a schema', () => {
  it('«válido» of a schema that is not exact is labelled as such; a counter-instance is shown', async () => {
    const t = table('[A ⇒ B ; B ⇒ C] ⇒₁ [A ⇒ C]', 'st-t', NO_NAMES, {}, 'globalSubst');
    const valid = t.rows.filter((r) => r.status === 'valid');
    expect(valid.length).toBeGreaterThan(0);
    expect(valid.every((r) => r.notion === 'globalSubst' || r.notion === 'global')).toBe(true);
    expect(valid.some((r) => r.inexact === true)).toBe(true);
    const bad = table('[⇒ A] ⇒₁ [⇒ B]', 'st-t', NO_NAMES, {}, 'globalSubst').rows.find((r) => r.status === 'invalid');
    expect(bad?.model?.kind).toBe('instance');
  });

  it('the page writes «global (sustitucional)» and «Válido (inexacto)»', async () => {
    const { user } = renderApp('es');
    await user.click(screen.getByRole('button', { name: /¿En qué lógicas vale\?/ }));
    await user.selectOptions(screen.getByRole('combobox', { name: 'Noción de validez' }), 'globalSubst');
    expect(document.querySelector('[data-hint="schema"]')).not.toBeNull();
    await user.click(screen.getByRole('textbox', { name: 'Inferencia o metainferencia' }));
    await user.paste('[A ⇒ B ; B ⇒ C] ⇒₁ [A ⇒ C]');
    await user.click(screen.getByRole('button', { name: 'Calcular' }));
    await waitFor(() => expect(document.querySelector('.table-result')).not.toBeNull(), { timeout: 30000 });
    const cell = document.querySelector<HTMLElement>('td.cell-valid[data-inexact]');
    expect(cell).not.toBeNull();
    expect(cell?.textContent).toContain('Válido (inexacto)');
    await user.click(within(cell as HTMLElement).getByRole('button'));
    expect(document.querySelector('.details-row')?.textContent).toContain('global (sustitucional)');
    expect(document.querySelector('.details-row')?.textContent).toContain('no es exacta');
  });
});

describe('derivability from hypotheses', () => {
  async function start(user: User, goal: string) {
    await chooseLogic(user, 'lkr');
    await user.type(screen.getByRole('textbox', { name: 'Objetivo' }), goal);
    await user.click(screen.getByRole('button', { name: 'Comenzar' }));
  }
  const hypBox = (): HTMLTextAreaElement =>
    screen.getByRole('textbox', { name: 'Hipótesis (una por línea)' });

  it('a derivation is found and checked; its badge says that it depends on hypotheses', async () => {
    const { user } = renderApp('es');
    await start(user, 'p, r ⇒ q');
    await user.click(screen.getByText('Derivar desde hipótesis', { selector: 'summary' }));
    await user.type(hypBox(), 'p ⇒ q');
    await user.click(screen.getByRole('button', { name: 'Buscar derivación' }));
    await waitFor(() => expect(document.querySelector('[data-hyp="proved"]')).not.toBeNull(), { timeout: 30000 });
    expect(document.querySelector('.badge-hypotheses')).not.toBeNull();
    expect(document.querySelector('.prover .badge-verified')).toBeNull();
  });

  it('not finding one says «no se encontró», never «no derivable»', async () => {
    const { user } = renderApp('es');
    await start(user, '⇒ s');
    await user.click(screen.getByText('Derivar desde hipótesis', { selector: 'summary' }));
    await user.type(hypBox(), 'p ⇒ q');
    await user.click(screen.getByRole('button', { name: 'Buscar derivación' }));
    await waitFor(() => expect(document.querySelector('[data-hyp="not-found"]')).not.toBeNull(), { timeout: 30000 });
    const text = document.querySelector('[data-hyp="not-found"]')?.textContent ?? '';
    expect(text).toContain('No se encontró');
    expect(text).not.toContain('No derivable');
    expect(document.querySelector('.prover [data-state="not-derivable"]')).toBeNull();
  });
});

describe('both languages', () => {
  it('the panel and the states are written in English too', async () => {
    const { user } = renderApp('en');
    await user.selectOptions(screen.getByRole('combobox', { name: 'Logic' }), 'st-t');
    const p = panel();
    await user.click(within(p).getByText('Names', { selector: 'summary', exact: false }));
    await user.selectOptions(within(p).getByRole('combobox', { name: 'Table of the library' }), 'liar');
    await user.click(within(p).getByRole('button', { name: 'Add table' }));
    expect(denotations()).toContain('λ ↦ ¬T λ');
  });

  it('the keys of the new states exist in both dictionaries', () => {
    for (const lang of ['es', 'en'] as const) {
      for (const k of ['cell.vacuous', 'cell.validInexact', 'notion.globalSubst', 'detail.vacuous', 'hyp.notFound']) {
        expect(DICTIONARIES[lang][k]?.trim(), `${lang}:${k}`).toBeTruthy();
      }
    }
    expect(signatureFor(reg, reg.logic('st-t').calculus.signature, names('liar')).names.size).toBe(1);
  });
});

describe('the card, the unknown answers and the formats of the model', () => {
  it('the card of a logic without a semantics shows its scope, what is omitted and the sources not consulted', async () => {
    const { user } = renderApp('es');
    for (const id of ['lkr', 'lkr-plus', 'lkr-val', 'sttv']) {
      await chooseLogic(user, id);
      const card = visible('.logic-card') as HTMLElement;
      const scope = reg.logic(id).scope;
      expect(scope, id).toBeDefined();
      expect(card.querySelector('[data-card="scope"]')?.textContent, id).toContain(scope?.es ?? '?');
      for (const m of scope?.missing_sources ?? []) {
        expect(card.querySelector('[data-card="missing-sources"]')?.textContent, id).toContain(m);
      }
      for (const o of scope?.omitted ?? []) {
        expect(card.querySelector('[data-card="omitted"]')?.textContent, id).toContain(o);
      }
    }
  });

  it('a search that ends in «desconocido» says why, and does not say «no derivable»', async () => {
    const { user } = renderApp('es');
    await chooseLogic(user, 'lkr');
    await user.type(screen.getByRole('textbox', { name: 'Objetivo' }), '⇒ s');
    await user.click(screen.getByRole('button', { name: 'Comenzar' }));
    await user.click(screen.getByRole('button', { name: 'Buscar prueba' }));
    await waitFor(() => expect(visible('.prover .notice-unknown')).toBeDefined(), { timeout: 30000 });
    const note = visible('.prover .notice-unknown') as HTMLElement;
    expect(note.querySelector('.unknown-why')?.getAttribute('data-reason')).not.toBe('unspecified');
    expect(note.textContent).toContain('no muestra que el secuente sea inválido');
    expect(visible('.prover [data-state="not-derivable"]')).toBeUndefined();
  });

  it('the keys of a valuation with T are read back as formulas, names and quotations included', () => {
    expect(formulaOfKey('@tr($"λ")')).toEqual({ kind: 'pred', op: 'tr', args: [{ kind: 'name', id: 'λ' }] });
    expect(formulaOfKey('@tr(⌜"p"⌝)')).toEqual({
      kind: 'pred',
      op: 'tr',
      args: [{ kind: 'quote', body: { kind: 'atom', name: 'p' } }],
    });
    expect(formulaOfKey('@tr($"λ"')).toBeNull();
  });

  it('a proof with T, a name and a quotation goes through JSON and back, replayed by the kernel', () => {
    const named = namedRegistry(reg, names('liar')).reg;
    const l = named.logic('st-t');
    const goal = parseSequent('T ⌜p⌝ ⇒ T ⌜p⌝, T λ', l.calculus.signature, 'set', l.calculus.format.arrow);
    const r = searchLogic(named, 'st-t', goal);
    expect(r.status).toBe('proved');
    if (r.status !== 'proved') return;
    const json = toJSON(r.proof);
    const back = fromJSON(JSON.parse(JSON.stringify(json)), named);
    expect(equalSequent(back.conclusion, r.proof.conclusion)).toBe(true);
    // without the table the proof does not read: the file is not trusted
    expect(() => fromJSON(JSON.parse(JSON.stringify(json)), reg)).toThrow();
  });
});
