// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// @vitest-environment jsdom

// The Constructor in first order (P6.3b): the palette binds a variable with its quantifier and the
// kernel judges the rules with an eigenvariable or a free term; the BP21 classification [BP21 p. 267].

import { screen } from '@testing-library/react';
import { describe, expect, it } from 'vitest';
import { describeCondition } from '../../ui/builder/axioms';
import { checkStep, readSequent } from '../../ui/builder/check';
import { paletteFor } from '../../ui/builder/palette';
import { fillHole, tokenize } from '../../ui/builder/tokens';
import { translate } from '../../ui/i18n';
import { classesOf, theoremOf } from '../../ui/lib/formula-class';
import { reg } from '../helpers/registry';
import { renderApp } from './helpers';

const logic = reg.logic('fo-g3c');
const sig = logic.calculus.signature;
const sq = (text: string) => {
  const r = readSequent(reg, logic, tokenize(text, sig));
  if (r.kind !== 'ok') throw new Error(text);
  return r.sequent;
};
const step = (rule: string, conclusion: string, ...premises: string[]) =>
  checkStep(logic.calculus, rule, sq(conclusion), premises.map(sq)).kind;

describe('first order in the Constructor', () => {
  it('offers quantifiers with variables, terms, and no quotation marks', () => {
    const p = paletteFor(logic, ['x', 'a']);
    const ids = (g: string) => p.groups.find((x) => x.id === g)?.items.map((i) => i.id) ?? [];
    expect(ids('quantifiers')).toEqual(['forall', 'exists']);
    expect(ids('connectives')).not.toContain('forall');
    expect(ids('terms')).toEqual(expect.arrayContaining(['x', 'a', 'f']));
    expect(ids('atoms')).not.toContain('x');
    expect(ids('quotes')).toEqual([]);
    expect(p.variables).toContain('y');
  });

  it('says the eigenvariable condition of R∀ and L∃', () => {
    const rules = paletteFor(logic).ruleGroups.flatMap((g) => g.rules);
    for (const id of ['forall_R', 'exists_L']) {
      const c = rules.find((r) => r.ruleId === id)?.conditions;
      expect(c, id).toBeDefined();
      const text = (c ?? []).map((x) => describeCondition(x, (k, q) => translate('es', k, q), sig));
      expect(text.join()).toContain('variable propia');
    }
  });

  it('the kernel judges R∀: a fresh variable passes, a free one is rejected', () => {
    expect(step('forall_R', '⇒ ∀x P(x)', '⇒ P(y)')).toBe('ok');
    expect(step('forall_R', 'P(y) ⇒ ∀x P(x)', 'P(y) ⇒ P(y)')).toBe('rejected');
    expect(step('forall_R', '⇒ ∀x P(x)')).toBe('waiting');
  });

  it('the kernel judges L∀ with the term read from the premise', () => {
    expect(step('forall_L', '∀x P(x) ⇒ P(a)', 'P(a), ∀x P(x) ⇒ P(a)')).toBe('ok');
    expect(step('forall_L', '∀x P(x) ⇒ Q(a)', 'Q(b), ∀x P(x) ⇒ Q(a)')).toBe('rejected');
  });

  it('a quantifier with its variable does not fill a formula hole', () => {
    const forall = paletteFor(logic).groups.find((g) => g.id === 'quantifiers')?.items[0]?.token;
    const hole = { kind: 'hole', text: 'C', sort: 'formula' } as const;
    expect(forall).toBeDefined();
    if (forall !== undefined) {
      expect(fillHole([hole], 0, [forall, { kind: 'atom', text: 'x' }])).toBeNull();
    }
  });
});

describe('BP21: classification of a formula [BP21 p. 267]', () => {
  const row = (logicId: string) => ({
    logicId,
    name: { es: logicId, en: logicId },
    group: 'classical' as never,
    tags: [],
    kind: 'semantic' as const,
    status: 'invalid' as const,
  });

  it('p ∧ ¬p is a falsity in CL and a contingency in LP', () => {
    const a = theoremOf(reg, 'lk', '⇒ p ∧ ¬p');
    expect(a).not.toBeNull();
    if (a === null) return;
    const classes = classesOf(reg, [row('cl'), row('kleene-basic:lp')], a);
    expect(classes.get('cl')).toBe('falsity');
    expect(classes.get('kleene-basic:lp')).toBe('contingency');
  });

  it('is only offered for ⇒ A', () => {
    expect(theoremOf(reg, 'lk', 'p ⇒ q')).toBeNull();
    expect(theoremOf(reg, 'lk', '⇒ p, q')).toBeNull();
  });
});

describe('the interface', () => {
  it('a quantifier button writes itself with the chosen variable', async () => {
    const { user } = renderApp('es');
    await user.click(screen.getByRole('button', { name: 'Constructor' }));
    await user.selectOptions(screen.getByRole('combobox', { name: 'Lógica' }), 'fo-g3c');
    await user.selectOptions(screen.getByLabelText('Variable ligada'), 'y');
    await user.click(screen.getByRole('button', { name: '∀y' }));
    expect(document.querySelector('.builder-main')?.textContent).toContain('∀');
    expect(document.querySelector('.builder-main')?.textContent).toContain('y');
  });

  it('a KLM logic shows that its base K enters as hypotheses', async () => {
    const { user } = renderApp('es');
    await user.selectOptions(screen.getByRole('combobox', { name: 'Lógica' }), 'klm-p');
    expect(document.querySelector('[data-knowledge-base]')?.textContent).toContain('hipótesis');
  });
});
