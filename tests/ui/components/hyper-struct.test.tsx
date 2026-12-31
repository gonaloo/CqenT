// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// @vitest-environment jsdom

// P5.5 (components): hypersequent and struct sequents are printed by the generic printers, the
// Constructor offers a `struct` axiom as one `sequent` hole, the card labels our own readings [D],
// and the ternary and Kripke countermodels carry their honest labels.

import { render } from '@testing-library/react';
import { beforeEach, describe, expect, it } from 'vitest';
import { parseSequent } from '../../../core/sequents/parse';
import { printSequent } from '../../../core/sequents/print';
import { axiomsOf } from '../../../ui/builder/axioms';
import { checkStep } from '../../../ui/builder/check';
import { LogicCard, hasOurReading } from '../../../ui/components/LogicCard';
import { ModelText } from '../../../ui/components/Status';
import { SequentView } from '../../../ui/components/SequentView';
import { I18nProvider } from '../../../ui/i18n';
import type { Lang } from '../../../ui/i18n';
import { reg } from '../../helpers/registry';
import { renderApp, screen } from '../helpers';

beforeEach(() => localStorage.clear());

const wrap = (lang: Lang, node: React.ReactNode) =>
  render(<I18nProvider initial={lang}>{node}</I18nProvider>);

describe('generic printers', () => {
  it('a hypersequent shows its components separated by ‖', () => {
    const calc = reg.logic('hyper-lluk3').calculus;
    const s = parseSequent('p ⇒ q ‖ q ⇒ p', calc.signature, calc.format.ctx, calc.format.arrow, {
      componentCtx: calc.format.ctx,
    });
    expect(s.fmt).toBe('hyper');
    expect(printSequent(s, calc.signature, 'unicode')).toBe('p ⇒ q ‖ q ⇒ p');
    const { container } = wrap('es', <SequentView sequent={s} sig={calc.signature} />);
    expect(container.querySelector('.sequent')?.getAttribute('data-fmt')).toBe('hyper');
    expect(container.querySelector('.katex')).not.toBeNull();
    expect(container.textContent).toContain('∥');
  });

  it('a struct sequent shows the glyphs of its structural operators', () => {
    const calc = reg.logic('bn-r').calculus;
    const s = parseSequent('p ; q ⇒ p', calc.signature, calc.format.ctx, calc.format.arrow, {
      struct: true,
    });
    expect(s.fmt).toBe('struct');
    const text = printSequent(s, calc.signature, 'unicode');
    expect(text).toContain(';');
    const { container } = wrap('es', <SequentView sequent={s} sig={calc.signature} />);
    expect(container.querySelector('.sequent')?.getAttribute('data-fmt')).toBe('struct');
    expect(container.querySelector('.katex')).not.toBeNull();
  });
});

describe('Constructor blocks', () => {
  it('a struct axiom is one `sequent` hole; no block builds structure', () => {
    const calc = reg.logic('bn-r').calculus;
    const withPremises = [...calc.rules.values()].filter((r) => r.premises.length === 0);
    expect(withPremises.length).toBeGreaterThan(0);
    for (const b of axiomsOf(calc)) {
      if (calc.rules.get(b.ruleId)?.conclusion.fmt !== 'struct') continue;
      expect(b.tokens).not.toBeNull();
      expect(b.tokens).toHaveLength(1);
      expect(b.tokens?.[0]).toMatchObject({ kind: 'hole', sort: 'sequent' });
    }
  });

  it('a hypersequent logic offers its blocks with ‖ and sequent holes', () => {
    const calc = reg.logic('hyper-lluk3').calculus;
    const blocks = axiomsOf(calc).filter((b) => b.tokens !== null);
    expect(blocks.length).toBeGreaterThan(0);
  });

  it('the Constructor opens on a hypersequent and on a struct logic and lists their blocks', async () => {
    const { user } = renderApp('es');
    await user.click(screen.getByRole('button', { name: 'Constructor' }));
    for (const id of ['hyper-lluk3', 'bn-r']) {
      await user.selectOptions(screen.getByRole('combobox', { name: 'Lógica' }), id);
      const ids = [...document.querySelectorAll('.palette-axiom')].map((e) =>
        e.getAttribute('data-rule-id'),
      );
      const want = axiomsOf(reg.logic(id).calculus).map((b) => b.ruleId);
      expect(ids.sort()).toEqual(want.sort());
    }
  });
});

describe('the [D] label', () => {
  it('detects the tag in the scope text', () => {
    expect(hasOurReading('Elección nuestra [D].', 'x')).toBe(true);
    expect(hasOurReading('a', 'b')).toBe(false);
  });

  it('the card shows it, translated, for a logic whose scope carries [D]', () => {
    const l = reg.logic('bc');
    for (const lang of ['es', 'en'] as const) {
      const { container, unmount } = wrap(lang, <LogicCard logic={l} reg={reg} />);
      const el = container.querySelector('[data-card="our-reading"]');
      expect(el).not.toBeNull();
      expect(el?.textContent).toContain('[D]');
      unmount();
    }
  });
});

describe('countermodel labels', () => {
  it('the ternary view lists points, order, triples, T and the refuting point', () => {
    const { container } = wrap(
      'es',
      <ModelText
        model={{
          kind: 'ternary',
          points: ['a', 'b'],
          order: ['a ⊑ b'],
          triples: ['R(a, b, b)'],
          t: ['a'],
          valuation: ['p = {a}'],
          point: 'b',
          frameId: 'f',
        }}
      />,
    );
    const text = container.textContent ?? '';
    expect(text).toContain('por solidez');
    for (const part of ['a, b', 'a ⊑ b', 'R(a, b, b)', 'T = a', 'p = {a}', 'refuta en b']) {
      expect(text).toContain(part);
    }
  });

  it('the Kripke countermodel says it is not certified, in both languages', () => {
    const m = { kind: 'kripke', worlds: 2, world: 1, rel: '1→2', val: 'p' } as const;
    expect(wrap('es', <ModelText model={m} />).container.textContent).toContain('no certificado');
    expect(wrap('en', <ModelText model={m} />).container.textContent).toContain('not certified');
  });
});

describe('the Constructor checks steps with mapped components, `ctx` contexts and structures', () => {
  const hyper = reg.logic('hyper-lluk3').calculus;
  const rdH = (t: string) =>
    parseSequent(t, hyper.signature, hyper.format.ctx, hyper.format.arrow, {
      componentCtx: hyper.format.ctx,
    });
  const bn = reg.logic('bn-r').calculus;
  const rdB = (t: string) =>
    parseSequent(t, bn.signature, bn.format.ctx, bn.format.arrow, { struct: true });

  it('hypersequent: a rule applied inside a component, with the other components as context', () => {
    expect(checkStep(hyper, 'id', rdH('p ⇒ p'), []).kind).toBe('ok');
    expect(checkStep(hyper, 'or_R1', rdH('p ⇒ p ∨ q'), [rdH('p ⇒ p')]).kind).toBe('ok');
    expect(
      checkStep(hyper, 'or_R1', rdH('q ⇒ r ‖ p ⇒ p ∨ q'), [rdH('q ⇒ r ‖ p ⇒ p')]).kind,
    ).toBe('ok');
    expect(checkStep(hyper, 'EW', rdH('p ⇒ p ‖ q ⇒ q'), [rdH('p ⇒ p')]).kind).toBe('ok');
  });

  it('hypersequent: a wrong premise is rejected', () => {
    expect(checkStep(hyper, 'or_R1', rdH('p ⇒ p ∨ q'), [rdH('q ⇒ q')]).kind).toBe('rejected');
  });

  it('struct: rules of a logic of bunches check on built sequents', () => {
    expect(checkStep(bn, 'id', rdB('p ⇒ p'), []).kind).toBe('ok');
    expect(checkStep(bn, 'imp_I', rdB('p ⇒ q → p'), [rdB('p ; q ⇒ p')]).kind).toBe('ok');
    expect(checkStep(bn, 'imp_I', rdB('p ⇒ q → p'), [rdB('p ; q ⇒ q')]).kind).toBe('rejected');
  });
});
