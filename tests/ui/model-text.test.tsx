// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// @vitest-environment jsdom

import { cleanup, render } from '@testing-library/react';
import { afterEach, describe, expect, it } from 'vitest';
import { ModelText } from '../../ui/components/Status';
import { I18nProvider } from '../../ui/i18n';
import type { ModelView } from '../../ui/lib/describe';

afterEach(() => cleanup());

const text = (model: ModelView): string =>
  render(
    <I18nProvider initial="es">
      <ModelText model={model} />
    </I18nProvider>,
  ).container.textContent ?? '';

describe('ModelText: first order and KLM', () => {
  it('writes a finite first-order countermodel', () => {
    const s = text({
      kind: 'fo',
      domain: ['0', '1'],
      functions: ['a = 0'],
      predicates: ['P = {0}'],
      assignment: ['x = 1'],
    });
    expect(s).toContain('dominio {0, 1}');
    expect(s).toContain('a = 0; P = {0}');
    expect(s).toContain('asignación: x = 1');
  });

  it('a bounded search does not prove validity, and says when it was cut', () => {
    const bound = text({ kind: 'fo-bound', upTo: 3, exhausted: false });
    expect(bound).toContain('hasta 3 elementos');
    expect(bound).toContain('no prueba validez');
    cleanup();
    expect(text({ kind: 'fo-bound', upTo: 2, exhausted: true })).toContain('se cortó');
  });

  it('writes a preferential model', () => {
    const s = text({
      kind: 'preferential',
      modelKind: 'preferential',
      states: [
        { name: 's1', worlds: ['p=1, q=0'] },
        { name: 's2', worlds: ['p=1, q=1'] },
      ],
      order: ['s1 ≺ s2'],
    });
    expect(s).toContain('s1 {p=1, q=0}; s2 {p=1, q=1}');
    expect(s).toContain('s1 ≺ s2');
  });

  it('writes the refuting world of M', () => {
    expect(text({ kind: 'klm-monotone', valuation: 'p=1, q=0' })).toContain('mundo p=1, q=0');
  });
});
