// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// @vitest-environment jsdom

// The colour theme: it follows the operating system by default, the selector overrides it,
// and the choice survives a remount.

import { act, cleanup } from '@testing-library/react';
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest';
import { renderApp, screen } from './helpers';

type Listener = () => void;

/** A controllable `matchMedia` for the dark-scheme query. */
function fakeMatchMedia(initialDark: boolean) {
  let dark = initialDark;
  const listeners = new Set<Listener>();
  vi.stubGlobal('matchMedia', (query: string) => ({
    get matches() {
      return dark && query.includes('dark');
    },
    media: query,
    addEventListener: (_: string, l: Listener) => listeners.add(l),
    removeEventListener: (_: string, l: Listener) => listeners.delete(l),
  }));
  return {
    setDark(v: boolean) {
      dark = v;
      for (const l of [...listeners]) l();
    },
  };
}

const theme = () => document.documentElement.dataset['theme'];

beforeEach(() => {
  localStorage.clear();
  delete document.documentElement.dataset['theme'];
});
afterEach(() => {
  cleanup();
  vi.unstubAllGlobals();
});

describe('theme', () => {
  it('by default it follows matchMedia (dark)', () => {
    fakeMatchMedia(true);
    renderApp();
    expect(theme()).toBe('dark');
    expect(screen.getByRole('button', { name: 'Sistema' }).getAttribute('aria-pressed')).toBe(
      'true',
    );
  });

  it('by default it follows matchMedia (light), and reacts to the system changing', () => {
    const mm = fakeMatchMedia(false);
    renderApp();
    expect(theme()).toBe('light');
    act(() => mm.setDark(true));
    expect(theme()).toBe('dark');
  });

  it('the selector sets data-theme and the choice survives a remount', async () => {
    fakeMatchMedia(false);
    const { user } = renderApp();
    await user.click(screen.getByRole('button', { name: 'Oscuro' }));
    expect(theme()).toBe('dark');
    expect(localStorage.getItem('cqent.theme')).toBe('dark');
    cleanup();
    delete document.documentElement.dataset['theme'];
    const again = renderApp();
    expect(theme()).toBe('dark');
    await again.user.click(screen.getByRole('button', { name: 'Claro' }));
    expect(theme()).toBe('light');
    // a fixed choice ignores the system
    expect(screen.getByRole('button', { name: 'Claro' }).getAttribute('aria-pressed')).toBe('true');
  });

  it('works without matchMedia (it is light)', () => {
    vi.stubGlobal('matchMedia', undefined);
    renderApp();
    expect(theme()).toBe('light');
  });

  it('the theme buttons are translated', () => {
    fakeMatchMedia(false);
    renderApp('en');
    for (const name of ['System', 'Light', 'Dark']) {
      expect(screen.getByRole('button', { name })).toBeTruthy();
    }
  });

  it('the logo is an img with the accessible name and the visible text for screen readers', () => {
    fakeMatchMedia(false);
    renderApp();
    expect(screen.getAllByRole('img', { name: 'Cqen⊢' }).length).toBeGreaterThan(0);
  });
});
