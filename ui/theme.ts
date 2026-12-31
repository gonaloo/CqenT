// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Colour theme: «system» follows the operating system (matchMedia, and its changes), «light»
// and «dark» are fixed. The resolved theme is written to `<html data-theme>`; styles.css does
// the rest.

import { useCallback, useEffect, useState } from 'react';
import { loadTheme, saveTheme } from './session';
import type { ThemePref } from './session';

export type { ThemePref };
export type Theme = 'light' | 'dark';

const QUERY = '(prefers-color-scheme: dark)';

function mediaQuery(): MediaQueryList | null {
  return typeof window !== 'undefined' && typeof window.matchMedia === 'function'
    ? window.matchMedia(QUERY)
    : null;
}

/** The theme in effect for a preference. Without matchMedia (old engines, tests) it is light. */
export function resolveTheme(pref: ThemePref): Theme {
  if (pref !== 'system') return pref;
  return mediaQuery()?.matches === true ? 'dark' : 'light';
}

export function applyTheme(pref: ThemePref): void {
  document.documentElement.dataset['theme'] = resolveTheme(pref);
}

/** The stored preference, the setter, and the live resolution of «system». */
export function useTheme(): {
  readonly pref: ThemePref;
  readonly setPref: (p: ThemePref) => void;
} {
  const [pref, setPrefState] = useState<ThemePref>(loadTheme);
  useEffect(() => {
    applyTheme(pref);
    if (pref !== 'system') return undefined;
    const mq = mediaQuery();
    if (mq === null) return undefined;
    const onChange = () => applyTheme('system');
    mq.addEventListener('change', onChange);
    return () => mq.removeEventListener('change', onChange);
  }, [pref]);
  const setPref = useCallback((p: ThemePref) => {
    setPrefState(p);
    saveTheme(p);
  }, []);
  return { pref, setPref };
}
