// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Session storage: the interface language, the colour theme and the logics defined by the user (YAML texts).
// Everything is optional: without localStorage (tests, private mode) the session is in memory.

export type Lang = 'es' | 'en';
export type ThemePref = 'system' | 'light' | 'dark';

const LANG_KEY = 'cqent.lang';
const THEME_KEY = 'cqent.theme';
const LOGICS_KEY = 'cqent.userLogics';

function storage(): Storage | null {
  try {
    return typeof localStorage === 'undefined' ? null : localStorage;
  } catch {
    return null;
  }
}

export function loadLang(): Lang {
  const v = storage()?.getItem(LANG_KEY);
  return v === 'en' ? 'en' : 'es';
}

export function saveLang(lang: Lang): void {
  storage()?.setItem(LANG_KEY, lang);
}

export function loadTheme(): ThemePref {
  const v = storage()?.getItem(THEME_KEY);
  return v === 'light' || v === 'dark' ? v : 'system';
}

export function saveTheme(theme: ThemePref): void {
  storage()?.setItem(THEME_KEY, theme);
}

export function loadUserTexts(): Record<string, string> {
  try {
    const raw = storage()?.getItem(LOGICS_KEY);
    if (raw === null || raw === undefined) return {};
    const v: unknown = JSON.parse(raw);
    if (typeof v !== 'object' || v === null || Array.isArray(v)) return {};
    return Object.fromEntries(
      Object.entries(v).filter((e): e is [string, string] => typeof e[1] === 'string'),
    );
  } catch {
    return {};
  }
}

export function saveUserTexts(texts: Readonly<Record<string, string>>): void {
  storage()?.setItem(LOGICS_KEY, JSON.stringify(texts));
}
