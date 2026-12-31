// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Interface texts: Spanish (default) and English. The dictionaries are flat JSON files
// (ui/i18n/es.json, en.json) whose leading "$comment" member carries the license notice, since
// JSON cannot hold comments; a test checks that both have exactly the same keys.

import { createContext, useCallback, useContext, useMemo, useState } from 'react';
import type { ReactNode } from 'react';
import { loadLang, saveLang } from '../session';
import type { Lang } from '../session';
import en from './en.json';
import es from './es.json';

export type { Lang };
export type Key = Exclude<keyof typeof es, '$comment'>;
export type Params = Readonly<Record<string, string | number>>;

export const DICTIONARIES: Readonly<Record<Lang, Readonly<Record<string, string>>>> = { es, en };

/** Translate; `{name}` placeholders are replaced from `params`. Unknown keys show the key. */
export function translate(lang: Lang, key: Key, params: Params = {}): string {
  const text = DICTIONARIES[lang][key] ?? DICTIONARIES.es[key] ?? key;
  return text.replace(/\{(\w+)\}/g, (m, name: string) => String(params[name] ?? m));
}

export type I18n = {
  readonly lang: Lang;
  readonly setLang: (l: Lang) => void;
  readonly t: (key: Key, params?: Params) => string;
};

const I18nContext = createContext<I18n | null>(null);

export function I18nProvider(props: { readonly children: ReactNode; readonly initial?: Lang }) {
  const [lang, setLangState] = useState<Lang>(props.initial ?? loadLang());
  const setLang = useCallback((l: Lang) => {
    setLangState(l);
    saveLang(l);
  }, []);
  const value = useMemo<I18n>(
    () => ({ lang, setLang, t: (key, params) => translate(lang, key, params) }),
    [lang, setLang],
  );
  return <I18nContext.Provider value={value}>{props.children}</I18nContext.Provider>;
}

export function useI18n(): I18n {
  const v = useContext(I18nContext);
  if (v === null) throw new Error('useI18n outside of I18nProvider');
  return v;
}
