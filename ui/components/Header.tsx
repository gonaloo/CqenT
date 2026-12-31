// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { useI18n } from '../i18n';
import type { Key } from '../i18n';
import { useTheme } from '../theme';
import type { ThemePref } from '../theme';
import { Logo } from './About';

const THEMES: readonly ThemePref[] = ['system', 'light', 'dark'];

export type Page = 'prover' | 'builder' | 'table' | 'switches' | 'paradoxes' | 'yaml';
export const PAGES: readonly Page[] = ['prover', 'builder', 'table', 'switches', 'paradoxes', 'yaml'];

export function Header(props: {
  readonly page: Page;
  readonly onPage: (p: Page) => void;
  readonly onAbout: () => void;
}) {
  const { t, lang, setLang } = useI18n();
  const { pref, setPref } = useTheme();
  return (
    <header className="app-header">
      <div className="brand">
        <Logo />
        <span className="motto">{t('app.motto')}</span>
      </div>
      <nav aria-label={t('nav.label')}>
        {PAGES.map((p) => (
          <button
            key={p}
            type="button"
            className={p === props.page ? 'tab active' : 'tab'}
            aria-current={p === props.page ? 'page' : undefined}
            onClick={() => props.onPage(p)}
          >
            {t(`nav.${p}` as Key)}
          </button>
        ))}
      </nav>
      <div className="header-tools">
        <span role="group" aria-label={t('lang.label')}>
          <button
            type="button"
            className={lang === 'es' ? 'tab active' : 'tab'}
            aria-pressed={lang === 'es'}
            onClick={() => setLang('es')}
          >
            ES
          </button>
          <button
            type="button"
            className={lang === 'en' ? 'tab active' : 'tab'}
            aria-pressed={lang === 'en'}
            onClick={() => setLang('en')}
          >
            EN
          </button>
        </span>
        <span role="group" aria-label={t('theme.label')}>
          {THEMES.map((p) => (
            <button
              key={p}
              type="button"
              className={p === pref ? 'tab active' : 'tab'}
              aria-pressed={p === pref}
              onClick={() => setPref(p)}
            >
              {t(`theme.${p}` as Key)}
            </button>
          ))}
        </span>
        <button type="button" onClick={props.onAbout}>
          {t('nav.about')}
        </button>
      </div>
    </header>
  );
}
