// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { cleanup, render, screen, within } from '@testing-library/react';
import userEvent from '@testing-library/user-event';
import { afterEach } from 'vitest';
import { App } from '../../ui/App';
import { I18nProvider } from '../../ui/i18n';
import type { Lang } from '../../ui/i18n';
import { inlineClient } from '../../ui/worker/client';

afterEach(() => cleanup());

export function renderApp(lang: Lang = 'es', userTexts: Record<string, string> = {}) {
  const user = userEvent.setup();
  const view = render(
    <I18nProvider initial={lang}>
      <App client={inlineClient()} initialUserTexts={userTexts} />
    </I18nProvider>,
  );
  return { user, view };
}

export { screen, within };
