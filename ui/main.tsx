// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { StrictMode } from 'react';
import { createRoot } from 'react-dom/client';
import 'katex/dist/katex.min.css';
import { App } from './App';
import { I18nProvider } from './i18n';
import './styles.css';
import { loadTheme } from './session';
import { applyTheme } from './theme';

// the theme goes on before the first render, so there is no flash of the wrong one
applyTheme(loadTheme());

const el = document.getElementById('root');
if (el === null) throw new Error('index.html lacks <div id="root">');
createRoot(el).render(
  <StrictMode>
    <I18nProvider>
      <App />
    </I18nProvider>
  </StrictMode>,
);
