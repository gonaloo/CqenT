// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The "About" window. CLAUDE.md rule 1 and section 7(b) of the license: it always shows the
// logo and the notice «CqenT — creado originalmente por <author>». It takes no prop, flag or
// setting that could hide or alter the attribution.

import { useState } from 'react';
import pkg from '../../package.json';
import bibliography from '../../docs/bibliography.md?raw';
import limitationsEs from '../../docs/limitaciones.md?raw';
import limitationsEn from '../../docs/limitations.en.md?raw';
import logoSvg from '../assets/logo.svg?raw';
import { ATTRIBUTION, AUTHOR, LICENSE, LOGO, MOTTO } from '../attribution';
import { useI18n } from '../i18n';

// The logo is a path-only SVG (no text, no runtime font): its viewBox and outline are read from
// the generated asset, and it is drawn inline with `currentColor` so that it follows the theme.
const LOGO_VIEWBOX = /viewBox="([^"]+)"/.exec(logoSvg)?.[1] ?? '0 0 100 30';
const LOGO_PATH = /<path[^>]* d="([^"]+)"/.exec(logoSvg)?.[1] ?? '';

export function Logo(props: { readonly large?: boolean }) {
  return (
    <span className={props.large === true ? 'logo logo-large' : 'logo'}>
      <svg role="img" aria-label={LOGO} viewBox={LOGO_VIEWBOX} focusable="false">
        <path fill="currentColor" d={LOGO_PATH} />
      </svg>
      <span className="sr-only">{LOGO}</span>
    </span>
  );
}

export function About(props: { readonly onClose: () => void }) {
  const { t, lang } = useI18n();
  const [showBib, setShowBib] = useState(false);
  const [showLim, setShowLim] = useState(false);
  return (
    <div className="modal-backdrop">
      <div className="modal" role="dialog" aria-modal="true" aria-label={t('about.title')}>
        <h2>{t('about.title')}</h2>
        <p className="about-logo">
          <Logo large />
        </p>
        <p className="about-attribution" data-testid="attribution">
          {ATTRIBUTION}
        </p>
        <p className="about-translation">{t('about.translation', { AUTHOR })}</p>
        <p>{MOTTO}</p>
        <p data-testid="about-version">{t('about.version', { version: pkg.version })}</p>
        <p>
          {t('about.license', { license: LICENSE })} <small>{t('about.licenseNote')}</small>
        </p>
        <p>
          <button type="button" onClick={() => setShowBib(!showBib)} aria-expanded={showBib}>
            {t('about.bibliography')}
          </button>
        </p>
        {showBib && <pre className="bibliography">{bibliography}</pre>}
        <p>
          <button type="button" onClick={() => setShowLim(!showLim)} aria-expanded={showLim}>
            {t('about.limitations')}
          </button>
        </p>
        {showLim && (
          <pre className="bibliography limitations">
            {lang === 'es' ? limitationsEs : limitationsEn}
          </pre>
        )}
        <p>
          <button type="button" onClick={props.onClose}>
            {t('about.close')}
          </button>
        </p>
      </div>
    </div>
  );
}
