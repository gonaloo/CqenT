// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The card of a logic: where its definition comes from, how much of the source it covers, and what
// is known to be left out. Everything is read from the data of the logic (`sources`, `scope`,
// `rule_derivability`, `equivalent_to`); nothing here is specific to a logic.

import { useState } from 'react';
import type { Registry } from '../../core/definitions/registry';
import type { CompiledLogic } from '../../core/definitions/types';
import { useI18n } from '../i18n';
import type { Key } from '../i18n';
import { errataMentioned, errataText } from '../lib/errata';
import { RuleStatusPanel } from './RuleStatus';

/** True when the scope marks something as reconstructed or as our own reading (the tag [D]). */
export function hasOurReading(...texts: readonly string[]): boolean {
  return texts.some((x) => x.includes('[D]'));
}

export function LogicCard({ logic, reg }: { readonly logic: CompiledLogic; readonly reg?: Registry }) {
  const { t, lang } = useI18n();
  const [errata, setErrata] = useState<string | null>(null);
  const scope = logic.scope;
  const files = scope === undefined ? [] : errataMentioned(scope.es, scope.en);
  const rd = logic.ruleDerivability;
  return (
    <details className="logic-card" data-logic-card={logic.id}>
      <summary>{t('card.title')}</summary>
      <h4>{logic.name[lang]}</h4>
      <div className="card-section" data-card="sources">
        <strong>{t('logic.sources')}</strong>
        {logic.sources.length === 0 ? (
          <p>—</p>
        ) : (
          <ul>
            {logic.sources.map((s, i) => (
              <li key={i}>
                {s.ref}, {s.where}
              </li>
            ))}
          </ul>
        )}
      </div>
      <div className="card-section" data-card="scope">
        <strong>{t('card.scope')}</strong>
        {scope === undefined ? (
          <p>{t('card.noScope')}</p>
        ) : (
          <>
            <p>
              <span className="card-badge" data-fragment={scope.fragment}>
                {t(scope.fragment ? 'card.fragment' : 'card.whole')}
              </span>{' '}
              {scope[lang]}
            </p>
            {hasOurReading(scope.es, scope.en) && (
              <p className="muted" data-card="our-reading">
                <span className="card-badge">[D]</span> {t('card.ourReading')}
              </p>
            )}
            {scope.omitted !== undefined && scope.omitted.length > 0 && (
              <div data-card="omitted">
                <em>{t('card.omitted')}</em>
                <ul>
                  {scope.omitted.map((o, i) => (
                    <li key={i}>{o}</li>
                  ))}
                </ul>
              </div>
            )}
            {scope.missing_sources !== undefined && scope.missing_sources.length > 0 && (
              <div data-card="missing-sources">
                <em>{t('card.missingSources')}</em>
                <ul>
                  {scope.missing_sources.map((o, i) => (
                    <li key={i}>{o}</li>
                  ))}
                </ul>
              </div>
            )}
          </>
        )}
      </div>
      {rd !== undefined && (
        <div className="card-section" data-card="rule-derivability">
          <strong>{t('card.ruleDerivability')}</strong>
          <p>
            {t('card.ruleDerivabilityText', {
              semlogic: rd.semlogic,
              notion: t(`notion.${rd.notion}` as Key),
              source: `${rd.source.ref}, ${rd.source.where}`,
            })}
          </p>
        </div>
      )}
      {reg !== undefined && <RuleStatusPanel logic={logic} reg={reg} />}
      {logic.equivalentTo.length > 0 && (
        <div className="card-section" data-card="equivalent">
          <strong>{t('card.equivalent')}</strong>
          <ul>
            {logic.equivalentTo.map((e) => (
              <li key={e.logic}>
                {e.logic}
                {e.source !== undefined ? ` — ${e.source.ref}, ${e.source.where}` : ''}
              </li>
            ))}
          </ul>
        </div>
      )}
      {files.length > 0 && (
        <div className="card-section" data-card="errata">
          <strong>{t('card.errata')}</strong>{' '}
          {files.map((f) => (
            <button
              key={f}
              type="button"
              className="link-button"
              aria-expanded={errata === f}
              onClick={() => setErrata(errata === f ? null : f)}
            >
              {f}
            </button>
          ))}
          {errata !== null && <pre className="errata-text">{errataText(errata)}</pre>}
        </div>
      )}
      {logic.tags.length > 0 && (
        <p className="muted" data-card="tags">
          {t('card.tags')}: {logic.tags.join(', ')}
        </p>
      )}
    </details>
  );
}
