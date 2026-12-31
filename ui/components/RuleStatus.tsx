// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// «Derivable / admisible / ninguna / desconocido» for a rule given as a token (premises and conclusion
// written as concrete sequents), read from core/transform/ruleStatus.ts. The verdict rests on the theorem
// cited by the logic (`rule_derivability`) or on the tables of classical LK; otherwise it is «desconocido»
// and nothing is guessed from a failed search.

import { useState } from 'react';
import type { Registry } from '../../core/definitions/registry';
import type { CompiledLogic } from '../../core/definitions/types';
import { parseSequent } from '../../core/sequents/parse';
import { tokenStatus } from '../../core/transform/ruleStatus';
import type { StatusVerdict } from '../../core/transform/ruleStatus';
import { useI18n } from '../i18n';
import type { Key } from '../i18n';

type Outcome =
  | { readonly kind: 'verdict'; readonly verdict: StatusVerdict }
  | { readonly kind: 'error'; readonly message: string };

export function RuleStatusPanel({ logic, reg }: { readonly logic: CompiledLogic; readonly reg: Registry }) {
  const { t } = useI18n();
  const [premises, setPremises] = useState('');
  const [conclusion, setConclusion] = useState('');
  const [out, setOut] = useState<Outcome | null>(null);

  const run = (): void => {
    const cal = logic.calculus;
    try {
      const parse = (s: string) => parseSequent(s, cal.signature, cal.format.ctx, cal.format.arrow);
      const ps = premises
        .split(';')
        .map((s) => s.trim())
        .filter((s) => s !== '')
        .map(parse);
      const verdict = tokenStatus(
        logic,
        { premises: ps, conclusion: parse(conclusion) },
        (id, o) => reg.semLogic(id, o),
      );
      setOut({ kind: 'verdict', verdict });
    } catch (e) {
      setOut({ kind: 'error', message: e instanceof Error ? e.message : String(e) });
    }
  };

  const basisText = (v: StatusVerdict): string => {
    if (v.basis.kind === 'theorem') {
      return t('rule.basisTheorem', { semlogic: v.basis.semlogic, citation: v.basis.citation });
    }
    if (v.basis.kind === 'lk-tables') return t('rule.basisTables', { citation: v.basis.citation });
    return t('rule.basisNone');
  };

  return (
    <div className="card-section" data-card="rule-status">
      <strong>{t('rule.title')}</strong>
      <p className="muted">
        <small>{t('rule.hint')}</small>
      </p>
      <label>
        {t('rule.premises')}{' '}
        <input type="text" value={premises} aria-label={t('rule.premises')} onChange={(e) => setPremises(e.target.value)} />
      </label>{' '}
      <label>
        {t('rule.conclusion')}{' '}
        <input type="text" value={conclusion} aria-label={t('rule.conclusion')} onChange={(e) => setConclusion(e.target.value)} />
      </label>{' '}
      <button type="button" onClick={run} disabled={conclusion.trim() === ''}>
        {t('rule.classify')}
      </button>
      {out !== null && out.kind === 'error' && (
        <div className="notice notice-error" role="alert">
          {out.message}
        </div>
      )}
      {out !== null && out.kind === 'verdict' && (
        <div className="notice notice-info" role="status" data-rule-status={out.verdict.status}>
          <strong>{t(`rule.status.${out.verdict.status}` as Key)}</strong> {basisText(out.verdict)}
          <p data-rule-scope="instance">{t('rule.instanceOnly')}</p>
        </div>
      )}
    </div>
  );
}
