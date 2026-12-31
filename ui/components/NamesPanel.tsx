// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The panel «Nombres» (V5): the environment of names of the logics that have a truth predicate.
// The user picks tables of the library (some with a parameter, like the Curry sentence) or defines
// names of their own, and sees what each name denotes. The environment is applied to the
// signature of the logic by the core (`signatureFor`); when it cannot be applied the panel says
// why, in words, next to the message of the core. It only edits data: the parser, the search,
// the builder, the table and the counter-models all read the same environment.

import { useMemo, useState } from 'react';
import type { Registry } from '../../core/definitions/registry';
import { parseFormula } from '../../core/syntax/parse';
import type { Signature } from '../../core/syntax/signature';
import { useI18n } from '../i18n';
import {
  admitsNames,
  denotations,
  explainNames,
  isEmptyEnv,
  NamesProblem,
  NO_NAMES,
  signatureFor,
} from '../lib/names';
import type { NamesEnv } from '../lib/names';
import { isSentenceSystem } from '../lib/paradoxes';

type Props = {
  readonly reg: Registry;
  /** The signature of the logic (or language) the names are for. */
  readonly signature: Signature;
  readonly env: NamesEnv;
  readonly onChange: (env: NamesEnv) => void;
};

/** What a parameter is filled with at first: `⊥` when the language has it, else the letter `p`. */
function defaultArg(sig: Signature): string {
  try {
    parseFormula('⊥', sig);
    return '⊥';
  } catch {
    return 'p';
  }
}

export function NamesPanel({ reg, signature, env, onChange }: Props) {
  const { t, lang } = useI18n();
  const [pick, setPick] = useState('');
  const [name, setName] = useState('');
  const [den, setDen] = useState('');

  const applied = useMemo((): { sig: Signature } | { problem: string } => {
    try {
      return { sig: signatureFor(reg, signature, env) };
    } catch (e) {
      if (e instanceof NamesProblem) return { problem: e.message };
      throw e;
    }
  }, [reg, signature, env]);

  if (!admitsNames(signature)) return null;

  const docs = reg.namesDocs();
  // the systems of sentences are chosen in the tab «Paradojas», not here
  const choices = docs.filter((d) => !isSentenceSystem(d));
  const total = env.tables.length + env.custom.length;
  const problem = 'problem' in applied ? explainNames(applied.problem) : null;

  const addTable = (): void => {
    const doc = docs.find((d) => d.id === pick);
    if (doc === undefined) return;
    const args = Object.fromEntries((doc.params ?? []).map((p) => [p, defaultArg(signature)]));
    onChange({ ...env, tables: [...env.tables, { id: doc.id, args }] });
    setPick('');
  };

  const addCustom = (): void => {
    if (name.trim() === '' && den.trim() === '') return;
    onChange({ ...env, custom: [...env.custom, { name: name.trim(), den: den.trim() }] });
    setName('');
    setDen('');
  };

  return (
    <details className="names-panel" data-names-count={total}>
      <summary>
        {t('names.title')}
        {total > 0 ? ` (${t('names.active', { n: total })})` : ''}
      </summary>
      <p className="muted">
        <small>{t('names.hint')}</small>
      </p>

      <div className="names-library">
        <label>
          {t('names.library')}{' '}
          <select value={pick} aria-label={t('names.library')} onChange={(e) => setPick(e.target.value)}>
            <option value="">{t('names.choose')}</option>
            {choices.map((d) => (
              <option key={d.id} value={d.id}>
                {d.name[lang]} — {Object.keys(d.names).join(', ')}
              </option>
            ))}
          </select>
        </label>{' '}
        <button type="button" onClick={addTable} disabled={pick === ''}>
          {t('names.addTable')}
        </button>
      </div>

      {env.tables.length > 0 && (
        <ul className="names-tables">
          {env.tables.map((tb, i) => {
            const doc = docs.find((d) => d.id === tb.id);
            return (
              <li key={`${tb.id}:${i}`} data-names-table={tb.id}>
                <strong>{doc?.name[lang] ?? tb.id}</strong>{' '}
                <button
                  type="button"
                  aria-label={t('names.removeTable', { id: tb.id })}
                  onClick={() => onChange({ ...env, tables: env.tables.filter((_, j) => j !== i) })}
                >
                  ×
                </button>
                {(doc?.params ?? []).map((p) => (
                  <label key={p} className="names-param">
                    {' '}
                    {t('names.param', { param: p })}{' '}
                    <input
                      type="text"
                      size={8}
                      value={tb.args[p] ?? ''}
                      aria-label={t('names.param', { param: p })}
                      onChange={(e) =>
                        onChange({
                          ...env,
                          tables: env.tables.map((x, j) =>
                            j === i ? { ...x, args: { ...x.args, [p]: e.target.value } } : x,
                          ),
                        })
                      }
                    />
                  </label>
                ))}
                {(doc?.sources ?? []).length > 0 && (
                  <small className="muted">
                    {' '}
                    {t('names.sources', {
                      id: tb.id,
                      sources: (doc?.sources ?? []).map((s) => `${s.ref}, ${s.where}`).join('; '),
                    })}
                  </small>
                )}
              </li>
            );
          })}
        </ul>
      )}

      <form
        className="names-custom"
        onSubmit={(e) => {
          e.preventDefault();
          addCustom();
        }}
      >
        <strong>{t('names.custom')}</strong>{' '}
        <label>
          {t('names.customName')}{' '}
          <input
            type="text"
            size={6}
            value={name}
            aria-label={t('names.customName')}
            onChange={(e) => setName(e.target.value)}
          />
        </label>{' '}
        :={' '}
        <label>
          {t('names.customDen')}{' '}
          <input
            type="text"
            size={22}
            value={den}
            placeholder={t('names.customDenPlaceholder')}
            aria-label={t('names.customDen')}
            onChange={(e) => setDen(e.target.value)}
          />
        </label>{' '}
        <button type="submit">{t('names.addCustom')}</button>
      </form>
      {env.custom.length > 0 && (
        <ul className="names-own">
          {env.custom.map((c, i) => (
            <li key={`${c.name}:${i}`} data-names-own={c.name}>
              <code>
                {c.name} := {c.den}
              </code>{' '}
              <button
                type="button"
                aria-label={t('names.removeCustom', { name: c.name })}
                onClick={() => onChange({ ...env, custom: env.custom.filter((_, j) => j !== i) })}
              >
                ×
              </button>
            </li>
          ))}
        </ul>
      )}

      {problem !== null && 'problem' in applied && (
        <div className="notice notice-error" role="alert" data-names-error={problem.key}>
          <strong>{t('names.error')}</strong> {t(problem.key, problem.params)}
          <div>
            <small className="muted">
              {t('names.errorDetail')}: {applied.problem}
            </small>
          </div>
        </div>
      )}

      {'sig' in applied && (
        <div className="names-denotations" data-names-denotations>
          {applied.sig.names.size === 0 ? (
            <p className="muted">{t('names.none')}</p>
          ) : (
            <>
              <p>{t('names.denotations')}</p>
              <ul>
                {denotations(applied.sig).map((d) => (
                  <li key={d.name}>
                    <code>
                      {d.name} ↦ {d.text}
                    </code>
                  </li>
                ))}
              </ul>
            </>
          )}
        </div>
      )}

      {!isEmptyEnv(env) && (
        <button type="button" onClick={() => onChange(NO_NAMES)}>
          {t('names.clear')}
        </button>
      )}
    </details>
  );
}
