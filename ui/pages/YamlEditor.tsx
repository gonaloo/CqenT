// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The YAML editor: a text area for definition documents, validated against logics/schema.json
// (Ajv, with readable errors) and by compiling every logic, and registered for the session
// (kept in localStorage). A registered logic appears in every selector and in the table.

import { useState } from 'react';
import { useI18n } from '../i18n';
import { parseDefinitions } from '../../loader/load';
import { defaultLogicId } from '../lib/defaults';
import { buildRegistry } from '../registry';

export const TEMPLATE = `# Ejemplo: cálculo clásico sin Cut (cambia "id" y los interruptores)
cqent: 1
kind: logic
id: mi-logica
name: { es: "Mi lógica", en: "My logic" }
extends: ${defaultLogicId(buildRegistry({}))}
switches: { cut: off }
equivalent_to: []
semantics: { kind: none }
tags: [custom]
`;

export type Validation =
  | { readonly ok: true; readonly ids: readonly string[] }
  | { readonly ok: false; readonly message: string };

/**
 * Validate a definition text: schema (Ajv) first, then compilation of every logic in the
 * context of the shipped definitions and the other user definitions.
 */
export function validateDefinitions(
  text: string,
  others: Readonly<Record<string, string>> = {},
): Validation {
  try {
    const docs = parseDefinitions(text, 'editor');
    if (docs.length === 0) return { ok: false, message: 'empty' };
    const reg = buildRegistry({ ...others, 'draft.yaml': text });
    const ids: string[] = [];
    for (const d of docs) {
      if (d.kind === 'logic') {
        reg.logic(d.id);
        ids.push(d.id);
      }
    }
    return { ok: true, ids };
  } catch (e) {
    return { ok: false, message: e instanceof Error ? e.message : String(e) };
  }
}

type Props = {
  readonly userTexts: Readonly<Record<string, string>>;
  readonly onSave: (name: string, text: string) => void;
  readonly onRemove: (name: string) => void;
};

export function YamlEditorPage({ userTexts, onSave, onRemove }: Props) {
  const { t } = useI18n();
  const [text, setText] = useState(TEMPLATE);
  const [name, setName] = useState<string | null>(null);
  const [result, setResult] = useState<Validation | null>(null);

  const others = Object.fromEntries(Object.entries(userTexts).filter(([k]) => k !== name));
  const validate = (): Validation => {
    const v = validateDefinitions(text, others);
    setResult(v);
    return v;
  };
  const register = (): void => {
    const v = validate();
    if (!v.ok) return;
    const fileName = name ?? `${v.ids[0] ?? 'definicion'}.yaml`;
    onSave(fileName, text);
    setName(fileName);
  };

  return (
    <section className="yaml-editor">
      <p>{t('yaml.intro')}</p>
      <textarea
        className="yaml-text"
        rows={18}
        spellCheck={false}
        value={text}
        aria-label={t('yaml.text')}
        onChange={(e) => {
          setText(e.target.value);
          setResult(null);
        }}
      />
      <div className="toolbar">
        <button type="button" onClick={() => void validate()}>
          {t('yaml.validate')}
        </button>
        <button type="button" onClick={register}>
          {t('yaml.register')}
        </button>
      </div>
      {result?.ok === true && (
        <div className="notice notice-ok" role="status">
          {t('yaml.valid', { ids: result.ids.join(', ') || '—' })}
        </div>
      )}
      {result?.ok === false && (
        <div className="notice notice-error" role="alert">
          <strong>{t('yaml.invalid')}</strong>
          <pre>{result.message}</pre>
        </div>
      )}
      <h3>{t('yaml.registered')}</h3>
      {Object.keys(userTexts).length === 0 && <p className="muted">{t('yaml.none')}</p>}
      <ul className="user-logics">
        {Object.entries(userTexts).map(([n, body]) => (
          <li key={n}>
            <code>{n}</code>{' '}
            <button
              type="button"
              onClick={() => {
                setText(body);
                setName(n);
                setResult(null);
              }}
            >
              {t('yaml.edit')}
            </button>{' '}
            <button type="button" onClick={() => onRemove(n)}>
              {t('yaml.remove')}
            </button>
          </li>
        ))}
      </ul>
    </section>
  );
}
