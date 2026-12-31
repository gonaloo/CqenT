// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Selector of logics grouped by tags, with the sources of the selected logic always visible.

import { useMemo } from 'react';
import type { Registry } from '../../core/definitions/registry';
import type { CompiledLogic } from '../../core/definitions/types';
import { useI18n } from '../i18n';
import type { Key } from '../i18n';
import { GROUP_ORDER, groupOf } from '../lib/describe';
import { LogicCard } from './LogicCard';

type Props = {
  readonly reg: Registry;
  readonly value: string;
  readonly onChange: (id: string) => void;
  /** Which logics are offered (default: those with rules). */
  readonly filter?: (l: CompiledLogic) => boolean;
  readonly label?: Key;
  readonly showSources?: boolean;
};

const hasRules = (l: CompiledLogic): boolean => l.calculus.rules.size > 0;

export function logicsOf(reg: Registry, filter: (l: CompiledLogic) => boolean = hasRules) {
  const out: CompiledLogic[] = [];
  for (const id of reg.logicIds()) {
    try {
      const l = reg.logic(id);
      if (filter(l)) out.push(l);
    } catch {
      // a broken user definition is reported by the YAML editor, not here
    }
  }
  return out;
}

export function LogicSelect({
  reg,
  value,
  onChange,
  filter,
  label = 'logic.select',
  showSources = true,
}: Props) {
  const { t, lang } = useI18n();
  const groups = useMemo(() => {
    const all = logicsOf(reg, filter);
    return GROUP_ORDER.map((g) => ({
      group: g,
      logics: all.filter((l) => groupOf(l.tags) === g),
    })).filter((g) => g.logics.length > 0);
  }, [reg, filter]);
  const current = useMemo(() => {
    try {
      return reg.hasLogic(value) ? reg.logic(value) : undefined;
    } catch {
      return undefined;
    }
  }, [reg, value]);
  return (
    <div className="logic-select">
      <label>
        {t(label)}{' '}
        <select value={value} onChange={(e) => onChange(e.target.value)} aria-label={t(label)}>
          {groups.map((g) => (
            <optgroup key={g.group} label={t(`group.${g.group}` as Key)}>
              {g.logics.map((l) => (
                <option key={l.id} value={l.id}>
                  {l.name[lang]}
                </option>
              ))}
            </optgroup>
          ))}
        </select>
      </label>
      {showSources && current !== undefined && (
        <p className="sources">
          <span>{t('logic.sources')}: </span>
          {current.sources.length === 0 && <span>—</span>}
          {current.sources.map((s, i) => (
            <span key={i} className="source">
              {i > 0 ? '; ' : ''}
              {s.ref}, {s.where}
            </span>
          ))}
        </p>
      )}
      {showSources && current !== undefined && <LogicCard logic={current} reg={reg} />}
    </div>
  );
}
