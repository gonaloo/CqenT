// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The tab «Paradojas» (P3.2): a finite system of sentences of the library (the liar and its
// relatives, pairs of truth-tellers, the examples of the literature), a method of analysis, and
// what the core says about it: acceptable assignments, fixed points, the least, maximal and
// intrinsic ones, the label of each sentence with its definition and source, and the revision
// classification in a column of its own. Everything shown is `analyseSentences` and
// `classifyNames`; the page only reads and lays out. A `DefinitionError` is shown in words and
// never breaks the tab. Exactness is copied from the core: S* is an approximation.

import { useMemo, useState } from 'react';
import type { Registry } from '../../core/definitions/registry';
import type { RevisionLabel, Valuation } from '../../core/semantics/sentences';
import { useI18n } from '../i18n';
import type { Key } from '../i18n';
import {
  analyse,
  exactnessOf,
  sentenceSystemDocs,
  valueInputs,
  valuationKeys,
  valuationText,
} from '../lib/paradoxes';
import type { ParadoxView } from '../lib/paradoxes';

type Values = Readonly<Record<string, 0 | 1>>;

function ValuationList(props: {
  readonly id: string;
  readonly title: Key;
  readonly names: readonly string[];
  readonly list: readonly Valuation[];
}) {
  const { t } = useI18n();
  return (
    <section data-valuation-list={props.id}>
      <h4>
        {t(props.title)} ({props.list.length})
      </h4>
      {props.list.length === 0 ? (
        <p className="muted">{t('paradox.none')}</p>
      ) : (
        <ul data-valuations={valuationKeys(props.list)}>
          {props.list.map((v, i) => (
            <li key={i}>{valuationText(props.names, v)}</li>
          ))}
        </ul>
      )}
    </section>
  );
}

function revisionText(l: RevisionLabel, t: ReturnType<typeof useI18n>['t']): string {
  switch (l.kind) {
    case 'categorical':
      return `${t('paradox.rev.categorical', { value: l.value })}${l.exact ? '' : ` (${t('paradox.rev.approx')})`}`;
    case 'paradoxical':
      return t('paradox.rev.paradoxical');
    case 'truth-teller':
      return t('paradox.rev.truthTeller');
    case 'mixed':
      return t('paradox.rev.mixed');
    case 'undetermined':
      return t('paradox.rev.undetermined');
  }
}

function Result(props: { readonly view: ParadoxView }) {
  const { t } = useI18n();
  const { view } = props;
  const r = view.result;
  const names = view.names;
  const exactness = exactnessOf(r);
  return (
    <div className="paradox-result" data-method={r.method} data-exactness={exactness}>
      <p data-exactness-note>
        <strong>{t('paradox.exactness')}</strong> {t(`paradox.exact.${exactness}` as Key)}
      </p>
      {r.method === 'acceptable' && (
        <>
          <p data-acceptable-kind={r.verdict}>
            {t('paradox.verdict')}: <strong>{t(`paradox.acc.${r.verdict}` as Key)}</strong>
          </p>
          <ValuationList id="assignments" title="paradox.assignments" names={names} list={r.assignments} />
        </>
      )}
      {r.method === 'kripke-least' && (
        <>
          <ValuationList id="least" title="paradox.least" names={names} list={[r.valuation]} />
          <p className="muted" data-levels>
            {t('paradox.levels')}:{' '}
            {names.map((n, i) => `${n}: ${r.levels[i] ?? t('paradox.noLevel')}`).join('; ')}
          </p>
        </>
      )}
      {r.method === 'kripke-all' && (
        <ValuationList id="fixed" title="paradox.fixed" names={names} list={r.fixedPoints} />
      )}
      {r.method === 'kripke-maximal' && (
        <ValuationList id="maximal" title="paradox.maximal" names={names} list={r.maximal} />
      )}
      {r.method === 'kripke-intrinsic' && (
        <>
          <ValuationList id="intrinsic" title="paradox.intrinsic" names={names} list={r.intrinsic} />
          <ValuationList id="greatest" title="paradox.greatest" names={names} list={[r.greatest]} />
        </>
      )}
      {r.method === 'supervaluation' && (
        <>
          <ValuationList id="least" title="paradox.least" names={names} list={[r.least]} />
          <ValuationList id="fixed" title="paradox.fixed" names={names} list={r.fixedPoints} />
        </>
      )}
      {(r.method === 'revision-n' || r.method === 'revision-sharp' || r.method === 'revision-star') && (
        <>
          <ValuationList
            id="hypotheses"
            title={
              r.method === 'revision-n'
                ? 'paradox.hypothesesN'
                : r.method === 'revision-sharp'
                  ? 'paradox.hypothesesSharp'
                  : 'paradox.hypothesesStar'
            }
            names={names}
            list={r.hypotheses}
          />
          {r.method !== 'revision-n' && (
            <section data-revision-classification={r.method}>
              <h4>{t('paradox.revisionTitle')}</h4>
              <p className="muted">
                <small>{t('paradox.def.revision')}</small>
              </p>
              <table className="where-table">
                <thead>
                  <tr>
                    <th>{t('paradox.name')}</th>
                    <th>{t('paradox.revisionLabel')}</th>
                  </tr>
                </thead>
                <tbody>
                  {names.map((n) => {
                    const l = r.classification.get(n);
                    return (
                      <tr key={n} data-name={n} data-revision-label={l?.kind ?? ''}>
                        <td>
                          <code>{n}</code>
                        </td>
                        <td>{l === undefined ? '' : revisionText(l, t)}</td>
                      </tr>
                    );
                  })}
                </tbody>
              </table>
            </section>
          )}
        </>
      )}
    </div>
  );
}

function Labels(props: { readonly view: ParadoxView }) {
  const { t } = useI18n();
  const { view } = props;
  const sys = view.labels;
  return (
    <section className="paradox-labels">
      <h3>{t('paradox.labelsTitle')}</h3>
      <p data-system-kind={sys.acceptable}>
        {t('paradox.systemKind')}: <strong>{t(`paradox.sys.${sys.acceptable}` as Key)}</strong>{' '}
        <small className="muted">({t('paradox.acceptableCount', { n: sys.acceptableCount })})</small>
      </p>
      <table className="where-table">
        <thead>
          <tr>
            <th>{t('paradox.name')}</th>
            <th>{t('paradox.label.grounded')}</th>
            <th>{t('paradox.label.paradoxical')}</th>
            <th>{t('paradox.label.truthTeller')}</th>
            <th>{t('paradox.label.acceptableValues')}</th>
          </tr>
        </thead>
        <tbody>
          {view.names.map((n) => {
            const l = sys.names.get(n);
            if (l === undefined) return null;
            return (
              <tr
                key={n}
                data-name={n}
                data-grounded={String(l.grounded)}
                data-paradoxical={String(l.paradoxical)}
                data-truth-teller={String(l.truthTeller)}
              >
                <td>
                  <code>{n}</code>
                </td>
                <td>
                  {l.grounded
                    ? t('paradox.yesLevel', { level: l.level ?? 0 })
                    : t('paradox.no')}
                </td>
                <td>{l.paradoxical ? t('paradox.yes') : t('paradox.no')}</td>
                <td>{l.truthTeller ? t('paradox.yes') : t('paradox.no')}</td>
                <td>{l.acceptableValues.length === 0 ? '∅' : l.acceptableValues.join(', ')}</td>
              </tr>
            );
          })}
        </tbody>
      </table>
    </section>
  );
}

const DEFINITIONS: readonly { readonly id: string; readonly def: Key; readonly src: Key }[] = [
  { id: 'grounded', def: 'paradox.def.grounded', src: 'paradox.src.grounded' },
  { id: 'paradoxical', def: 'paradox.def.paradoxical', src: 'paradox.src.paradoxical' },
  { id: 'truth-teller', def: 'paradox.def.truthTeller', src: 'paradox.src.truthTeller' },
  { id: 'hypodoxical', def: 'paradox.def.hypodoxical', src: 'paradox.src.acceptable' },
  { id: 'determined', def: 'paradox.def.determined', src: 'paradox.src.acceptable' },
  { id: 'acceptable-paradoxical', def: 'paradox.def.accParadoxical', src: 'paradox.src.acceptable' },
  { id: 'revision', def: 'paradox.def.revision', src: 'paradox.src.revision' },
];

function Definitions() {
  const { t } = useI18n();
  return (
    <details className="paradox-definitions" open>
      <summary>{t('paradox.defsTitle')}</summary>
      <dl>
        {DEFINITIONS.map((d) => (
          <div key={d.id} data-definition={d.id}>
            <dt>{t(`paradox.name.${d.id}` as Key)}</dt>
            <dd>
              {t(d.def)} <small className="muted">({t(d.src)})</small>
            </dd>
          </div>
        ))}
      </dl>
    </details>
  );
}

export function ParadoxesPage(props: { readonly reg: Registry }) {
  const { t, lang } = useI18n();
  const { reg } = props;
  const systems = useMemo(() => sentenceSystemDocs(reg), [reg]);
  const schemes = useMemo(() => reg.truthSchemes(), [reg]);
  const [systemId, setSystemId] = useState(systems[0]?.id ?? '');
  const [schemeId, setSchemeId] = useState(schemes[0]?.id ?? '');
  const [values, setValues] = useState<Values>({});

  const system = systems.find((d) => d.id === systemId);
  const scheme = schemes.find((d) => d.id === schemeId);
  const inputs = useMemo(() => (system === undefined ? [] : valueInputs(reg, system)), [reg, system]);
  const outcome = useMemo(
    () => (system === undefined || scheme === undefined ? null : analyse(reg, system.id, scheme.id, values)),
    [reg, system, scheme, values],
  );

  if (system === undefined || scheme === undefined) {
    return (
      <section className="paradoxes-page">
        <p className="muted">{t('paradox.empty')}</p>
      </section>
    );
  }
  const refs = (list: readonly { readonly ref: string; readonly where: string }[] | undefined): string =>
    (list ?? []).map((s) => `${s.ref}, ${s.where}`).join('; ');

  return (
    <section className="paradoxes-page">
      <h2>{t('paradox.title')}</h2>
      <p className="muted">{t('paradox.intro')}</p>
      <div className="paradox-controls">
        <label>
          {t('paradox.system')}{' '}
          <select
            value={systemId}
            aria-label={t('paradox.system')}
            onChange={(e) => {
              setSystemId(e.target.value);
              setValues({});
            }}
          >
            {systems.map((d) => (
              <option key={d.id} value={d.id}>
                {d.name[lang]}
              </option>
            ))}
          </select>
        </label>{' '}
        <label>
          {t('paradox.method')}{' '}
          <select
            value={schemeId}
            aria-label={t('paradox.method')}
            onChange={(e) => setSchemeId(e.target.value)}
          >
            {schemes.map((d) => (
              <option key={d.id} value={d.id}>
                {d.name[lang]}
              </option>
            ))}
          </select>
        </label>
      </div>
      <p data-system-names>
        <strong>{t('paradox.denotations')}</strong>{' '}
        {Object.entries(system.names).map(([n, den]) => (
          <code key={n} className="paradox-den">
            {n} := {den}{' '}
          </code>
        ))}
      </p>
      <p className="muted">
        <small>
          {t('paradox.sources', { sources: refs(system.sources) })} · {t('paradox.methodSources', { sources: refs(scheme.sources) })}
        </small>
      </p>
      {inputs.length > 0 && (
        <fieldset className="paradox-values">
          <legend>{t('paradox.values')}</legend>
          {inputs.map((i) => (
            <label key={i.name}>
              {t(i.kind === 'param' ? 'paradox.param' : 'paradox.atom', { name: i.name })}{' '}
              <select
                value={values[i.name] === undefined ? '' : String(values[i.name])}
                aria-label={t(i.kind === 'param' ? 'paradox.param' : 'paradox.atom', { name: i.name })}
                onChange={(e) => {
                  const { [i.name]: _old, ...rest } = values;
                  setValues(e.target.value === '' ? rest : { ...rest, [i.name]: e.target.value === '1' ? 1 : 0 });
                }}
              >
                <option value="">—</option>
                <option value="0">0</option>
                <option value="1">1</option>
              </select>{' '}
            </label>
          ))}
        </fieldset>
      )}
      {outcome !== null && !outcome.ok && (
        <div className="notice notice-error" role="alert" data-paradox-error>
          {t(outcome.error.key, outcome.error.params)}
        </div>
      )}
      {outcome?.ok === true && (
        <>
          <Result view={outcome.view} />
          <Labels view={outcome.view} />
        </>
      )}
      <Definitions />
    </section>
  );
}
