// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// «¿En qué lógicas vale?»: one inference or metainference, one row per logic and per way of
// answering. The computation runs in the worker. Cells are told apart on purpose:
// valid / invalid / derivable / not derivable / unknown (search limit) / out of language.

import { useMemo, useState } from 'react';
import type { Registry } from '../../core/definitions/registry';
import { fromJSON } from '../../core/export/json';
import { LogicSelect } from '../components/LogicSelect';
import { NamesPanel } from '../components/NamesPanel';
import { ProofTree } from '../components/ProofTree';
import { ErrorText, ModelText, UnknownWhy, VerifiedBadge } from '../components/Status';
import { useI18n } from '../i18n';
import { ATOM_WARNING_THRESHOLD } from '../../core/meta/validity';
import { parseSequent } from '../../core/sequents/parse';
import { objectAtomsSafe } from '../lib/atoms';
import { defaultTableLanguage } from '../lib/defaults';
import { parseOptionsFor } from '../lib/parse-options';
import { classesOf, theoremOf } from '../lib/formula-class';
import type { FormulaClass } from '../../core/meta/classify';
import type { Key } from '../i18n';
import { GROUP_ORDER } from '../lib/describe';
import { NO_NAMES, namedRegistry } from '../lib/names';
import type { NamesEnv } from '../lib/names';
import type { Group } from '../lib/describe';
import { fromProof } from '../prover/state';
import { CancelledError } from '../worker/client';
import type { ComputeClient } from '../worker/client';
import type { ErrorView, Extras, NotionChoice, RowView, TableView } from '../worker/protocol';

type Props = {
  readonly reg: Registry;
  readonly extras: Extras;
  readonly client: ComputeClient;
  readonly initialText?: string;
  /** Language of the input when the page is opened with a text (default: the first of the shipped ones). */
  readonly initialLanguage?: string;
  /** The names declared (V5); the panel is shown when the language of the input has a truth predicate. */
  readonly names?: NamesEnv;
  readonly onNames?: (env: NamesEnv) => void;
};

const NOTIONS: readonly NotionChoice[] = [
  'default',
  'local',
  'global',
  'global2',
  'absGlobal',
  'globalSubst',
];

const CELL_KEY: Readonly<Record<RowView['status'], Key>> = {
  valid: 'cell.valid',
  invalid: 'cell.invalid',
  vacuous: 'cell.vacuous',
  derivable: 'cell.derivable',
  'not-derivable': 'cell.notDerivable',
  unknown: 'status.unknown',
  'out-of-language': 'cell.outOfLanguage',
};

/** The text of the cell: a row by cited theorem says so (it has no proof to verify). */
function cellKey(row: RowView): Key {
  if (row.kind === 'theorem') {
    return row.status === 'derivable' ? 'cell.derivableByTheorem' : 'cell.notDerivableByTheorem';
  }
  // a schema without a counter-instance that is not exact does not prove validity
  if (row.status === 'valid' && row.inexact === true) return 'cell.validInexact';
  return CELL_KEY[row.status];
}

function Details(props: { readonly row: RowView; readonly reg: Registry }) {
  const { t, lang } = useI18n();
  const { row, reg } = props;
  const verified = useMemo(() => {
    if (row.proof === undefined) return null;
    try {
      return fromJSON(row.proof, reg); // replayed by the kernel's `infer`
    } catch {
      return null;
    }
  }, [row.proof, reg]);
  const glyph = (id: string): string => reg.vocabulary().get(id)?.unicode ?? id;
  return (
    <div className="row-details">
      {row.kind === 'theorem' && (
        <div className="notice notice-info" data-state="cited-theorem">
          <p>
            <strong>{t(cellKey(row))}</strong>{' '}
            {t('detail.citedTheorem', {
              semlogic: row.via ?? '?',
              notion: t(`notion.${row.notion ?? 'local'}` as Key),
              source: row.citation ?? t('status.noCitation'),
            })}
          </p>
          <p>{t('detail.citedNoProof')}</p>
          {row.model !== undefined && (
            <p>
              <ModelText model={row.model} />
              {row.refuteOnly === true && <em> {t('status.refuteOnly')}</em>}
            </p>
          )}
        </div>
      )}
      {row.status === 'out-of-language' && (
        <p>{t('detail.outOfLanguage', { missing: (row.missing ?? []).map(glyph).join(' ') })}</p>
      )}
      {row.kind !== 'theorem' && row.status === 'valid' && (
        <p>
          {row.inexact === true
            ? t('detail.inexact')
            : row.how === 'theorem'
              ? t('detail.byTheorem', { source: row.citation ?? '' })
              : t('detail.exhaustive')}
        </p>
      )}
      {row.status === 'vacuous' && (
        <p data-state="vacuous">
          <strong>{t('cell.vacuous')}.</strong> {t('detail.vacuous')}
        </p>
      )}
      {row.kind !== 'theorem' && row.status === 'invalid' && row.model !== undefined && (
        <p>
          <ModelText model={row.model} />
          {row.refuteOnly === true && <em> {t('status.refuteOnly')}</em>}
        </p>
      )}
      {row.kind !== 'theorem' && row.status === 'not-derivable' && (
        <p>
          <strong>{t('cell.notDerivable')}</strong>{' '}
          {row.how === 'equivalence'
            ? t('status.viaEquivalence', {
                via: row.via ?? '?',
                source: row.citation ?? t('status.noCitation'),
              })
            : row.how === 'calculus-decision'
              ? t('status.viaDecision')
              : t('status.viaExhaustive')}
          {row.model !== undefined && (
            <>
              {' '}
              <ModelText model={row.model} />
              {row.refuteOnly === true && <em> {t('status.refuteOnly')}</em>}
            </>
          )}
        </p>
      )}
      {row.status === 'unknown' && (
        <p>
          <strong>{t('status.unknown')}</strong>{' '}
          <UnknownWhy detail={row.detail} citation={row.citation} />
        </p>
      )}
      {row.kind !== 'theorem' && row.status === 'derivable' && (
        <>
          {verified !== null ? (
            <>
              <VerifiedBadge proof={verified} />
              <div className="tree-scroll">
                <ProofTree
                  tree={fromProof(verified)}
                  calc={verified.calculus}
                  macros={reg.logic(row.logicId).latexMacros}
                />
              </div>
            </>
          ) : (
            <pre className="outline">{(row.outline ?? []).join('\n')}</pre>
          )}
        </>
      )}
      {row.encodedAs !== undefined && <p>{t('detail.encodedAs', { s: row.encodedAs })}</p>}
      {row.note === 'D16' && <p className="note-d16">{t('note.D16')}</p>}
      <p className="muted">
        {row.name[lang]}
        {row.notion !== undefined ? ` · ${t(`notion.${row.notion}` as Key)}` : ''}
      </p>
    </div>
  );
}

function titleOf(row: RowView, t: (k: Key, p?: Record<string, string | number>) => string): string {
  if (row.model !== undefined) {
    const m = row.model;
    return m.kind === 'valuation' || m.kind === 'global' ? m.text : t('detail.hoverModel');
  }
  if (row.outline !== undefined && row.outline[0] !== undefined) return row.outline[0];
  return t(cellKey(row));
}

export function WhereValidPage({
  reg: base,
  extras,
  client,
  initialText = '',
  initialLanguage,
  names = NO_NAMES,
  onNames,
}: Props) {
  const { t, lang } = useI18n();
  // the proofs of the table are replayed over the logics with the names declared
  const reg = useMemo(() => namedRegistry(base, names).reg, [base, names]);
  const [text, setText] = useState(initialText);
  const [language, setLanguage] = useState(
    initialText !== '' && initialLanguage !== undefined && reg.hasLogic(initialLanguage)
      ? initialLanguage
      : defaultTableLanguage(reg),
  );
  const [notion, setNotion] = useState<NotionChoice>('default');
  const [maxLevel, setMaxLevel] = useState(3);
  const [groups, setGroups] = useState<ReadonlySet<Group>>(new Set(GROUP_ORDER));
  // the tags of the logics shown: a row stays when it has at least one of the chosen tags
  const [tagsChosen, setTagsChosen] = useState<ReadonlySet<string>>(new Set());
  const [busy, setBusy] = useState(false);
  const [error, setError] = useState<ErrorView | null>(null);
  const [table, setTable] = useState<TableView | null>(null);
  const [open, setOpen] = useState<string | null>(null);
  const [asked, setAsked] = useState({ text: '', language: '' });

  const run = async (): Promise<void> => {
    setBusy(true);
    setError(null);
    setOpen(null);
    try {
      const resp = await client.run({
        kind: 'table',
        extras,
        names,
        text,
        language,
        notion,
        maxLevel,
      });
      if (resp.kind === 'error') {
        setError(resp.error);
        setTable(null);
      } else if (resp.kind === 'table') {
        setAsked({ text, language });
        setTable(resp.table);
      }
    } catch (e) {
      if (!(e instanceof CancelledError)) {
        setError({ kind: 'other', message: e instanceof Error ? e.message : String(e) });
      }
    } finally {
      setBusy(false);
    }
  };

  const allRows = table?.rows ?? [];
  const tagCounts = new Map<string, number>();
  for (const r of allRows) for (const tag of r.tags) tagCounts.set(tag, (tagCounts.get(tag) ?? 0) + 1);
  const tagList = [...tagCounts.keys()].sort();
  // a tag chosen for an earlier table and absent from this one must not hide every row
  const activeTags = new Set([...tagsChosen].filter((x) => tagCounts.has(x)));
  const shown = allRows.filter(
    (r) => groups.has(r.group) && (activeTags.size === 0 || r.tags.some((x) => activeTags.has(x))),
  );
  // said before anything is enumerated: the atoms of what is written and not yet computed
  const pendingAtoms = useMemo(() => {
    try {
      const { signature, format } = reg.logic(language).calculus;
      return objectAtomsSafe(
        parseSequent(text, signature, 'set', format.arrow, parseOptionsFor(format)),
      );
    } catch {
      return 0;
    }
  }, [reg, language, text]);
  const hasD16 = shown.some((r) => r.note === 'D16');
  // the column of BP21 only when what was asked is about one formula (⇒ A)
  const theorem = useMemo(
    () => (table === null ? null : theoremOf(reg, asked.language, asked.text)),
    [reg, table, asked],
  );
  const classes = useMemo(
    () => (theorem === null || table === null ? null : classesOf(reg, table.rows, theorem)),
    [reg, table, theorem],
  );

  return (
    <section className="where-valid">
      {onNames !== undefined && base.hasLogic(language) && (
        <NamesPanel
          reg={base}
          signature={base.logic(language).calculus.signature}
          env={names}
          onChange={onNames}
        />
      )}
      <form
        className="table-form"
        onSubmit={(e) => {
          e.preventDefault();
          void run();
        }}
      >
        <label>
          {t('table.input')}{' '}
          <input
            type="text"
            className="goal-input"
            value={text}
            aria-label={t('table.input')}
            placeholder={t('table.placeholder')}
            onChange={(e) => setText(e.target.value)}
          />
        </label>{' '}
        <button type="submit" disabled={busy || text.trim() === ''}>
          {t('table.compute')}
        </button>
        {busy && (
          <>
            {' '}
            <span role="status" className="spinner">
              {t('prover.searching')}
            </span>{' '}
            <button
              type="button"
              onClick={() => {
                client.cancel();
                setBusy(false);
              }}
            >
              {t('prover.cancel')}
            </button>
          </>
        )}
        <div className="table-options">
          <LogicSelect
            reg={base}
            value={language}
            onChange={setLanguage}
            filter={() => true}
            label="table.language"
            showSources={false}
          />
          <label>
            {t('table.notion')}{' '}
            <select
              value={notion}
              aria-label={t('table.notion')}
              onChange={(e) => setNotion(e.target.value as NotionChoice)}
            >
              {NOTIONS.map((n) => (
                <option key={n} value={n}>
                  {t(`notion.${n}` as Key)}
                </option>
              ))}
            </select>
          </label>{' '}
          <label>
            {t('table.maxLevel')}{' '}
            <input
              type="number"
              min={1}
              max={8}
              value={maxLevel}
              aria-label={t('table.maxLevel')}
              onChange={(e) => setMaxLevel(Math.max(1, Math.min(8, Number(e.target.value) || 1)))}
            />
          </label>
        </div>
        {notion === 'globalSubst' && (
          <p className="muted" data-hint="schema">
            <small>{t('detail.schemaHint')}</small>
          </p>
        )}
        <fieldset className="group-filter">
          <legend>{t('table.groups')}</legend>
          {GROUP_ORDER.map((g) => (
            <label key={g}>
              <input
                type="checkbox"
                checked={groups.has(g)}
                onChange={(e) => {
                  const next = new Set(groups);
                  if (e.target.checked) next.add(g);
                  else next.delete(g);
                  setGroups(next);
                }}
              />{' '}
              {t(`group.${g}` as Key)}{' '}
            </label>
          ))}
        </fieldset>
      </form>
      {pendingAtoms > ATOM_WARNING_THRESHOLD && (table === null || text !== asked.text) && (
        <div className="notice notice-info" role="note" data-warning="atoms">
          {t('table.manyAtomsBefore', { n: pendingAtoms })}
        </div>
      )}
      {table === null && error === null && !busy && (
        <p className="muted" data-empty-state="table">
          {t('table.empty')}
        </p>
      )}
      {error !== null && <ErrorText error={error} />}
      {table !== null && (
        <div className="table-result">
          <p>
            {t('table.parsed')} <code>{table.parsed}</code>
            {table.level !== null ? ` · ${t('table.level', { n: table.level })}` : ''}
          </p>
          {table.atoms > ATOM_WARNING_THRESHOLD && (
            <div className="notice notice-info" role="note">
              {t('table.manyAtoms', { n: table.atoms })}
            </div>
          )}
          {tagList.length > 0 && (
            <details className="tag-filter" open={activeTags.size > 0}>
              <summary>
                {t('table.tags')}
                {activeTags.size > 0 ? ` (${activeTags.size})` : ''}
              </summary>
              <fieldset>
                <legend className="sr-only">{t('table.tags')}</legend>
                {tagList.map((tag) => (
                  <label key={tag} className="tag-choice">
                    <input
                      type="checkbox"
                      checked={tagsChosen.has(tag)}
                      onChange={(e) => {
                        const next = new Set(tagsChosen);
                        if (e.target.checked) next.add(tag);
                        else next.delete(tag);
                        setTagsChosen(next);
                      }}
                    />{' '}
                    {tag} <small>({tagCounts.get(tag)})</small>
                  </label>
                ))}
              </fieldset>
              <button
                type="button"
                disabled={tagsChosen.size === 0}
                onClick={() => setTagsChosen(new Set())}
              >
                {t('table.tagsClear')}
              </button>
            </details>
          )}
          <p className="muted" data-testid="table-count">
            {t('table.shown', { n: shown.length, total: allRows.length })}
          </p>
          {shown.length === 0 && (
            <p className="muted" data-empty-state="rows">
              {t(allRows.length === 0 ? 'table.noRows' : 'table.noneShown')}
            </p>
          )}
          {hasD16 && (
            <div className="notice notice-info" role="note">
              {t('note.D16')}
            </div>
          )}
          {GROUP_ORDER.filter((g) => groups.has(g)).map((g) => {
            const rows = shown.filter((r) => r.group === g);
            if (rows.length === 0) return null;
            return (
              <div key={g} className="table-group" data-group={g}>
                <h3>{t(`group.${g}` as Key)}</h3>
                <table className="where-table">
                  <thead>
                    <tr>
                      <th>{t('table.logic')}</th>
                      <th>{t('table.way')}</th>
                      <th>{t('table.result')}</th>
                      {classes !== null && (
                        <th title={t('table.formulaClassTitle')}>{t('table.formulaClass')}</th>
                      )}
                    </tr>
                  </thead>
                  <tbody>
                    {rows.map((r) => {
                      const key = `${r.logicId}|${r.kind}|${r.notion ?? ''}`;
                      return (
                        <RowLines
                          key={key}
                          rowKey={key}
                          row={r}
                          reg={reg}
                          open={open === key}
                          onToggle={() => setOpen(open === key ? null : key)}
                          lang={lang}
                          formulaClass={classes === null ? undefined : (classes.get(r.logicId) ?? null)}
                        />
                      );
                    })}
                  </tbody>
                </table>
              </div>
            );
          })}
        </div>
      )}
    </section>
  );
}

function RowLines(props: {
  readonly rowKey: string;
  readonly row: RowView;
  readonly reg: Registry;
  readonly open: boolean;
  readonly onToggle: () => void;
  readonly lang: 'es' | 'en';
  /** Undefined: no column; null: the column is there and this row has no classification. */
  readonly formulaClass: FormulaClass | null | undefined;
}) {
  const { t } = useI18n();
  const { row, open } = props;
  return (
    <>
      <tr
        className="where-row"
        data-logic={row.logicId}
        data-kind={row.kind}
        data-status={row.status}
        onClick={props.onToggle}
      >
        <td>
          {row.name[props.lang]}
          {row.note === 'D16' && (
            <sup className="d16-mark" title={t('note.D16')}>
              {' '}
              †
            </sup>
          )}
        </td>
        <td>{t(`kind.${row.kind}` as Key)}</td>
        <td
          className={`cell cell-${row.status}`}
          title={titleOf(row, t)}
          {...(row.inexact === true ? { 'data-inexact': 'true' } : {})}
        >
          <button
            type="button"
            className="cell-button"
            aria-expanded={open}
            onClick={(e) => {
              e.stopPropagation();
              props.onToggle();
            }}
          >
            {t(cellKey(row))}
          </button>
        </td>
        {props.formulaClass !== undefined && (
          <td data-formula-class={props.formulaClass ?? ''}>
            {props.formulaClass === null ? '—' : t(`formulaClass.${props.formulaClass}` as Key)}
          </td>
        )}
      </tr>
      {open && (
        <tr className="details-row">
          <td colSpan={props.formulaClass === undefined ? 3 : 4}>
            <Details row={row} reg={props.reg} />
          </td>
        </tr>
      )}
    </>
  );
}
