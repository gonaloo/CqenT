// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The editor of structural switches: pick a base logic, flip identity, cut, weakening,
// contraction (also bounded), exchange, the kind of context and `max_right`. The result is a
// definition document assembled in memory (never special code in the engine); the editor shows
// which registered logic it coincides with, and lets the user try sequents or save it.

import { useMemo, useState } from 'react';
import { stringify } from 'yaml';
import type { Registry } from '../../core/definitions/registry';
import { recognizePresets } from '../../core/definitions/switches';
import type { CompiledLogic, LogicDoc, SwitchValue } from '../../core/definitions/types';
import type { ContextKind } from '../../core/sequents/types';
import { LogicSelect } from '../components/LogicSelect';
import { defaultLogicId } from '../lib/defaults';
import { useI18n } from '../i18n';
import type { Key } from '../i18n';
import { buildRegistry } from '../registry';
import type { ComputeClient } from '../worker/client';
import { ProverPanel } from './Prover';

/** Fixed id of the logic assembled by the editor (never derived from the id of the base). */
export const CUSTOM_ID = 'custom-switches';

type Three = 'on' | 'off';
type Contr = 'off' | 'on' | 'bounded';

export type SwitchState = {
  readonly identity: Three;
  readonly cut: 'off' | 'split' | 'shared';
  readonly wl: Three;
  readonly wr: Three;
  readonly cl: Contr;
  readonly cr: Contr;
  readonly clN: number;
  readonly crN: number;
  readonly el: Three;
  readonly er: Three;
  readonly ctx: ContextKind;
  readonly maxRight: '' | '1';
};

const onOff = (v: SwitchValue | undefined): Three => (v === 'on' ? 'on' : 'off');
const contr = (v: SwitchValue | undefined): Contr =>
  typeof v === 'object' ? 'bounded' : v === 'on' ? 'on' : 'off';
const bound = (v: SwitchValue | undefined): number => (typeof v === 'object' ? v.bound : 2);

export function stateOf(l: CompiledLogic): SwitchState {
  const sw = l.switches;
  const cut = sw.get('cut');
  const mr = l.calculus.format.maxRight;
  return {
    identity: onOff(sw.get('identity')),
    cut: cut === 'split' || cut === 'shared' ? cut : 'off',
    wl: onOff(sw.get('weakening_left')),
    wr: onOff(sw.get('weakening_right')),
    cl: contr(sw.get('contraction_left')),
    cr: contr(sw.get('contraction_right')),
    clN: bound(sw.get('contraction_left')),
    crN: bound(sw.get('contraction_right')),
    el: onOff(sw.get('exchange_left')),
    er: onOff(sw.get('exchange_right')),
    ctx: l.calculus.format.ctx,
    maxRight: mr === 1 ? '1' : '',
  };
}

/** The definition document of the base logic with the switches of `s` (standalone, no `extends`). */
export function docOf(base: CompiledLogic, s: SwitchState, id = CUSTOM_ID): LogicDoc {
  const oneSided = base.calculus.format.fmt === 'one';
  const contraction = (c: Contr, n: number): SwitchValue => (c === 'bounded' ? { bound: n } : c);
  const switches: Record<string, SwitchValue> = { ...(base.doc.switches ?? {}) };
  switches['identity'] = s.identity;
  switches['cut'] = s.cut;
  switches['weakening_right'] = s.wr;
  switches['contraction_right'] = contraction(s.cr, s.crN);
  if (!oneSided) {
    switches['weakening_left'] = s.wl;
    switches['contraction_left'] = contraction(s.cl, s.clN);
    switches['exchange_left'] = s.ctx === 'sequence' ? s.el : 'implicit';
    switches['exchange_right'] = s.ctx === 'sequence' ? s.er : 'implicit';
  }
  const baseSeq = base.doc.sequent;
  const { max_right: _mr, ...seqRest } = baseSeq ?? {
    format: 'two-sided' as const,
    context: s.ctx,
  };
  const sequent = {
    ...seqRest,
    context: oneSided ? 'multiset' : s.ctx,
    ...(s.maxRight === '1' ? { max_right: 1 } : {}),
  } as NonNullable<LogicDoc['sequent']>;
  const { complete_source: _cs, incomplete_source: _is, ...searchRest } = base.doc.search ?? {};
  // `sources` is dropped: the new logic is not attributed to a book; the base is only named in a tag
  const { sources: _src, ...baseRest } = base.doc;
  return {
    ...baseRest,
    id,
    name: { es: 'Lógica personalizada (interruptores)', en: 'Custom logic (switches)' },
    switches,
    sequent,
    // what holds for the base (equivalences, admissibility, semantics, completeness of the
    // search) is NOT inherited: the structural rules changed
    equivalent_to: [],
    bridges: [],
    admissible: [],
    semantics: { kind: 'none' },
    search: { ...searchRest, complete: false },
    tags: ['custom', `base:${base.doc.id}`],
  };
}

const THREE: readonly Three[] = ['on', 'off'];

function Choice<T extends string>(props: {
  readonly label: string;
  readonly value: T;
  readonly options: readonly T[];
  readonly show: (v: T) => string;
  readonly onChange: (v: T) => void;
  readonly disabled?: boolean;
}) {
  return (
    <label className="switch-field">
      {props.label}{' '}
      <select
        value={props.value}
        disabled={props.disabled === true}
        aria-label={props.label}
        onChange={(e) => props.onChange(e.target.value as T)}
      >
        {props.options.map((o) => (
          <option key={o} value={o}>
            {props.show(o)}
          </option>
        ))}
      </select>
    </label>
  );
}

type Props = {
  readonly reg: Registry;
  readonly userTexts: Readonly<Record<string, string>>;
  readonly onSave: (name: string, text: string) => void;
  readonly client: ComputeClient;
};

const editable = (l: CompiledLogic): boolean =>
  (l.calculus.format.fmt === 'two' || l.calculus.format.fmt === 'one') && l.calculus.rules.size > 0;

export function SwitchesPage({ reg, userTexts, onSave, client }: Props) {
  const { t, lang } = useI18n();
  const [baseId, setBaseId] = useState(() => defaultLogicId(reg));
  const base = reg.logic(baseId);
  const [state, setState] = useState<SwitchState>(() => stateOf(base));
  const [testing, setTesting] = useState(false);
  const [saveId, setSaveId] = useState('');
  const [saveMsg, setSaveMsg] = useState<string | null>(null);
  const oneSided = base.calculus.format.fmt === 'one';
  const set = (patch: Partial<SwitchState>): void => {
    setState({ ...state, ...patch });
    setTesting(false);
  };

  const built = useMemo(() => {
    try {
      const doc = docOf(base, state);
      const compiled = reg.compileDoc(doc);
      return {
        doc,
        text: stringify(doc),
        presets: recognizePresets(reg, compiled),
        error: null as string | null,
      };
    } catch (e) {
      return {
        doc: null,
        text: '',
        presets: [] as string[],
        error: e instanceof Error ? e.message : String(e),
      };
    }
  }, [reg, base, state]);

  const tryReg = useMemo(() => {
    if (!testing || built.doc === null) return null;
    try {
      const extras = { ...userTexts, 'custom-switches.yaml': built.text };
      return { reg: buildRegistry(extras), extras, error: null as string | null };
    } catch (e) {
      return { reg: null, extras: {}, error: e instanceof Error ? e.message : String(e) };
    }
  }, [testing, built, userTexts]);

  const save = (): void => {
    if (built.doc === null) return;
    if (!/^[a-z][a-z0-9-]*$/.test(saveId) || reg.hasLogic(saveId)) {
      setSaveMsg(t('switches.badId'));
      return;
    }
    onSave(`${saveId}.yaml`, stringify({ ...built.doc, id: saveId, tags: ['custom'] }));
    setSaveMsg(t('switches.saved', { id: saveId }));
  };

  const sw = (k: string): string => t(`sw.${k}` as Key);
  const showContr = (v: Contr): string => (v === 'bounded' ? sw('bounded') : sw(v));

  return (
    <section className="switches">
      <p>{t('switches.intro')}</p>
      <LogicSelect
        reg={reg}
        value={baseId}
        filter={editable}
        label="switches.base"
        onChange={(id) => {
          setBaseId(id);
          setState(stateOf(reg.logic(id)));
          setTesting(false);
        }}
      />
      <div className="switch-grid">
        <Choice
          label={sw('identity')}
          value={state.identity}
          options={THREE}
          show={sw}
          onChange={(v) => set({ identity: v })}
        />
        <Choice
          label={sw('cut')}
          value={state.cut}
          options={['off', 'split', 'shared'] as const}
          show={(v) => sw(`cut.${v}`)}
          onChange={(v) => set({ cut: v })}
        />
        <Choice
          label={sw('wl')}
          value={state.wl}
          options={THREE}
          show={sw}
          disabled={oneSided}
          onChange={(v) => set({ wl: v })}
        />
        <Choice
          label={sw('wr')}
          value={state.wr}
          options={THREE}
          show={sw}
          onChange={(v) => set({ wr: v })}
        />
        <Choice
          label={sw('cl')}
          value={state.cl}
          options={['off', 'on', 'bounded'] as const}
          show={showContr}
          disabled={oneSided}
          onChange={(v) => set({ cl: v })}
        />
        {state.cl === 'bounded' && (
          <label className="switch-field">
            {sw('bound')}{' '}
            <input
              type="number"
              min={1}
              max={9}
              value={state.clN}
              aria-label={sw('bound')}
              onChange={(e) => set({ clN: Math.max(1, Number(e.target.value) || 1) })}
            />
          </label>
        )}
        <Choice
          label={sw('cr')}
          value={state.cr}
          options={['off', 'on', 'bounded'] as const}
          show={showContr}
          onChange={(v) => set({ cr: v })}
        />
        {state.cr === 'bounded' && (
          <label className="switch-field">
            {sw('bound')}{' '}
            <input
              type="number"
              min={1}
              max={9}
              value={state.crN}
              aria-label={sw('bound')}
              onChange={(e) => set({ crN: Math.max(1, Number(e.target.value) || 1) })}
            />
          </label>
        )}
        <Choice
          label={sw('el')}
          value={state.el}
          options={THREE}
          show={sw}
          disabled={oneSided || state.ctx !== 'sequence'}
          onChange={(v) => set({ el: v })}
        />
        <Choice
          label={sw('er')}
          value={state.er}
          options={THREE}
          show={sw}
          disabled={oneSided || state.ctx !== 'sequence'}
          onChange={(v) => set({ er: v })}
        />
        <Choice
          label={sw('ctx')}
          value={state.ctx}
          options={['sequence', 'multiset', 'set'] as const}
          show={(v) => sw(`ctx.${v}`)}
          disabled={oneSided}
          onChange={(v) => set({ ctx: v })}
        />
        <Choice
          label={sw('maxRight')}
          value={state.maxRight}
          options={['', '1'] as const}
          show={(v) => (v === '' ? sw('none') : '1')}
          disabled={oneSided}
          onChange={(v) => set({ maxRight: v })}
        />
      </div>
      <p className="muted">{t('switches.effect')}</p>

      {built.error !== null && (
        <div className="notice notice-error" role="alert">
          {built.error}
        </div>
      )}
      {built.error === null && (
        <div className="recognized" data-testid="recognized">
          <strong>{t('switches.recognized')}</strong>{' '}
          {built.presets.length === 0
            ? t('switches.noPreset')
            : built.presets
                .map((id) => {
                  try {
                    return reg.logic(id).name[lang];
                  } catch {
                    return id;
                  }
                })
                .join('; ')}
        </div>
      )}

      <div className="toolbar">
        <button type="button" onClick={() => setTesting(true)} disabled={built.doc === null}>
          {t('switches.try')}
        </button>
        <label>
          {t('switches.saveId')}{' '}
          <input
            type="text"
            value={saveId}
            aria-label={t('switches.saveId')}
            onChange={(e) => setSaveId(e.target.value)}
          />
        </label>
        <button type="button" onClick={save} disabled={built.doc === null || saveId === ''}>
          {t('switches.save')}
        </button>
        {saveMsg !== null && <span role="status">{saveMsg}</span>}
      </div>
      {tryReg?.error !== null && tryReg?.error !== undefined && (
        <div className="notice notice-error" role="alert">
          {tryReg.error}
        </div>
      )}
      {tryReg?.reg !== null && tryReg?.reg !== undefined && (
        <ProverPanel
          key={built.text}
          reg={tryReg.reg}
          logicId={CUSTOM_ID}
          extras={tryReg.extras}
          client={client}
        />
      )}
    </section>
  );
}
