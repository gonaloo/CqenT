// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The panel «Eliminar Cut»: the snapshots of the elimination one by one (previous, next, play), each one a
// complete proof checked by the kernel, with the grade and rank that go down, and at the end the proof
// without Cut that has the same conclusion.

import { useEffect, useMemo, useState } from 'react';
import type { Proof } from '../../core/kernel';
import type { Calculus } from '../../core/rules/types';
import { printFormula } from '../../core/syntax/print';
import { useI18n } from '../i18n';
import type { Key } from '../i18n';
import { cutElimView, REDUCTION_KEYS } from '../lib/cutelim';
import { fromProof } from '../prover/state';
import { Tex } from '../lib/tex';
import { ProofTree } from './ProofTree';

type Props = {
  readonly calc: Calculus;
  readonly proof: Proof;
  readonly macros?: Readonly<Record<string, string>>;
};

const PLAY_MS = 900;

export function CutElim({ calc, proof, macros }: Props) {
  const { t } = useI18n();
  const [started, setStarted] = useState(false);
  const [index, setIndex] = useState(0);
  const [playing, setPlaying] = useState(false);
  // recomputed only after the user asks for it, and again if the proof changes
  const view = useMemo(() => (started ? cutElimView(calc, proof) : null), [started, calc, proof]);
  const total = view !== null && view.kind === 'steps' ? view.steps.length : 0;

  useEffect(() => {
    setStarted(false);
    setIndex(0);
    setPlaying(false);
  }, [proof]);

  useEffect(() => {
    if (!playing) return undefined;
    if (index >= total - 1) {
      setPlaying(false);
      return undefined;
    }
    const id = setTimeout(() => setIndex((i) => i + 1), PLAY_MS);
    return () => clearTimeout(id);
  }, [playing, index, total]);

  const reductionText = (name: string): string => {
    const key = REDUCTION_KEYS[name];
    if (key !== undefined) return t(key as Key);
    if (name.startsWith('principal-')) {
      const id = name.slice(10);
      const op = calc.signature.connectives.get(id)?.unicode ?? id;
      return t('cutelim.red.principal', { op });
    }
    return name;
  };

  const step = view !== null && view.kind === 'steps' ? view.steps[index] : undefined;
  const tree = useMemo(() => (step === undefined ? null : fromProof(step.proof)), [step]);
  const last = view !== null && view.kind === 'steps' && index === total - 1;

  return (
    <details className="cutelim-panel" data-cutelim>
      <summary>{t('cutelim.title')}</summary>
      <p className="muted">
        <small>{t('cutelim.hint')}</small>
      </p>
      {!started && (
        <button type="button" onClick={() => setStarted(true)}>
          {t('cutelim.start')}
        </button>
      )}
      {view !== null && view.kind === 'unsupported' && (
        <div className="notice notice-unknown" role="status" data-cutelim-state="unsupported">
          <strong>{t('cutelim.unsupported')}</strong> {view.message}
        </div>
      )}
      {view !== null && view.kind === 'none' && (
        <div className="notice notice-info" role="status" data-cutelim-state="none">
          {t('cutelim.noCut')}
        </div>
      )}
      {view !== null && view.kind === 'steps' && step !== undefined && tree !== null && (
        <div data-cutelim-state={view.done ? 'done' : 'stuck'}>
          <div className="toolbar">
            <button type="button" onClick={() => setIndex((i) => Math.max(0, i - 1))} disabled={index === 0}>
              {t('cutelim.prev')}
            </button>
            <button type="button" onClick={() => setIndex((i) => Math.min(total - 1, i + 1))} disabled={last}>
              {t('cutelim.next')}
            </button>
            <button type="button" onClick={() => setPlaying((p) => !p)} disabled={last && !playing}>
              {playing ? t('cutelim.pause') : t('cutelim.play')}
            </button>
            <button
              type="button"
              onClick={() => {
                setPlaying(false);
                setIndex(0);
              }}
              disabled={index === 0}
            >
              {t('cutelim.restart')}
            </button>
            <span className="count" data-cutelim-counter>
              {t('cutelim.stepOf', { n: index + 1, total })}
            </span>
          </div>
          <p data-cutelim-info>
            {step.kind === 'start' && t('cutelim.start0')}
            {step.kind !== 'start' && step.reduction !== undefined && (
              <>
                {t('cutelim.reduction')}:{' '}
                {reductionText(step.reduction)}
              </>
            )}
            {step.formula !== undefined && (
              <>
                {' · '}
                {t('cutelim.formula')}: <Tex tex={printFormula(step.formula, calc.signature, 'latex')} macros={macros ?? {}} />
              </>
            )}
            {step.grade !== undefined && (
              <>
                {' · '}
                {t('cutelim.grade')}: <span data-cutelim-grade>{step.grade}</span>
              </>
            )}
            {step.rank !== undefined && (
              <>
                {' · '}
                {t('cutelim.rank')}: <span data-cutelim-rank>{step.rank}</span>
              </>
            )}
          </p>
          <div className="tree-scroll">
            <ProofTree tree={tree} calc={calc} {...(macros !== undefined ? { macros } : {})} />
          </div>
          {last && view.done && (
            <div className="notice notice-ok" role="status" data-cutelim-final>
              {t('cutelim.final')}
            </div>
          )}
          {last && !view.done && (
            <div className="notice notice-unknown" role="status" data-cutelim-final="stuck">
              <strong>{t('cutelim.stuck')}</strong>
              <ul>
                {view.omitted.map((o, i) => (
                  <li key={i}>{o}</li>
                ))}
              </ul>
            </div>
          )}
        </div>
      )}
    </details>
  );
}
