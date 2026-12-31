// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The honest states of a derivation question. Three outcomes are told apart on purpose:
//   - «Prueba verificada por el núcleo»: only with a `Proof` returned by the kernel's `infer`;
//   - «No derivable», always with its origin (exhaustive cut-free search, or an equivalence
//     with a cited result);
//   - «Desconocido (límite de búsqueda)»: styled differently, never presented as negative.

import type { Proof } from '../../core/kernel';
import type { UnknownDetail } from '../../core/search/result';
import { useI18n } from '../i18n';
import type { Key } from '../i18n';
import type { ModelView, SemanticView } from '../lib/describe';
import { explainNames } from '../lib/names';
import type { ErrorView, SearchView } from '../worker/protocol';

/**
 * The badge. Its prop is a kernel `Proof`: there is no way to show it for anything else, and a
 * proof that still rests on hypotheses never gets it (see `HypothesesBadge`).
 */
export function VerifiedBadge(props: { readonly proof: Proof }) {
  const { t } = useI18n();
  if (props.proof.hypotheses.length > 0) return null;
  return (
    <div className="badge badge-verified" role="status" data-kernel-steps={countSteps(props.proof)}>
      <span aria-hidden="true">✓ </span>
      {t('status.verified')}
    </div>
  );
}

/** A derivation accepted by the kernel from open leaves taken as hypotheses: not a proof of the root. */
export function HypothesesBadge(props: { readonly proof: Proof }) {
  const { t } = useI18n();
  const n = props.proof.hypotheses.length;
  if (n === 0) return null;
  return (
    <div
      className="badge badge-hypotheses"
      role="status"
      data-hypotheses={n}
      data-kernel-steps={countSteps(props.proof)}
    >
      <span aria-hidden="true">○ </span>
      {t('status.verifiedFromHypotheses', { n })}
    </div>
  );
}

function countSteps(p: Proof): number {
  return 1 + p.premises.reduce((a, q) => a + countSteps(q), 0);
}

export function ModelText(props: { readonly model: ModelView }) {
  const { t } = useI18n();
  const m = props.model;
  switch (m.kind) {
    case 'valuation':
      return <span className="model">{t('model.valuation', { v: m.text })}</span>;
    case 'global':
      return <span className="model">{t('model.global', { v: m.text })}</span>;
    case 'global2':
      return (
        <span className="model">
          {t('model.global2', { premises: m.premises.map((i) => i + 1).join(', ') || '∅' })}
        </span>
      );
    case 'ternary':
      return (
        <span className="model" data-model="ternary">
          {t('model.ternary', {
            points: m.points.join(', '),
            order: m.order.join('; ') || '—',
            triples: m.triples.join('; ') || '—',
            t: m.t.join(', ') || '∅',
            valuation: m.valuation.join('; '),
            point: m.point,
          })}
        </span>
      );
    case 'kripke':
      return (
        <span className="model" data-model="kripke">
          {t('model.kripke', { worlds: m.worlds, world: m.world, rel: m.rel, val: m.val })}
        </span>
      );
    case 'fo':
      return (
        <span className="model" data-model="fo">
          {t('model.fo', {
            domain: `{${m.domain.join(', ')}}`,
            tables: [...m.functions, ...m.predicates].join('; ') || '—',
            assignment: m.assignment.join(', ') || '∅',
          })}
        </span>
      );
    case 'fo-bound':
      return (
        <span className="model" data-model="fo-bound">
          {t(m.exhausted ? 'model.foLimit' : 'model.foBound', { upTo: m.upTo })}
        </span>
      );
    case 'preferential':
      return (
        <span className="model" data-model="preferential">
          {t('model.pref', {
            modelKind: m.modelKind,
            states: m.states.map((s) => `${s.name} {${s.worlds.join(' | ')}}`).join('; '),
            order: m.order.join(', ') || '∅',
          })}
        </span>
      );
    case 'klm-monotone':
      return (
        <span className="model" data-model="klm-monotone">
          {t('model.klm', { v: m.valuation })}
        </span>
      );
    case 'vacuous':
      return <span className="model" data-model="vacuous">{t('model.vacuous')}</span>;
    case 'instance':
      return (
        <span className="model">
          {m.text !== undefined
            ? t('model.instanceWith', { instance: m.instance, v: m.text })
            : t('model.instance', { instance: m.instance })}
        </span>
      );
    case 'absGlobal':
      return (
        <span className="model">
          {t('model.absGlobal', { sets: m.sets.map((s) => `{${s}}`).join(' ; ') })}
          {m.text !== undefined ? ` — ${t('model.valuation', { v: m.text })}` : ''}
        </span>
      );
  }
}

export function ErrorText(props: { readonly error: ErrorView }) {
  const { t } = useI18n();
  const e = props.error;
  switch (e.kind) {
    case 'match':
      return (
        <div className="notice notice-info" role="note">
          {t('error.noInteractive')} <small>{e.message}</small>
        </div>
      );
    case 'format':
      return (
        <div className="notice notice-error" role="alert">
          {t('error.format')} <small>{e.message}</small>
        </div>
      );
    case 'inconsistency':
      return (
        <div className="notice notice-error" role="alert">
          {t('error.inconsistency')} <small>{e.message}</small>
        </div>
      );
    case 'parse':
      return (
        <div className="notice notice-error" role="alert">
          {t('error.parse')} <small>{e.message}</small>
        </div>
      );
    case 'names': {
      const why = explainNames(e.message);
      return (
        <div className="notice notice-error" role="alert" data-names-error={why.key}>
          {t('error.names')} {t(why.key, why.params)} <small>{e.message}</small>
        </div>
      );
    }
    default:
      return (
        <div className="notice notice-error" role="alert">
          {t('error.other')} <small>{e.message}</small>
        </div>
      );
  }
}

/** The outcome of a proof search on a goal (the «proved» case is shown by the tree and the badge). */
export function SearchStatus(props: { readonly view: SearchView }) {
  const { t } = useI18n();
  const v = props.view;
  switch (v.status) {
    case 'proved':
      return (
        <div className="notice notice-ok" role="status">
          {t('search.proved')}
        </div>
      );
    case 'refuted':
      return (
        <div className="notice notice-negative" role="status" data-state="not-derivable">
          <strong>{t('status.notDerivable')}</strong>{' '}
          {v.basis === 'equivalence'
            ? t('status.viaEquivalence', {
                via: v.via ?? '?',
                source: v.citation ?? t('status.noCitation'),
              })
            : t('status.viaExhaustive')}
          {v.model !== undefined && (
            <div>
              <ModelText model={v.model} />
              {v.refuteOnly === true && <em> {t('status.refuteOnly')}</em>}
            </div>
          )}
        </div>
      );
    case 'unknown':
      return (
        <div className="notice notice-unknown" role="status" data-state="unknown">
          <strong>{t('status.unknown')}</strong>{' '}
          <UnknownWhy detail={v.detail} citation={v.citation} />
        </div>
      );
    case 'error':
      return <ErrorText error={v.error} />;
  }
}

/** WHY the answer is «unknown»: a reason code, never a hard-coded logic. */
export function UnknownWhy(props: {
  readonly detail: UnknownDetail | undefined;
  readonly citation?: string | undefined;
}) {
  const { t } = useI18n();
  const d = props.detail;
  return (
    <span className="unknown-why" data-reason={d ?? 'unspecified'}>
      {d === undefined ? t('unknown.unspecified') : t(`unknown.${d}` as Key)}
      {d === 'no-completeness-theorem' && props.citation !== undefined && (
        <span className="citation"> {t('unknown.citation', { source: props.citation })}</span>
      )}
    </span>
  );
}

/** What the semantics says, apart from the proof state. */
export function SemanticStatus(props: { readonly view: SemanticView }) {
  const { t } = useI18n();
  const v = props.view;
  switch (v.kind) {
    case 'none':
      return null;
    case 'skipped':
      return (
        <div className="notice notice-info" data-semantic="skipped">
          {t('semantic.skipped', { n: v.atoms })}
        </div>
      );
    case 'valid':
      return (
        <div className="notice notice-semantic" data-semantic="valid">
          <strong>{t('semantic.valid')}</strong>
          {v.citation !== undefined && <> {t('semantic.validBy', { source: v.citation })}</>}
        </div>
      );
    case 'vacuous':
      return (
        <div className="notice notice-vacuous" data-semantic="vacuous">
          <strong>{t('cell.vacuous')}.</strong> {t('semantic.vacuous')}
        </div>
      );
    case 'noCounter':
      return (
        <div className="notice notice-info" data-semantic="no-counter-model">
          {t('semantic.noCounter')}
        </div>
      );
    case 'invalid':
      return (
        <div className="notice notice-semantic-negative" data-semantic="invalid">
          <strong>{t('semantic.counter')}</strong> <ModelText model={v.model} />
          {v.refuteOnly && <em> {t('status.refuteOnly')}</em>}
        </div>
      );
  }
}
