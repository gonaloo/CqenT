// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// One tree of the draft: premises above, the rule line, the conclusion below. Every node shows
// what the kernel made of its step. The state is told by an icon and a border, never by colour:
// accepted (✓, solid), rejected (✗, double), unknown (?, dashed), hypothesis (○, dotted).

import type { DragEvent } from 'react';
import type { Calculus } from '../../core/rules/types';
import type { DropRejection } from '../builder/axioms';
import type { Analysis, NodeAnalysis, NodeState, ReadFailure, Rejection } from '../builder/check';
import type { DraftNode } from '../builder/draft';
import { RULE_MIME, readDraggedAxiom } from '../builder/tokens';
import type { Token } from '../builder/tokens';
import { useI18n } from '../i18n';
import type { Key } from '../i18n';
import { TokenSlot } from './TokenSlot';

type Props = {
  readonly root: DraftNode;
  readonly analysis: Analysis;
  readonly calc: Calculus;
  /** The sequent being edited and the position of the caret in it. */
  readonly active: number | null;
  readonly caret: number;
  readonly selected: ReadonlySet<number>;
  readonly onActivate: (id: number) => void;
  readonly onCaret: (caret: number) => void;
  readonly onTokens: (id: number, tokens: readonly Token[], caret: number) => void;
  readonly onRule: (id: number, rule: string | null) => void;
  /** An axiom block was dropped on the step. */
  readonly onAxiom: (id: number, ruleId: string) => void;
  readonly onAddPremise: (id: number) => void;
  readonly onRemove: (id: number) => void;
  readonly onToggleSelect: (id: number) => void;
};

export function Rejected(props: { readonly why: Rejection }) {
  const { t } = useI18n();
  const w = props.why;
  switch (w.code) {
    case 'unknown-rule':
      return <>{t('builder.reject.unknownRule', { rule: w.rule })}</>;
    case 'no-match':
      return <>{t('builder.reject.noMatch')}</>;
    case 'premises':
      return (
        <>
          {t('builder.reject.premises')}
          {w.expected.length > 0 && <code> {w.expected.join('   ;   ')}</code>}
        </>
      );
    case 'kernel':
      return <>{t('builder.reject.kernel', { reason: w.reason })}</>;
  }
}

/** Why an axiom block was not applied (shown and announced). */
export function DropReason(props: { readonly why: DropRejection }) {
  const { t } = useI18n();
  const w = props.why;
  switch (w.code) {
    case 'step':
      return <Rejected why={w.why} />;
    case 'unreadable':
      return (
        <>
          {t('builder.drop.unreadable')} <Failure failure={w.failure} />
        </>
      );
    case 'premises':
      return <>{t('builder.drop.premises')}</>;
    case 'holes':
      return <>{t('builder.drop.holes')}</>;
    case 'noSchema':
      return <>{t('builder.drop.noSchema')}</>;
  }
}

export function Failure(props: { readonly failure: ReadFailure }) {
  const { t } = useI18n();
  const f = props.failure;
  switch (f.kind) {
    case 'format':
      return <>{t('goal.formatMismatch', { expected: f.expected, got: f.got })}</>;
    case 'sort':
      return <>{t(f.side === 'ant' ? 'goal.sortAnt' : 'goal.sortCons', { op: f.glyph })}</>;
    case 'syntax':
      return <>{f.message}</>;
  }
}

function StateLine(props: { readonly analysis: NodeAnalysis }) {
  const { t } = useI18n();
  const { read, state } = props.analysis;
  const s: NodeState = state;
  switch (s.kind) {
    case 'accepted':
      return <>{t('builder.state.accepted')}</>;
    case 'hypothesis':
      return <>{t('builder.state.hypothesis')}</>;
    case 'rejected':
      return (
        <>
          <strong>{t('builder.state.rejected')}</strong> <Rejected why={s.why} />
        </>
      );
    case 'unknown':
      return (
        <>
          <strong>{t('builder.state.unknown')}</strong>{' '}
          {t(`builder.unknown.${s.why}` as Key)}
        </>
      );
    case 'incomplete':
      return (
        <>
          {s.why === 'parse' && read.kind === 'error' ? (
            <Failure failure={read.failure} />
          ) : (
            t(`builder.incomplete.${s.why}` as Key)
          )}
        </>
      );
  }
}

function Node(props: Props & { readonly node: DraftNode; readonly top: boolean }) {
  const { t } = useI18n();
  const { node, calc, analysis, top } = props;
  const a = analysis.nodes.get(node.id);
  const state = a?.state.kind ?? 'incomplete';
  const isActive = props.active === node.id;
  const label = t('builder.slot', { n: node.id });

  const onRuleDrop = (e: DragEvent): void => {
    const id = e.dataTransfer.getData(RULE_MIME);
    if (id === '' || !calc.rules.has(id)) return;
    e.preventDefault();
    e.stopPropagation();
    props.onRule(node.id, id);
  };

  const onAxiomDrop = (e: DragEvent): void => {
    const id = readDraggedAxiom(e.dataTransfer);
    if (id === null) return;
    e.preventDefault();
    e.stopPropagation();
    props.onAxiom(node.id, id);
  };

  return (
    <div className="pt-node dt-node" data-node-id={node.id}>
      {node.children.length > 0 && (
        <div className="pt-premises">
          {node.children.map((c) => (
            <Node key={c.id} {...props} node={c} top={false} />
          ))}
        </div>
      )}
      <div className="dt-conclusion">
        <div
          className="dt-box"
          data-state={state}
          data-rule={node.rule ?? ''}
          onDragOver={(e) => e.preventDefault()}
          onDrop={onAxiomDrop}
        >
          {top && (
            <label className="dt-select">
              <input
                type="checkbox"
                checked={props.selected.has(node.id)}
                aria-label={t('builder.select', { n: node.id })}
                onChange={() => props.onToggleSelect(node.id)}
              />
            </label>
          )}
          <TokenSlot
            tokens={node.tokens}
            sig={calc.signature}
            {...(calc.format.arrow !== undefined ? { arrow: calc.format.arrow } : {})}
            label={label}
            placeholder={t('builder.slotPlaceholder')}
            active={isActive}
            caret={props.caret}
            onActivate={() => props.onActivate(node.id)}
            onCaret={props.onCaret}
            onChange={(tokens, caret) => props.onTokens(node.id, tokens, caret)}
          />
          <div className="dt-state" data-state={state}>
            {a !== undefined && <StateLine analysis={a} />}
          </div>
        </div>
        <div
          className="dt-rule"
          onDragOver={(e) => e.preventDefault()}
          onDrop={onRuleDrop}
        >
          <select
            value={node.rule ?? ''}
            aria-label={t('builder.ruleOf', { n: node.id })}
            onChange={(e) => props.onRule(node.id, e.target.value === '' ? null : e.target.value)}
          >
            <option value="">{t('builder.noRule')}</option>
            {node.rule !== null && !calc.rules.has(node.rule) && (
              <option value={node.rule}>{node.rule}</option>
            )}
            {[...calc.rules.values()].map((r) => (
              <option key={r.id} value={r.id}>
                {r.label.unicode}
              </option>
            ))}
          </select>
        </div>
        <div className="dt-actions">
          <button
            type="button"
            onClick={() => props.onAddPremise(node.id)}
            aria-label={t('builder.addPremiseTo', { n: node.id })}
          >
            {t('builder.addPremise')}
          </button>{' '}
          <button
            type="button"
            onClick={() => props.onRemove(node.id)}
            aria-label={t('builder.removeNode', { n: node.id })}
          >
            {t('builder.remove')}
          </button>
        </div>
      </div>
    </div>
  );
}

export function DraftTree(props: Props) {
  return (
    <div className="proof-tree draft-tree" role="tree" data-root-id={props.root.id}>
      <Node {...props} node={props.root} top />
    </div>
  );
}
