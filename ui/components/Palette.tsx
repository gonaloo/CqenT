// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The side panel. Each piece can be dragged to a sequent, or chosen with the keyboard (Enter on
// the button), which inserts it in the active sequent. A rule can be dropped on a step, or
// chosen to be applied to the active one. The rules with no premises are offered whole, as axiom
// blocks: dragged (or chosen) they write the sequent they conclude, with holes to fill.

import { Fragment, useState } from 'react';
import type { DragEvent } from 'react';
import { useI18n } from '../i18n';
import type { Key } from '../i18n';
import { describeCondition } from '../builder/axioms';
import { AXIOM_MIME, RULE_MIME, TOKEN_MIME } from '../builder/tokens';
import type { Token } from '../builder/tokens';
import type { Palette as PaletteData } from '../builder/palette';
import type { Signature } from '../../core/syntax/signature';

type Props = {
  readonly palette: PaletteData;
  /** A piece was chosen: a quantifier comes with its bound variable, so there can be two tokens. */
  readonly onToken: (...tokens: Token[]) => void;
  readonly onRule: (ruleId: string) => void;
  /** An axiom block was chosen (click or Enter): it goes to the active sequent. */
  readonly onAxiom: (ruleId: string) => void;
  /** The signature, to say the conditions of a block in words. */
  readonly signature: Signature;
  /** Add an atom: returns an error text, or null when it was added. */
  readonly onAddAtom: (name: string) => 'invalid' | null;
  readonly rulesEnabled: boolean;
};

function dragToken(e: DragEvent, tokens: readonly Token[]): void {
  e.dataTransfer.setData(TOKEN_MIME, JSON.stringify(tokens));
  e.dataTransfer.setData('text/plain', tokens.map((t) => t.text).join(' '));
  e.dataTransfer.effectAllowed = 'copy';
}

function dragAxiom(e: DragEvent, ruleId: string): void {
  e.dataTransfer.setData(AXIOM_MIME, ruleId);
  // dropped on the rule line of a step it only sets the rule, as a plain rule does
  e.dataTransfer.setData(RULE_MIME, ruleId);
  e.dataTransfer.setData('text/plain', ruleId);
  e.dataTransfer.effectAllowed = 'copy';
}

function dragRule(e: DragEvent, ruleId: string): void {
  e.dataTransfer.setData(RULE_MIME, ruleId);
  e.dataTransfer.setData('text/plain', ruleId);
  e.dataTransfer.effectAllowed = 'copy';
}

export function Palette(props: Props) {
  const { t } = useI18n();
  const [atom, setAtom] = useState('');
  const [atomError, setAtomError] = useState(false);
  const [chosenVar, setChosenVar] = useState('');
  const variables = props.palette.variables;
  const boundVar = variables.includes(chosenVar) ? chosenVar : (variables[0] ?? '');
  const piece = (it: Token): Token[] =>
    it.binder === true ? [it, { kind: 'atom', text: boundVar }] : [it];
  // the rules with no premises are offered as blocks, not twice
  const blockIds = new Set(props.palette.axioms.map((b) => b.ruleId));
  const rest = props.palette.ruleGroups
    .map((g) => ({ role: g.role, rules: g.rules.filter((r) => !blockIds.has(r.ruleId)) }))
    .filter((g) => g.rules.length > 0);

  const addAtom = (): void => {
    const name = atom.trim();
    if (name === '') return;
    if (props.onAddAtom(name) === null) {
      setAtom('');
      setAtomError(false);
    } else setAtomError(true);
  };

  return (
    <div className="palette" role="region" aria-label={t('builder.palette')}>
      <h3>{t('builder.palette')}</h3>
      {props.palette.groups.map((g) => (
        <div key={g.id} className="palette-group" data-group={g.id}>
          <h4>{t(`builder.group.${g.id}` as Key)}</h4>
          {g.id === 'quantifiers' && (
            <label className="palette-bound">
              {t('builder.boundVar')}{' '}
              <select
                value={boundVar}
                aria-label={t('builder.boundVar')}
                onChange={(e) => setChosenVar(e.target.value)}
              >
                {variables.map((v) => (
                  <option key={v} value={v}>
                    {v}
                  </option>
                ))}
              </select>
            </label>
          )}
          <div className="palette-items">
            {g.items.map((it) => (
              <button
                key={`${g.id}:${it.id}`}
                type="button"
                className="palette-item"
                draggable
                data-group={g.id}
                data-token-id={it.id}
                data-token-kind={it.token.kind}
                {...(it.abbreviation === true ? { 'data-abbreviation': 'true' } : {})}
                {...(it.atomNegation === true ? { 'data-atom-negation': 'true' } : {})}
                {...(it.role !== undefined ? { 'data-role': it.role } : {})}
                title={
                  it.denotes !== undefined
                    ? t('builder.nameTitle', { name: it.id, den: it.denotes })
                    : it.role === 'predicate'
                      ? t('builder.predicateTitle')
                      : it.role === 'quote-open'
                        ? t('builder.quoteOpen')
                        : it.role === 'quote-close'
                          ? t('builder.quoteClose')
                          : it.atomNegation === true
                            ? t('builder.atomNegation')
                            : it.abbreviation === true
                              ? t('builder.abbreviation')
                              : t('builder.insertHint')
                }
                onDragStart={(e) => dragToken(e, piece(it.token))}
                onClick={() => props.onToken(...piece(it.token))}
              >
                {it.token.binder === true ? `${it.token.text}${boundVar}` : it.token.text}
              </button>
            ))}
          </div>
          {g.id === 'atoms' && (
            <form
              className="palette-atom-form"
              onSubmit={(e) => {
                e.preventDefault();
                addAtom();
              }}
            >
              <input
                type="text"
                className="atom-field"
                size={6}
                value={atom}
                aria-label={t('builder.newAtom')}
                placeholder={t('builder.newAtomPlaceholder')}
                aria-invalid={atomError}
                onChange={(e) => {
                  setAtom(e.target.value);
                  setAtomError(false);
                }}
              />{' '}
              <button type="submit">{t('builder.addAtom')}</button>
              {atomError && (
                <span role="alert" className="palette-error">
                  {' '}
                  {t('builder.atomInvalid')}
                </span>
              )}
            </form>
          )}
        </div>
      ))}
      {props.palette.axioms.length > 0 && (
        <div className="palette-group palette-axioms" data-group="axioms">
          <h4>{t('builder.group.axioms')}</h4>
          <p className="muted">
            <small>{t('builder.axiomsHint')}</small>
          </p>
          {props.palette.axioms.map((b) => (
            <div key={b.ruleId} className="palette-axiom-block" data-axiom-block={b.ruleId}>
              <button
                type="button"
                className="palette-item palette-rule palette-axiom"
                draggable
                data-rule-id={b.ruleId}
                data-role={b.role}
                data-schema={b.tokens !== null}
                title={t(b.tokens === null ? 'builder.axiomNoSchema' : 'builder.axiomHint', {
                  rule: b.ruleId,
                })}
                onDragStart={(e) => dragAxiom(e, b.ruleId)}
                onClick={() => props.onAxiom(b.ruleId)}
              >
                <span className="axiom-label">{b.label}</span>
                {b.text !== '' && (
                  <>
                    {' '}
                    <code className="axiom-schema">{b.text}</code>
                  </>
                )}
              </button>
              {b.conditions.length > 0 && (
                <small className="muted axiom-conditions" data-conditions={b.ruleId}>
                  {' '}
                  {t('builder.axiomConditions')}{' '}
                  {b.conditions
                    .map((c) => describeCondition(c, t, props.signature))
                    .join('; ')}
                </small>
              )}
            </div>
          ))}
        </div>
      )}
      {rest.length > 0 && (
        <div className="palette-group palette-rules" data-group="rules">
          <h4>{t('builder.group.rules')}</h4>
          {rest.map((g) => (
            <div key={g.role} className="palette-rule-role" data-role={g.role}>
              <h5>{t(`builder.role.${g.role}` as Key)}</h5>
              <div className="palette-items">
                {g.rules.map((r) => (
                  <Fragment key={r.ruleId}>
                  <button
                    type="button"
                    className="palette-item palette-rule"
                    draggable
                    disabled={!props.rulesEnabled}
                    data-rule-id={r.ruleId}
                    title={t('builder.ruleHint', { rule: r.ruleId })}
                    onDragStart={(e) => dragRule(e, r.ruleId)}
                    onClick={() => props.onRule(r.ruleId)}
                  >
                    {r.label}
                  </button>
                  {r.conditions !== undefined && (
                    <small className="muted axiom-conditions" data-conditions={r.ruleId}>
                      {r.label}: {t('builder.axiomConditions')}{' '}
                      {r.conditions
                        .map((c) => describeCondition(c, t, props.signature))
                        .join('; ')}
                    </small>
                  )}
                  </Fragment>
                ))}
              </div>
            </div>
          ))}
        </div>
      )}
    </div>
  );
}
