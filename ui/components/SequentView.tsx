// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// A sequent typeset with KaTeX. In formula formats (two-sided, one-sided, three-sided,
// antisequent) every formula is a button: clicking it asks for the rules that apply to it.

import { Fragment } from 'react';
import type { ReactNode } from 'react';
import type { Sequent, SequentArrow } from '../../core/sequents/types';
import { arrowText, printSequent } from '../../core/sequents/print';
import { printFormula } from '../../core/syntax/print';
import type { Formula } from '../../core/syntax/formula';
import type { Signature } from '../../core/syntax/signature';
import { Tex } from '../lib/tex';

export type Pick = { readonly slot: string; readonly formula: Formula; readonly index: number };

type Props = {
  readonly sequent: Sequent;
  readonly sig: Signature;
  /** Turnstile of the format of a two-sided calculus (default `⇒`; Hilbert `⊢`, KLM `|∼`). */
  readonly arrow?: SequentArrow;
  readonly macros?: Readonly<Record<string, string>>;
  /** When given, formulas are clickable. */
  readonly onPick?: (p: Pick) => void;
  readonly picked?: { readonly slot: string; readonly index: number } | null;
};

export function SequentView({ sequent, sig, arrow: turnstile, macros = {}, onPick, picked = null }: Props) {
  const slotView = (slot: string, xs: readonly Formula[]): ReactNode =>
    xs.map((f, i) => (
      <Fragment key={`${slot}${i}`}>
        {i > 0 && <span className="sep">,</span>}
        {onPick === undefined ? (
          <Tex tex={printFormula(f, sig, 'latex')} macros={macros} />
        ) : (
          <button
            type="button"
            className={
              picked !== null && picked.slot === slot && picked.index === i
                ? 'formula picked'
                : 'formula'
            }
            data-slot={slot}
            onClick={(e) => {
              e.stopPropagation();
              onPick({ slot, formula: f, index: i });
            }}
          >
            <Tex tex={printFormula(f, sig, 'latex')} macros={macros} />
          </button>
        )}
      </Fragment>
    ));
  const arrow = (tex: string): ReactNode => (
    <span className="arrow">
      <Tex tex={tex} macros={macros} />
    </span>
  );
  switch (sequent.fmt) {
    case 'two':
    case 'anti':
      return (
        <span className="sequent" data-fmt={sequent.fmt}>
          {slotView('left', sequent.left)}
          {arrow(
            sequent.fmt === 'anti'
              ? '\\nRightarrow'
              : turnstile === undefined
                ? '\\Rightarrow'
                : arrowText(turnstile, 'latex'),
          )}
          {slotView('right', sequent.right)}
        </span>
      );
    case 'one':
      return (
        <span className="sequent" data-fmt="one">
          {arrow('\\vdash')}
          {slotView('items', sequent.items)}
        </span>
      );
    case 'three':
      return (
        <span className="sequent" data-fmt="three">
          {slotView('zero', sequent.zero)}
          {arrow('\\mid')}
          {slotView('half', sequent.half)}
          {arrow('\\mid')}
          {slotView('one', sequent.one)}
        </span>
      );
    default:
      return (
        <span className="sequent" data-fmt={sequent.fmt}>
          <Tex tex={printSequent(sequent, sig, 'latex', turnstile)} macros={macros} />
        </span>
      );
  }
}
