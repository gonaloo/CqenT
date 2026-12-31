// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// A sequent made of tokens. It takes tokens dropped from the palette, tokens inserted from the
// keyboard (palette button with Enter, or typing), and moves a caret: ←/→ move it, Backspace and
// Delete remove the token before or after it. Typed text is read into tokens on space, Enter or
// when the field loses the focus.
//
// A hole (of an axiom block) is selected when the caret is just after it. Tab and Shift+Tab move
// between holes; typing and pressing Enter, or dropping a piece on it, fills it (and every hole of
// the same name: they are bound).

import { Fragment, useRef, useState } from 'react';
import type { DragEvent, KeyboardEvent } from 'react';
import type { SequentArrow } from '../../core/sequents/types';
import type { Signature } from '../../core/syntax/signature';
import {
  deleteAfter,
  deleteBefore,
  fillAtCaret,
  fillHole,
  insertTokens,
  isHole,
  moveToHole,
  readDraggedTokens,
  tokenize,
} from '../builder/tokens';
import type { Token } from '../builder/tokens';
import { useI18n } from '../i18n';
import type { Key } from '../i18n';

type Props = {
  readonly tokens: readonly Token[];
  readonly sig: Signature;
  /** Turnstile of the sequent format of the logic (`⊢`, `|∼`); default `⇒`. */
  readonly arrow?: SequentArrow;
  /** Accessible name of the typing field. */
  readonly label: string;
  readonly placeholder?: string;
  readonly active: boolean;
  readonly caret: number;
  readonly onActivate: () => void;
  readonly onCaret: (caret: number) => void;
  readonly onChange: (tokens: readonly Token[], caret: number) => void;
};

export function TokenSlot(props: Props) {
  const { tokens, sig, arrow, active, onActivate, onCaret, onChange } = props;
  const { t } = useI18n();
  const [buffer, setBuffer] = useState('');
  const input = useRef<HTMLInputElement>(null);
  const caret = Math.max(0, Math.min(props.caret, tokens.length));

  /** A hole is selected when the caret is just after it: what is typed then fills it. */
  const holeSelected = caret > 0 && isHole(tokens[caret - 1]);

  const commit = (text: string): void => {
    setBuffer('');
    if (text.trim() === '') return;
    const read = tokenize(text, sig, arrow);
    const r = fillAtCaret(tokens, caret, read) ?? insertTokens(tokens, caret, read);
    onChange(r.tokens, r.caret);
  };

  const onKeyDown = (e: KeyboardEvent<HTMLInputElement>): void => {
    if (e.ctrlKey || e.metaKey || e.altKey) return;
    const empty = buffer === '';
    switch (e.key) {
      case 'Enter':
        if (!empty) {
          e.preventDefault();
          commit(buffer); // fills the selected hole, or inserts
        }
        break;
      case 'Tab': {
        if (!empty && holeSelected && !e.shiftKey) {
          // what was typed fills the hole, and the caret goes to the next open one
          e.preventDefault();
          commit(buffer);
          break;
        }
        const to = empty ? moveToHole(tokens, caret, e.shiftKey ? -1 : 1) : null;
        if (to !== null) {
          e.preventDefault();
          onCaret(to);
        }
        break;
      }
      case 'ArrowLeft':
        if (empty) {
          e.preventDefault();
          onCaret(Math.max(0, caret - 1));
        }
        break;
      case 'ArrowRight':
        if (empty) {
          e.preventDefault();
          onCaret(Math.min(tokens.length, caret + 1));
        }
        break;
      case 'Home':
        if (empty) {
          e.preventDefault();
          onCaret(0);
        }
        break;
      case 'End':
        if (empty) {
          e.preventDefault();
          onCaret(tokens.length);
        }
        break;
      case 'Backspace':
        if (empty && caret > 0) {
          e.preventDefault();
          const r = deleteBefore(tokens, caret);
          onChange(r.tokens, r.caret);
        }
        break;
      case 'Delete':
        if (empty && caret < tokens.length) {
          e.preventDefault();
          const r = deleteAfter(tokens, caret);
          onChange(r.tokens, r.caret);
        }
        break;
    }
  };

  const allowDrop = (e: DragEvent): void => e.preventDefault();
  const drop = (e: DragEvent, at: number, onToken = false): void => {
    const dragged = readDraggedTokens(e.dataTransfer);
    if (dragged === null) return;
    e.preventDefault();
    e.stopPropagation();
    onActivate();
    // a piece dropped on a hole fills it, if it suits it; otherwise it goes after it
    const filled = onToken && isHole(tokens[at - 1]) ? fillHole(tokens, at - 1, dragged) : null;
    const r = filled ?? insertTokens(tokens, at, dragged);
    onChange(r.tokens, r.caret);
  };

  const mark = <span className="slot-caret" aria-hidden="true" />;
  return (
    <div
      className={active ? 'token-slot active' : 'token-slot'}
      data-active={active}
      onClick={() => {
        onActivate();
        input.current?.focus();
      }}
      onDragOver={allowDrop}
      onDrop={(e) => drop(e, caret)}
    >
      {tokens.map((tk, i) => (
        <Fragment key={i}>
          {active && caret === i && mark}
          <span
            className={isHole(tk) ? 'token token-hole' : 'token'}
            data-kind={tk.kind}
            {...(isHole(tk)
              ? {
                  'data-sort': tk.sort,
                  'data-selected': active && caret === i + 1,
                  title: t(`builder.hole.${tk.sort}` as Key, { name: tk.text }),
                  style: {
                    borderStyle: 'dashed',
                    borderColor: 'var(--ink)',
                    fontStyle: 'italic',
                    ...(active && caret === i + 1
                      ? { outline: '2px solid var(--ink)', outlineOffset: 1, fontWeight: 700 }
                      : {}),
                  },
                }
              : {})}
            onClick={(e) => {
              e.stopPropagation();
              onActivate();
              onCaret(i + 1);
            }}
            onDragOver={allowDrop}
            onDrop={(e) => drop(e, i + 1, true)}
          >
            {isHole(tk) && tk.sort === 'label' ? `${tk.text}:` : tk.text}
          </span>
        </Fragment>
      ))}
      {active && caret === tokens.length && mark}
      <input
        ref={input}
        type="text"
        className="slot-input"
        value={buffer}
        aria-label={props.label}
        placeholder={tokens.length === 0 ? props.placeholder : undefined}
        autoComplete="off"
        spellCheck={false}
        size={Math.max(4, buffer.length + 1)}
        onFocus={onActivate}
        onBlur={() => commit(buffer)}
        onKeyDown={onKeyDown}
        onChange={(e) => {
          const v = e.target.value;
          // with a hole selected the filling may have spaces (p ∧ q): it is read on Enter
          if (/\s$/.test(v) && !holeSelected) commit(v);
          else setBuffer(v);
        }}
      />
    </div>
  );
}
