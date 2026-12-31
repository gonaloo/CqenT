// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The term the user types for a quantifier rule: a variable, a constant or a function
// application. It is only input: the kernel judges the step.

import { fnTerm, varTerm } from '../../core/syntax/formula';
import type { Term } from '../../core/syntax/formula';
import { isVariable } from '../../core/syntax/signature';
import type { Signature } from '../../core/syntax/signature';

export function parseTermText(text: string, sig: Signature): Term {
  const src = text.replace(/\s+/g, '');
  let pos = 0;
  const bad = (): never => {
    throw new Error(`«${text}»`);
  };
  const term = (): Term => {
    const word = /^[^(),]+/.exec(src.slice(pos))?.[0] ?? bad();
    pos += word.length;
    const arity = sig.functions.get(word);
    if (arity === undefined) {
      return isVariable(sig, word) ? varTerm(word.replace(/'/g, '′')) : bad();
    }
    const args: Term[] = [];
    if (arity > 0) {
      for (const sep of ['(', ...Array<string>(arity - 1).fill(',')]) {
        if (src[pos++] !== sep) bad();
        args.push(term());
      }
      if (src[pos++] !== ')') bad();
    }
    return fnTerm(word, ...args);
  };
  const t = term();
  return pos === src.length ? t : bad();
}
