// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The palette of the Constructor offers the connectives of every logic of the registry, including the
// ones added in v1.1 (the additive conditional, the external connectives, ↓ ↑ ∼ △ ▽ ∘ □ ◇): each piece,
// put in a formula, is read back by the parser as that connective (P1.6).

import { describe, expect, it } from 'vitest';
import { paletteFor } from '../../ui/builder/palette';
import { tokenize, tokensToText } from '../../ui/builder/tokens';
import type { Token } from '../../ui/builder/tokens';
import { parseFormula } from '../../core/syntax/parse';
import { reg } from '../helpers/registry';

/** Connectives added to the vocabulary in v1.1 that some logic of the registry uses. */
const NEW = ['aimp', 'ext_t', 'ext_f', 'ext_and', 'ext_or', 'meaningful', 'meaningless', 'excl_neg', 'delta', 'nabla', 'cons'];

describe('every piece of the palette is read back as the connective it stands for', () => {
  // all the logics, also those without rules (the palette is built for any of them)
  const ids = reg.logicIds();

  it('there are logics to check, and the new connectives are used by some of them', () => {
    expect(ids.length).toBeGreaterThan(100);
    const used = new Set(ids.flatMap((id) => [...reg.logic(id).calculus.signature.connectives.keys()]));
    for (const c of NEW) expect(used.has(c), c).toBe(true);
  });

  it('prefix, postfix and infix connectives and constants, in every logic', () => {
    let checked = 0;
    for (const id of ids) {
      const l = reg.logic(id);
      const sig = l.calculus.signature;
      const items = paletteFor(l).groups.flatMap((g) =>
        g.id === 'connectives' || g.id === 'constants' || g.id === 'quantifiers' ? g.items : [],
      );
      for (const it of items) {
        const decl = sig.connectives.get(it.id);
        expect(decl, `${id}:${it.id}`).toBeDefined();
        if (decl === undefined) continue;
        const p: Token = { kind: 'atom', text: 'p' };
        const q: Token = { kind: 'atom', text: 'q' };
        let tokens: Token[];
        if (decl.arity === 0) tokens = [it.token];
        // a quantifier is followed by its bound variable: `∀ x p`
        else if (decl.binder === true) tokens = [it.token, { kind: 'atom', text: 'x' }, p];
        else if (decl.arity === 1) tokens = decl.fixity === 'postfix' ? [p, it.token] : [it.token, p];
        else tokens = [p, it.token, q];
        const text = tokensToText(tokens);
        // typed back in the interface, the text gives the same pieces
        expect(tokenize(text, sig).map((t) => t.text), `${id}:${it.id} «${text}»`).toEqual(
          tokens.map((t) => t.text),
        );
        const f = parseFormula(text, sig);
        const root = f.kind === 'app' ? f.op : f.kind === 'const' ? f.id : f.kind === 'quant' ? f.q : f.kind;
        // an abbreviation of the logic is expanded by the parser: its root is another connective
        if (!sig.abbreviations.has(it.id)) expect(root, `${id}:${it.id} «${text}»`).toBe(it.id);
        checked++;
      }
    }
    expect(checked).toBeGreaterThan(500);
  });
});
