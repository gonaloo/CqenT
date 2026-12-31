// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { fvar, appPat } from '../../core/syntax/formula';
import { makeSignature } from '../../core/syntax/signature';
import type { ConnectiveDecl, Fixity, Signature } from '../../core/syntax/signature';

function d(
  id: string,
  arity: number,
  fixity: Fixity,
  prec: number,
  unicode: string,
  aliases: string[],
  latex: string,
): ConnectiveDecl {
  return { id, arity, fixity, prec, unicode, aliases, latex };
}

/** Vocabulary used by the unit tests (a test fixture, not the project's connectives.yaml). */
export const DECLS: Record<string, ConnectiveDecl> = {
  neg: d('neg', 1, 'prefix', 90, '¬', ['~'], '\\neg'),
  lneg: d('lneg', 1, 'postfix', 90, '^⊥', ['^'], '^{\\perp}'),
  bang: d('bang', 1, 'prefix', 90, '!', [], '!'),
  whynot: d('whynot', 1, 'prefix', 90, '?', [], '?'),
  and: d('and', 2, 'infixl', 40, '∧', ['/\\'], '\\wedge'),
  with: d('with', 2, 'infixl', 40, '&', [], '\\&'),
  tensor: d('tensor', 2, 'infixl', 40, '⊗', ['*'], '\\otimes'),
  fuse: d('fuse', 2, 'infixl', 40, '•', ['.'], '\\bullet'),
  or: d('or', 2, 'infixl', 30, '∨', ['\\/'], '\\vee'),
  plus: d('plus', 2, 'infixl', 30, '⊕', ['+'], '\\oplus'),
  par: d('par', 2, 'infixl', 30, '⅋', ['par'], '\\parr'),
  imp: d('imp', 2, 'infixr', 20, '⊃', ['→', '->'], '\\supset'),
  lolli: d('lolli', 2, 'infixr', 20, '⊸', ['-o'], '\\multimap'),
  over: d('over', 2, 'infixl', 10, '/', [], '/'),
  under: d('under', 2, 'infixr', 10, '\\', [], '\\backslash'),
  top: d('top', 0, 'prefix', 0, '⊤', ['T'], '\\top'),
  bot: d('bot', 0, 'prefix', 0, '⊥', ['F'], '\\bot'),
  one: d('one', 0, 'prefix', 0, '1', [], '1'),
  zero: d('zero', 0, 'prefix', 0, '0', [], '0'),
  half: d('half', 0, 'prefix', 0, '½', ['1/2', 'λ'], '\\tfrac{1}{2}'),
};

const pick = (...ids: string[]): ConnectiveDecl[] =>
  ids.map((i) => {
    const x = DECLS[i];
    if (x === undefined) throw new Error(`no decl ${i}`);
    return x;
  });

export const DUALS = new Map([
  ['tensor', 'par'],
  ['par', 'tensor'],
  ['with', 'plus'],
  ['plus', 'with'],
  ['one', 'bot'],
  ['bot', 'one'],
  ['top', 'zero'],
  ['zero', 'top'],
  ['bang', 'whynot'],
  ['whynot', 'bang'],
]);

/** Classical language: ¬ ∧ ∨ ⊃ ⊤ ⊥. */
export const classicalSig: Signature = makeSignature(pick('neg', 'and', 'or', 'imp', 'top', 'bot'));

/** Kleene language: ⊃ is an abbreviation of ¬A ∨ B; constants ⊤ ⊥ ½. */
export const kleeneSig: Signature = makeSignature(
  pick('neg', 'and', 'or', 'imp', 'top', 'bot', 'half'),
  {
    abbreviations: new Map([
      ['imp', { params: ['A', 'B'], body: appPat('or', appPat('neg', fvar('A')), fvar('B')) }],
    ]),
  },
);

/** One-sided classical linear logic: negation only on atoms; ⊸ abbreviates A^⊥ ⅋ B. */
export const cllSig: Signature = makeSignature(
  pick(
    'lneg',
    'tensor',
    'par',
    'with',
    'plus',
    'bang',
    'whynot',
    'one',
    'bot',
    'top',
    'zero',
    'lolli',
  ),
  {
    duals: DUALS,
    atomNegation: 'lneg',
    abbreviations: new Map([
      [
        'lolli',
        {
          params: ['A', 'B'],
          body: appPat('par', { kind: 'dual', arg: fvar('A') }, fvar('B')),
        },
      ],
    ]),
  },
);

/** Everything at once (no abbreviations): used for print/parse round trips. */
export const fullSig: Signature = makeSignature(Object.values(DECLS), {
  duals: DUALS,
  atomNegation: 'lneg',
});
