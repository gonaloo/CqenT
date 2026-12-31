// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Sorts of structural operators (C1, plan R11): `sort` / `arg_sorts` are checked when a rule is
// instantiated, in core/rules (never in the kernel). Source of the typing: Pao02 Def. 4.13, p. 131.

import { describe, expect, it } from 'vitest';
import { instantiate, InstantiationError } from '../../core/rules/instantiate';
import { parseSequentPat } from '../../core/rules/parsePattern';
import { leaf, node } from '../../core/sequents/struct';
import type { Struct } from '../../core/sequents/struct';
import { atom } from '../../core/syntax/formula';
import { displayKit } from '../helpers/display';
import type { Subst } from '../../core/rules/types';

const k = displayKit('dl-lr');
const sig = k.calc.signature;
const ops = sig.structOps;
const p: Struct = leaf(atom('p'));
const q: Struct = leaf(atom('q'));
const n = (op: string, ...a: Struct[]): Struct => node(ops, op, a);

const run = (pat: string, vars: Record<string, Struct>) => {
  const s: Subst = { f: new Map(Object.entries(vars)), c: new Map(), l: new Map() };
  return instantiate(parseSequentPat(pat, sig, { vars: true, struct: true }), s, sig, 'multiset');
};

describe('sorts of structural operators (dl-lr)', () => {
  it('accepts well-typed instances', () => {
    expect(() => run('X ⇒ Y', { X: n('lr_comma', p, q), Y: n('lr_back', p, q) })).not.toThrow();
    expect(() => run('X ⇒ Y', { X: n('lr_semi', p, q), Y: n('lr_semi', p, q) })).not.toThrow();
    // the star flips the side: `*` of a consequent structure stands in the antecedent
    expect(() => run('X ⇒ Y', { X: n('lr_star', n('lr_back', p, q)), Y: n('lr_star', n('lr_comma', p, q)) })).not.toThrow();
  });

  it('rejects "," in the consequent', () => {
    expect(() => run('X ⇒ Y', { X: p, Y: n('lr_comma', p, q) })).toThrow(InstantiationError);
  });

  it('rejects "\\" in the antecedent', () => {
    expect(() => run('X ⇒ Y', { X: n('lr_back', p, q), Y: p })).toThrow(InstantiationError);
  });

  it('flip: "*" inverts the side of its argument', () => {
    // *(X,Y) in the consequent is fine (the comma ends up in an antecedent position), not in the antecedent
    expect(() => run('X ⇒ Y', { X: n('lr_star', n('lr_comma', p, q)), Y: p })).toThrow(InstantiationError);
    expect(() => run('X ⇒ Y', { X: p, Y: n('lr_star', n('lr_back', p, q)) })).toThrow(InstantiationError);
  });

  it('both: ";" passes the side to its arguments', () => {
    expect(() => run('X ⇒ Y', { X: p, Y: n('lr_semi', p, n('lr_comma', p, q)) })).toThrow(InstantiationError);
    expect(() => run('X ⇒ Y', { X: n('lr_semi', p, n('lr_back', p, q)), Y: p })).toThrow(InstantiationError);
  });
});
