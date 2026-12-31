// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { freeVars } from '../syntax/quant';
import type { Struct } from './struct';
import type { Inf, LItem, Sequent } from './types';

function structVars(s: Struct, out: Set<string>): void {
  if (s.kind === 'leaf') freeVars(s.f).forEach((v) => out.add(v));
  else s.args.forEach((a) => structVars(a, out));
}

function infVars(i: Inf, out: Set<string>): void {
  if (i.kind === 'inf') [...i.left, ...i.right].forEach((x) => infVars(x, out));
  else freeVars(i).forEach((v) => out.add(v));
}

/** Free (first-order) variables of a sequent: the union over all its formulas. */
export function sequentFreeVars(s: Sequent): ReadonlySet<string> {
  const out = new Set<string>();
  const go = (q: Sequent): void => {
    switch (q.fmt) {
      case 'two':
      case 'anti':
        [...q.left, ...q.right].forEach((f) => freeVars(f).forEach((v) => out.add(v)));
        return;
      case 'one':
        q.items.forEach((f) => freeVars(f).forEach((v) => out.add(v)));
        return;
      case 'three':
        [...q.zero, ...q.half, ...q.one].forEach((f) => freeVars(f).forEach((v) => out.add(v)));
        return;
      case 'labelled':
        [...q.left, ...q.right].forEach((it: LItem) => infVars(it.body, out));
        return;
      case 'struct':
        structVars(q.left, out);
        structVars(q.right, out);
        return;
      case 'hyper':
        q.components.forEach(go);
        return;
      case 'meta':
        [...q.premises, ...q.conclusions].forEach(go);
    }
  };
  go(s);
  return out;
}
