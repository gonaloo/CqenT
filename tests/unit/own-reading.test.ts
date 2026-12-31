// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// R12.1.3: the label [D] of the interface comes from `scope`, so every logic with a [D] rule has to
// say so there, in both languages.

import { describe, expect, it } from 'vitest';
import { buildRegistry } from '../../ui/registry';

const reg = buildRegistry({});
const plain = (x: unknown): string =>
  JSON.stringify(x, (_k, v: unknown) => (v instanceof Map ? [...v] : v));
/** Rules marked [D] only by a comment of their ruleset (plan R11.6). */
const BY_COMMENT = /^(dist_comma|lr_tensor.*|r3)$/;

describe('every logic with a [D] rule declares it in scope', () => {
  it('in es and en', () => {
    let seen = 0;
    const missing: string[] = [];
    for (const id of reg.logicIds()) {
      const l = reg.logic(id);
      const own = [...l.calculus.rules.values()].filter(
        (r) => BY_COMMENT.test(r.id) || plain(r).includes('[D]'),
      );
      if (own.length === 0) continue;
      seen++;
      if (!(l.scope?.es.includes('[D]') === true && l.scope.en.includes('[D]'))) {
        missing.push(`${id}: ${own.map((r) => r.id).join(', ')}`);
      }
    }
    expect(seen).toBeGreaterThan(1);
    expect(missing).toEqual([]);
  });

  it('the readings of R11.6 that no rule marks are labelled too', () => {
    for (const id of ['lr-plus', 'dl-lr', 'modal-t']) {
      const scope = reg.logic(id).scope;
      expect(scope?.es, id).toContain('[D]');
      expect(scope?.en, id).toContain('[D]');
    }
  });
});
