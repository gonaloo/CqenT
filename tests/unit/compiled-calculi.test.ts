// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Snapshot of the compiled calculus of every registered logic (plan v1.1, anexo R2, punto 3): a digest of
// its glyph-independent dump (tests/helpers/calc-dump.ts). A change in how definitions are compiled that
// alters the rules of some logic shows up here, by logic id; nothing is accepted in bulk.
//
// History: when the canonical reading of rulesets was introduced (P1.3b), the calculus of every logic
// that existed then stayed identical except lc, lcm, lg and lrm-nd, whose BW, ML and MR went from
// `role: operational` to `role: structural` with `search: true` (reviewed one by one).
//
// To see what changed in a logic: CQENT_DUMP_DIR=<dir> vitest run tests/unit/compiled-calculi.test.ts
// writes one <id>.txt per logic; diff it against the dump of the previous commit. To record a deliberate
// change, edit tests/unit/snapshots/compiled-calculi.json for the logics concerned, one by one.

import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { describe, expect, it } from 'vitest';
import { digest, dumpCalculus } from '../helpers/calc-dump';
import { reg } from '../helpers/registry';

const SNAPSHOT_FILE = 'tests/unit/snapshots/compiled-calculi.json';
const stored = JSON.parse(readFileSync(SNAPSHOT_FILE, 'utf8')) as Record<string, string>;

describe('compiled calculi: snapshot', () => {
  const dir = process.env['CQENT_DUMP_DIR'];
  const current: Record<string, string> = {};
  for (const id of reg.logicIds().sort()) {
    const text = dumpCalculus(reg.logic(id));
    current[id] = digest(text);
    if (dir !== undefined) {
      mkdirSync(dir, { recursive: true });
      writeFileSync(`${dir}/${id}.txt`, text);
    }
  }

  // CQENT_UPDATE_SNAPSHOT=1 rewrites the snapshot from the current registry (used by the
  // dispatcher after merging several branches that add logics); the run then compares against it.
  if (process.env['CQENT_UPDATE_SNAPSHOT'] === '1') {
    const sorted = Object.fromEntries(Object.keys(current).sort().map((k) => [k, current[k]]));
    writeFileSync(SNAPSHOT_FILE, `${JSON.stringify(sorted, null, 1).replace(/\n/g, '\r\n')}\r\n`);
    for (const k of Object.keys(stored)) delete stored[k];
    Object.assign(stored, sorted);
  }

  it('records exactly the registered logics', () => {
    expect(Object.keys(current)).toEqual(Object.keys(stored).sort());
  });

  for (const id of Object.keys(current)) {
    it(`calculus of '${id}' is unchanged`, () => {
      expect(current[id]).toBe(stored[id]);
    });
  }
});
