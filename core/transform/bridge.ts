// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// `bridges` (V29): a logic declares, with a citation, that an object of it holds iff its image by
// a translation holds in another logic. The image is built here and the answer is the search of
// the target calculus (its proofs are kernel-verified like any other).

import type { Registry } from '../definitions/registry';
import { DefinitionError } from '../definitions/types';
import { searchLogic } from '../search/backward';
import type { SearchOptions, SearchResult } from '../search/result';
import { recontext } from '../sequents/construct';
import type { Sequent } from '../sequents/types';
import { applyTranslation } from './translate';

/** The image of `obj` by the `index`-th bridge of the logic `logicId`, written in the target's context. */
export function bridgeImage(reg: Registry, logicId: string, index: number, obj: Sequent): Sequent {
  const bridge = reg.logic(logicId).bridges[index];
  if (bridge === undefined) throw new DefinitionError(`Logic '${logicId}' has no bridge #${index}`);
  const t = reg.translation(bridge.translation);
  if (t.from !== undefined && t.from !== logicId) {
    throw new DefinitionError(
      `Logic '${logicId}': translation '${t.id}' goes out of '${t.from}', not of this logic`,
    );
  }
  const image = applyTranslation(t.spec, obj, t.target);
  return recontext(image, reg.logic(bridge.target).calculus.format.ctx);
}

/** Decide `obj` of `logicId` through its `index`-th bridge: search in the target calculus. */
export function viaBridge(
  reg: Registry,
  logicId: string,
  index: number,
  obj: Sequent,
  opts: SearchOptions = {},
): SearchResult {
  const bridge = reg.logic(logicId).bridges[index];
  if (bridge === undefined) throw new DefinitionError(`Logic '${logicId}' has no bridge #${index}`);
  return searchLogic(reg, bridge.target, bridgeImage(reg, logicId, index, obj), opts);
}
