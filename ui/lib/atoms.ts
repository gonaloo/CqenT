// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { objectAtoms } from '../../core/meta/satisfy';
import type { Sequent } from '../../core/sequents/types';

/** Number of distinct atoms of an object (0 if it is not a semantic object). */
export function objectAtomsSafe(obj: Sequent): number {
  try {
    return objectAtoms(obj).length;
  } catch {
    return 0;
  }
}
