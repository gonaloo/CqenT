// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The options with which `parseSequent` reads a sequent typed by the user, from the format of the
// calculus: a hypersequent (`… ‖ …`) is read with the context kind of its components, a struct
// sequent (display, bunches) with `struct: true`, and any other format as usual.

import type { ContextKind, SequentFormat } from '../../core/sequents/types';

export type ParseOptions = { readonly componentCtx?: ContextKind; readonly struct?: boolean };

export function parseOptionsFor(format: SequentFormat): ParseOptions | undefined {
  if (format.fmt === 'hyper') return { componentCtx: format.component?.ctx ?? format.ctx };
  if (format.fmt === 'struct') return { struct: true };
  return undefined;
}
