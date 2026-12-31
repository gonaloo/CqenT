// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// An example of goal for the empty state of the prover, read from the format of the sequents and
// the signature of the logic (never from its name). Null: the placeholder says enough.

import type { CompiledLogic } from '../../core/definitions/types';

export function goalExample(logic: CompiledLogic): string | null {
  const { format, signature } = logic.calculus;
  if (format.fmt === 'hyper') return 'p ⇒ q ‖ q ⇒ p';
  if (format.fmt === 'struct') {
    const op = [...signature.structOps.values()].find((o) => o.arity === 2);
    return op === undefined ? 'p ⇒ p' : `p ${op.unicode} q ⇒ p`;
  }
  if (format.fmt !== 'two') return null;
  if (format.arrow === '|∼') return 'p |∼ q';
  const x = [...signature.variables.names][0];
  if (x !== undefined) return `∀${x} P(${x}) ⇒ P(${x})`;
  if (signature.connectives.has('box')) return `□p ${format.arrow ?? '⇒'} p`;
  return null;
}
