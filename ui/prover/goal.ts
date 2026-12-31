// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Reading the goal typed by the user for a logic.

import { encodeObject } from '../../core/definitions/encodings';
import type { Registry } from '../../core/definitions/registry';
import type { CompiledLogic } from '../../core/definitions/types';
import { labelled } from '../../core/sequents/construct';
import { sortViolation } from '../../core/rules/instantiate';
import type { Signature } from '../../core/syntax/signature';
import { parseSequent } from '../../core/sequents/parse';
import type { Sequent } from '../../core/sequents/types';
import { parseOptionsFor } from '../lib/parse-options';

/** The goal does not have the sequent format of the logic and cannot be translated. */
export class GoalFormatError extends Error {
  constructor(
    readonly expected: string,
    readonly got: string,
  ) {
    super(`Expected a '${expected}' sequent, got '${got}'`);
    this.name = 'GoalFormatError';
  }
}

/** A structural operator written on the side its sort forbids (checked when the goal is typed). */
export class GoalSortError extends Error {
  constructor(
    readonly glyph: string,
    readonly side: 'ant' | 'cons',
  ) {
    super(`'${glyph}' cannot stand in the ${side === 'ant' ? 'antecedent' : 'consequent'}`);
    this.name = 'GoalSortError';
  }
}

/** Throw GoalSortError when the typed sequent breaks a declared sort. */
export function assertSorts(sig: Signature, s: Sequent): void {
  const v = sortViolation(sig, s);
  if (v !== null) throw new GoalSortError(sig.structOps.get(v.op)?.unicode ?? v.op, v.side);
}

/** `⇒` and `=>`: the empty sequent. */
const EMPTY = /^(⇒|=>)$/;

/**
 * Parse `text` with the signature of `l`. A two-sided inference or a metainference is
 * translated with the `encode` of the logic when it has a different sequent format (3SK, G3SK).
 * The empty labelled sequent cannot be written in text: it is built with `labelled(...)`.
 */
export function parseGoal(
  reg: Registry,
  l: CompiledLogic,
  text: string,
): { readonly goal: Sequent; readonly translated: boolean } {
  const { signature, format } = l.calculus;
  const t = text.trim();
  if (format.fmt === 'labelled' && EMPTY.test(t)) {
    return { goal: labelled(format.ctx, [], []), translated: false };
  }
  // a calculus of `⊢ A` or `|∼` sequents reads its own turnstile (the usual `⇒` is read too)
  const s = parseSequent(t, signature, format.ctx, format.arrow, parseOptionsFor(format));
  assertSorts(signature, s);
  if (s.fmt === format.fmt) return { goal: s, translated: false };
  const e = l.encode;
  if (e !== undefined && (s.fmt === 'two' || (s.fmt === 'meta' && !s.anti))) {
    if ((e.from === 'two-sided' && s.fmt === 'two') || e.from === 'meta') {
      return { goal: encodeObject(reg, e, s, format.ctx), translated: true };
    }
  }
  throw new GoalFormatError(format.fmt, s.fmt);
}
