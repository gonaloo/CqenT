// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Encodings: how an inference or metainference typed by the user is translated into the sequents
// of a presentation (the `encode` field of a logic), so that one object can be asked of
// calculi with different sequent formats [TB25 Def. 4.5.5; CTL22 Obs. 6, Cor. 6-7; PD23 8.1].
//   two-sided -> three-sided   `Γ ⇒ Δ` becomes `Γ' | Σ' | Δ'` (ST: `Γ | Γ,Δ | Δ`, TS: `Γ | ∅ | Δ`, ...)
//   two-sided -> labelled      `Γ ⇒ Δ` becomes `x:Γ ⇒ y:Δ` (ST: `s:Γ ⇒ t:Δ`)
//   two-sided -> struct        `Γ ⇒ Δ` becomes `⋆Γ ⇒ ⋆Δ`: each side joined by an operator, `unit` for an empty one
//   meta -> labelled           `Π ⇒ₙ Σ` becomes `⇒ ℓ:(Π ⇒ Σ)` with ℓ the standard tree (decision D22)

import type { Registry } from './registry';
import { atLevel, objectLevel } from '../meta/levels';
import { inf, infDepth, labelled, litem, SequentError, structSeq, three } from '../sequents/construct';
import { labelDepth, pairLabel, S, T } from '../sequents/labels';
import type { ContextKind, Inf, Label, Sequent } from '../sequents/types';
import type { Std } from '../semantics/standard';
import { leaf, node } from '../sequents/struct';
import type { StructOps } from '../sequents/struct';
import type { Formula } from '../syntax/formula';
import type { EncodeDoc } from './types';
import { DefinitionError } from './types';

export type Side = 'L' | 'R';

export type EncodeSpec =
  | {
      readonly from: 'two-sided';
      readonly to: 'three-sided';
      readonly zero: readonly Side[];
      readonly half: readonly Side[];
      readonly one: readonly Side[];
    }
  | {
      readonly from: 'two-sided';
      readonly to: 'labelled';
      readonly left: 's' | 't';
      readonly right: 's' | 't';
    }
  | {
      readonly from: 'two-sided';
      readonly to: 'struct';
      readonly leftJoin: string;
      readonly rightJoin: string;
      readonly unit: string;
      /** The structural operators of the signature the sequents are built under. */
      readonly ops: StructOps;
    }
  | { readonly from: 'meta'; readonly to: 'labelled'; readonly labelFrom: string };

export class EncodeError extends Error {
  constructor(message: string) {
    super(message);
    this.name = 'EncodeError';
  }
}

/** Validate the `encode` field of a logic definition. */
export function parseEncode(
  doc: EncodeDoc,
  logicId: string,
  ops: StructOps = new Map(),
): EncodeSpec {
  const bad = (m: string): never => {
    throw new DefinitionError(`Logic '${logicId}': encode: ${m}`);
  };
  if (doc.from === 'two-sided' && doc.to === 'struct') {
    const need = (v: string | undefined, what: string, arity: number): string => {
      if (v === undefined) return bad(`'${what}' is required for two-sided -> struct`);
      const spec = ops.get(v);
      if (spec === undefined) return bad(`'${what}' names '${v}', which is not a structural operator of the logic`);
      if (spec.arity !== arity) return bad(`'${what}' must be an operator of arity ${arity}, '${v}' has ${spec.arity}`);
      return v;
    };
    return {
      from: 'two-sided',
      to: 'struct',
      leftJoin: need(doc.left_join, 'left_join', 2),
      rightJoin: need(doc.right_join, 'right_join', 2),
      unit: need(doc.unit, 'unit', 0),
      ops,
    };
  }
  if (doc.from === 'two-sided' && doc.to === 'three-sided') {
    if (doc.zero === undefined || doc.half === undefined || doc.one === undefined) {
      return bad("'zero', 'half' and 'one' are required for two-sided -> three-sided");
    }
    return { from: 'two-sided', to: 'three-sided', zero: doc.zero, half: doc.half, one: doc.one };
  }
  if (doc.from === 'two-sided' && doc.to === 'labelled') {
    if (doc.left === undefined || doc.right === undefined) {
      return bad("'left' and 'right' are required for two-sided -> labelled");
    }
    return { from: 'two-sided', to: 'labelled', left: doc.left, right: doc.right };
  }
  if (doc.from === 'meta' && doc.to === 'labelled') {
    if (doc.label_from === undefined) return bad("'label_from' is required for meta -> labelled");
    return { from: 'meta', to: 'labelled', labelFrom: doc.label_from };
  }
  return bad(`unsupported translation ${doc.from} -> ${doc.to}`);
}

/** The label tree of a standard: leaves `S`/`T` of the strong Kleene scheme become `s`/`t` (D22). */
export function stdLabel(std: Std): Label {
  if (std.kind === 'leaf') {
    if (std.tag === 'S') return S;
    if (std.tag === 'T') return T;
    throw new EncodeError(`The standard '${std.tag}' has no label (only strong S and T do)`);
  }
  return pairLabel(stdLabel(std.prem), stdLabel(std.conc));
}

/** The inference object of a level-0 or metainferential object (`Π ⇒ₙ Σ` over its elements). */
export function inferenceOf(obj: Sequent): Inf {
  if (obj.fmt === 'two') return inf(obj.left, obj.right);
  if (obj.fmt === 'meta' && !obj.anti) {
    return inf(obj.premises.map(inferenceOf), obj.conclusions.map(inferenceOf));
  }
  throw new EncodeError(`A '${obj.fmt}' sequent is not an inference object`);
}

const pick = (sides: readonly Side[], l: readonly Formula[], r: readonly Formula[]): Formula[] =>
  sides.flatMap((x) => (x === 'L' ? [...l] : [...r]));

/**
 * Translate `obj` into the sequent format of the presentation. The result uses context kind
 * `ctx`. Throws `EncodeError` when the object cannot be translated.
 */
export function encodeObject(
  reg: Registry,
  spec: EncodeSpec,
  obj: Sequent,
  ctx: ContextKind,
): Sequent {
  if (spec.to === 'struct') {
    if (obj.fmt !== 'two') throw new EncodeError('Only inferences have a struct encoding');
    const side = (join: string, fs: readonly Formula[]): ReturnType<typeof leaf> => {
      const [first, ...rest] = fs;
      if (first === undefined) return node(spec.ops, spec.unit, []);
      return rest.reduce((acc, f) => node(spec.ops, join, [acc, leaf(f)]), leaf(first));
    };
    return structSeq(spec.ops, side(spec.leftJoin, obj.left), side(spec.rightJoin, obj.right));
  }
  if (spec.to === 'three-sided') {
    if (obj.fmt !== 'two') throw new EncodeError('Only inferences have a three-sided encoding');
    return three(
      ctx,
      pick(spec.zero, obj.left, obj.right),
      pick(spec.half, obj.left, obj.right),
      pick(spec.one, obj.left, obj.right),
    );
  }
  if (spec.from === 'two-sided') {
    if (obj.fmt !== 'two') throw new EncodeError('Only inferences have this labelled encoding');
    const label = (x: 's' | 't'): Label => (x === 's' ? S : T);
    const lt = spec as Extract<EncodeSpec, { to: 'labelled'; from: 'two-sided' }>;
    return labelled(
      ctx,
      obj.left.map((f) => litem(label(lt.left), f)),
      obj.right.map((f) => litem(label(lt.right), f)),
    );
  }
  // meta -> labelled: the label is the standard tree of the family at the level of the object
  const family = reg.semLogic(`${spec.labelFrom}:omega`);
  if (family.std.kind !== 'omega') {
    throw new EncodeError(`'${spec.labelFrom}' is not an ω-hierarchy`);
  }
  const level = objectLevel(obj);
  const label = stdLabel(atLevel(family.std, level));
  let body: Inf;
  try {
    body = inferenceOf(obj);
  } catch (e) {
    // an empty metainference `[] ⇒ₖ []` inside another one has no depth: it cannot be encoded
    if (e instanceof SequentError) throw new EncodeError(`This object has no labelled encoding (${e.message})`);
    throw e;
  }
  if (infDepth(body) !== labelDepth(label)) {
    throw new EncodeError('This object has no labelled encoding (an empty metainference)');
  }
  return labelled(ctx, [], [litem(label, body)]);
}
