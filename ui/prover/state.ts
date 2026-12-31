// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The derivation being built by the user: a tree of goals. Nothing here is trusted: the tree is
// turned into a `Proof` only by replaying every step through the kernel (`toProof`), and the
// interface shows the "verified by the kernel" badge only when that succeeds on a closed tree.

import { infer } from '../../core/kernel';
import type { Proof } from '../../core/kernel';
import type { Calculus, Subst } from '../../core/rules/types';
import type { Sequent } from '../../core/sequents/types';

export type PNode = {
  readonly sequent: Sequent;
  /** Absent while the goal is open. */
  readonly step?: {
    readonly rule: string;
    readonly subst: Subst;
    readonly children: readonly PNode[];
  };
};

export type Path = readonly number[];

export const root = (goal: Sequent): PNode => ({ sequent: goal });

export function nodeAt(tree: PNode, path: Path): PNode | undefined {
  let cur: PNode | undefined = tree;
  for (const i of path) cur = cur?.step?.children[i];
  return cur;
}

/** Paths of the open goals, left to right. */
export function openGoals(tree: PNode, path: Path = []): Path[] {
  if (tree.step === undefined) return [path];
  return tree.step.children.flatMap((c, i) => openGoals(c, [...path, i]));
}

function replaceAt(tree: PNode, path: Path, f: (n: PNode) => PNode): PNode {
  const [head, ...rest] = path;
  if (head === undefined) return f(tree);
  if (tree.step === undefined) return tree;
  const children = tree.step.children.map((c, i) => (i === head ? replaceAt(c, rest, f) : c));
  return { ...tree, step: { ...tree.step, children } };
}

/** Apply a rule at an open goal: the premises become new open goals. */
export function applyAt(
  tree: PNode,
  path: Path,
  rule: string,
  subst: Subst,
  premises: readonly Sequent[],
): PNode {
  return replaceAt(tree, path, (n) =>
    n.step !== undefined
      ? n
      : { ...n, step: { rule, subst, children: premises.map((s) => root(s)) } },
  );
}

/** Reopen a goal (discard the steps above it). */
export function reopenAt(tree: PNode, path: Path): PNode {
  return replaceAt(tree, path, (n) => ({ sequent: n.sequent }));
}

/** The tree of a proof returned by the kernel (hypothesis leaves stay open). */
export function fromProof(p: Proof): PNode {
  if (p.rule === null || p.subst === null) return { sequent: p.conclusion };
  return {
    sequent: p.conclusion,
    step: { rule: p.rule, subst: p.subst, children: p.premises.map(fromProof) },
  };
}

/** Number of rule applications in the tree. */
export function stepCount(tree: PNode): number {
  return tree.step === undefined ? 0 : 1 + tree.step.children.reduce((a, c) => a + stepCount(c), 0);
}

/**
 * Replay the whole tree through the kernel. `null` while there are open goals. A KernelError
 * is NOT caught here: it means a step was wrong and the caller shows it.
 */
export function toProof(calc: Calculus, tree: PNode): Proof | null {
  if (tree.step === undefined) return null;
  const premises: Proof[] = [];
  for (const c of tree.step.children) {
    const p = toProof(calc, c);
    if (p === null) return null;
    premises.push(p);
  }
  return infer(calc, tree.step.rule, tree.step.subst, premises);
}

/** Replace the node at `path` by another tree (used to graft a proof found by the search). */
export function graftAt(tree: PNode, path: Path, sub: PNode): PNode {
  return replaceAt(tree, path, (n) => (n.step !== undefined ? n : sub));
}
