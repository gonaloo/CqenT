// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The draft: a forest of nodes the user builds. It is only a drawing. It becomes a proof only
// when `check.ts` replays it through the kernel, step by step.

import { cleanToken, isToken } from './tokens';
import type { Token } from './tokens';

export type DraftNode = {
  readonly id: number;
  readonly tokens: readonly Token[];
  /** Rule applied to reach this node from its children; null = a leaf taken as hypothesis. */
  readonly rule: string | null;
  readonly children: readonly DraftNode[];
};

export type Draft = { readonly roots: readonly DraftNode[]; readonly nextId: number };

/** What undo and redo cover: the forest and the sequent of the argument mode. */
export type Workspace = { readonly draft: Draft; readonly arg: readonly Token[] };

const blank = (id: number): DraftNode => ({ id, tokens: [], rule: null, children: [] });

export const emptyDraft = (): Draft => ({ roots: [blank(1)], nextId: 2 });
export const emptyWorkspace = (): Workspace => ({ draft: emptyDraft(), arg: [] });

export function findNode(d: Draft, id: number): DraftNode | undefined {
  const go = (nodes: readonly DraftNode[]): DraftNode | undefined => {
    for (const n of nodes) {
      if (n.id === id) return n;
      const r = go(n.children);
      if (r !== undefined) return r;
    }
    return undefined;
  };
  return go(d.roots);
}

export const isRoot = (d: Draft, id: number): boolean => d.roots.some((r) => r.id === id);

function mapNode(
  nodes: readonly DraftNode[],
  id: number,
  f: (n: DraftNode) => DraftNode,
): readonly DraftNode[] {
  return nodes.map((n) =>
    n.id === id ? f(n) : { ...n, children: mapNode(n.children, id, f) },
  );
}

export function setTokens(d: Draft, id: number, tokens: readonly Token[]): Draft {
  return { ...d, roots: mapNode(d.roots, id, (n) => ({ ...n, tokens })) };
}

export function setRule(d: Draft, id: number, rule: string | null): Draft {
  return { ...d, roots: mapNode(d.roots, id, (n) => ({ ...n, rule })) };
}

/** Write the tokens and the rule of a node in one step (so one undo reverts both). */
export function setTokensAndRule(
  d: Draft,
  id: number,
  tokens: readonly Token[],
  rule: string | null,
): Draft {
  return { ...d, roots: mapNode(d.roots, id, (n) => ({ ...n, tokens, rule })) };
}

/** A new root that already has its tokens and rule. */
export function addRootWith(
  d: Draft,
  tokens: readonly Token[],
  rule: string | null,
): { draft: Draft; newId: number } {
  const newId = d.nextId;
  return {
    draft: { roots: [...d.roots, { id: newId, tokens, rule, children: [] }], nextId: newId + 1 },
    newId,
  };
}

/** Build upwards: a new empty premise on top of a node. */
export function addPremise(d: Draft, id: number): { draft: Draft; newId: number } {
  const newId = d.nextId;
  return {
    draft: {
      roots: mapNode(d.roots, id, (n) => ({ ...n, children: [...n.children, blank(newId)] })),
      nextId: newId + 1,
    },
    newId,
  };
}

/** A new empty root. */
export function addRoot(d: Draft): { draft: Draft; newId: number } {
  const newId = d.nextId;
  return { draft: { roots: [...d.roots, blank(newId)], nextId: newId + 1 }, newId };
}

/** Remove a node together with everything above it. */
export function removeNode(d: Draft, id: number): Draft {
  const drop = (nodes: readonly DraftNode[]): readonly DraftNode[] =>
    nodes.filter((n) => n.id !== id).map((n) => ({ ...n, children: drop(n.children) }));
  return { ...d, roots: drop(d.roots) };
}

/**
 * Build downwards: the selected roots become the premises of a new node (kept in the order
 * they have in the forest) that takes the place of the first of them. Null if none is a root.
 */
export function joinRoots(
  d: Draft,
  ids: readonly number[],
  rule: string | null,
): { draft: Draft; newId: number } | null {
  const chosen = d.roots.filter((r) => ids.includes(r.id));
  const first = chosen[0];
  if (first === undefined) return null;
  const newId = d.nextId;
  const joined: DraftNode = { id: newId, tokens: [], rule, children: chosen };
  const roots: DraftNode[] = [];
  for (const r of d.roots) {
    if (r.id === first.id) roots.push(joined);
    else if (!ids.includes(r.id)) roots.push(r);
  }
  return { draft: { roots, nextId: newId + 1 }, newId };
}

export function nodeCount(d: Draft): number {
  const go = (nodes: readonly DraftNode[]): number =>
    nodes.reduce((a, n) => a + 1 + go(n.children), 0);
  return go(d.roots);
}

/** Names of the atoms written in the draft (so the palette offers them). */
export function atomsIn(w: Workspace): string[] {
  const out = new Set<string>();
  const add = (ts: readonly Token[]): void => {
    for (const t of ts) if (t.kind === 'atom') out.add(t.text);
  };
  const go = (nodes: readonly DraftNode[]): void => {
    for (const n of nodes) {
      add(n.tokens);
      go(n.children);
    }
  };
  go(w.draft.roots);
  add(w.arg);
  return [...out];
}

// ------------------------------------------------------------------ undo and redo

export const MAX_HISTORY = 100;

export type History<T> = {
  readonly past: readonly T[];
  readonly present: T;
  readonly future: readonly T[];
};

export const initHistory = <T>(present: T): History<T> => ({ past: [], present, future: [] });

export function pushHistory<T>(h: History<T>, next: T): History<T> {
  if (next === h.present) return h;
  return { past: [...h.past, h.present].slice(-MAX_HISTORY), present: next, future: [] };
}

export function undoHistory<T>(h: History<T>): History<T> {
  const prev = h.past[h.past.length - 1];
  if (prev === undefined) return h;
  return { past: h.past.slice(0, -1), present: prev, future: [h.present, ...h.future] };
}

export function redoHistory<T>(h: History<T>): History<T> {
  const next = h.future[0];
  if (next === undefined) return h;
  return { past: [...h.past, h.present].slice(-MAX_HISTORY), present: next, future: h.future.slice(1) };
}

// ------------------------------------------------------------------ saving the draft (cqent-draft v1)

export const DRAFT_KIND = 'cqent-draft';
export const DRAFT_VERSION = 1;

const LIMITS = { nodes: 2000, depth: 200, tokens: 500 };

export class DraftFormatError extends Error {
  constructor(message: string) {
    super(message);
    this.name = 'DraftFormatError';
  }
}

type NodeJSON = {
  readonly tokens: readonly Token[];
  readonly rule: string | null;
  readonly children: readonly NodeJSON[];
};

export type DraftJSON = {
  readonly kind: typeof DRAFT_KIND;
  readonly version: typeof DRAFT_VERSION;
  readonly logic: string;
  readonly roots: readonly NodeJSON[];
  readonly arg: readonly Token[];
};

const nodeJSON = (n: DraftNode): NodeJSON => ({
  tokens: n.tokens,
  rule: n.rule,
  children: n.children.map(nodeJSON),
});

export function draftToJSON(w: Workspace, logicId: string): DraftJSON {
  return {
    kind: DRAFT_KIND,
    version: DRAFT_VERSION,
    logic: logicId,
    roots: w.draft.roots.map(nodeJSON),
    arg: w.arg,
  };
}

const bad = (what: string): never => {
  throw new DraftFormatError(what);
};

type Obj = { readonly [k: string]: unknown };
const asObj = (x: unknown, what: string, keys: readonly string[]): Obj => {
  if (typeof x !== 'object' || x === null || Array.isArray(x)) return bad(`${what}: not an object`);
  const o = x as Obj;
  for (const k of Object.keys(o)) if (!keys.includes(k)) bad(`${what}: unexpected '${k}'`);
  return o;
};

function readTokens(x: unknown, what: string): Token[] {
  if (!Array.isArray(x) || x.length > LIMITS.tokens) return bad(`${what}: bad token list`);
  if (!x.every(isToken)) return bad(`${what}: bad token`);
  return x.map(cleanToken);
}

/**
 * Read a saved draft. Only the shape is checked here: the file carries no verdict, so every
 * step is checked again by the kernel when the draft is shown. Throws DraftFormatError.
 */
export function draftFromJSON(json: unknown): { workspace: Workspace; logic: string } {
  const o = asObj(json, 'draft', ['kind', 'version', 'logic', 'roots', 'arg']);
  if (o['kind'] !== DRAFT_KIND) bad(`not a '${DRAFT_KIND}' file`);
  if (o['version'] !== DRAFT_VERSION) bad(`unsupported version`);
  const logic = o['logic'];
  if (typeof logic !== 'string' || logic.length === 0 || logic.length > 200) bad('logic');
  const rootsRaw = o['roots'];
  if (!Array.isArray(rootsRaw)) bad('roots');
  let count = 0;
  const node = (x: unknown, depth: number): DraftNode => {
    if (depth > LIMITS.depth || ++count > LIMITS.nodes) return bad('draft too large');
    const n = asObj(x, 'node', ['tokens', 'rule', 'children']);
    const rule = n['rule'];
    if (rule !== null && (typeof rule !== 'string' || rule.length === 0 || rule.length > 200)) {
      bad('node rule');
    }
    const kids = n['children'];
    if (!Array.isArray(kids)) return bad('node children');
    const id = count; // ids are reassigned: the file's own numbering is not trusted
    return {
      id,
      tokens: readTokens(n['tokens'], 'node'),
      rule: rule as string | null,
      children: kids.map((k) => node(k, depth + 1)),
    };
  };
  const roots = (rootsRaw as unknown[]).map((r) => node(r, 0));
  const arg = readTokens(o['arg'], 'arg');
  return { workspace: { draft: { roots, nextId: count + 1 }, arg }, logic: logic as string };
}
