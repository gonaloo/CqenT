// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The errata of the sources (docs/errata-*.md) are bundled with the interface, so that the card of
// a logic can show them without leaving the application. A logic points to one in the text of its
// `scope` (as `docs/errata-hilbert.md`): that is the whole link, there is no per-logic code.

const FILES = import.meta.glob('../../docs/errata-*.md', {
  query: '?raw',
  import: 'default',
  eager: true,
}) as Readonly<Record<string, string>>;

const BY_NAME = new Map<string, string>(
  Object.entries(FILES).map(([path, text]) => [path.slice(path.lastIndexOf('/') + 1), text]),
);

const MENTION = /docs\/(errata-[a-z0-9-]+\.md)/g;

/** The errata files (`errata-hilbert.md`, ...) mentioned in some texts, without repeats. */
export function errataMentioned(...texts: readonly string[]): string[] {
  const out: string[] = [];
  for (const text of texts) {
    for (const m of text.matchAll(MENTION)) {
      const name = m[1];
      if (name !== undefined && BY_NAME.has(name) && !out.includes(name)) out.push(name);
    }
  }
  return out;
}

/** The text of an errata file bundled with the interface. */
export function errataText(name: string): string | undefined {
  return BY_NAME.get(name);
}
