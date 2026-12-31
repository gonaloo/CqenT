// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { it } from 'vitest';

/** A result of the literature, titled "<ID> · <source>". If it fails, the bug is in the code. */
export function fact(
  id: string,
  source: string,
  fn: () => void | Promise<void>,
  timeoutMs?: number,
): void {
  it(`${id} · ${source}`, fn, timeoutMs);
}

/** A fact deduced by the reader or the architect (tests/derived/): same shape, other folder. */
export const derived = fact;

/** Registered but pending (reconstructed fact, later stage). */
export function factTodo(id: string, source: string): void {
  it.todo(`${id} · ${source}`);
}
