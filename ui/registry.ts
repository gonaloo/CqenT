// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The definitions of logics/ as the browser sees them: the YAML texts are bundled by Vite
// (`?raw` imports), so no file system access is needed (loader/fs.ts is Node-only and the
// boundary script forbids importing it from ui/). User definitions are added on top.

import type { Registry } from '../core/definitions/registry';
import { registryFromTexts } from '../loader/load';

const raw = import.meta.glob('../logics/**/*.yaml', {
  query: '?raw',
  import: 'default',
  eager: true,
}) as Record<string, string>;

/** Texts of the shipped definitions, keyed by path. */
export const BASE_TEXTS: Readonly<Record<string, string>> = raw;

/** Registry of the shipped definitions plus user texts (`name -> YAML`). Throws LoadError/DefinitionError. */
export function buildRegistry(user: Readonly<Record<string, string>> = {}): Registry {
  const extra = Object.fromEntries(Object.entries(user).map(([k, v]) => [`user/${k}`, v]));
  return registryFromTexts({ ...BASE_TEXTS, ...extra });
}
