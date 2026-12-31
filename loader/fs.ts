// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Node-only helpers: read the definitions of a `logics/` directory (used by tests, scripts
// and the desktop build). The browser build uses the bundle made by scripts/bundle-logics.mjs.

import { readdirSync, readFileSync, statSync } from 'node:fs';
import { join, relative, sep } from 'node:path';
import type { Registry } from '../core/definitions/registry';
import { registryFromTexts } from './load';

function yamlFiles(dir: string, root = dir, out: string[] = []): string[] {
  for (const name of readdirSync(dir).sort()) {
    const full = join(dir, name);
    if (statSync(full).isDirectory()) {
      if (name !== 'dist') yamlFiles(full, root, out);
    } else if (/\.ya?ml$/.test(name)) out.push(relative(root, full).split(sep).join('/'));
  }
  return out;
}

/** Texts of every YAML file under `dir`, keyed by relative path. */
export function readDefinitionTexts(dir: string): Record<string, string> {
  const out: Record<string, string> = {};
  for (const rel of yamlFiles(dir)) out[rel] = readFileSync(join(dir, rel), 'utf8');
  return out;
}

export function loadRegistry(dir = 'logics'): Registry {
  return registryFromTexts(readDefinitionTexts(dir));
}
