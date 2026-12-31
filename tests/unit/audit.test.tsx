// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// @vitest-environment jsdom

// Attribution and copyright audit (CLAUDE.md rules 1 and 2): SPDX headers on every source file,
// no source PDF tracked by git, and the About window with the logo and the notice in both
// interface languages. The temp-dir detection of a missing header is in scripts.test.ts.

import { spawnSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { describe, expect, it } from 'vitest';
import { renderApp, screen } from '../ui/helpers';

// @ts-expect-error the .mjs scripts ship without declarations
import { walk as walkUntyped } from '../../scripts/walk.mjs';
// @ts-expect-error the .mjs scripts ship without declarations
import { checkHeaders as checkUntyped } from '../../scripts/check-headers.mjs';

const walk = walkUntyped as (root: string) => string[];
const checkHeaders = checkUntyped as (root: string) => string[];
const ROOT = resolve(__dirname, '../..');
const SPDX = '// SPDX-License-Identifier: GPL-3.0-or-later';
const COPYRIGHT = '// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors';
const AUTHOR = 'Gonzalo Pablo Figueroa De la Fuente';

describe('SPDX headers', () => {
  const files = walk(ROOT).filter(
    (f) =>
      (/^(core|ui|loader|scripts|tests)\/.*\.(ts|tsx|mjs|js)$/.test(f) ||
        /^src-tauri\/src\/.*\.rs$/.test(f)) &&
      !f.endsWith('.d.ts'),
  );

  it('the audit covers a non-trivial set of files', () => {
    expect(files.length).toBeGreaterThan(100);
  });

  it('every source file carries the two exact lines near the top', () => {
    const bad = files.filter((f) => {
      const lines = readFileSync(resolve(ROOT, f), 'utf8').split(/\r?\n/, 6).map((l) => l.trim());
      return !lines.includes(SPDX) || !lines.includes(COPYRIGHT);
    });
    expect(bad).toEqual([]);
  });

  it('scripts/check-headers.mjs passes on the whole tree', () => {
    expect(checkHeaders(ROOT)).toEqual([]);
  });
});

describe('source documents are not tracked (CLAUDE.md rule 2)', () => {
  const git = spawnSync('git', ['ls-files'], { cwd: ROOT, encoding: 'utf8' });
  const available = git.status === 0;
  (available ? it : it.skip)('git ls-files has no PDF, docs/fuentes/ or Fuentes/', () => {
    const tracked = git.stdout.split('\n').filter((l) => l !== '');
    expect(tracked.length).toBeGreaterThan(100);
    const bad = tracked.filter(
      (f) => /\.pdf$/i.test(f) || f.startsWith('docs/fuentes/') || /^Fuentes\//i.test(f),
    );
    expect(bad).toEqual([]);
  });
});

describe('About window in both languages', () => {
  for (const lang of ['es', 'en'] as const) {
    it(`logo, notice and its translation (${lang})`, async () => {
      const { user } = renderApp(lang);
      await user.click(screen.getByRole('button', { name: lang === 'es' ? 'Acerca de' : 'About' }));
      const dialog = screen.getByRole('dialog');
      expect(dialog.textContent).toContain('Cqen⊢');
      expect(screen.getByTestId('attribution').textContent).toBe(
        `CqenT — creado originalmente por ${AUTHOR}`,
      );
      expect(dialog.textContent).toContain(`(CqenT — originally created by ${AUTHOR})`);
    });
  }
});
