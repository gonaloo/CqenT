// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The exported LaTeX must compile with pdflatex using only the packages declared in the exported
// preamble. The command comes from the PDFLATEX environment variable or the PATH; the tests
// are skipped (with a warning) when pdflatex is not available.

import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { describe, expect, it } from 'vitest';
import { latexDocument, toLatex } from '../../core/export/latex';
import type { LatexStyle } from '../../core/export/latex';
import { infer } from '../../core/kernel';
import type { Proof } from '../../core/kernel';
import { parseSpec } from '../../core/meta/sxy';
import { antiForm, proveSxy } from '../../core/search/tactics/sxy';
import { parseSequent } from '../../core/sequents/parse';
import { atom } from '../../core/syntax/formula';
import { mkCalculus, mkRule } from '../helpers/calc';
import { exportSamples } from '../helpers/export-samples';
import { classicalSig } from '../helpers/signatures';
import { reg, run } from '../helpers/registry';

const cmd = process.env['PDFLATEX'] ?? 'pdflatex';
const available = spawnSync(cmd, ['--version'], { encoding: 'utf8' }).status === 0;
if (!available) {
  console.warn(`[latex] pdflatex not found (PDFLATEX=${process.env['PDFLATEX'] ?? ''}): compile tests skipped`);
}

function proved(id: string, text: string): Proof {
  const r = run(id, text);
  if (r.status !== 'proved') throw new Error(`${id}: ${text} not proved`);
  return r.proof;
}

/** A proof whose last step has three premises (a toy ternary rule). */
function ternary(): Proof {
  const sig = classicalSig;
  const calc = mkCalculus('toy3', sig, { fmt: 'two', ctx: 'multiset' }, [
    mkRule(sig, { id: 'id', conclusion: 'A ⇒ A' }),
    mkRule(sig, {
      id: 'and3',
      premises: ['Γ ⇒ Δ, A', 'Γ ⇒ Δ, B', 'Γ ⇒ Δ, C'],
      conclusion: 'Γ ⇒ Δ, A ∧ (B ∧ C)',
    }),
  ]);
  const p = infer(calc, 'id', { f: new Map([['A', atom('p')]]), c: new Map(), l: new Map() }, []);
  return infer(
    calc,
    'and3',
    {
      f: new Map([['A', atom('p')], ['B', atom('p')], ['C', atom('p')]]),
      c: new Map([['Γ', [atom('p')]], ['Δ', []]]),
      l: new Map(),
    },
    [p, p, p],
  );
}

/** A proof in S⁺_{ST/ST} or S⁻_{ST/ST} of a metasequent of level 1. */
function sxy(text: string, minus: boolean): Proof {
  const sig = reg.logic('s-plus-st').calculus.signature;
  const g = parseSequent(text, sig, 'multiset');
  const r = proveSxy(reg, parseSpec('st/st'), minus ? antiForm(g) : g);
  if (r.status !== 'proved') throw new Error(`${text} not derivable`);
  return r.proof;
}

const samples: [string, () => Proof][] = [
  ['LK ⇒ p ∨ ¬p', () => proved('lk', '⇒ p ∨ ¬p')],
  ['LJ p ⇒ ¬¬p', () => proved('lj', 'p ⇒ ¬¬p')],
  ['CLL with ⅋ and ⊗', () => proved('mall', '⊢ p^⊥ ⅋ q^⊥, q ⊗ p')],
  ['Lambek LAM-01', () => proved('lambek', 'a ⇒ b/(a\\b)')],
  ['LA p ⇒ q → p', () => proved('la', 'p ⇒ q → p')],
  ['three premises', ternary],
  ['3SK p,¬p | p,¬p | q', () => proved('3sk', 'p, ¬p | p, ¬p | q')],
  ['G3SK s:p, s:¬p ⇒ s:q', () => proved('g3sk', 's:p, s:¬p ⇒ s:q')],
  ['G3SKω ⇒ (p ⇒^{st} p)', () => proved('g3sk-omega', '⇒ (p ⇒^{st} p)')],
  ['S⁺_{ST/ST} (CAL-H23)', () => sxy('[p ⇒ q ∧ r ; q ⇒ q ∨ s] ⇒₁ [r ⇒ r ∧ p]', false)],
  ['S⁻_{ST/ST} (CAL-H25)', () => sxy('[p ∧ q ⇒ p ; q ⇒ q ∨ s] ⇒₁ [r ⇒ r ∧ p]', true)],
  ...exportSamples,
];

describe.skipIf(!available)('LaTeX compiles with pdflatex', () => {
  for (const style of ['bussproofs', 'ebproof'] as LatexStyle[]) {
    for (const [name, make] of samples) {
      it(`${style}: ${name}`, () => {
        const proof = make();
        const { preamble, body } = toLatex(proof, {
          style,
          macros: reg.hasLogic(proof.calculus.id) ? reg.logic(proof.calculus.id).latexMacros : {},
        });
        const dir = mkdtempSync(join(tmpdir(), 'cqent-latex-'));
        try {
          writeFileSync(join(dir, 'proof.tex'), latexDocument(preamble, [body]));
          const r = spawnSync(
            cmd,
            ['-interaction=nonstopmode', '-halt-on-error', 'proof.tex'],
            { cwd: dir, encoding: 'utf8', timeout: 90_000 },
          );
          const log = existsSync(join(dir, 'proof.log')) ? readFileSync(join(dir, 'proof.log'), 'utf8') : '';
          expect(r.status, `${r.stdout}\n${log.slice(-2000)}`).toBe(0);
          expect(existsSync(join(dir, 'proof.pdf'))).toBe(true);
        } finally {
          rmSync(dir, { recursive: true, force: true });
        }
      });
    }
  }
});
