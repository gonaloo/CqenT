// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { describe, expect, it } from 'vitest';
import { ImportError, fromJSON, toJSON } from '../../core/export/json';
import { LatexError, toLatex } from '../../core/export/latex';
import { KernelError, Proof } from '../../core/kernel';
import { exportSamples } from '../helpers/export-samples';
import { run, reg } from '../helpers/registry';

function proof(id: string, text: string): Proof {
  const r = run(id, text);
  if (r.status !== 'proved') throw new Error(`${id}: ${text} not proved`);
  return r.proof;
}

describe('LaTeX export', () => {
  it('bussproofs body of p ⇒ p ∨ q (exact)', () => {
    const { body } = toLatex(proof('lk', 'p ⇒ p ∨ q'));
    expect(body).toBe(
      [
        '\\begin{prooftree}',
        '\\AxiomC{}',
        '\\RightLabel{\\scriptsize $\\mathrm{Id}$}',
        '\\UnaryInfC{$p \\Rightarrow p$}',
        '\\RightLabel{\\scriptsize $\\vee R_1$}',
        '\\UnaryInfC{$p \\Rightarrow p \\vee q$}',
        '\\end{prooftree}',
      ].join('\n'),
    );
  });

  it('ebproof body and declared preamble', () => {
    const r = toLatex(proof('lk', 'p ⇒ p ∨ q'), { style: 'ebproof', macros: { '\\LK': '\\mathsf{LK}' } });
    expect(r.body).toContain('\\infer1[\\scriptsize $\\vee R_1$]{p \\Rightarrow p \\vee q}');
    expect(r.preamble).toContain('\\usepackage{ebproof}');
    expect(r.preamble).not.toContain('bussproofs');
    expect(r.preamble).toContain('\\providecommand{\\LK}{\\mathsf{LK}}');
    expect(r.preamble).toContain('\\providecommand{\\parr}');
    for (const pkg of ['amsmath', 'amssymb', 'graphicx']) expect(r.preamble).toContain(pkg);
  });

  it('formats: one-sided turnstile, par glyph, Lambek backslash', () => {
    expect(toLatex(proof('mall', '⊢ p^⊥ ⅋ q^⊥, q ⊗ p')).body).toContain('\\vdash p^{\\perp} \\parr q^{\\perp}');
    expect(toLatex(proof('lambek', 'a ⇒ b/(a\\b)')).body).toContain('b / (a \\backslash b)');
  });

  it('rejects an invalid macro name', () => {
    expect(() => toLatex(proof('lk', 'p ⇒ p'), { macros: { 'bad name': 'x' } })).toThrow(LatexError);
  });
});

describe('JSON round trip', () => {
  const samples: [string, string][] = [
    ['lk', '⇒ p ∨ ¬p'],
    ['lj', 'p ⇒ ¬¬p'],
    ['mall', '⊢ (p ⊗ (q ⊕ r))^⊥, (p ⊗ q) ⊕ (p ⊗ r)'],
    ['cll', '⊢ ?p^⊥, !p ⊗ !p'],
    ['la', 'p ⇒ q → p'],
    ['lambek', 'a ⇒ b/(a\\b)'],
  ];
  for (const [id, text] of samples) {
    it(`${id}: ${text}`, () => {
      const p = proof(id, text);
      const json = JSON.parse(JSON.stringify(toJSON(p))) as unknown;
      const back = fromJSON(json, reg);
      expect(Proof.isProof(back)).toBe(true);
      expect(back.conclusion).toEqual(p.conclusion);
      expect(back.calculus).toBe(p.calculus);
    });
  }

  it('rejects a tampered rule, substitution, conclusion text and logic', () => {
    const good = JSON.parse(JSON.stringify(toJSON(proof('lk', 'p ⇒ p ∨ q')))) as {
      logic: string;
      proof: { rule: string; conclusion: string; subst: { f: Record<string, unknown> } };
    };
    const copy = (): typeof good => JSON.parse(JSON.stringify(good)) as typeof good;

    const rule = copy();
    rule.proof.rule = 'and_R';
    expect(() => fromJSON(rule, reg)).toThrow(KernelError);

    const subst = copy();
    subst.proof.subst.f['B'] = { kind: 'atom', name: 'r' };
    expect(() => fromJSON(subst, reg)).toThrow(ImportError); // conclusion text no longer matches

    const text = copy();
    text.proof.conclusion = 'p ⇒ q';
    expect(() => fromJSON(text, reg)).toThrow(ImportError);

    const logic = copy();
    logic.logic = 'lj';
    expect(() => fromJSON(logic, reg)).not.toThrow(); // same rules exist in LJ: still a valid proof
    logic.logic = 'nope';
    expect(() => fromJSON(logic, reg)).toThrow(ImportError);

    expect(() => fromJSON({ cqent: 1, kind: 'proof', logic: 'lk', proof: 3 }, reg)).toThrow(ImportError);
    expect(() => fromJSON('x', reg)).toThrow(ImportError);
  });

  it('rejects a substitution that the kernel does not accept', () => {
    const good = JSON.parse(JSON.stringify(toJSON(proof('lk', 'p ⇒ p ∨ q')))) as {
      proof: { premises: { subst: { f: Record<string, unknown> } }[] };
    };
    good.proof.premises[0]!.subst.f['A'] = { kind: 'atom', name: 'q' };
    expect(() => fromJSON(good, reg)).toThrow();
  });
});

describe('export of the formats added after v1', () => {
  for (const [name, make] of exportSamples) {
    it(`${name}: JSON round trip and LaTeX in both styles`, () => {
      const p = make();
      const json = JSON.parse(JSON.stringify(toJSON(p))) as unknown;
      // the replay goes through the kernel of the registered logic
      const back = fromJSON(json, reg);
      expect(Proof.isProof(back)).toBe(true);
      expect(back.conclusion).toEqual(p.conclusion);
      for (const style of ['bussproofs', 'ebproof'] as const) {
        const { body } = toLatex(p, { style });
        // math glyphs that pdflatex cannot read never reach the body
        expect(/[^\x20-\x7e\n]/.exec(body)?.[0]).toBeUndefined();
      }
    });
  }

  it('writes |∼, the hypersequent bar, quantifiers and primes', () => {
    const body = (n: string): string => {
      const s = exportSamples.find(([name]) => name.startsWith(n));
      if (s === undefined) throw new Error(n);
      return toLatex(s[1]()).body;
    };
    expect(body('KLM')).toContain('p \\vee q \\mathrel{|\\!\\sim} r');
    expect(body('hypersequent')).toContain('\\parallel');
    expect(body('quantifiers with a fresh')).toContain("P(y')");
    expect(body('quantifiers with a fresh')).toContain('\\forall y\\, P(y)');
    expect(body('atoms with primes')).toContain("p' ");
  });
});
