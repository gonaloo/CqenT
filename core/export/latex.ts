// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// LaTeX export of verified proofs (bussproofs by default, ebproof optionally). The result is
// a preamble (packages and macros to be pasted before \begin{document}) and a body.

import type { Proof } from '../kernel';
import { printSequent } from '../sequents/print';

export type LatexStyle = 'bussproofs' | 'ebproof';

export type LatexOptions = {
  readonly style?: LatexStyle;
  /** Extra macros of the logic, `{ "\\LK": "\\mathsf{LK}" }` (CompiledLogic.latexMacros). */
  readonly macros?: Readonly<Record<string, string>>;
};

export type LatexResult = { readonly preamble: string; readonly body: string };

export class LatexError extends Error {
  constructor(message: string) {
    super(message);
    this.name = 'LatexError';
  }
}

const BUS = ['', 'Unary', 'Binary', 'Trinary', 'Quaternary', 'Quinary'] as const;

function sequentTex(p: Proof): string {
  return printSequent(p.conclusion, p.calculus.signature, 'latex', p.calculus.format.arrow);
}

function labelTex(p: Proof): string {
  if (p.rule === null) return '';
  const rule = p.calculus.rules.get(p.rule);
  if (rule === undefined) throw new LatexError(`Unknown rule '${p.rule}'`);
  return `\\scriptsize $${rule.label.latex}$`;
}

function bussproofs(p: Proof, out: string[]): void {
  if (p.rule === null) {
    out.push(`\\AxiomC{$${sequentTex(p)}$}`);
    return;
  }
  const n = p.premises.length;
  if (n > 5) throw new LatexError(`bussproofs supports at most 5 premises, got ${n}`);
  if (n === 0) out.push('\\AxiomC{}');
  for (const q of p.premises) bussproofs(q, out);
  out.push(`\\RightLabel{${labelTex(p)}}`);
  out.push(`\\${BUS[Math.max(1, n)] ?? 'Unary'}InfC{$${sequentTex(p)}$}`);
}

function ebproof(p: Proof, out: string[]): void {
  if (p.rule === null) {
    out.push(`\\hypo{${sequentTex(p)}}`);
    return;
  }
  for (const q of p.premises) ebproof(q, out);
  out.push(`\\infer${p.premises.length}[${labelTex(p)}]{${sequentTex(p)}}`);
}

const MACRO_NAME = /^\\[A-Za-z]+$/;

function macroLines(macros: Readonly<Record<string, string>>): string[] {
  return Object.entries(macros).map(([name, body]) => {
    if (!MACRO_NAME.test(name)) throw new LatexError(`Invalid macro name '${name}'`);
    return `\\providecommand{${name}}{${body}}`;
  });
}

export function toLatex(proof: Proof, opts: LatexOptions = {}): LatexResult {
  const style = opts.style ?? 'bussproofs';
  const lines: string[] = [];
  if (style === 'bussproofs') bussproofs(proof, lines);
  else ebproof(proof, lines);
  const body = [`\\begin{prooftree}`, ...lines, `\\end{prooftree}`].join('\n');
  const preamble = [
    '\\usepackage{amsmath}',
    '\\usepackage{amssymb}',
    '\\usepackage{graphicx}',
    `\\usepackage{${style}}`,
    '\\providecommand{\\parr}{\\mathbin{\\rotatebox[origin=c]{180}{$\\&$}}}',
    ...macroLines(opts.macros ?? {}),
  ].join('\n');
  return { preamble, body };
}

/** A complete article around one or more exported proofs (used by the compile test). */
export function latexDocument(preamble: string, bodies: readonly string[]): string {
  return [
    '\\documentclass{article}',
    preamble,
    '\\begin{document}',
    ...bodies.map((b) => `\\begin{center}\n${b}\n\\end{center}`),
    '\\end{document}',
    '',
  ].join('\n');
}
