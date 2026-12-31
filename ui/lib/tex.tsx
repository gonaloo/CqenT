// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// KaTeX rendering. The macros of the export (\parr and the macros of each logic) are given to
// KaTeX so that what is shown is what the LaTeX export writes.

import katex from 'katex';
import { memo } from 'react';

/** KaTeX versions of the macros of the exported preamble. */
export const BASE_MACROS: Readonly<Record<string, string>> = {
  '\\parr': '\\mathbin{\\rotatebox{180}{\\&}}',
};

const cache = new Map<string, string>();

/** HTML of a LaTeX math fragment; never throws (malformed input is shown as text). */
export function texToHtml(tex: string, macros: Readonly<Record<string, string>> = {}): string {
  const key = `${JSON.stringify(macros)}\u0000${tex}`;
  const hit = cache.get(key);
  if (hit !== undefined) return hit;
  let html: string;
  try {
    html = katex.renderToString(tex, {
      throwOnError: false,
      strict: 'ignore',
      output: 'htmlAndMathml',
      macros: { ...BASE_MACROS, ...macros },
    });
  } catch {
    html = tex.replace(/[&<>]/g, (c) => (c === '&' ? '&amp;' : c === '<' ? '&lt;' : '&gt;'));
  }
  if (cache.size > 5000) cache.clear();
  cache.set(key, html);
  return html;
}

export const Tex = memo(function Tex(props: {
  readonly tex: string;
  readonly macros?: Readonly<Record<string, string>>;
}) {
  return (
    <span
      className="tex"
      dangerouslySetInnerHTML={{ __html: texToHtml(props.tex, props.macros ?? {}) }}
    />
  );
});
