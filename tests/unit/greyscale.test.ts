// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The interface is black and white: every colour written in styles.css and in the SVG assets
// has r = g = b. (The state of an answer is carried by icons and borders, not by colour.)

import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { describe, expect, it } from 'vitest';

const ROOT = join(import.meta.dirname, '..', '..');
const FILES = [
  'ui/styles.css',
  'ui/assets/logo.svg',
  'ui/public/favicon.svg',
  'src-tauri/app-icon.svg',
];
// names that are not a grey; `currentColor` and `transparent` carry no hue of their own
const NAMED =
  /\b(red|green|blue|yellow|orange|purple|pink|brown|cyan|magenta|teal|navy|olive|maroon|lime|aqua|gold|crimson|indigo|violet|salmon|coral|khaki)\b/i;

/** Every colour literal of a text as [r, g, b], whatever the notation. */
function colours(text: string): number[][] {
  const out: number[][] = [];
  for (const m of text.matchAll(/#([0-9a-f]{8}|[0-9a-f]{6}|[0-9a-f]{4}|[0-9a-f]{3})\b/gi)) {
    const h = m[1] ?? '';
    const step = h.length <= 4 ? 1 : 2;
    const part = (i: number) => {
      const s = h.slice(i * step, i * step + step);
      return parseInt(step === 1 ? s + s : s, 16);
    };
    out.push([part(0), part(1), part(2)]);
  }
  for (const m of text.matchAll(/rgba?\(\s*([\d.]+)[\s,]+([\d.]+)[\s,]+([\d.]+)/gi)) {
    out.push([Number(m[1]), Number(m[2]), Number(m[3])]);
  }
  return out;
}

/** WCAG relative luminance contrast of two greys. */
function contrast(a: number, b: number): number {
  const lin = (v: number) => {
    const c = v / 255;
    return c <= 0.03928 ? c / 12.92 : ((c + 0.055) / 1.055) ** 2.4;
  };
  const [hi, lo] = [Math.max(lin(a), lin(b)), Math.min(lin(a), lin(b))];
  return (hi + 0.05) / (lo + 0.05);
}

describe('black and white interface', () => {
  for (const file of FILES) {
    it(`${file}: every colour has r = g = b`, () => {
      const text = readFileSync(join(ROOT, file), 'utf8');
      const found = colours(text);
      for (const [r, g, b] of found) expect([r, g]).toEqual([b, b]);
      expect(NAMED.test(text.replace(/<!--[\s\S]*?-->|\/\*[\s\S]*?\*\//g, ''))).toBe(false);
    });
  }

  it('styles.css defines the palette for the light and the dark theme', () => {
    const css = readFileSync(join(ROOT, 'ui/styles.css'), 'utf8');
    expect(css).toMatch(/:root\[data-theme='light'\]/);
    expect(css).toMatch(/:root\[data-theme='dark'\]/);
    expect(css).toMatch(/color-scheme:\s*light/);
    expect(css).toMatch(/color-scheme:\s*dark/);
  });

  it('text over its background reaches 4.5:1 in both themes', () => {
    const css = readFileSync(join(ROOT, 'ui/styles.css'), 'utf8');
    for (const theme of ['light', 'dark']) {
      const block =
        new RegExp(`:root\\[data-theme='${theme}'\\]\\s*\\{([^}]*)\\}`).exec(css)?.[1] ?? '';
      const v = (name: string): number => {
        const hex = new RegExp(`--${name}:\\s*#([0-9a-f]{2})`, 'i').exec(block)?.[1];
        if (hex === undefined) throw new Error(`--${name} missing in the ${theme} theme`);
        return parseInt(hex, 16);
      };
      for (const fg of ['ink', 'muted']) {
        for (const bg of ['bg', 'panel', 'soft']) {
          expect(contrast(v(fg), v(bg)), `${theme}: ${fg} on ${bg}`).toBeGreaterThanOrEqual(4.5);
        }
      }
      // borders and separators: 3:1 against the page
      expect(contrast(v('line'), v('bg')), `${theme}: line on bg`).toBeGreaterThanOrEqual(3);
    }
  });
});
