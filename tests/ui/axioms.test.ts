// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Axiom blocks (pure part): every rule with no premises becomes a block whose schema is printed
// from the pattern of the rule. Filling its holes with distinct atoms must give exactly what the
// core instantiates from the same pattern (`instantiate`), whatever the logic. Holes are bound by
// name, a compound filling of a formula hole is parenthesised, and a node with holes is never
// read as a sequent (the kernel does not see it).

import fc from 'fast-check';
import { describe, expect, it } from 'vitest';
import { instantiate } from '../../core/rules/instantiate';
import type { Subst } from '../../core/rules/types';
import { litem } from '../../core/sequents/construct';
import { equalSequent } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import { parseOptionsFor } from '../../ui/lib/parse-options';
import { S, T } from '../../core/sequents/labels';
import type { Formula } from '../../core/syntax/formula';
import { atom } from '../../core/syntax/formula';
import { axiomsOf, describeCondition, planFree, planOnNode, schemaCaret } from '../../ui/builder/axioms';
import { analyze, readSequent } from '../../ui/builder/check';
import type { DraftNode } from '../../ui/builder/draft';
import {
  deleteAfter,
  deleteBefore,
  fillAtCaret,
  fillHole,
  hasHoles,
  holeIndexes,
  isHole,
  isToken,
  moveToHole,
  tokenize,
  tokensToText,
} from '../../ui/builder/tokens';
import type { Token } from '../../ui/builder/tokens';
import { translate } from '../../ui/i18n';
import { reg } from '../helpers/registry';

const NAMES = ['p', 'q', 'r', 's', 'p1', 'q1', 'r1', 's1'];

/** Fill every hole of a block with atoms taken in order from `names` (contexts get `size` of them). */
function fillAll(
  tokens: readonly Token[],
  names: readonly string[],
  size: number,
): { tokens: readonly Token[]; used: Map<string, string[]> } | null {
  let cur = tokens;
  const used = new Map<string, string[]>();
  let next = 0;
  for (let guard = 0; guard < 40; guard++) {
    const i = holeIndexes(cur)[0];
    if (i === undefined) return { tokens: cur, used };
    const h = cur[i] as Token;
    if (h.sort === 'label' || h.sort === 'sequent') return null;
    const n = h.sort === 'context' ? size : 1;
    const picked = names.slice(next, next + n);
    next += n;
    const fill: Token[] = [];
    picked.forEach((x, k) => {
      if (k > 0) fill.push({ kind: 'structure', text: ',' });
      fill.push({ kind: 'atom', text: x });
    });
    const r = fillHole(cur, i, fill);
    if (r === null) return null;
    used.set(`${h.sort}:${h.text}`, picked);
    cur = r.tokens;
  }
  return null;
}

describe('the blocks are the rules with no premises (source: rule schemas of the calculus)', () => {
  it('every logic: one block per rule without premises, nothing else', () => {
    for (const id of reg.logicIds()) {
      const calc = reg.logic(id).calculus;
      const expected = [...calc.rules.values()].filter((r) => r.premises.length === 0).map((r) => r.id);
      expect(axiomsOf(calc).map((b) => b.ruleId), id).toEqual(expected);
    }
  });

  it('the schema is printed with the arrow of the format', () => {
    const lk = axiomsOf(reg.logic('lk').calculus);
    expect(lk.find((b) => b.ruleId === 'id')?.text).toBe('A ⇒ A');
    expect(lk.find((b) => b.ruleId === 'bot_L')?.text).toBe('⊥, Γ ⇒ Δ');
    const cll = axiomsOf(reg.logic('cll').calculus);
    expect(cll.find((b) => b.ruleId === 'one_R')?.text).toBe('⊢ 1');
    const sk = axiomsOf(reg.logic('3sk').calculus);
    expect(sk.length).toBeGreaterThan(0);
    for (const b of sk) expect(b.text).toContain('|');
  });

  it('a Hilbert axiom is written with the arrow of its format and the precedence of the printer', () => {
    const calc = reg.logic('ab-t').calculus;
    expect(calc.format.arrow).toBe('⊢');
    const blocks = axiomsOf(calc);
    expect(blocks.find((x) => x.ruleId === 'A2')?.text).toBe('⊢ (A → B) → (B → C) → A → C');
    expect(blocks.find((x) => x.ruleId === 'A1')?.tokens?.filter(isHole).length).toBe(2);
    for (const b of blocks) expect(b.text.startsWith('⊢')).toBe(true);
  });
});

describe('filling the holes with distinct atoms is what the core instantiates', () => {
  const sample = [...reg.logicIds()];

  it('holds for every block of every logic (property)', () => {
    let checked = 0;
    fc.assert(
      fc.property(
        fc.shuffledSubarray(NAMES, { minLength: NAMES.length, maxLength: NAMES.length }),
        fc.integer({ min: 1, max: 2 }),
        (names, size) => {
          for (const id of sample) {
            const l = reg.logic(id);
            const calc = l.calculus;
            // labelled sequents hold labelled items: they have their own test below
            if (calc.format.fmt === 'labelled') continue;
            for (const b of axiomsOf(calc)) {
              if (b.tokens === null) continue;
              const filled = fillAll(b.tokens, names, size);
              if (filled === null) continue;
              const rule = calc.rules.get(b.ruleId);
              if (rule === undefined) throw new Error('rule');
              const f = new Map<string, Formula>();
              const c = new Map<string, Formula[]>();
              for (const [key, picked] of filled.used) {
                const [sort, name] = [key.slice(0, key.indexOf(':')), key.slice(key.indexOf(':') + 1)];
                if (sort === 'formula') f.set(name, atom(picked[0] as string));
                else c.set(name, picked.map((x) => atom(x)));
              }
              const subst: Subst = { f, c, l: new Map() };
              const want = instantiate(rule.conclusion, subst, calc.signature, calc.format.ctx);
              // read with the core parser and the arrow of the format (the page does not pass
              // the arrow yet, which is the work of P1.6)
              const text = tokensToText(filled.tokens);
              // hypersequent and struct formats are read with their options
              const opts = parseOptionsFor(calc.format);
              const got = parseSequent(text, calc.signature, calc.format.ctx, calc.format.arrow, opts);
              expect(equalSequent(got, want), `${id}/${b.ruleId}: ${text}`).toBe(true);
              checked++;
            }
          }
        },
      ),
      { numRuns: 6 },
    );
    expect(checked).toBeGreaterThan(100);
  });
});

describe('labelled sequents', () => {
  it('a label hole and the labelled contexts fill to what the core instantiates', () => {
    const l = reg.logic('g3sk');
    const calc = l.calculus;
    const b = axiomsOf(calc).find((x) => x.ruleId === 'init_same');
    const rule = calc.rules.get('init_same');
    if (b?.tokens == null || rule === undefined) throw new Error('no init_same');
    expect(b.text).toBe('x: P, Γ ⇒ Δ, x: P');
    const fill = (toks: readonly Token[], text: string): readonly Token[] => {
      const i = holeIndexes(toks)[0];
      if (i === undefined) throw new Error('no hole');
      const r = fillHole(toks, i, tokenize(text, calc.signature));
      if (r === null) throw new Error(`cannot fill with ${text}`);
      return r.tokens;
    };
    // holes in order: x, P, Γ, Δ
    let toks: readonly Token[] = b.tokens;
    for (const text of ['s:', 'p', 's: q, t: r', 't: s']) toks = fill(toks, text);
    expect(hasHoles(toks)).toBe(false);
    const got = readSequent(reg, l, toks);
    expect(got.kind).toBe('ok');
    const want = instantiate(
      rule.conclusion,
      {
        f: new Map([['P', atom('p')]]),
        c: new Map([
          ['Γ', [litem(S, atom('q')), litem(T, atom('r'))]],
          ['Δ', [litem(T, atom('s'))]],
        ]),
        l: new Map([['x', S]]),
      },
      calc.signature,
      calc.format.ctx,
    );
    expect(got.kind === 'ok' && equalSequent(got.sequent, want)).toBe(true);
  });
});

describe('holes', () => {
  const lk = reg.logic('lk');
  const idBlock = axiomsOf(lk.calculus).find((b) => b.ruleId === 'id');
  const botBlock = axiomsOf(lk.calculus).find((b) => b.ruleId === 'bot_L');
  const pq = tokenize('p ∧ q', lk.calculus.signature);

  it('a node with holes is not read: neither the parser nor the kernel see it', () => {
    const tokens = idBlock?.tokens ?? [];
    expect(readSequent(reg, lk, tokens)).toEqual({ kind: 'holes' });
    const a = analyze(reg, lk, [{ id: 1, tokens, rule: 'id', children: [] }]);
    expect(a.nodes.get(1)?.state).toEqual({ kind: 'incomplete', why: 'holes' });
    expect(a.proofs.size).toBe(0);
  });

  it('holes of the same name are bound: filling one fills all; a compound filling is parenthesised', () => {
    const tokens = idBlock?.tokens ?? [];
    expect(holeIndexes(tokens)).toEqual([0, 2]);
    const r = fillHole(tokens, 0, pq);
    expect(r === null ? '' : tokensToText(r.tokens)).toBe('(p ∧ q) ⇒ (p ∧ q)');
    // already a group: no second pair of parentheses
    const g = fillHole(tokens, 2, tokenize('(p ∧ q)', lk.calculus.signature));
    expect(g === null ? '' : tokensToText(g.tokens)).toBe('(p ∧ q) ⇒ (p ∧ q)');
    // `(p) ∧ (q)` is not one group
    const h = fillHole(tokens, 0, tokenize('(p) ∧ (q)', lk.calculus.signature));
    expect(h === null ? '' : tokensToText(h.tokens)).toBe('((p) ∧ (q)) ⇒ ((p) ∧ (q))');
  });

  it('a filled schema is accepted by the kernel; a wrong filling is judged, never trusted', () => {
    const filled = fillHole(idBlock?.tokens ?? [], 0, pq);
    const ok = analyze(reg, lk, [{ id: 1, tokens: filled?.tokens ?? [], rule: 'id', children: [] }]);
    expect(ok.nodes.get(1)?.state.kind).toBe('accepted');
    expect(ok.proofs.get(1)?.hypotheses).toEqual([]);
    const other = tokenize('p ⇒ q', lk.calculus.signature);
    const bad = analyze(reg, lk, [{ id: 1, tokens: other, rule: 'id', children: [] }]);
    expect(bad.nodes.get(1)?.state.kind).toBe('rejected');
    expect(bad.proofs.size).toBe(0);
  });

  it('a hole of the wrong sort refuses the filling; a label hole takes one label', () => {
    const tokens = idBlock?.tokens ?? [];
    expect(fillHole(tokens, 0, [])).toBeNull();
    expect(fillHole(tokens, 0, tokenize('∧', lk.calculus.signature))).toBeNull();
    expect(fillHole(tokens, 1, pq)).toBeNull(); // not a hole
    const labelled = axiomsOf(reg.logic('g3sk').calculus).find((b) => b.ruleId === 'init_same');
    const toks = labelled?.tokens ?? [];
    const i = toks.findIndex((t) => t.kind === 'hole' && t.sort === 'label');
    expect(i).toBeGreaterThanOrEqual(0);
    expect(fillHole(toks, i, pq)).toBeNull();
    const ok = fillHole(toks, i, [{ kind: 'label', text: 's:' }]);
    expect(ok === null ? [] : ok.tokens.filter((t) => t.kind === 'label').length).toBe(2);
  });

  it('fills the selected hole (the one before the caret), and moves on to the next open one', () => {
    const tokens = botBlock?.tokens ?? [];
    expect(holeIndexes(tokens).length).toBe(2); // Γ and Δ
    const at = holeIndexes(tokens)[0] as number;
    const r = fillAtCaret(tokens, at + 1, tokenize('p, q', lk.calculus.signature));
    expect(r === null ? '' : tokensToText(r.tokens)).toBe('⊥, p, q ⇒ Δ');
    expect(fillAtCaret(tokens, 0, pq)).toBeNull();
    // after the fill the caret is just after the next open hole
    expect(r === null ? -1 : r.caret).toBe(r === null ? -2 : (holeIndexes(r.tokens)[0] as number) + 1);
  });

  it('Tab and Shift+Tab walk the holes', () => {
    const tokens = botBlock?.tokens ?? [];
    const [a, b] = holeIndexes(tokens) as [number, number];
    expect(moveToHole(tokens, 0, 1)).toBe(a + 1);
    expect(moveToHole(tokens, a + 1, 1)).toBe(b + 1);
    expect(moveToHole(tokens, b + 1, 1)).toBeNull();
    expect(moveToHole(tokens, b + 1, -1)).toBe(a + 1);
    expect(moveToHole(tokens, a + 1, -1)).toBeNull();
  });

  it('deleting a context hole empties it and removes the neighbouring comma', () => {
    const tokens = botBlock?.tokens ?? []; // ⊥ , Γ ⇒ Δ
    const g = holeIndexes(tokens)[0] as number;
    const before = deleteBefore(tokens, g + 1);
    expect(tokensToText(before.tokens)).toBe('⊥ ⇒ Δ');
    expect(before.caret).toBe(g - 1);
    // a comma after it goes instead of the one before it
    const two = tokenize('Γ , ⊥ ⇒', lk.calculus.signature).map(
      (t): Token => (t.text === 'Γ' || t.kind === 'atom' ? { kind: 'hole', text: 'Γ', sort: 'context' } : t),
    );
    expect(tokensToText(deleteAfter(two, 0).tokens)).toBe('⊥ ⇒');
    // an ordinary token is removed alone
    expect(tokensToText(deleteBefore(tokenize('p , q', lk.calculus.signature), 2).tokens)).toBe('p q');
  });

  it('the holes survive the shape check of a token and nothing else carries a sort', () => {
    expect(isToken({ kind: 'hole', text: 'A', sort: 'formula' })).toBe(true);
    expect(isToken({ kind: 'hole', text: 'A' })).toBe(false);
    expect(isToken({ kind: 'hole', text: 'A', sort: 'other' })).toBe(false);
    expect(isToken({ kind: 'atom', text: 'p', sort: 'formula' })).toBe(false);
    expect(isHole({ kind: 'hole', text: 'A', sort: 'formula' })).toBe(true);
    expect(isHole({ kind: 'atom', text: 'p' })).toBe(false);
  });
});

describe('what a block does where it is dropped', () => {
  const lk = reg.logic('lk');
  const sig = lk.calculus.signature;
  const id = axiomsOf(lk.calculus).find((b) => b.ruleId === 'id');
  if (id === undefined) throw new Error('no id block');
  const node = (text: string, children: number[] = []) => ({
    tokens: tokenize(text, sig),
    children: children.map((n) => ({ id: n, tokens: [], rule: null, children: [] })),
  });

  it('on free space or an empty step: writes the schema, caret on its first hole', () => {
    for (const plan of [planFree(id), planOnNode(reg, lk, id, node(''))]) {
      expect(plan.kind).toBe('insert');
      if (plan.kind === 'insert') {
        expect(plan.tokens).toEqual(id.tokens);
        expect(plan.caret).toBe(schemaCaret(id.tokens ?? []));
        expect(plan.caret).toBe(1);
      }
    }
  });

  it('on a written leaf: the rule is set only if the step is accepted', () => {
    expect(planOnNode(reg, lk, id, node('p ⇒ p')).kind).toBe('close');
    const bad = planOnNode(reg, lk, id, node('p ⇒ q'));
    expect(bad.kind).toBe('reject');
    expect(bad.kind === 'reject' && bad.why.code).toBe('step');
  });

  it('on a step with premises, with holes or unreadable: refused with its reason', () => {
    const code = (n: Pick<DraftNode, 'tokens' | 'children'>): string => {
      const p = planOnNode(reg, lk, id, n);
      return p.kind === 'reject' ? p.why.code : p.kind;
    };
    expect(code(node('p ⇒ p', [2]))).toBe('premises');
    expect(code({ tokens: id.tokens ?? [], children: [] })).toBe('holes');
    expect(code(node('p ⇒ ⇒'))).toBe('unreadable');
  });

  it('a block whose schema cannot be written only closes leaves', () => {
    const none = { ...id, tokens: null, text: '' };
    expect(planFree(none)).toEqual({ kind: 'reject', why: { code: 'noSchema' } });
    expect(planOnNode(reg, lk, none, node('')).kind).toBe('reject');
    expect(planOnNode(reg, lk, none, node('p ⇒ p')).kind).toBe('close');
  });
});

describe('conditions are told in words', () => {
  it('every condition of every rule without premises has a sentence, in both languages', () => {
    let seen = 0;
    for (const id of reg.logicIds()) {
      const calc = reg.logic(id).calculus;
      for (const b of axiomsOf(calc)) {
        for (const c of b.conditions) {
          for (const lang of ['es', 'en'] as const) {
            const text = describeCondition(c, (k, p) => translate(lang, k, p), calc.signature);
            expect(text.length, `${id}/${b.ruleId}`).toBeGreaterThan(3);
            expect(text, `${id}/${b.ruleId}`).not.toContain('builder.');
            expect(text, `${id}/${b.ruleId}`).not.toMatch(/\{\w+\}/);
          }
          seen++;
        }
      }
    }
    expect(seen).toBeGreaterThan(0);
  });
});
