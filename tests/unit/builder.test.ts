// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The pure parts of the «Constructor»: the palette (only from the data of the logic), tokens,
// the draft, undo, and the check of steps and trees by the kernel (rule 3). No logic is named
// in ui/builder (rule 4).

import { readdirSync, readFileSync, statSync } from 'node:fs';
import { join } from 'node:path';
import { describe, expect, it } from 'vitest';
import type { LogicDoc } from '../../core/definitions/types';
import { Proof } from '../../core/kernel';
import { analyze, checkStep, readSequent, verdictOf } from '../../ui/builder/check';
import {
  MAX_HISTORY,
  addPremise,
  addRoot,
  draftFromJSON,
  draftToJSON,
  emptyDraft,
  emptyWorkspace,
  initHistory,
  joinRoots,
  pushHistory,
  redoHistory,
  removeNode,
  setRule,
  setTokens,
  undoHistory,
} from '../../ui/builder/draft';
import type { Draft, DraftNode } from '../../ui/builder/draft';
import { isAtomName, paletteFor } from '../../ui/builder/palette';
import {
  deleteAfter,
  deleteBefore,
  insertTokens,
  tokenize,
  tokensToText,
} from '../../ui/builder/tokens';
import { buildRegistry } from '../../ui/registry';
import { reg, seqOf } from '../helpers/registry';

const lk = reg.logic('lk');
const tk = (text: string, logic = lk) => tokenize(text, logic.calculus.signature);

const node = (
  id: number,
  text: string,
  rule: string | null,
  children: DraftNode[] = [],
  logic = lk,
): DraftNode => ({ id, tokens: tk(text, logic), rule, children });

const texts = (xs: readonly { token: { text: string } }[]): string[] => xs.map((x) => x.token.text);
const group = (logicId: string, g: string): string[] =>
  texts(paletteFor(reg.logic(logicId)).groups.find((x) => x.id === g)?.items ?? []);

describe('palette (only from the data of the logic)', () => {
  it('offers exactly the signature and the rules of the logic', () => {
    const p = paletteFor(lk);
    const sig = lk.calculus.signature;
    const connectives = [...sig.connectives.values()].filter((d) => d.arity > 0).map((d) => d.unicode);
    const constants = [...sig.connectives.values()].filter((d) => d.arity === 0).map((d) => d.unicode);
    expect(texts(p.groups.find((g) => g.id === 'connectives')?.items ?? [])).toEqual(connectives);
    expect(texts(p.groups.find((g) => g.id === 'constants')?.items ?? [])).toEqual(constants);
    expect(group('lk', 'structure')).toEqual(['⇒', ',']);
    expect(group('lk', 'atoms')).toEqual(['p', 'q', 'r', 's']);
    const ruleIds = p.ruleGroups.flatMap((g) => g.rules.map((r) => r.ruleId)).sort();
    expect(ruleIds).toEqual([...lk.calculus.rules.keys()].sort());
    // grouped by role
    for (const g of p.ruleGroups) {
      for (const r of g.rules) expect(lk.calculus.rules.get(r.ruleId)?.role).toBe(g.role);
    }
  });

  it('follows the sequent format: one-sided, three-sided, labelled, antisequent', () => {
    expect(group('cll', 'structure')).toEqual(['⊢', ',']);
    expect(group('3sk', 'structure')).toEqual(['|', ',']);
    expect(group('g3sk', 'structure')).toEqual(['s:', 't:', '⇒', ',']);
    expect(group('s-minus-st', 'structure')).toEqual(['⇏', ',']);
  });

  it('marks the abbreviations and the negation of atoms of the logic', () => {
    const cll = paletteFor(reg.logic('cll')).groups.find((g) => g.id === 'connectives');
    expect(cll?.items.find((i) => i.id === 'lneg')?.atomNegation).toBe(true);
    expect(cll?.items.find((i) => i.id === 'lneg')?.token.postfix).toBe(true);
    expect(cll?.items.find((i) => i.id === 'lolli')?.abbreviation).toBe(true);
    expect(cll?.items.find((i) => i.id === 'tensor')?.abbreviation).toBeUndefined();
  });

  it('a metainferential format offers [ ; ] and the arrows up to its level', () => {
    const doc: LogicDoc = {
      cqent: 1,
      kind: 'logic',
      id: 'meta-level-3',
      language: { connectives: ['neg', 'and'], constants: ['top'] },
      sequent: { format: 'meta', context: 'set', level: 3 },
    };
    const l = reg.compileDoc(doc);
    const s = texts(paletteFor(l).groups.find((g) => g.id === 'structure')?.items ?? []);
    expect(s).toEqual(expect.arrayContaining(['[', ';', ']', '⇒₁', '⇒₂', '⇒₃']));
    expect(s).not.toContain('⇒₄');
  });

  it('a connective that only a user definition declares appears', () => {
    const user = `cqent: 1
kind: vocabulary
connectives:
  - { id: nand, arity: 2, fixity: infixl, prec: 25, unicode: "↑", aliases: [], latex: "\\\\uparrow" }
---
cqent: 1
kind: logic
id: user-nand
name: { es: "LK con nand", en: "LK with nand" }
extends: lk
language: { connectives: [neg, and, or, imp, nand], constants: [top, bot], display: { imp: "⊃" } }
semantics: { kind: none }
tags: [custom]
`;
    const mine = buildRegistry({ 'nand.yaml': user });
    expect(reg.vocabulary().has('nand')).toBe(false);
    const items = paletteFor(mine.logic('user-nand')).groups.find((g) => g.id === 'connectives');
    expect(texts(items?.items ?? [])).toContain('↑');
  });

  it('extra atoms are offered when they are valid atoms of the signature', () => {
    const sig = lk.calculus.signature;
    expect(isAtomName('p1', sig)).toBe(true);
    expect(isAtomName('P', sig)).toBe(false);
    expect(isAtomName('1p', sig)).toBe(false);
    const atoms = texts(paletteFor(lk, ['p1', 'p', 'Bad']).groups[0]?.items ?? []);
    expect(atoms).toEqual(['p', 'q', 'r', 's', 'p1']);
  });
});

describe('tokens', () => {
  it('reads typed text, normalising the arrows and the aliases', () => {
    expect(tokensToText(tk('p /\\ ~q => r'))).toBe('p ∧ ¬ q ⇒ r');
    expect(tk('p => q').map((t) => t.kind)).toEqual(['atom', 'structure', 'atom']);
    expect(tk('=>_2')[0]?.text).toBe('⇒₂');
    expect(tk('|- p')[0]?.text).toBe('⊢');
  });

  it('the text of a sequent is read back by the parser of the logic', () => {
    const r = readSequent(reg, lk, tk('p, ¬p ⇒ q'));
    expect(r.kind).toBe('ok');
    if (r.kind === 'ok') expect(r.sequent).toEqual(seqOf('lk', 'p, ¬p ⇒ q'));
    expect(readSequent(reg, lk, []).kind).toBe('empty');
    expect(readSequent(reg, lk, tk('p ⇒ ⇒ q')).kind).toBe('error');
  });

  it('a sequent of another format is an error: there is no translation', () => {
    const cll = reg.logic('cll');
    const r = readSequent(reg, cll, tk('p ⇒ p', cll));
    expect(r).toMatchObject({ kind: 'error', failure: { kind: 'format', expected: 'one' } });
    const three = reg.logic('st-3sk');
    const r3 = readSequent(reg, three, tokenize('p ⇒ p', three.calculus.signature));
    expect(r3).toMatchObject({ kind: 'error', failure: { kind: 'format', expected: 'three' } });
  });

  it('inserts and deletes around the caret', () => {
    const a = tk('p q');
    const ins = insertTokens(a, 1, tk('∧'));
    expect(tokensToText(ins.tokens)).toBe('p ∧ q');
    expect(ins.caret).toBe(2);
    expect(tokensToText(deleteBefore(ins.tokens, 2).tokens)).toBe('p q');
    expect(tokensToText(deleteAfter(ins.tokens, 1).tokens)).toBe('p q');
    expect(deleteBefore(a, 0).tokens).toBe(a);
  });
});

describe('draft', () => {
  it('builds upwards and downwards', () => {
    let d: Draft = emptyDraft();
    const up = addPremise(d, 1);
    d = up.draft;
    expect(d.roots[0]?.children.map((c) => c.id)).toEqual([up.newId]);
    const second = addRoot(d);
    d = second.draft;
    const joined = joinRoots(d, [1, second.newId], 'and_R');
    expect(joined).not.toBeNull();
    const roots = joined?.draft.roots ?? [];
    expect(roots).toHaveLength(1);
    expect(roots[0]?.rule).toBe('and_R');
    expect(roots[0]?.children.map((c) => c.id)).toEqual([1, second.newId]);
    expect(removeNode(joined?.draft ?? d, 1).roots[0]?.children.map((c) => c.id)).toEqual([second.newId]);
    expect(joinRoots(d, [999], null)).toBeNull();
  });

  it('undo and redo keep at most 100 states', () => {
    let h = initHistory(0);
    for (let i = 1; i <= 150; i++) h = pushHistory(h, i);
    expect(h.past).toHaveLength(MAX_HISTORY);
    expect(h.present).toBe(150);
    h = undoHistory(h);
    expect(h.present).toBe(149);
    h = redoHistory(h);
    expect(h.present).toBe(150);
    expect(redoHistory(h)).toBe(h);
    expect(undoHistory(initHistory(0)).present).toBe(0);
    // a new edit discards the redo stack
    h = pushHistory(undoHistory(h), -1);
    expect(h.future).toEqual([]);
  });

  it('saves and reads back as cqent-draft v1', () => {
    const w = {
      draft: setRule(setTokens(emptyDraft(), 1, tk('p ⇒ p')), 1, 'id'),
      arg: tk('p ⇒ q'),
    };
    const json = draftToJSON(w, 'lk');
    expect(json).toMatchObject({ kind: 'cqent-draft', version: 1, logic: 'lk' });
    const back = draftFromJSON(JSON.parse(JSON.stringify(json)));
    expect(back.logic).toBe('lk');
    expect(back.workspace.draft.roots[0]?.rule).toBe('id');
    expect(tokensToText(back.workspace.draft.roots[0]?.tokens ?? [])).toBe('p ⇒ p');
    expect(tokensToText(back.workspace.arg)).toBe('p ⇒ q');
  });

  it('rejects a tampered file', () => {
    const good = draftToJSON(emptyWorkspace(), 'lk');
    const bads: unknown[] = [
      null,
      [],
      { ...good, version: 2 },
      { ...good, kind: 'proof' },
      { ...good, extra: 1 },
      { ...good, logic: 7 },
      { ...good, roots: 'x' },
      { ...good, roots: [{ tokens: [{ kind: 'nope', text: 'p' }], rule: null, children: [] }] },
      { ...good, roots: [{ tokens: [], rule: 7, children: [] }] },
      { ...good, roots: [{ tokens: [], rule: null }] },
      { ...good, roots: [{ tokens: [], rule: null, children: [], hypothesis: true }] },
      { ...good, arg: [{ kind: 'atom', text: '' }] },
    ];
    for (const b of bads) expect(() => draftFromJSON(b), JSON.stringify(b)).toThrow();
  });
});

describe('the kernel judges every step', () => {
  const conclusionOf = (text: string) => seqOf('lk', text);

  it('accepts an axiom and gives a proof without hypotheses', () => {
    const root = node(1, 'p ⇒ p', 'id');
    const a = analyze(reg, lk, [root]);
    expect(a.nodes.get(1)?.state).toEqual({ kind: 'accepted' });
    const v = verdictOf(root, a);
    expect(v.kind).toBe('verified');
    if (v.kind === 'verified') {
      expect(Proof.isProof(v.proof)).toBe(true);
      expect(v.proof.hypotheses).toEqual([]);
    }
  });

  it('a wrong step is rejected and gives no verdict', () => {
    const root = node(1, 'p ⇒ q', 'id');
    const a = analyze(reg, lk, [root]);
    expect(a.nodes.get(1)?.state).toMatchObject({ kind: 'rejected' });
    expect(verdictOf(root, a).kind).toBe('none');
    const wrongPremise = node(1, 'p ∧ q ⇒ p', 'and_L1', [node(2, 'q ⇒ q', 'id')]);
    const b = analyze(reg, lk, [wrongPremise]);
    expect(b.nodes.get(1)?.state).toMatchObject({ kind: 'rejected', why: { code: 'premises' } });
    expect(verdictOf(wrongPremise, b).kind).toBe('none');
    const unknownRule = node(1, 'p ⇒ p', 'nope');
    expect(analyze(reg, lk, [unknownRule]).nodes.get(1)?.state).toMatchObject({
      kind: 'rejected',
      why: { code: 'unknown-rule' },
    });
  });

  it('the premises may come in any order', () => {
    // and_R asks for  Γ ⇒ Δ, A  and  Γ ⇒ Δ, B ; the user may write them in either order
    const inOrder = node(1, 'p ⇒ p ∧ q', 'and_R', [node(2, 'p ⇒ p', null), node(3, 'p ⇒ q', null)]);
    const swapped = node(1, 'p ⇒ p ∧ q', 'and_R', [node(2, 'p ⇒ q', null), node(3, 'p ⇒ p', null)]);
    for (const root of [inOrder, swapped]) {
      const a = analyze(reg, lk, [root]);
      expect(a.nodes.get(1)?.state).toEqual({ kind: 'accepted' });
      expect(verdictOf(root, a).kind).toBe('hypotheses');
    }
  });

  it('a lone leaf is a hypothesis, not a derivation', () => {
    const root = node(1, 'p ⇒ q', null);
    const a = analyze(reg, lk, [root]);
    expect(a.nodes.get(1)?.state).toEqual({ kind: 'hypothesis' });
    expect(verdictOf(root, a).kind).toBe('none');
  });

  it('an open leaf gives «from hypotheses», never the verified verdict (rule 3)', () => {
    const root = node(1, 'p ∧ q ⇒ p', 'and_L1', [node(2, 'p ⇒ p', null)]);
    const a = analyze(reg, lk, [root]);
    expect(a.nodes.get(1)?.state).toEqual({ kind: 'accepted' });
    expect(a.nodes.get(2)?.state).toEqual({ kind: 'hypothesis' });
    const v = verdictOf(root, a);
    expect(v.kind).toBe('hypotheses');
    if (v.kind === 'hypotheses') {
      expect(v.n).toBe(1);
      expect(v.proof.hypotheses).toHaveLength(1);
    }
  });

  it('only a closed tree gets the verified verdict', () => {
    const closed = node(1, 'p ∧ q ⇒ p', 'and_L1', [node(2, 'p ⇒ p', 'id')]);
    const v = verdictOf(closed, analyze(reg, lk, [closed]));
    expect(v.kind).toBe('verified');
    if (v.kind === 'verified') expect(v.proof.conclusion).toEqual(conclusionOf('p ∧ q ⇒ p'));
  });

  it('a step without its rule, or with unreadable parts, is incomplete', () => {
    const noRule = node(1, 'p ∧ q ⇒ p', null, [node(2, 'p ⇒ p', 'id')]);
    expect(analyze(reg, lk, [noRule]).nodes.get(1)?.state).toEqual({
      kind: 'incomplete',
      why: 'no-rule',
    });
    const badChild = node(1, 'p ∧ q ⇒ p', 'and_L1', [node(2, 'p ⇒ ⇒', 'id')]);
    const a = analyze(reg, lk, [badChild]);
    expect(a.nodes.get(2)?.state).toEqual({ kind: 'incomplete', why: 'parse' });
    expect(a.nodes.get(1)?.state).toEqual({ kind: 'incomplete', why: 'children' });
    expect(analyze(reg, lk, [node(1, '', null)]).nodes.get(1)?.state).toEqual({
      kind: 'incomplete',
      why: 'empty',
    });
  });

  it('missing premises are waited for; a premise that does not fit is rejected', () => {
    const none = node(1, 'p ∧ q ⇒ p', 'and_L1');
    expect(analyze(reg, lk, [none]).nodes.get(1)?.state).toEqual({ kind: 'incomplete', why: 'premises' });
    const noneCut = node(1, 'p ⇒ r', 'cut_split');
    expect(analyze(reg, lk, [noneCut]).nodes.get(1)?.state).toEqual({ kind: 'incomplete', why: 'premises' });
    const oneCut = node(1, 'p ⇒ r', 'cut_split', [node(2, 'p ⇒ q', null)]);
    expect(analyze(reg, lk, [oneCut]).nodes.get(1)?.state).toEqual({ kind: 'incomplete', why: 'premises' });
    const stray = node(1, 'p ∧ q ⇒ p', 'and_L1', [node(2, 's ⇒ s', null), node(3, 'q ⇒ q', null)]);
    expect(analyze(reg, lk, [stray]).nodes.get(1)?.state).toMatchObject({ kind: 'rejected' });
    expect(verdictOf(none, analyze(reg, lk, [none])).kind).toBe('none');
  });

  it('a Cut step is completed: the cut formula is found among the premises', () => {
    const root = node(1, 'p ⇒ r', 'cut_split', [node(2, 'p ⇒ q', null), node(3, 'q ⇒ r', null)]);
    const a = analyze(reg, lk, [root]);
    expect(a.nodes.get(1)?.state).toEqual({ kind: 'accepted' });
    const reversed = node(1, 'p ⇒ r', 'cut_split', [node(2, 'q ⇒ r', null), node(3, 'p ⇒ q', null)]);
    expect(analyze(reg, lk, [reversed]).nodes.get(1)?.state).toEqual({ kind: 'accepted' });
    const v = verdictOf(root, a);
    expect(v.kind).toBe('hypotheses');
    if (v.kind === 'hypotheses') expect(v.n).toBe(2);
    // with a cut formula that is not in the premises, nothing fits
    const wrong = node(1, 'p ⇒ r', 'cut_split', [node(2, 'p ⇒ q', null), node(3, 's ⇒ r', null)]);
    expect(analyze(reg, lk, [wrong]).nodes.get(1)?.state).toMatchObject({ kind: 'rejected' });
  });

  it('a Cut of a proof gives the verified verdict when both premises are proved', () => {
    const root = node(1, 'p ⇒ p', 'cut_split', [node(2, 'p ⇒ p', 'id'), node(3, 'p ⇒ p', 'id')]);
    expect(verdictOf(root, analyze(reg, lk, [root])).kind).toBe('verified');
  });

  it('checkStep is the kernel-checked step: the same answer for the same input (cached)', () => {
    const goal = conclusionOf('p ∧ q ⇒ p');
    const kid = conclusionOf('p ⇒ p');
    const a = checkStep(lk.calculus, 'and_L1', goal, [kid]);
    const b = checkStep(lk.calculus, 'and_L1', goal, [kid]);
    expect(a).toBe(b);
    expect(a.kind).toBe('ok');
  });

  it('works for a one-sided and a three-sided calculus too', () => {
    const cll = reg.logic('cll');
    const p = analyze(reg, cll, [
      { id: 1, tokens: tokenize('⊢ p, p^⊥', cll.calculus.signature), rule: 'id', children: [] },
    ]);
    expect(p.nodes.get(1)?.state.kind).toBe('accepted');
    const sk = reg.logic('st-3sk');
    const t = analyze(reg, sk, [
      { id: 1, tokens: tokenize('p | | p', sk.calculus.signature), rule: 'id', children: [] },
    ]);
    expect(['accepted', 'rejected']).toContain(t.nodes.get(1)?.state.kind);
  });
});

describe('rule 4: the builder names no logic', () => {
  const files = (dir: string): string[] =>
    readdirSync(dir).flatMap((n) => {
      const p = join(dir, n);
      return statSync(p).isDirectory() ? files(p) : /\.(ts|tsx)$/.test(n) ? [p] : [];
    });
  const ROOT = join(import.meta.dirname, '..', '..');
  const builderFiles = [
    ...files(join(ROOT, 'ui', 'builder')),
    join(ROOT, 'ui', 'pages', 'Builder.tsx'),
    join(ROOT, 'ui', 'components', 'Palette.tsx'),
    join(ROOT, 'ui', 'components', 'TokenSlot.tsx'),
    join(ROOT, 'ui', 'components', 'DraftTree.tsx'),
  ];

  it('no id of a logic appears in the files of the builder', () => {
    expect(builderFiles.length).toBeGreaterThanOrEqual(8);
    const ids = reg.logicIds();
    expect(ids.length).toBeGreaterThan(30);
    for (const file of builderFiles) {
      // the license header names the author («De la Fuente»), which is not a logic
      const text = readFileSync(file, 'utf8').split('\n').slice(2).join('\n');
      for (const id of ids) {
        const re = new RegExp(`(?<![\\w-])${id.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}(?![\\w-])`);
        expect(re.test(text), `${file} names the logic '${id}'`).toBe(false);
      }
    }
  });
});
