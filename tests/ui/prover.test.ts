// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The pure parts of the interface: the proof tree state, the rule options, goal parsing, the
// compute functions of the worker, and the reasons for «unknown».

import { describe, expect, it } from 'vitest';
import { KernelError } from '../../core/kernel';
import { MatchError } from '../../core/rules/match';
import { parseSequent } from '../../core/sequents/parse';
import { search } from '../../core/search/backward';
import { two } from '../../core/sequents/construct';
import type { Calculus, RuleSchema } from '../../core/rules/types';
import { optionsFor } from '../../ui/prover/options';
import { parseGoal, GoalFormatError } from '../../ui/prover/goal';
import { applyAt, openGoals, root, toProof, graftAt, fromProof } from '../../ui/prover/state';
import { semanticView } from '../../ui/lib/describe';
import { compute, computeSearch } from '../../ui/worker/compute';
import type { SearchView, TableRequest } from '../../ui/worker/protocol';
import { validateDefinitions, TEMPLATE } from '../../ui/pages/YamlEditor';
import { docOf, stateOf } from '../../ui/pages/Switches';
import { buildRegistry } from '../../ui/registry';
import { texToHtml } from '../../ui/lib/tex';
import { reg, seqOf, run } from '../helpers/registry';

const lk = reg.logic('lk');

describe('proof tree state', () => {
  it('closes only when every step passes through the kernel', () => {
    const goal = seqOf('lk', 'p ⇒ p');
    const t0 = root(goal);
    expect(toProof(lk.calculus, t0)).toBeNull();
    expect(openGoals(t0)).toEqual([[]]);
    const r = run('lk', 'p ⇒ p');
    if (r.status !== 'proved') throw new Error('expected a proof');
    const t1 = fromProof(r.proof);
    expect(openGoals(t1)).toEqual([]);
    expect(toProof(lk.calculus, t1)?.conclusion).toEqual(goal);
    // a tree with a wrong step is rejected by the kernel, not shown as proved
    const bad = applyAt(
      t0,
      [],
      'neg_R',
      r.proof.subst ?? { f: new Map(), c: new Map(), l: new Map() },
      [],
    );
    expect(() => toProof(lk.calculus, bad)).toThrow(KernelError);
    expect(graftAt(t0, [], t1).step?.rule).toBe(r.proof.rule);
  });
});

describe('rule options', () => {
  it('lists the rules applicable to a clicked formula', () => {
    const goal = seqOf('lk', '⇒ p ∨ q');
    if (goal.fmt !== 'two') throw new Error('expected a two-sided sequent');
    const formula = goal.right[0];
    if (formula === undefined) throw new Error('expected a formula');
    const o = optionsFor(lk.calculus, goal, { slot: 'right', formula });
    const ids = o.options.map((x) => x.ruleId);
    expect(ids).toContain('or_R1');
    expect(ids).toContain('or_R2');
    expect(ids).not.toContain('and_R');
  });

  it('says «sin aplicación interactiva» (unsupported) instead of crashing on a MatchError', () => {
    const bad: RuleSchema = {
      id: 'bad',
      label: { unicode: 'Bad', latex: 'Bad' },
      premises: [],
      conclusion: { fmt: 'svar', name: 'π' },
      conditions: [],
      role: 'axiom',
    };
    const calc: Calculus = { ...lk.calculus, rules: new Map([['bad', bad]]) };
    expect(() => optionsFor(calc, seqOf('lk', 'p ⇒ p'), null)).not.toThrow();
    const o = optionsFor(calc, seqOf('lk', 'p ⇒ p'), null);
    expect(o.unsupported).not.toBeNull();
    expect(o.options).toEqual([]);
    expect(new MatchError('x')).toBeInstanceOf(Error);
  });

  it('works on labelled and three-sided goals through the all-rules list', () => {
    const l = reg.logic('st-g3sk');
    const { goal, translated } = parseGoal(reg, l, 'p ⇒ p');
    expect(translated).toBe(true);
    expect(goal.fmt).toBe('labelled');
    const o = optionsFor(l.calculus, goal, null);
    expect(o.unsupported).toBeNull();
    expect(o.options.length).toBeGreaterThan(0);
  });
});

describe('goal parsing', () => {
  it('builds the empty labelled sequent with labelled(...)', () => {
    const { goal } = parseGoal(reg, reg.logic('g3sk'), '⇒');
    expect(goal).toMatchObject({ fmt: 'labelled', left: [], right: [] });
  });
  it('rejects a goal that cannot have the format of the logic', () => {
    expect(() => parseGoal(reg, reg.logic('cll'), 'p ⇒ p')).toThrow(GoalFormatError);
  });
});

describe('compute (worker functions)', () => {
  const sPlus = reg.logic('s-plus-st').calculus.signature;
  void sPlus;

  it('a search is proved with a replayable JSON, refuted with its origin, or unknown with a reason', () => {
    const proved = computeSearch(reg, {
      kind: 'search',
      extras: {},
      logicId: 'lk',
      goal: seqOf('lk', 'p ⇒ p'),
    });
    expect(proved.status).toBe('proved');
    const refuted = computeSearch(reg, {
      kind: 'search',
      extras: {},
      logicId: 'lj',
      goal: seqOf('lj', '⇒ p ∨ ¬p'),
    });
    expect(refuted).toMatchObject({ status: 'refuted', basis: 'equivalence', via: 'g3ip' });
    expect((refuted as { citation?: string }).citation).toContain('NvP01');
    const unknown = computeSearch(reg, {
      kind: 'search',
      extras: {},
      logicId: 'st-3sk',
      goal: parseGoal(reg, reg.logic('st-3sk'), 'p ⇒ q').goal,
    });
    expect(unknown).toMatchObject({ status: 'unknown', detail: 'no-completeness-theorem' });
    expect((unknown as { citation?: string }).citation).toContain('R12');
  });

  it('a goal of another format is an error view, not an exception', () => {
    const v: SearchView = computeSearch(reg, {
      kind: 'search',
      extras: {},
      logicId: 'lk',
      goal: parseSequent('p | | q', reg.logic('3sk').calculus.signature, 'set'),
    });
    expect(v).toMatchObject({ status: 'error', error: { kind: 'format' } });
  });

  it('the table: out of language, refute-only, calculus rows', () => {
    const req: TableRequest = {
      kind: 'table',
      extras: {},
      text: 'p ⊗ q ⇒ p ⊗ q',
      language: 'll',
      notion: 'default',
      maxLevel: 3,
    };
    const r = compute(req);
    if (r.kind !== 'table') throw new Error('expected a table');
    const lkRow = r.table.rows.find((x) => x.logicId === 'lk' && x.kind === 'calculus');
    expect(lkRow).toMatchObject({ status: 'out-of-language', missing: ['tensor'] });
    const bad = compute({ ...req, text: 'p ⇒ ' + '(' });
    expect(bad.kind).toBe('error');
  });

  it('reasons for «unknown»: contraction, node limit, no completeness theorem', () => {
    const lkGoal = seqOf('lk', '⇒ p ∨ q');
    const r1 = search(lk.calculus, lkGoal, { maxNodes: 5000 });
    expect(r1).toMatchObject({ status: 'unknown', detail: 'contraction-active' });
    const g3 = reg.logic('g3cp').calculus;
    const r2 = search(g3, seqOf('g3cp', '⇒ ((p ⊃ q) ⊃ p) ⊃ p'), { maxNodes: 2, complete: true });
    expect(r2).toMatchObject({ status: 'unknown', detail: 'node-limit' });
    const r3 = search(g3, seqOf('g3cp', '⇒ p'), { complete: false });
    expect(r3).toMatchObject({ status: 'unknown', detail: 'no-completeness-theorem' });
    void two;
  });
});

describe('semantic verdicts', () => {
  it('fold readings only refute, and say so', () => {
    const la = reg.logic('la');
    expect(semanticView(la, seqOf('la', 'p ⇒ q'))).toMatchObject({
      kind: 'invalid',
      refuteOnly: true,
    });
    expect(semanticView(la, seqOf('la', 'p ⇒ p'))).toEqual({ kind: 'none' });
    expect(semanticView(reg.logic('lk'), seqOf('lk', 'p ⇒ p'))).toEqual({ kind: 'valid' });
  });
});

describe('editors', () => {
  it('validates the template and reports schema errors with their path', () => {
    expect(validateDefinitions(TEMPLATE)).toEqual({ ok: true, ids: ['mi-logica'] });
    const bad = validateDefinitions('cqent: 1\nkind: logic\nid: x\nbogus: 1\n');
    expect(bad.ok).toBe(false);
    if (!bad.ok) expect(bad.message).toContain('bogus');
    const broken = validateDefinitions('cqent: 1\nkind: logic\nid: y\nextends: nope\n');
    expect(broken.ok).toBe(false);
  });

  it('the switch editor assembles a standalone, honest definition', () => {
    const base = reg.logic('g3cp');
    const doc = docOf(base, { ...stateOf(base), cut: 'split' });
    expect(doc.id).toBe('custom-switches');
    expect(doc.equivalent_to).toEqual([]);
    expect(doc.search?.complete).toBe(false);
    expect(doc.semantics).toEqual({ kind: 'none' });
    // not attributed to a book: no sources, and the base is only named in a tag
    expect(doc.sources).toBeUndefined();
    expect(doc.tags).toContain('base:g3cp');
    const reg2 = buildRegistry();
    expect(reg2.compileDoc(doc).id).toBe('custom-switches');
  });
});

describe('typesetting', () => {
  it('renders every connective glyph of the vocabulary without KaTeX errors', () => {
    for (const spec of reg.vocabulary().values()) {
      const tex =
        spec.arity === 0 ? spec.latex : spec.arity === 1 ? `${spec.latex} A` : `A ${spec.latex} B`;
      const html = texToHtml(tex);
      expect(html, spec.id).not.toContain('katex-error');
    }
  });
});
