// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// P5.0b: the YAML formats of the Tanda 5 (plan v1.1, R6.3 and R9.4): hyper (with `lift`), struct
// (`structural_operators`, `struct_ops`, `equivalent`, `encode`, `struct-reading`), kripke,
// `search.strategy: none`. Minimal documents live in tests/fixtures/tanda5/; they compile, their
// rules are accepted by the kernel in small derivations, and every error of R6.3 and R9.4 is a
// DefinitionError (one test each). The library of logics is not touched.

import { readFileSync } from 'node:fs';
import { describe, expect, it } from 'vitest';
import { assume, infer } from '../../core/kernel';
import type { Proof } from '../../core/kernel';
import { encodeObject } from '../../core/definitions/encodings';
import type { Registry } from '../../core/definitions/registry';
import { DefinitionError } from '../../core/definitions/types';
import type { CompiledLogic, LogicDoc } from '../../core/definitions/types';
import { checkSchema, SchemaError } from '../../core/meta/schemas';
import { ruleCandidates } from '../../core/rules/match';
import type { Subst } from '../../core/rules/types';
import { searchLogic } from '../../core/search/backward';
import { refuteKripke } from '../../core/semantics/kripke';
import { checkSequentSem, isSoundOnlySem } from '../../core/semantics/sequent-sem';
import { equalSequent } from '../../core/sequents/equal';
import { formatViolation } from '../../core/sequents/format';
import { parseSequent } from '../../core/sequents/parse';
import type { Sequent } from '../../core/sequents/types';
import { app, atom } from '../../core/syntax/formula';
import { LoadError, parseDefinitions, registryFromTexts } from '../../loader/load';
import { readDefinitionTexts } from '../../loader/fs';
import { reg as full } from '../helpers/registry';

const HEAD = 'cqent: 1\n';
const fixture = (name: string): string =>
  readFileSync(`tests/fixtures/tanda5/${name}.yaml`, 'utf8');

// the part of the library the fixtures lean on: vocabulary, the classical matrix and two rulesets
const LIB = readDefinitionTexts('logics');
const BASE: Record<string, string> = Object.fromEntries(
  ['connectives.yaml', 'matrices/cl2.yaml', 'rulesets/structural-2s.yaml', 'rulesets/gentzen-2s.yaml'].map(
    (k) => [k, LIB[k] as string],
  ),
);
const FIXTURES: Record<string, string> = {
  hyper: fixture('hyper'),
  display: fixture('display'),
  modal: fixture('modal'),
};

/** A registry of the base, the fixtures and, optionally, more YAML text. */
const regWith = (extra?: string): Registry =>
  registryFromTexts({ ...BASE, ...FIXTURES, ...(extra !== undefined ? { extra: HEAD + extra } : {}) });
const mini = regWith();

/** The message of the DefinitionError that compiling logic `id` of `yaml` raises. */
function defError(yaml: string, id: string): string {
  const r = regWith(yaml);
  try {
    r.logic(id);
  } catch (e) {
    expect(e).toBeInstanceOf(DefinitionError);
    return (e as Error).message;
  }
  throw new Error(`expected a DefinitionError compiling '${id}'`);
}

/** A DefinitionError from a document that the schema would not let through (an in-memory one). */
function docError(doc: unknown): string {
  try {
    mini.compileDoc(doc as LogicDoc);
  } catch (e) {
    expect(e).toBeInstanceOf(DefinitionError);
    return (e as Error).message;
  }
  throw new Error('expected a DefinitionError');
}

/** One backward step of a rule: the candidate whose premises are exactly `premises`. */
function stepper(l: CompiledLogic, parse: (t: string) => Sequent) {
  const calc = l.calculus;
  return (id: string, goal: string, premises: string[], subs: Proof[]): Proof => {
    const rule = calc.rules.get(id);
    if (rule === undefined) throw new Error(`no rule ${id}`);
    const g = parse(goal);
    const cand = [...ruleCandidates(calc, rule, g)].find(
      (k) =>
        k.premises.length === premises.length &&
        k.premises.every((q, i) => equalSequent(q, parse(premises[i] as string))),
    );
    if (cand === undefined) throw new Error(`no candidate of ${id} for ${goal}`);
    return infer(calc, id, cand.subst, subs);
  };
}

// ------------------------------------------------------------------ hyper

describe('hyper: the minimal calculus compiles and the kernel accepts its rules', () => {
  const l = mini.logic('p50b-hyper');
  const sig = l.calculus.signature;
  const hs = (t: string): Sequent => parseSequent(t, sig, 'multiset', undefined, {});
  const step = stepper(l, hs);

  it('the format carries the component format, and every sequent it builds conforms', () => {
    expect(l.calculus.format).toMatchObject({
      fmt: 'hyper',
      ctx: 'multiset',
      component: { fmt: 'two', ctx: 'multiset' },
    });
    expect(formatViolation(hs('p ⇒ q ‖ q ⇒ p'), l.calculus.format)).toBeNull();
  });

  it('`lift` rewrites the rules of a two-sided ruleset (Ξ added to the premises and the conclusion)', () => {
    const impR = l.calculus.rules.get('imp_R');
    expect(impR?.conclusion.fmt).toBe('hyper');
    if (impR?.conclusion.fmt !== 'hyper') throw new Error('format');
    expect(impR.conclusion.components.map((c) => c.kind)).toEqual(['cvar', 'one']);
    expect(impR.conclusion.components[0]).toEqual({ kind: 'cvar', name: 'Ξ' });
    expect(impR.premises).toHaveLength(1);
    // additive: the context Ξ is shared by the premises of a rule with two premises
    const impL = l.calculus.rules.get('imp_L');
    if (impL === undefined) throw new Error('no imp_L');
    expect(impL.premises).toHaveLength(2);
    for (const p of impL.premises) {
      expect(p.fmt === 'hyper' && p.components[0]).toEqual({ kind: 'cvar', name: 'Ξ' });
    }
    // the formula slots of the lifted structural rules are gone (a hypersequent has none)
    expect(l.calculus.rules.get('WL')?.structural).toEqual({ kind: 'weakening' });
  });

  it('a rule with a single component is read as a hypersequent, not as a two-sided sequent (PatOpts.hyper)', () => {
    const id = l.calculus.rules.get('id');
    expect(id?.conclusion.fmt).toBe('hyper');
    if (id?.conclusion.fmt !== 'hyper') throw new Error('format');
    expect(id.conclusion.components).toHaveLength(1);
    expect(id.conclusion.componentCtx).toBe('multiset');
  });

  it('EW and EC come from the YAML with the slot `components`', () => {
    expect(l.calculus.rules.get('EW')?.structural).toEqual({ kind: 'weakening', slot: 'components' });
    expect(l.calculus.rules.get('EC')?.structural).toEqual({ kind: 'contraction', slot: 'components' });
  });

  it('a derivation with identity, ⊃R, EW and EC is verified by the kernel', () => {
    const a = step('id', 'p ⇒ p', [], []);
    const b = step('imp_R', '⇒ p ⊃ p', ['p ⇒ p'], [a]);
    const c = step('EW', '⇒ p ⊃ p ‖ ⇒ p ⊃ p', ['⇒ p ⊃ p'], [b]);
    const d = step('EC', '⇒ p ⊃ p', ['⇒ p ⊃ p ‖ ⇒ p ⊃ p'], [c]);
    expect(equalSequent(d.conclusion, hs('⇒ p ⊃ p'))).toBe(true);
    // a step that is not an instance of the rule is refused
    const w = assume(l.calculus, hs('p ⇒ q'));
    expect(() => step('EC', '⇒ p ⊃ p', ['p ⇒ q'], [w])).toThrow();
  });

  it('the proof search finds a hypersequent proof', () => {
    const r = searchLogic(mini, 'p50b-hyper', hs('⇒ p ⊃ p'));
    expect(r.status).toBe('proved');
  });
});

describe('hyper: semantics (a hypersequent holds when some component does)', () => {
  const l = mini.logic('p50b-hyper');
  const sig = l.calculus.signature;
  const hs = (t: string): Sequent => parseSequent(t, sig, 'multiset', undefined, {});
  const sem = l.seqSem;
  if (sem === undefined) throw new Error('no semantics');

  it('compiles to a sound-only reading', () => {
    expect(sem.kind).toBe('hyper');
    expect(isSoundOnlySem(sem)).toBe(true);
    expect(l.sem).toBeUndefined();
    expect(mini.hasSemLogic('p50b-hyper')).toBe(false);
  });

  it('p ⇒ q ‖ q ⇒ p is valid, p ⇒ q is not (and gives a counter-valuation)', () => {
    expect(checkSequentSem(sem, hs('p ⇒ q ‖ q ⇒ p'), sig).valid).toBe(true);
    const bad = checkSequentSem(sem, hs('p ⇒ q'), sig);
    expect(bad.valid).toBe(false);
    expect(checkSequentSem(sem, hs('p ⇒ p'), sig).valid).toBe(true);
  });
});

// ------------------------------------------------------------------ struct

describe('struct: the minimal display calculus compiles and the kernel accepts its rules', () => {
  const l = mini.logic('p50b-display');
  const sig = l.calculus.signature;
  const ss = (t: string): Sequent => parseSequent(t, sig, 'multiset', undefined, { struct: true });
  const step = stepper(l, ss);

  it('the signature carries the structural operators and the format is struct', () => {
    expect([...sig.structOps.keys()].sort()).toEqual(['tst_sc', 'tst_star', 'tst_unit']);
    expect(l.calculus.format).toMatchObject({ fmt: 'struct', ctx: 'multiset' });
    expect(mini.structuralOperators().size).toBe(3);
  });

  it('`equivalent` makes one structural rule per ordered pair, id <id>:<i>><j>, never searched', () => {
    const ids = [...l.calculus.rules.keys()].filter((k) => k.startsWith('dp'));
    expect(ids.sort()).toEqual(['dp1:1>2', 'dp1:2>1', 'dp2:1>2', 'dp2:2>1']);
    const r = l.calculus.rules.get('dp1:1>2');
    expect(r).toMatchObject({ role: 'structural', structural: { kind: 'other' }, search: false });
    expect(r?.premises).toHaveLength(1);
  });

  it('a derivation with the canonical `;`, the connective rules and a display postulate', () => {
    const idp = step('id', 'p ⇒ p', [], []);
    const idq = step('id', 'q ⇒ q', [], []);
    const pq = step('wk', 'p ; q ⇒ p', ['p ⇒ p'], [idp]);
    // `q ; p` and `p ; q` are the same structure (ac)
    const qp = step('wk', 'q ; p ⇒ q', ['q ⇒ q'], [idq]);
    const goal = step('and_R', 'p ; q ⇒ p ∧ q', ['p ; q ⇒ p', 'p ; q ⇒ q'], [pq, qp]);
    expect(equalSequent(goal.conclusion, ss('q ; p ⇒ p ∧ q'))).toBe(true);
    // the display postulate from an assumed sequent
    const h = assume(l.calculus, ss('p ⇒ q*'));
    const d = step('dp1:1>2', 'q ⇒ p*', ['p ⇒ q*'], [h]);
    expect(d.hypotheses).toHaveLength(1);
    expect(equalSequent(d.conclusion, ss('q ⇒ p*'))).toBe(true);
  });

  it('a context Y⟦X⟧ is only possible with `sequent.holes: true`', () => {
    const doc = (holes: string): string => `kind: logic
id: p50b-holes
language: { connectives: [neg], struct_ops: [tst_unit, tst_star, tst_sc] }
sequent: { format: struct${holes} }
rules:
  - { id: r, role: structural, structural: { kind: other }, label: { unicode: "r", latex: "r" },
      premises: ["Y⟦X⟧ ⇒ Z"], conclusion: "X ⇒ Z" }
`;
    expect(defError(doc(''), 'p50b-holes')).toMatch(/holes/);
    const ok = regWith(doc(', holes: true')).logic('p50b-holes');
    expect(ok.calculus.rules.get('r')?.premises[0]).toMatchObject({ fmt: 'struct', left: { kind: 'ctx' } });
  });

  it('`right_formula` is part of the format', () => {
    const r = regWith(`kind: logic
id: p50b-rf
language: { connectives: [neg], struct_ops: [tst_sc] }
sequent: { format: struct, right_formula: true }
`);
    expect(r.logic('p50b-rf').calculus.format).toMatchObject({ fmt: 'struct', rightFormula: true });
  });
});

describe('struct: reading as formulas, encoding and search', () => {
  const l = mini.logic('p50b-display');
  const sig = l.calculus.signature;
  const ss = (t: string): Sequent => parseSequent(t, sig, 'multiset', undefined, { struct: true });
  const sem = l.seqSem;
  if (sem === undefined) throw new Error('no semantics');

  it('struct-reading: X ⇒ Y holds when a(X) ⊃ c(Y) is valid', () => {
    expect(sem.kind).toBe('struct-reading');
    expect(isSoundOnlySem(sem)).toBe(true);
    expect(checkSequentSem(sem, ss('p ; q ⇒ p ∧ q'), sig).valid).toBe(true);
    expect(checkSequentSem(sem, ss('p ⇒ p'), sig).valid).toBe(true);
    // p ⊃ ¬q is not valid
    expect(checkSequentSem(sem, ss('p ⇒ q*'), sig).valid).toBe(false);
    // the star turns sides: p ⇒ q* and q ⇒ p* agree (display postulate), also semantically
    expect(checkSequentSem(sem, ss('q ⇒ p*'), sig).valid).toBe(false);
    expect(checkSequentSem(sem, ss('p* ⇒ q*'), sig).valid).toBe(false);
    expect(checkSequentSem(sem, ss('p* ; p ⇒ q'), sig).valid).toBe(true);
    // the unit: I as antecedent is ⊤, as succedent ⊥
    expect(checkSequentSem(sem, ss('I ⇒ p ∨ p*'), sig).valid).toBe(false); // ⊤ ⊃ (p ∨ ¬ a(p))
    expect(checkSequentSem(sem, ss('p ⇒ I'), sig).valid).toBe(false);
    expect(checkSequentSem(sem, ss('I ⇒ p ∨ ¬p'), sig).valid).toBe(true);
  });

  it('encode two-sided -> struct joins each side with its operator and uses the unit for an empty side', () => {
    const e = l.encode;
    if (e === undefined) throw new Error('no encode');
    const two = parseSequent('p, q ⇒ r', sig, 'multiset');
    expect(equalSequent(encodeObject(mini, e, two, 'multiset'), ss('p ; q ⇒ r'))).toBe(true);
    const empty = parseSequent('⇒ r', sig, 'multiset');
    expect(equalSequent(encodeObject(mini, e, empty, 'multiset'), ss('I ⇒ r'))).toBe(true);
  });

  it('`search.strategy: none` answers «unknown» without searching', () => {
    expect(l.search.strategy).toBe('none');
    const r = searchLogic(mini, 'p50b-display', ss('p ⇒ p'));
    expect(r).toEqual({ status: 'unknown', reason: 'incomplete-search', detail: 'no-search' });
    expect(mini.logic('p50b-hyper').search.strategy).toBeUndefined();
    // without it a struct calculus goes through the backward search like any other
    const r2 = regWith('kind: logic\nid: p50b-display-s\nextends: p50b-display\nsearch: { strategy: backward }\n');
    const goal = parseSequent('p ; q ⇒ p ∧ q', r2.logic('p50b-display-s').calculus.signature, 'multiset', undefined, { struct: true });
    // (the structural rules without slot only enter the search with `search: true`, so it need not find this one)
    expect(searchLogic(r2, 'p50b-display-s', goal).status).not.toBe('refuted');
    expect(searchLogic(r2, 'p50b-display-s', parseSequent('p ⇒ p', r2.logic('p50b-display-s').calculus.signature, 'multiset', undefined, { struct: true })).status).toBe('proved');
  });
});

// ------------------------------------------------------------------ modal: mapped and kripke

describe('modal: a rule with a mapped context compiles and the kernel accepts it', () => {
  const l = mini.logic('p50b-k');
  const sig = l.calculus.signature;
  const seq = (t: string): Sequent => parseSequent(t, sig, 'multiset');
  const step = stepper(l, seq);

  it('□Δ is a mapped item in the conclusion of the rule', () => {
    const r = l.calculus.rules.get('boxK');
    if (r?.conclusion.fmt !== 'two') throw new Error('format');
    expect(r.conclusion.left.map((i) => i.kind)).toEqual(['cvar', 'mapped']);
    expect(r.conclusion.left[1]).toEqual({ kind: 'mapped', op: 'box', name: 'Δ' });
  });

  it('□p, □q ⇒ □q from p, q ⇒ q (maximal Δ) and a non-maximal instance', () => {
    const a = step('id', 'q ⇒ q', [], []);
    const b = step('WL', 'p, q ⇒ q', ['q ⇒ q'], [a]);
    const c = step('boxK', '□p, □q ⇒ □q', ['p, q ⇒ q'], [b]);
    expect(equalSequent(c.conclusion, seq('□q, □p ⇒ □q'))).toBe(true);
    // Δ = [q] and Σ = [□p]: not maximal, yet an instance of the rule
    const s: Subst = {
      f: new Map([['A', atom('q')]]),
      c: new Map([
        ['Δ', [atom('q')]],
        ['Σ', [app('box', atom('p'))]],
        ['Θ', []],
      ]),
      l: new Map(),
    };
    const d = infer(l.calculus, 'boxK', s, [a]);
    expect(equalSequent(d.conclusion, seq('□p, □q ⇒ □q'))).toBe(true);
  });

  it('a mapped context has a legible message where an inverse or a schema would need it', () => {
    const m = defError(
      `kind: logic
id: p50b-inv
extends: p50b-k
derive: { inverses: [boxK] }
`,
      'p50b-inv',
    );
    expect(m).toMatch(/mapped/);
    // `inverses: all` skips the rule without complaint
    expect(regWith(`kind: logic\nid: p50b-inv-all\nextends: p50b-k\nderive: { inverses: all }\n`).logic('p50b-inv-all')).toBeDefined();
    expect(() => checkSchema(full.semLogic('lk'), '[¬Δ ⇒ A] =>2 [¬Δ ⇒ A]')).toThrow(SchemaError);
    expect(() => checkSchema(full.semLogic('lk'), '[¬Δ ⇒ A] =>2 [¬Δ ⇒ A]')).toThrow(/Mapped/);
  });
});

describe('modal: the Kripke refuter', () => {
  const k = mini.logic('p50b-k');
  const t = mini.logic('p50b-t');
  const seqOf = (l: CompiledLogic, text: string): Sequent =>
    parseSequent(text, l.calculus.signature, 'multiset');

  it('compiles to a spec, not to a semantic logic', () => {
    expect(k.kripke).toEqual({ box: 'box', dia: 'dia', frame: [], maxWorlds: 3, maxAtoms: 3 });
    expect(t.kripke?.frame).toEqual(['reflexive']);
    expect(k.sem).toBeUndefined();
    expect(mini.hasSemLogic('p50b-k')).toBe(false);
  });

  it('□p ⇒ p is refuted in K and not in T; □p ⇒ □□p is refuted in T (frame conditions)', () => {
    const sk = k.kripke;
    const st = t.kripke;
    if (sk === undefined || st === undefined) throw new Error('no kripke');
    expect(refuteKripke(sk, seqOf(k, '□p ⇒ p'), k.calculus.signature)).not.toBeNull();
    expect(refuteKripke(st, seqOf(t, '□p ⇒ p'), t.calculus.signature)).toBeNull();
    expect(refuteKripke(st, seqOf(t, '□p ⇒ □□p'), t.calculus.signature)).not.toBeNull();
    // ◇ is the abbreviation of ¬□¬: ◇p ⇒ p is refuted in K
    expect(refuteKripke(sk, seqOf(k, '◇p ⇒ p'), k.calculus.signature)).not.toBeNull();
  });

  it('the kernel accepts the T rule next to the K rule', () => {
    const sig = t.calculus.signature;
    const seq = (x: string): Sequent => parseSequent(x, sig, 'multiset');
    const step = stepper(t, seq);
    const a = step('id', 'p ⇒ p', [], []);
    const b = step('boxL', '□p ⇒ p', ['p ⇒ p'], [a]);
    expect(equalSequent(b.conclusion, seq('□p ⇒ p'))).toBe(true);
  });
});

// ------------------------------------------------------------------ errors of R6.3 and R9.4

describe('errors are DefinitionError (one test each)', () => {
  const display = (extra: string): string => `kind: logic
id: e
extends: p50b-display
${extra}`;

  it('a structural operator whose glyph is the glyph of a connective of the logic', () => {
    const m = defError(
      `kind: logic
id: e
language: { connectives: [and, tensor], struct_ops: [tst_star] }
sequent: { format: struct }
`,
      'e',
    );
    expect(m).toMatch(/glyph '\*'/);
  });

  it('encode with a unit that is not a structural operator of the logic', () => {
    const m = defError(
      display('encode: { from: two-sided, to: struct, left_join: tst_sc, right_join: tst_sc, unit: nope }'),
      'e',
    );
    expect(m).toMatch(/nope/);
  });

  it('encode with an operator of the wrong arity', () => {
    const m = defError(
      display('encode: { from: two-sided, to: struct, left_join: tst_star, right_join: tst_sc, unit: tst_unit }'),
      'e',
    );
    expect(m).toMatch(/arity 2/);
  });

  it('encode to struct in a logic that is not struct', () => {
    const m = defError(
      `kind: logic
id: e
extends: p50b-k
encode: { from: two-sided, to: struct, left_join: tst_sc, right_join: tst_sc, unit: tst_unit }
`,
      'e',
    );
    expect(m).toMatch(/struct/);
  });

  it('struct_ops outside the struct format, and an unknown structural operator', () => {
    expect(
      defError(`kind: logic\nid: e\nlanguage: { connectives: [neg], struct_ops: [tst_sc] }\nsequent: { format: two-sided, context: multiset }\n`, 'e'),
    ).toMatch(/struct_ops/);
    expect(
      defError(`kind: logic\nid: e\nlanguage: { connectives: [neg], struct_ops: [nope] }\nsequent: { format: struct }\n`, 'e'),
    ).toMatch(/unknown structural operator 'nope'/);
  });

  it('two structural operators with the same glyph', () => {
    const r = registryFromTexts({
      ...BASE,
      v: `${HEAD}kind: vocabulary
connectives: []
structural_operators:
  - { id: x1, arity: 2, unicode: ";", latex: ";", fixity: infixl, prec: 1 }
  - { id: x2, arity: 2, unicode: ";", latex: ";", fixity: infixl, prec: 2 }
`,
      l: `${HEAD}kind: logic\nid: e\nlanguage: { connectives: [neg], struct_ops: [x1, x2] }\nsequent: { format: struct }\n`,
    });
    expect(() => r.logic('e')).toThrow(DefinitionError);
  });

  it('a duplicate structural operator in the vocabulary', () => {
    expect(() =>
      registryFromTexts({
        ...BASE,
        v: `${HEAD}kind: vocabulary
connectives: []
structural_operators:
  - { id: x1, arity: 2, unicode: ";", latex: ";", fixity: infixl, prec: 1 }
  - { id: x1, arity: 2, unicode: ",", latex: ",", fixity: infixl, prec: 1 }
`,
      }),
    ).toThrow(DefinitionError);
  });

  it('`rest.only` and `split.connective` must be connectives of the language', () => {
    const doc = (only: string, conn: string): string => `kind: logic
id: e
language: { connectives: [neg, imp] }
sequent: { format: two-sided, context: multiset }
rules:
  - id: r
    role: operational
    connective: imp
    label: { unicode: "r", latex: "r" }
    premises:
      - each: { bind: X, over: Θ, split: { connective: ${conn}, into: [A, B] }, rest: { name: Θ′, from: Δ, only: ${only} } }
        seq: "A, Γ ⇒ Θ′, B"
    conclusion: "Γ ⇒ Δ, Θ"
`;
    expect(defError(doc('zzz', 'imp'), 'e')).toMatch(/rest\.only.*'zzz'/);
    expect(defError(doc('imp', 'zzz'), 'e')).toMatch(/split\.connective.*'zzz'/);
    expect(regWith(doc('imp', 'imp')).logic('e')).toBeDefined();
  });

  it('a hypersequent has no formula slots: the slot `left` is an error that names `components`', () => {
    const m = defError(
      `kind: logic
id: e
language: { connectives: [neg] }
sequent: { format: hyper, context: multiset, component: { context: multiset } }
rules:
  - { id: w, role: structural, structural: { kind: weakening, slot: left }, label: { unicode: "w", latex: "w" },
      premises: ["Ξ ‖ Γ ⇒ Δ"], conclusion: "Ξ ‖ A, Γ ⇒ Δ" }
`,
      'e',
    );
    expect(m).toMatch(/slot 'left'.*components/);
  });

  it('the slot `components` outside the hyper format, and a formula slot in a struct calculus', () => {
    expect(
      defError(
        `kind: logic\nid: e\nlanguage: { connectives: [neg] }\nsequent: { format: two-sided, context: multiset }\nrules:\n  - { id: w, role: structural, structural: { kind: weakening, slot: components }, label: { unicode: "w", latex: "w" }, premises: ["Γ ⇒ Δ"], conclusion: "A, Γ ⇒ Δ" }\n`,
        'e',
      ),
    ).toMatch(/components/);
    expect(
      defError(
        display(`rules:\n  - { id: w, role: structural, structural: { kind: weakening, slot: left }, label: { unicode: "w", latex: "w" }, premises: ["X ⇒ Y"], conclusion: "X ; Z ⇒ Y" }`),
        'e',
      ),
    ).toMatch(/no formula slots/);
  });

  it('`equivalent`: fewer than two sequents, outside struct, or next to a conclusion', () => {
    const rule = { id: 'q', label: { unicode: 'q', latex: 'q' } };
    const struct = {
      kind: 'logic',
      id: 'e',
      extends: 'p50b-display',
    };
    expect(docError({ ...struct, rules: [{ ...rule, equivalent: ['X ⇒ Y'] }] })).toMatch(/at least two/);
    expect(
      docError({ ...struct, rules: [{ ...rule, equivalent: ['X ⇒ Y', 'Y ⇒ X'], conclusion: 'X ⇒ Y' }] }),
    ).toMatch(/excludes/);
    expect(
      docError({
        cqent: 1,
        kind: 'logic',
        id: 'e',
        language: { connectives: ['neg'] },
        sequent: { format: 'two-sided', context: 'multiset' },
        rules: [{ ...rule, equivalent: ['Γ ⇒ Δ', 'Δ ⇒ Γ'] }],
      }),
    ).toMatch(/only applies to the struct format/);
    // the schema also refuses it
    expect(() =>
      parseDefinitions(`${HEAD}kind: logic\nid: e\nrules:\n  - { id: q, label: { unicode: q, latex: q }, equivalent: ["X ⇒ Y"] }\n`),
    ).toThrow(LoadError);
  });

  it('`lift`: not in a hyper ruleset, from a ruleset that is not two-sided, over a rule that uses Ξ', () => {
    const rs = (format: string, lift: string, rules = '[]'): string =>
      `kind: ruleset\nid: bad-rs\nformat: ${format}\ncontext_compat: [multiset]\nlift: ${lift}\nrules: ${rules}\n---\n${HEAD}kind: logic\nid: e\nlanguage: { connectives: [neg, imp] }\nsequent: { format: ${format}, context: multiset }\ninclude: [bad-rs]\n`;
    expect(
      defError(rs('two-sided', '{ ruleset: gentzen-2s, context: additive, axioms: bare }'), 'e'),
    ).toMatch(/only applies to a hyper ruleset/);
    expect(
      defError(rs('hyper', '{ ruleset: p50b-hyper-op, context: additive, axioms: bare }'), 'e'),
    ).toMatch(/not a two-sided one/);
    expect(
      defError(
        `kind: ruleset\nid: xi-2s\nformat: two-sided\ncontext_compat: [multiset]\nrules:\n  - { id: r, role: axiom, label: { unicode: r, latex: r }, conclusion: "Ξ, A ⇒ A" }\n---\n${HEAD}${rs('hyper', '{ ruleset: xi-2s, context: additive, axioms: bare }')}`,
        'e',
      ),
    ).toMatch(/already uses the context Ξ/);
    // multiplicative: the contexts of the premises are Ξ1, Ξ2 and the conclusion has them both
    const r = regWith(
      `kind: logic
id: p50b-mult
extends: p50b-hyper
include: [mult-op]
---
${HEAD}kind: ruleset
id: mult-op
format: hyper
context_compat: [multiset]
lift: { ruleset: gentzen-2s, context: multiplicative, axioms: context }
rules: []
`,
    );
    const impL = r.logic('p50b-mult').calculus.rules.get('imp_L');
    if (impL?.conclusion.fmt !== 'hyper') throw new Error('format');
    expect(impL.conclusion.components.map((c) => (c.kind === 'cvar' ? c.name : c.kind))).toEqual([
      'Ξ1',
      'Ξ2',
      'one',
    ]);
    // axioms: context gives an axiom the context Ξ; bare leaves it as a single component
    const ax = regWith(`kind: ruleset\nid: ax-2s\nformat: two-sided\ncontext_compat: [multiset]\nrules:\n  - { id: a, role: axiom, label: { unicode: a, latex: a }, conclusion: "A ⇒ A" }\n---\n${HEAD}kind: ruleset\nid: ax-ctx\nformat: hyper\ncontext_compat: [multiset]\nlift: { ruleset: ax-2s, context: additive, axioms: context }\nrules: []\n---\n${HEAD}kind: ruleset\nid: ax-bare\nformat: hyper\ncontext_compat: [multiset]\nlift: { ruleset: ax-2s, context: additive, axioms: bare }\nrules: []\n---\n${HEAD}kind: logic\nid: e1\nlanguage: { connectives: [neg] }\nsequent: { format: hyper, context: multiset }\ninclude: [ax-ctx]\n---\n${HEAD}kind: logic\nid: e2\nlanguage: { connectives: [neg] }\nsequent: { format: hyper, context: multiset }\ninclude: [ax-bare]\n`);
    const comps = (id: string): number | undefined => {
      const c = ax.logic(id).calculus.rules.get('a')?.conclusion;
      return c?.fmt === 'hyper' ? c.components.length : undefined;
    };
    expect(comps('e1')).toBe(2);
    expect(comps('e2')).toBe(1);
  });

  it('sequent fields that belong to another format', () => {
    expect(
      defError(`kind: logic\nid: e\nsequent: { format: two-sided, context: multiset, holes: true }\n`, 'e'),
    ).toMatch(/holes/);
    expect(
      defError(`kind: logic\nid: e\nsequent: { format: two-sided, context: multiset, component: { context: multiset } }\n`, 'e'),
    ).toMatch(/component/);
    expect(
      defError(`kind: logic\nid: e\nsequent: { format: struct, min_components: 1 }\n`, 'e'),
    ).toMatch(/min_components/);
    expect(defError(`kind: logic\nid: e\nsequent: { format: two-sided }\n`, 'e')).toMatch(/context/);
  });

  it('kripke: needs sound_only, a known frame, modal connectives of the language and a two-valued matrix', () => {
    const doc = (patch: Record<string, string>): string => {
      const f = { matrix: 'cl2', modal: '{ box: box }', frame: '[reflexive]', sound: 'sound_only: true', ...patch };
      return `kind: logic
id: e
language: { connectives: [neg, box] }
sequent: { format: two-sided, context: multiset }
semantics: { kind: kripke, matrix: ${f.matrix}, modal: ${f.modal}, frame: ${f.frame}, ${f.sound}, semantic_source: { ref: Wan98, where: "p. 98" } }
`;
    };
    expect(regWith(doc({})).logic('e').kripke).toMatchObject({ box: 'box', maxWorlds: 3, maxAtoms: 3 });
    // the schema wants `sound_only: true`; the compiler checks it too (an in-memory document)
    expect(() => regWith(doc({ sound: 'exact: true' }))).toThrow(LoadError);
    expect(
      docError({
        cqent: 1,
        kind: 'logic',
        id: 'e',
        language: { connectives: ['neg', 'box'] },
        sequent: { format: 'two-sided', context: 'multiset' },
        semantics: {
          kind: 'kripke',
          matrix: 'cl2',
          modal: { box: 'box' },
          frame: [],
          sound_only: false,
          semantic_source: { ref: 'W', where: 'x' },
        },
      }),
    ).toMatch(/sound_only/);
    expect(() => regWith(doc({ frame: '[quasi]' }))).toThrow(LoadError);
    expect(
      docError({
        cqent: 1,
        kind: 'logic',
        id: 'e',
        language: { connectives: ['neg', 'box'] },
        sequent: { format: 'two-sided', context: 'multiset' },
        semantics: { kind: 'kripke', matrix: 'cl2', modal: { box: 'box' }, frame: ['quasi'], sound_only: true, semantic_source: { ref: 'W', where: 'x' } },
      }),
    ).toMatch(/unknown frame condition 'quasi'/);
    expect(defError(doc({ modal: '{ box: nec }' }), 'e')).toMatch(/modal\.box/);
    expect(defError(doc({ modal: '{ box: box, dia: pos }' }), 'e')).toMatch(/modal\.dia/);
    expect(defError(doc({ matrix: 'cl2x' }), 'e')).toMatch(/cl2x/);
    // a schema error, too: the loader refuses a kripke semantics without `sound_only: true`
    expect(() =>
      parseDefinitions(`${HEAD}kind: logic\nid: e\nsemantics: { kind: kripke, matrix: cl2, modal: { box: box }, frame: [], semantic_source: { ref: W, where: x } }\n`),
    ).toThrow(LoadError);
    // two-sided only
    expect(
      defError(
        `kind: logic\nid: e\nlanguage: { connectives: [neg, box], struct_ops: [tst_sc] }\nsequent: { format: struct }\nsemantics: { kind: kripke, matrix: cl2, modal: { box: box }, frame: [], sound_only: true, semantic_source: { ref: W, where: x } }\n`,
        'e',
      ),
    ).toMatch(/two-sided/);
    // bounds: the schema refuses them, and so does the compiler
    const bound = { cqent: 1, kind: 'logic', id: 'e', language: { connectives: ['neg', 'box'] }, sequent: { format: 'two-sided', context: 'multiset' } };
    const sem = { kind: 'kripke', matrix: 'cl2', modal: { box: 'box' }, frame: [], max_worlds: 0, sound_only: true, semantic_source: { ref: 'W', where: 'x' } };
    expect(docError({ ...bound, semantics: sem })).toMatch(/max_worlds/);
  });

  it('semantics `hyper`: needs a hyper format, a component and a fold', () => {
    expect(
      defError(`kind: logic\nid: e\nextends: p50b-k\nsemantics: { kind: hyper, component: { kind: fold } }\n`, 'e'),
    ).toMatch(/needs 'sequent.format: hyper'/);
    expect(
      docError({
        cqent: 1,
        kind: 'logic',
        id: 'e',
        language: { connectives: ['neg'] },
        sequent: { format: 'hyper', context: 'multiset' },
        semantics: { kind: 'hyper' },
      }),
    ).toMatch(/needs 'component'/);
    expect(
      defError(`kind: logic\nid: e\nextends: p50b-hyper\nsemantics: { kind: hyper, component: { kind: standard, matrix: cl2 } }\n`, 'e'),
    ).toMatch(/fold/);
  });

  it('semantics `struct-reading`: every operator needs a reading over its own arguments', () => {
    const sem = (reading: string, extra = 'sound_only: true'): string => `kind: logic
id: e
language: { connectives: [neg, and, or, imp], struct_ops: [tst_sc, tst_star] }
sequent: { format: struct }
semantics:
  kind: struct-reading
  matrix: cl2
  standard: { prem: { values: ["1"] }, conc: { values: ["1"] } }
  imp: imp
  reading: { ${reading} }
  ${extra}
`;
    const ok = 'tst_sc: { ant: "a($1) ∧ a($2)", cons: "c($1) ∨ c($2)" }, tst_star: { ant: "¬ c($1)", cons: "¬ a($1)" }';
    expect(regWith(sem(ok)).logic('e').seqSem?.kind).toBe('struct-reading');
    // an operator the reading does not cover, and one the logic does not have
    expect(defError(sem('tst_sc: { ant: "a($1) ∧ a($2)", cons: "c($1) ∨ c($2)" }'), 'e')).toMatch(/'tst_star' has no reading/);
    expect(defError(sem(`${ok}, nope: { ant: "⊤", cons: "⊥" }`), 'e')).toMatch(/'nope', which is not a structural operator/);
    // a reading that mentions a second argument of a unary operator, or a variable that is not an argument
    expect(defError(sem(ok.replace('¬ c($1)', '¬ c($2)')), 'e')).toMatch(/'C2' is not an argument of 'tst_star'/);
    expect(defError(sem(ok.replace('¬ c($1)', '¬ Q')), 'e')).toMatch(/'Q' is not an argument of 'tst_star'/);
    // sound_only or exact (with its source), not both and not neither
    expect(defError(sem(ok, 'sound_only: false'), 'e')).toMatch(/sound_only/);
    expect(defError(sem(ok, 'exact: true'), 'e')).toMatch(/semantic_source/);
    expect(defError(sem(ok, 'sound_only: true\n  exact: true'), 'e')).toMatch(/incompatible/);
    // a schema error, too: the loader needs the reading
    expect(() => parseDefinitions(`${HEAD}kind: logic\nid: e\nsemantics: { kind: struct-reading, matrix: cl2 }\n`)).toThrow(LoadError);
  });

  it('`search.strategy: none` cannot be complete', () => {
    expect(
      defError(`kind: logic\nid: e\nextends: p50b-display\nsearch: { strategy: none, complete: true, complete_source: "x" }\n`, 'e'),
    ).toMatch(/strategy: none/);
  });
});

// ------------------------------------------------------------------ small points of R9.4

describe('R9.4: names.tags, split/rest and the separator `| |`', () => {
  it('`names.tags` is accepted by the schema and kept in the document', () => {
    const r = regWith(`kind: names\nid: p50b-names\nname: { es: "n", en: "n" }\nnames: { a: "p" }\ntags: [sentence-system]\n`);
    expect(r.namesDoc('p50b-names').tags).toEqual(['sentence-system']);
  });

  it('`split` and `rest` are in the schema (G3LC compiles)', () => {
    expect(full.logic('g3lc').calculus.rules.get('imp_SR')?.premises[0]).toMatchObject({ fmt: 'each' });
  });

  it('`p | | q` is a three-sided sequent with an empty middle; `p || q` is not', () => {
    const sig = full.logic('lk').calculus.signature;
    const three = parseSequent('p | | q', sig, 'multiset');
    expect(three.fmt).toBe('three');
    if (three.fmt !== 'three') throw new Error('format');
    expect(three.half).toEqual([]);
    expect(() => parseSequent('p || q', sig, 'multiset')).toThrow();
  });

  it('the schema takes the new documents and refuses a hyper `lift` without `axioms`', () => {
    for (const f of Object.values(FIXTURES)) expect(parseDefinitions(f, 'fixture').length).toBeGreaterThan(0);
    expect(() =>
      parseDefinitions(`${HEAD}kind: ruleset\nid: r\nformat: hyper\ncontext_compat: [multiset]\nlift: { ruleset: x, context: additive }\nrules: []\n`),
    ).toThrow(LoadError);
  });
});
