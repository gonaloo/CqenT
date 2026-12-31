// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Micro-extensions of the definition format of v1.1 (P1.2): `min_right`, `arrow`, `search: false`,
// `sound_only` / `semantic_source`, `kind: fold`, `p_matrix` / `q_matrix`, `atom_values`,
// `rule_derivability`, `scope` and the new connectives. Every example of logic-format.md §9 is here.

import { describe, expect, it } from 'vitest';
import type { Registry } from '../../core/definitions/registry';
import { DefinitionError } from '../../core/definitions/types';
import type { LogicDoc } from '../../core/definitions/types';
import { infer } from '../../core/kernel';
import type { Proof } from '../../core/kernel';
import { ruleCandidates } from '../../core/rules/match';
import { whereValid } from '../../core/search/compare';
import { refuteByFold } from '../../core/semantics/fold-reading';
import { checkSequent0 } from '../../core/semantics/validity0';
import { formatViolation } from '../../core/sequents/format';
import { parseSequent } from '../../core/sequents/parse';
import { printSequent } from '../../core/sequents/print';
import type { Sequent } from '../../core/sequents/types';
import { parseFormula } from '../../core/syntax/parse';
import { printFormula } from '../../core/syntax/print';
import { equalFormulas } from '../../core/syntax/formulas';
import { readDefinitionTexts } from '../../loader/fs';
import { LoadError, parseDefinitions, registryFromTexts } from '../../loader/load';
import { reg, runCalc } from '../helpers/registry';

const HEAD = 'cqent: 1\n';

/** The shipped registry plus extra definition files. */
function withExtra(text: string): Registry {
  return registryFromTexts({ ...readDefinitionTexts('logics'), 'extra.yaml': text });
}

const logicOf = (text: string, id: string, r: Registry = reg) => {
  const doc = parseDefinitions(text).find((d) => d.kind === 'logic' && d.id === id);
  if (doc === undefined) throw new Error(`no logic ${id}`);
  return r.compileDoc(doc as LogicDoc);
};

const rejects = (yaml: string): string => {
  try {
    parseDefinitions(yaml, 'fixture.yaml');
  } catch (e) {
    expect(e).toBeInstanceOf(LoadError);
    return (e as Error).message;
  }
  throw new Error('expected a LoadError');
};

// ------------------------------------------------------------------ min_right and arrow

const HILBERT = `${HEAD}kind: logic
id: hil-test
language: { connectives: [imp] }
sequent: { format: two-sided, context: sequence, max_left: 0, min_right: 1, max_right: 1, arrow: "⊢" }
rules:
  - { id: K, role: axiom, label: { unicode: K, latex: K }, conclusion: "⊢ A ⊃ (B ⊃ A)" }
  - { id: S, role: axiom, label: { unicode: S, latex: S },
      conclusion: "⊢ (A ⊃ (B ⊃ C)) ⊃ ((A ⊃ B) ⊃ (A ⊃ C))" }
  - { id: MP, role: operational, label: { unicode: MP, latex: MP },
      premises: ["⊢ A", "⊢ A ⊃ B"], conclusion: "⊢ B" }
`;

describe('min_right and arrow (Hilbert style sequents)', () => {
  const hil = logicOf(HILBERT, 'hil-test');
  const calc = hil.calculus;
  const goal = (t: string): Sequent => parseSequent(t, calc.signature, 'sequence', calc.format.arrow);

  it('compiles the format', () => {
    expect(calc.format).toMatchObject({ fmt: 'two', minRight: 1, maxRight: 1, maxLeft: 0, arrow: '⊢' });
  });

  it('reads and prints `⊢ A` as a two-sided sequent with an empty antecedent', () => {
    const s = goal('⊢ p ⊃ p');
    expect(s).toMatchObject({ fmt: 'two', left: [], right: [expect.anything()] });
    expect(printSequent(s, calc.signature, 'unicode', calc.format.arrow)).toBe('⊢ p ⊃ p');
    expect(printSequent(s, calc.signature, 'ascii', calc.format.arrow)).toBe('|- p -> p');
    expect(printSequent(s, calc.signature, 'latex', calc.format.arrow)).toBe('\\vdash p \\supset p');
    // ASCII input and the default arrow still parse
    expect(goal('|- p -> p')).toEqual(s);
    expect(parseSequent('⇒ p ⊃ p', calc.signature, 'sequence', calc.format.arrow)).toEqual(s);
  });

  it('rejects an empty succedent (min_right) and a nonempty antecedent (max_left)', () => {
    expect(formatViolation(goal('⊢'), calc.format)).toMatch(/fewer than 1/);
    expect(formatViolation(goal('p ⊢ q'), calc.format)).toMatch(/more than 0/);
    expect(formatViolation(goal('⊢ p'), calc.format)).toBeNull();
  });

  it('verifies the Hilbert derivation of ⊢ p ⊃ p with the kernel', () => {
    const rule = (id: string) => {
      const r = calc.rules.get(id);
      if (r === undefined) throw new Error(id);
      return r;
    };
    const axiom = (id: string, text: string): Proof => {
      const c = [...ruleCandidates(calc, rule(id), goal(text))][0];
      if (c === undefined) throw new Error(`${id} does not match ${text}`);
      return infer(calc, id, c.subst, []);
    };
    const mp = (a: Proof, ab: Proof, text: string): Proof => {
      const c = [...ruleCandidates(calc, rule('MP'), goal(text))][0];
      if (c === undefined) throw new Error('MP');
      const f = new Map(c.subst.f);
      const premise = a.conclusion;
      if (premise.fmt !== 'two') throw new Error('shape');
      f.set('A', premise.right[0] ?? (() => { throw new Error('empty'); })());
      return infer(calc, 'MP', { ...c.subst, f }, [a, ab]);
    };
    const s1 = axiom(
      'S',
      '⊢ (p ⊃ ((p ⊃ p) ⊃ p)) ⊃ ((p ⊃ (p ⊃ p)) ⊃ (p ⊃ p))',
    );
    const k1 = axiom('K', '⊢ p ⊃ ((p ⊃ p) ⊃ p)');
    const m1 = mp(k1, s1, '⊢ (p ⊃ (p ⊃ p)) ⊃ (p ⊃ p)');
    const k2 = axiom('K', '⊢ p ⊃ (p ⊃ p)');
    const m2 = mp(k2, m1, '⊢ p ⊃ p');
    expect(printSequent(m2.conclusion, calc.signature, 'unicode', calc.format.arrow)).toBe('⊢ p ⊃ p');
  });

  it('only allows `arrow` with the two-sided format and a valid glyph', () => {
    expect(rejects(`${HEAD}kind: logic\nid: x\nsequent: { format: two-sided, context: set, arrow: "=>>" }\n`)).toMatch(
      /arrow/,
    );
    expect(() =>
      reg.compileDoc({
        cqent: 1,
        kind: 'logic',
        id: 'bad-arrow',
        language: { connectives: ['neg'] },
        sequent: { format: 'one-sided', context: 'multiset', arrow: '⊢' },
      }),
    ).toThrow(DefinitionError);
  });

  it('writes a KLM-like arrow with ASCII input `|~`', () => {
    const klm = logicOf(
      `${HEAD}kind: logic\nid: klm-test\nlanguage: { connectives: [neg, and, or, imp] }\nsequent: { format: two-sided, context: sequence, min_left: 1, max_left: 1, min_right: 1, max_right: 1, arrow: "|∼" }\n`,
      'klm-test',
    );
    const sig = klm.calculus.signature;
    const s = parseSequent('p ∧ q |~ p', sig, 'sequence', '|∼');
    expect(s).toEqual(parseSequent('p ∧ q |∼ p', sig, 'sequence', '|∼'));
    expect(printSequent(s, sig, 'unicode', '|∼')).toBe('p ∧ q |∼ p');
    expect(printSequent(s, sig, 'ascii', '|∼')).toBe('p /\\ q |~ p');
    expect(formatViolation(s, klm.calculus.format)).toBeNull();
    expect(formatViolation(parseSequent('p, q |∼ p', sig, 'sequence', '|∼'), klm.calculus.format)).toMatch(
      /antecedent/,
    );
  });
});

// ------------------------------------------------------------------ search: false

describe('search: false', () => {
  const lkDoc = reg.logicDoc('lk');
  const andR = reg.ruleset('gentzen-2s').rules.find((r) => r.id === 'and_R');
  if (andR === undefined) throw new Error('gentzen-2s has no and_R');
  const quiet = reg.compileDoc({
    ...lkDoc,
    id: 'lk-quiet',
    equivalent_to: [],
    rules: [...(lkDoc.rules ?? []), { ...andR, search: false }],
  });
  const plain = reg.compileDoc({ ...lkDoc, id: 'lk-plain', equivalent_to: [] });
  const goalText = 'p, q ⇒ p ∧ q';

  it('keeps the rule for the verifier and the Constructor', () => {
    const rule = quiet.calculus.rules.get('and_R');
    expect(rule?.search).toBe(false);
    const goal = parseSequent(goalText, quiet.calculus.signature, 'multiset');
    const cands = [...ruleCandidates(quiet.calculus, rule as NonNullable<typeof rule>, goal)];
    const c = cands[0];
    if (c === undefined) throw new Error('and_R should match');
    expect(c.premises).toHaveLength(2);
  });

  it('is not used by the search', () => {
    expect(runCalc(plain, goalText).status).toBe('proved');
    expect(runCalc(quiet, goalText).status).not.toBe('proved');
  });

  it('migrates S^-, 3SK: the rules that the search never used now say so (results unchanged)', () => {
    for (const x of ['st', 'ts', 'lp', 'k3']) {
      const m = reg.logic(`s-minus-${x}`).calculus;
      expect(m.rules.get('LK_m')?.search).toBe(false);
      expect(m.rules.get('RK_m')?.search).toBe(false);
    }
    const sk3 = reg.logic('3sk').calculus;
    for (const id of ['cut_01', 'cut_0h', 'cut_h1']) expect(sk3.rules.get(id)?.search).toBe(false);
    expect(sk3.rules.get('id')?.search).toBeUndefined();
  });

  it('accepts only a boolean', () => {
    expect(
      rejects(
        `${HEAD}kind: ruleset\nid: r\nformat: two-sided\ncontext_compat: [set]\nrules:\n  - { id: R, role: axiom, search: nope, label: { unicode: R, latex: R }, conclusion: "p ⇒ p" }\n`,
      ),
    ).toMatch(/search/);
  });
});

// ------------------------------------------------------------------ semantics fixtures

const SK_OPS = `ops:
  neg: [2, 1, 0]
  and: [[0, 0, 0], [0, 1, 1], [0, 1, 2]]
  or: [[0, 1, 2], [1, 1, 2], [2, 2, 2]]
  imp: [[2, 2, 2], [1, 1, 2], [0, 1, 2]]`;

const LANG = 'language: { connectives: [neg, and, or, imp] }\nsequent: { format: two-sided, context: multiset }\ntags: [v11-test]';

const SEM = `${HEAD}kind: matrix
id: sk-atoms01
domain: ["0", "½", "1"]
constants: { top: 2, bot: 0, half: 1 }
${SK_OPS}
atom_values: ["0", "1"]
---
${HEAD}kind: matrix
id: sk-classes
domain: ["0", "½", "1"]
constants: { top: 2, bot: 0, half: 1 }
${SK_OPS}
atom_values:
  classes: [{ suffix: "_d", values: ["0", "1"] }]
---
${HEAD}kind: logic
id: sem-p
${LANG}
semantics: { kind: p_matrix, matrix: sk, premises: ["1"], conclusions: ["1", "½"] }
---
${HEAD}kind: logic
id: sem-st
${LANG}
semantics: { kind: standard, matrix: sk, standard: { prem: { values: ["1"] }, conc: { values: ["1", "½"] } } }
---
${HEAD}kind: logic
id: sem-q
${LANG}
semantics: { kind: q_matrix, matrix: sk, rejected: ["0"], accepted: ["1"] }
---
${HEAD}kind: logic
id: sem-ts
${LANG}
semantics: { kind: standard, matrix: sk, standard: { prem: { values: ["½", "1"] }, conc: { values: ["1"] } } }
---
${HEAD}kind: logic
id: sem-atoms
${LANG}
semantics: { kind: standard, matrix: sk-atoms01, standard: { prem: { values: ["1"] }, conc: { values: ["1"] } } }
---
${HEAD}kind: logic
id: sem-classes
${LANG}
semantics: { kind: standard, matrix: sk-classes, standard: { prem: { values: ["1"] }, conc: { values: ["1"] } } }
---
${HEAD}kind: logic
id: sem-sound
${LANG}
semantics:
  kind: standard
  matrix: sk
  standard: { prem: { values: ["1"] }, conc: { values: ["1"] } }
  sound_only: true
  semantic_source: { ref: dC74, where: "Thm. 2" }
`;

const sem = withExtra(SEM);
const seq = (id: string, t: string): Sequent => {
  const l = sem.logic(id);
  return parseSequent(t, l.calculus.signature, l.calculus.format.ctx);
};
const valid = (id: string, t: string): boolean => {
  const l = sem.logic(id);
  if (l.sem === undefined) throw new Error(`${id} has no semantics`);
  return checkSequent0(l.sem, seq(id, t)).valid;
};

const SAMPLE = [
  'p ⇒ p',
  'p, ¬p ⇒ q',
  '⇒ p ∨ ¬p',
  'p ∧ ¬p ⇒',
  'p ⇒ q ⊃ p',
  'p, p ⊃ q ⇒ q',
  '⇒ p ⊃ p',
  'p ∨ q ⇒ q ∨ p',
  '¬¬p ⇒ p',
  'p ⇒ ¬¬p',
];

describe('p_matrix and q_matrix shortcuts (D18)', () => {
  it('p_matrix is the pair of standards of `standard`', () => {
    for (const t of SAMPLE) expect(valid('sem-p', t), t).toBe(valid('sem-st', t));
    expect(sem.logic('sem-p').sem?.std).toMatchObject({ kind: 'pair' });
  });

  it('q_matrix: premises are the values that are not rejected', () => {
    for (const t of SAMPLE) expect(valid('sem-q', t), t).toBe(valid('sem-ts', t));
    expect(valid('sem-q', 'p ⇒ p')).toBe(false); // TS has no valid inference: p = ½
  });

  it('rejects a value both rejected and accepted, and an unknown value', () => {
    const doc = (s: string): LogicDoc =>
      parseDefinitions(`${HEAD}kind: logic\nid: x\n${LANG}\nsemantics: ${s}\n`)[0] as LogicDoc;
    expect(() => reg.compileDoc(doc('{ kind: q_matrix, matrix: sk, rejected: ["0"], accepted: ["0"] }'))).toThrow(
      /both rejected and accepted/,
    );
    expect(() => reg.compileDoc(doc('{ kind: p_matrix, matrix: sk, premises: ["7"], conclusions: ["1"] }'))).toThrow(
      DefinitionError,
    );
    expect(rejects(`${HEAD}kind: logic\nid: x\nsemantics: { kind: p_matrix, matrix: sk }\n`)).toMatch(/premises/);
    expect(rejects(`${HEAD}kind: logic\nid: x\nsemantics: { kind: q_matrix, matrix: sk, rejected: ["0"] }\n`)).toMatch(
      /accepted/,
    );
  });
});

describe('atom_values', () => {
  it('restricts the values of every atom of a matrix', () => {
    // with two-valued atoms the excluded middle holds in strong Kleene
    expect(valid('sem-atoms', '⇒ p ∨ ¬p')).toBe(true);
    expect(valid('sem-st', '⇒ p ∨ ¬p')).toBe(true); // conclusions {1, ½} accept ½
    expect(valid('sem-atoms', 'p ⇒ q ⊃ p')).toBe(true);
    const l = sem.logic('sem-atoms');
    expect(l.sem && checkSequent0(l.sem, seq('sem-atoms', 'p ⇒ q'))).toMatchObject({ valid: false });
  });

  it('restricts atoms by class (suffix or prefix of the name)', () => {
    expect(valid('sem-classes', '⇒ p_d ∨ ¬p_d')).toBe(true);
    expect(valid('sem-classes', '⇒ p ∨ ¬p')).toBe(false);
    expect(valid('sem-classes', '⇒ p_d ∨ ¬p_d, p')).toBe(true);
  });

  it('is checked: an unknown value, an empty list and a class without lexeme are rejected', () => {
    const bad = (atomValues: string): void => {
      const text = `${HEAD}kind: matrix\nid: m\ndomain: ["0", "1"]\nops: { neg: [1, 0] }\natom_values: ${atomValues}\n`;
      const [d] = parseDefinitions(text);
      expect(() => registryFromTexts({ 'm.yaml': text }).matrix('m')).toThrow(DefinitionError);
      expect(d?.kind).toBe('matrix');
    };
    bad('["2"]');
    bad('{ classes: [{ prefix: "x", values: ["7"] }] }');
    expect(rejects(`${HEAD}kind: matrix\nid: m\ndomain: ["0", "1"]\nops: {}\natom_values: []\n`)).toMatch(
      /atom_values/,
    );
    expect(
      rejects(`${HEAD}kind: matrix\nid: m\ndomain: ["0", "1"]\nops: {}\natom_values: { classes: [{ values: ["0"] }] }\n`),
    ).toMatch(/atom_values/);
  });
});

describe('sound_only and semantic_source on a standard semantics (V19)', () => {
  const l = sem.logic('sem-sound');
  const obj = (t: string): Sequent => seq('sem-sound', t);

  it('are carried to the semantic logic', () => {
    expect(l.sem?.soundOnly).toBe(true);
    expect(l.sem?.semanticSource).toEqual({ ref: 'dC74', where: 'Thm. 2' });
    expect(sem.logic('sem-st').sem?.soundOnly).toBeUndefined();
  });

  it('a sound-only semantics never says «valid»: the table only lists its refutations', () => {
    const rows = (t: string) => whereValid(sem, obj(t), { tags: ['v11-test'] }).filter((r) => r.logicId === 'sem-sound' && r.kind === 'semantic');
    expect(rows('p ⇒ p')).toEqual([]);
    const refuted = rows('p ⇒ q');
    expect(refuted).toHaveLength(1);
    expect(refuted[0]?.outcome).toMatchObject({ valid: false });
    // a semantics that is not sound-only does list the valid answer
    const other = whereValid(sem, obj('p ⇒ p'), { tags: ['v11-test'] }).filter((r) => r.logicId === 'sem-st' && r.kind === 'semantic');
    expect(other[0]?.outcome).toMatchObject({ valid: true });
  });

  it('rejects sound_only together with exact', () => {
    const doc = parseDefinitions(
      `${HEAD}kind: logic\nid: x\n${LANG}\nsemantics: { kind: standard, matrix: sk, standard: { prem: { values: ["1"] }, conc: { values: ["1"] } }, sound_only: true, exact: true }\n`,
    )[0] as LogicDoc;
    expect(() => reg.compileDoc(doc)).toThrow(/incompatible/);
  });
});

// ------------------------------------------------------------------ kind: fold

const L3LANG =
  'language: { connectives: [neg, imp, tensor, par], constants: [one, bot] }\nsequent: { format: two-sided, context: multiset }\ntags: [v11-test]';
const L3FOLD =
  'matrix: l3, left_fold: tensor, right_fold: par, imp: imp, empty_left: one, empty_right: bot, designated: ["1"]';

const FOLD = `${HEAD}kind: logic
id: fold-exact
${L3LANG}
semantics:
  kind: fold
  ${L3FOLD.replace(/, /g, '\n  ').replace(/(\w+): /g, '$1: ')}
  exact: true
  semantic_source: { ref: TB25, where: "Def. 5.3.1" }
---
${HEAD}kind: logic
id: fold-sound
${L3LANG}
semantics:
  kind: fold
  ${L3FOLD.replace(/, /g, '\n  ')}
  sound_only: true
---
${HEAD}kind: logic
id: fold-alias
${L3LANG}
semantics:
  kind: fold-reading
  ${L3FOLD.replace(/, /g, '\n  ')}
  sound_only: true
---
${HEAD}kind: logic
id: fold-cond
language: { connectives: [neg, and, or] }
sequent: { format: two-sided, context: multiset }
tags: [v11-test]
semantics:
  kind: fold
  matrix: sk
  items: { right: "¬A" }
  fold: and
  empty: top
  conditions: [{ if: ["1"], then: ["0"] }]
  exact: true
  semantic_source: { ref: PD23, where: "Def. 2.2.3 (K3 as S/S)" }
---
${HEAD}kind: logic
id: k3-ref
language: { connectives: [neg, and, or] }
sequent: { format: two-sided, context: multiset }
semantics: { kind: standard, matrix: sk, standard: { prem: { values: ["1"] }, conc: { values: ["1"] } } }
`;

describe('kind: fold (V20)', () => {
  const r = withExtra(FOLD);
  const fold = (id: string) => {
    const f = r.logic(id).fold;
    if (f === undefined) throw new Error(`${id} has no fold`);
    return f;
  };
  const goal = (id: string, t: string): Sequent =>
    parseSequent(t, r.logic(id).calculus.signature, 'multiset');

  it('fold-reading is an alias of the sound-only implication reading', () => {
    expect(fold('fold-alias')).toMatchObject({ soundOnly: true, imp: 'imp', leftFold: 'tensor' });
    for (const t of ['p ⇒ p', 'p ⇒ q', 'p ⇒ p ⊗ p', 'p, p ⇒ p', 'p ⇒ p ⅋ p']) {
      expect(refuteByFold(fold('fold-alias'), goal('fold-alias', t)).refuted, t).toBe(
        refuteByFold(fold('fold-sound'), goal('fold-sound', t)).refuted,
      );
    }
  });

  it('an exact fold decides validity (Lukasiewicz: p ⇒ p ⊗ p fails at ½)', () => {
    const f = fold('fold-exact');
    expect(f).toMatchObject({ soundOnly: false, semanticSource: { ref: 'TB25', where: 'Def. 5.3.1' } });
    expect(refuteByFold(f, goal('fold-exact', 'p ⇒ p')).refuted).toBe(false);
    expect(refuteByFold(f, goal('fold-exact', 'p ⇒ p ⅋ p')).refuted).toBe(false);
    const bad = refuteByFold(f, goal('fold-exact', 'p ⇒ p ⊗ p'));
    expect(bad).toMatchObject({ refuted: true });
    if (bad.refuted) expect(bad.v.get('p')).toBe(1); // index of ½
  });

  it('the table: an exact fold answers «valid» by its cited definition, a sound-only one stays silent', () => {
    const rows = (id: string, t: string) =>
      whereValid(r, goal(id, t), { tags: ['v11-test'] }).filter((x) => x.logicId === id && x.kind === 'semantic');
    const ok = rows('fold-exact', 'p ⇒ p');
    expect(ok).toHaveLength(1);
    expect(ok[0]?.outcome).toMatchObject({ valid: true, method: { theorem: { ref: 'TB25' } } });
    expect(rows('fold-sound', 'p ⇒ p')).toEqual([]);
    expect(rows('fold-exact', 'p ⇒ p ⊗ p')[0]?.outcome).toMatchObject({ valid: false });
    expect(rows('fold-sound', 'p ⇒ p ⊗ p')[0]?.outcome).toMatchObject({ valid: false });
  });

  it('items, a single fold operator and if/then conditions reproduce K3 (S/S)', () => {
    const f = fold('fold-cond');
    expect(f.conditions).toHaveLength(1);
    const k3 = r.logic('k3-ref').sem;
    if (k3 === undefined) throw new Error('k3-ref');
    for (const t of [
      'p ⇒ p',
      'p, ¬p ⇒ q',
      '⇒ p ∨ ¬p',
      'p ∧ ¬p ⇒',
      'p ∨ q ⇒ q ∨ p',
      '¬¬p ⇒ p',
      'p ⇒ q',
      '⇒',
      'p ∧ q ⇒ p',
      'p ⇒ p ∧ q',
    ]) {
      const s = goal('fold-cond', t);
      expect(!refuteByFold(f, s).refuted, t).toBe(checkSequent0(k3, s).valid);
    }
  });

  it('is validated: the reading must be marked and an exact one must cite its source', () => {
    const base = `${HEAD}kind: logic\nid: x\n${L3LANG}\nsemantics:\n  kind: fold\n  ${L3FOLD.replace(/, /g, '\n  ')}\n`;
    expect(rejects(base)).toMatch(/semantics/);
    expect(rejects(`${base}  exact: true\n`)).toMatch(/semantic_source/);
    expect(rejects(`${base}  exact: true\n  sound_only: true\n  semantic_source: { ref: A, where: b }\n`)).toMatch(
      /semantics/,
    );
    const noMarker = parseDefinitions(`${base}  sound_only: true\n`)[0] as LogicDoc;
    expect(() => reg.compileDoc(noMarker)).not.toThrow();
    const both = parseDefinitions(`${base}  sound_only: true\n  conditions: [{ if: ["1"], then: ["1"] }]\n`)[0] as LogicDoc;
    expect(() => reg.compileDoc(both)).toThrow(/both 'imp' and 'conditions'/);
    const noImp = parseDefinitions(
      `${HEAD}kind: logic\nid: x\n${L3LANG}\nsemantics: { kind: fold, matrix: l3, fold: tensor, empty: one, designated: ["1"], sound_only: true }\n`,
    )[0] as LogicDoc;
    expect(() => reg.compileDoc(noImp)).toThrow(/imp/);
  });
});

// ------------------------------------------------------------------ rule_derivability and scope

const META = `${HEAD}kind: logic
id: meta-fields
language: { connectives: [neg] }
sequent: { format: two-sided, context: multiset }
rule_derivability:
  semlogic: kleene-mixed:st/st
  notion: global
  source: { ref: TB25, where: "Thm. 3.3.31" }
scope:
  es: "Solo el fragmento proposicional."
  en: "Propositional fragment only."
  fragment: true
  omitted: ["quantifiers"]
  missing_sources: ["Zardini 2014"]
`;

describe('rule_derivability (V31) and scope', () => {
  it('are compiled into the logic', () => {
    const l = logicOf(META, 'meta-fields');
    expect(l.ruleDerivability).toEqual({
      semlogic: 'kleene-mixed:st/st',
      notion: 'global',
      source: { ref: 'TB25', where: 'Thm. 3.3.31' },
    });
    expect(l.scope).toMatchObject({ fragment: true, omitted: ['quantifiers'], missing_sources: ['Zardini 2014'] });
    expect(reg.logic('lk').scope).toBeUndefined();
  });

  it('survive `extends` (maps merge, the child wins)', () => {
    const child = parseDefinitions(`${HEAD}kind: logic\nid: child\nextends: lk\nscope: { es: "a", en: "b", fragment: false }\n`)[0] as LogicDoc;
    expect(reg.compileDoc(child).scope).toEqual({ es: 'a', en: 'b', fragment: false });
  });

  it('are validated by the schema', () => {
    expect(rejects(`${HEAD}kind: logic\nid: x\nrule_derivability: { semlogic: s, notion: weird, source: { ref: a, where: b } }\n`)).toMatch(
      /notion/,
    );
    expect(rejects(`${HEAD}kind: logic\nid: x\nrule_derivability: { semlogic: s, notion: local }\n`)).toMatch(/source/);
    expect(rejects(`${HEAD}kind: logic\nid: x\nscope: { es: "a", fragment: true }\n`)).toMatch(/en/);
  });

  it('a fragment must say what it leaves out', () => {
    const doc = parseDefinitions(`${HEAD}kind: logic\nid: x\nlanguage: { connectives: [neg] }\nsequent: { format: two-sided, context: set }\nscope: { es: "a", en: "b", fragment: true }\n`)[0] as LogicDoc;
    expect(() => reg.compileDoc(doc)).toThrow(/omitted/);
  });
});

// ------------------------------------------------------------------ new connectives

describe('new connectives of the vocabulary', () => {
  const NEW = `${HEAD}kind: logic
id: all-new
language:
  connectives: [neg, imp, aimp, ext_t, ext_f, ext_and, ext_or, meaningful, meaningless, excl_neg, delta, nabla, cons, box, dia]
  display: { imp: "→" }
sequent: { format: two-sided, context: set }
`;
  const l = logicOf(NEW, 'all-new');
  const sig = l.calculus.signature;
  const SAMPLES = [
    'p → q',
    'p ⊃ q',
    '(p → q) ⊃ r',
    '□p → ◇q',
    '□◇p',
    'Ⓣp ⊓ Ⓕq',
    'Ⓣp ⊔ ∼q',
    'p↓ ⊔ q↑',
    '∼(p ⊓ q)',
    '△p → ▽q',
    '∘p ⊃ ¬p',
    '¬□¬p',
  ];

  it('are written and read in Unicode, ASCII and as words, with the aimp of [TB25]', () => {
    for (const t of SAMPLES) {
      const f = parseFormula(t, sig);
      for (const style of ['unicode', 'ascii'] as const) {
        const again = parseFormula(printFormula(f, sig, style), sig);
        expect(equalFormulas(f, again), `${style}: ${t}`).toBe(true);
      }
    }
    const word = parseFormula('box p -> dia q', sig);
    expect(equalFormulas(word, parseFormula('□p → ◇q', sig))).toBe(true);
    expect(equalFormulas(parseFormula('ext_t p ext_and ext_f q', sig), parseFormula('Ⓣp ⊓ Ⓕq', sig))).toBe(true);
    expect(equalFormulas(parseFormula('p^d', sig), parseFormula('p↓', sig))).toBe(true);
    expect(printFormula(parseFormula('p ⊃ q', sig), sig, 'unicode')).toBe('p ⊃ q');
    expect(parseFormula('p -> q', sig)).toMatchObject({ op: 'imp' }); // the multiplicative one
    expect(parseFormula('p ⊃ q', sig)).toMatchObject({ op: 'aimp' });
  });

  it('prints LaTeX that needs no extra package', () => {
    const f = parseFormula('□p → ◇q ⊃ ∘r', sig);
    const tex = printFormula(f, sig, 'latex');
    expect(tex).toContain('\\Box');
    expect(tex).toContain('\\Diamond');
    expect(tex).toContain('\\circ');
    expect(tex).toContain('\\supset');
    expect(tex).toContain('\\rightarrow');
  });

  it('imp and aimp need `display` to share the glyph ⊃: without it the signature is rejected', () => {
    const doc = parseDefinitions(`${HEAD}kind: logic\nid: x\nlanguage: { connectives: [imp, aimp] }\nsequent: { format: two-sided, context: set }\n`)[0] as LogicDoc;
    expect(() => reg.compileDoc(doc)).toThrow(/Symbol '⊃'/);
  });
});
