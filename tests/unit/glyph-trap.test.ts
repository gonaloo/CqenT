// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The glyph trap (plan v1.1, anexo R2, punto 3): the patterns of a ruleset are read with the glyphs of
// connectives.yaml, never with the `display` of the logic that includes it; the rules of the logic itself
// are read with its own signature. An operational rule has to mention the connective it names.

import { describe, expect, it } from 'vitest';
import { DefinitionError } from '../../core/definitions/types';
import type { CompiledLogic } from '../../core/definitions/types';
import type { SequentPat } from '../../core/rules/types';
import { readDefinitionTexts } from '../../loader/fs';
import { registryFromTexts } from '../../loader/load';

const HEAD = `# SPDX-License-Identifier: GPL-3.0-or-later
# Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors
cqent: 1
`;

const BASE = readDefinitionTexts('logics');

function compile(yaml: string, id: string): CompiledLogic {
  return registryFromTexts({ ...BASE, 'synthetic.yaml': yaml }).logic(id);
}

/** Root connectives of the formulas on the right-hand side of a two-sided conclusion. */
function rightRoots(c: SequentPat): string[] {
  if (c.fmt !== 'two') throw new Error('expected a two-sided pattern');
  return c.right.flatMap((i) => (i.kind === 'one' && i.pat.kind === 'app' ? [i.pat.op] : []));
}

const RULESET = `${HEAD}kind: ruleset
id: synth-rs
format: two-sided
context_compat: [multiset]
rules:
  - { id: imp_R, connective: imp, role: operational, invertible: true, label: { unicode: "⊃R", latex: "\\\\supset R" },
      premises: ["A, Γ ⇒ B, Δ"], conclusion: "Γ ⇒ A ⊃ B, Δ" }
  - { id: imp_L, connective: imp, role: operational, label: { unicode: "→L", latex: "\\\\to L" },
      premises: ["Γ ⇒ A, Δ", "B, Π ⇒ Σ"], conclusion: "A → B, Γ, Π ⇒ Δ, Σ" }
`;

const LOGIC = (extra: string, display = '{ imp: "→" }'): string => `---
${HEAD}kind: logic
id: synth
language:
  connectives: [and, imp, aimp]
  display: ${display}
sequent: { format: two-sided, context: multiset }
include: [synth-rs]
${extra}`;

describe('glyph trap: rulesets are read with the canonical vocabulary', () => {
  it('a ruleset that writes imp as ⊃ keeps meaning imp in a logic with display and aimp', () => {
    const l = compile(
      RULESET +
        LOGIC(`rules:
  - { id: aimp_R, connective: aimp, role: operational, label: { unicode: "R⊃", latex: "R\\\\supset" },
      premises: ["A, Γ ⇒ B, Δ"], conclusion: "Γ ⇒ A ⊃ B, Δ" }
`),
      'synth',
    );
    const rules = l.calculus.rules;
    expect(rightRoots(rules.get('imp_R')!.conclusion)).toEqual(['imp']);
    // the own rule is read with the logic's signature, where ⊃ is the additive conditional
    expect(rightRoots(rules.get('aimp_R')!.conclusion)).toEqual(['aimp']);
    // the logic displays imp as → and aimp as ⊃
    expect(l.calculus.signature.connectives.get('imp')?.unicode).toBe('→');
    expect(l.calculus.signature.connectives.get('aimp')?.unicode).toBe('⊃');
    // the glyphs of the ruleset that only exist through the logic's display are still imp (alias → of the vocabulary)
    expect(rules.get('imp_L')?.premises).toHaveLength(2);
  });

  it('own rules of the logic are read with the logic display', () => {
    const l = compile(
      RULESET +
        LOGIC(`rules:
  - { id: own, connective: imp, role: operational, label: { unicode: "own", latex: "own" },
      premises: ["A, Γ ⇒ B, Δ"], conclusion: "Γ ⇒ A → B, Δ" }
`),
      'synth',
    );
    expect(rightRoots(l.calculus.rules.get('own')!.conclusion)).toEqual(['imp']);
  });

  it('without display nothing changes: ⊃ and → are both imp', () => {
    const l = compile(
      RULESET.replace('id: synth-rs', 'id: synth-rs') +
        `---
${HEAD}kind: logic
id: synth
language: { connectives: [and, imp] }
sequent: { format: two-sided, context: multiset }
include: [synth-rs]
`,
      'synth',
    );
    expect(rightRoots(l.calculus.rules.get('imp_R')!.conclusion)).toEqual(['imp']);
  });

  it('a ruleset rule about aimp cannot be written: ⊃ is imp there, and the rule is rejected', () => {
    const bad = `${HEAD}kind: ruleset
id: synth-rs
format: two-sided
context_compat: [multiset]
rules:
  - { id: aimp_R, connective: aimp, role: operational, label: { unicode: "R⊃", latex: "R\\\\supset" },
      premises: ["A, Γ ⇒ B, Δ"], conclusion: "Γ ⇒ A ⊃ B, Δ" }
`;
    expect(() => compile(bad + LOGIC(''), 'synth')).toThrow(DefinitionError);
    expect(() => compile(bad + LOGIC(''), 'synth')).toThrow(/aimp/);
  });

  it('an operational rule must mention the connective it names', () => {
    const bad = `${HEAD}kind: ruleset
id: synth-rs
format: two-sided
context_compat: [multiset]
rules:
  - { id: or_R, connective: or, role: operational, label: { unicode: "∨R", latex: "\\\\vee R" },
      premises: ["Γ ⇒ A, Δ"], conclusion: "Γ ⇒ A ∧ B, Δ" }
`;
    const logic = `---
${HEAD}kind: logic
id: synth
language: { connectives: [and, or] }
sequent: { format: two-sided, context: multiset }
include: [synth-rs]
`;
    expect(() => compile(bad + logic, 'synth')).toThrow(/never mention/);
  });

  it('a sequent rule must have its connective as principal connective somewhere (anexo R4.1)', () => {
    const rs = (conn: string, concl: string, prem: string): string => `${HEAD}kind: ruleset
id: synth-rs
format: two-sided
context_compat: [multiset]
rules:
  - { id: r, connective: ${conn}, role: operational, label: { unicode: "r", latex: "r" },
      premises: ["${prem}"], conclusion: "${concl}" }
`;
    const logic = `---
${HEAD}kind: logic
id: synth
language: { connectives: [and, imp] }
sequent: { format: two-sided, context: multiset }
include: [synth-rs]
`;
    // and only nested under imp, with contexts: rejected
    expect(() => compile(rs('and', 'Γ ⇒ (A ∧ B) ⊃ C, Δ', 'A, Γ ⇒ C, Δ') + logic, 'synth')).toThrow(
      DefinitionError,
    );
    expect(() => compile(rs('and', 'Γ ⇒ (A ∧ B) ⊃ C, Δ', 'A, Γ ⇒ C, Δ') + logic, 'synth')).toThrow(
      /principal/,
    );
    // principal in a premise (an elimination): accepted
    expect(
      compile(rs('and', 'Γ ⇒ A, Δ', 'Γ ⇒ A ∧ B, Δ') + logic, 'synth').calculus.rules.has('r'),
    ).toBe(true);
  });

  it('a rule of theorems may name a connective that is not the root of its conclusion', () => {
    const ok = `${HEAD}kind: ruleset
id: synth-rs
format: two-sided
context_compat: [multiset]
rules:
  - { id: fuse_I, connective: fuse, role: operational, label: { unicode: "∘I", latex: "\\\\circ I" },
      premises: ["⊢ A ⊃ (B ⊃ C)"], conclusion: "⊢ (A • B) ⊃ C" }
`;
    const logic = `---
${HEAD}kind: logic
id: synth
language: { connectives: [imp, fuse], display: { fuse: "∘" } }
sequent: { format: two-sided, context: multiset, max_left: 0, min_right: 1, max_right: 1, arrow: "⊢" }
include: [synth-rs]
`;
    expect(compile(ok + logic, 'synth').calculus.rules.has('fuse_I')).toBe(true);
  });
});

describe('search: true', () => {
  const logic = (rule: string): string => `${HEAD}kind: logic
id: synth
language: { connectives: [and] }
sequent: { format: two-sided, context: multiset }
rules:
  - ${rule}
`;
  it('is accepted on a structural rule without slot', () => {
    const l = compile(
      logic(
        `{ id: BW, role: structural, search: true, structural: { kind: other }, label: { unicode: "BW", latex: "BW" }, premises: ["Γ ⇒ Δ"], conclusion: "A, Γ ⇒ Δ, A" }`,
      ),
      'synth',
    );
    expect(l.calculus.rules.get('BW')?.search).toBe(true);
  });
  it('is rejected on an operational rule or on a structural rule with a slot', () => {
    expect(() =>
      compile(
        logic(
          `{ id: R, role: operational, search: true, label: { unicode: "R", latex: "R" }, premises: ["Γ ⇒ Δ"], conclusion: "Γ ⇒ Δ" }`,
        ),
        'synth',
      ),
    ).toThrow(/search: true/);
    expect(() =>
      compile(
        logic(
          `{ id: W, role: structural, search: true, structural: { kind: weakening, slot: left }, label: { unicode: "W", latex: "W" }, premises: ["Γ ⇒ Δ"], conclusion: "A, Γ ⇒ Δ" }`,
        ),
        'synth',
      ),
    ).toThrow(/search: true/);
  });
});
