// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// `rule_derivability.semlogic` has to name a logic with semantics (a registered one, or a member of a
// generated family): the compiler checks it and raises a DefinitionError (plan v1.1, anexo R2, P1.6).

import { describe, expect, it } from 'vitest';
import { DefinitionError } from '../../core/definitions/types';
import { readDefinitionTexts } from '../../loader/fs';
import { registryFromTexts } from '../../loader/load';

const HEAD = `# SPDX-License-Identifier: GPL-3.0-or-later
# Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors
cqent: 1
`;

const BASE = readDefinitionTexts('logics');

const logicWith = (id: string, semlogic: string): string => `${HEAD}kind: logic
id: ${id}
extends: lk-c-e
rule_derivability:
  semlogic: ${semlogic}
  notion: local
  source: { ref: TB25, where: "synthetic" }
`;

const compile = (id: string, semlogic: string) =>
  registryFromTexts({ ...BASE, 'synthetic.yaml': logicWith(id, semlogic) }).logic(id);

describe('rule_derivability.semlogic is checked against the registry', () => {
  it('a registered logic with semantics is accepted', () => {
    expect(compile('rd-ok', 'st-lk').ruleDerivability?.semlogic).toBe('st-lk');
    expect(compile('rd-ok2', 'ts-lk').ruleDerivability?.notion).toBe('local');
  });

  it('a member of a generated family is accepted', () => {
    expect(compile('rd-fam', 'kleene-basic:st').ruleDerivability?.semlogic).toBe('kleene-basic:st');
  });

  it('an unknown id is a DefinitionError that names it', () => {
    expect(() => compile('rd-bad', 'no-such-logic')).toThrow(DefinitionError);
    expect(() => compile('rd-bad', 'no-such-logic')).toThrow(/no-such-logic/);
  });

  it('a registered logic without semantics is a DefinitionError', () => {
    // a calculus of Hilbert style has no semantics of its own
    expect(registryFromTexts(BASE).logic('lhj').sem).toBeUndefined();
    expect(() => compile('rd-nosem', 'lhj')).toThrow(DefinitionError);
    // nor does a fold reading give a `SemLogic`: the theorems cite standards
    expect(() => compile('rd-fold', 'll')).toThrow(DefinitionError);
  });

  it('every rule_derivability of the shipped logics names an existing semantic logic', () => {
    const reg = registryFromTexts(BASE);
    const declared = reg
      .logicIds()
      .map((id) => reg.logic(id))
      .filter((l) => l.ruleDerivability !== undefined);
    expect(declared.length).toBeGreaterThan(0);
    for (const l of declared) {
      expect(reg.hasSemLogic(l.ruleDerivability?.semlogic ?? ''), l.id).toBe(true);
    }
  });
});
