// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// One proof per format added after v1 (bunches, display, hypersequents, modal, quantifiers with a
// variable of their own, KLM `|∼`), shared by the tests of the exporters (LaTeX and JSON). Every
// step is replayed by the kernel.

import type { Proof } from '../../core/kernel';
import { deriveFromHypotheses } from '../../core/search/hyp';
import { parseSequent } from '../../core/sequents/parse';
import { d, expectBunchProof, id } from './bunch-derive';
import { displayKit } from './display';
import { hyperStepper } from './hyper';
import { reg, run } from './registry';

function proved(logic: string, text: string): Proof {
  const r = run(logic, text);
  if (r.status !== 'proved') throw new Error(`${logic}: ${text} not proved`);
  return r.proof;
}

/** KLM P: `p ∨ q |∼ r` by Or from two hypotheses of the knowledge base. */
function klmFromBase(): Proof {
  const c = reg.logic('klm-p').calculus;
  const read = (t: string) => parseSequent(t, c.signature, c.format.ctx, c.format.arrow);
  const r = deriveFromHypotheses(c, ['p |∼ r', 'q |∼ r'].map(read), read('p ∨ q |∼ r'), {
    maxDepth: 6,
    contractionBudget: 1,
  });
  if (r.status !== 'proved') throw new Error('klm-p: not derived from the base');
  return r.proof;
}

/** DL{r} proves the assertion of modus ponens [Bel82 p. 398]: `I`, `∘` and `*`. */
function displayAssertion(): Proof {
  const k = displayKit('dl-r');
  const s1 = k.by('imp_L', 'p ⊃ q ⇒ p* ∘ q', k.by('id', 'p ⇒ p'), k.by('id', 'q ⇒ q'));
  const s2 = k.by('Ip', 'I ∘ (p ⊃ q) ⇒ p* ∘ q', s1);
  const s3 = k.to(s2, '(I ∘ (p ⊃ q)) ∘ p ⇒ q');
  const s4 = k.by('C', '(I ∘ p) ∘ (p ⊃ q) ⇒ q', s3);
  const s5 = k.by('imp_R', 'I ∘ p ⇒ (p ⊃ q) ⊃ q', s4);
  return k.by('imp_R', 'I ⇒ p ⊃ ((p ⊃ q) ⊃ q)', s5);
}

/** LLuk3': two components [Pao02 p. 125], the step Mx followed by EC. */
function hypersequent(): Proof {
  const st = hyperStepper('hyper-lluk3');
  const a = st('id', 'p ⇒ p', [], []);
  const mx = st('Mx', '⇒ p ‖ ⇒ p ‖ p, p ⇒', ['p ⇒ p', 'p ⇒ p'], [a, a]);
  return st('EC', '⇒ p ‖ p, p ⇒', ['⇒ p ‖ ⇒ p ‖ p, p ⇒'], [mx]);
}

export const exportSamples: readonly [string, () => Proof][] = [
  ['bunches (bn-bsub, `;`)', () => expectBunchProof('bn-bsub', d('imp_E', '(p → q) ; p ⇒ q', id('p → q ⇒ p → q'), id('p ⇒ p')))],
  [
    'bunches with a context and `,` (bn-l, fuse)',
    () =>
      expectBunchProof(
        'bn-l',
        d('fuse_E', 'p ∘ q ⇒ p ∘ q', id('p ∘ q ⇒ p ∘ q'), d('fuse_I', 'p ; q ⇒ p ∘ q', id('p ⇒ p'), id('q ⇒ q'))),
      ),
  ],
  ['display (dl-r: I, ∘, *)', displayAssertion],
  ['hypersequent (hyper-lluk3, ‖)', hypersequent],
  ['modal (modal-k, □)', () => proved('modal-k', '□(p ⊃ q), □p ⇒ □q')],
  ['quantifiers with a fresh variable (fo-g3c, y′)', () => proved('fo-g3c', '∀x P(x) ⇒ ∀y P(y)')],
  ['quantifiers, instances (fo-g3c)', () => proved('fo-g3c', '∀x P(x) ⇒ ∃x P(x)')],
  ['KLM |∼ from a base (klm-p)', klmFromBase],
  ['atoms with primes and subscripts', () => proved('lk', "p' ⇒ p', q_1")],
];
