// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Helpers of the display tests (P5.3b). Proofs are built by hand and every step goes through the
// kernel (`infer`): `by` finds the substitution of a rule from the conclusion, and `to` moves a
// proved sequent to another one by display postulates (a breadth-first search over the rules
// `dpN:i>j`, run backwards from the target). Nothing here creates a `Proof` directly.

import { assume, infer } from '../../core/kernel';
import type { Proof } from '../../core/kernel';
import { ruleCandidates } from '../../core/rules/match';
import type { Calculus, Subst } from '../../core/rules/types';
import { equalSequent, sequentKey } from '../../core/sequents/equal';
import { parseSequent } from '../../core/sequents/parse';
import type { Sequent } from '../../core/sequents/types';
import type { CompiledLogic } from '../../core/definitions/types';
import type { Formula } from '../../core/syntax/formula';
import { parseFormula } from '../../core/syntax/parse';
import { printFormula } from '../../core/syntax/print';
import { reg } from './registry';

export type DisplayKit = {
  readonly logic: CompiledLogic;
  readonly calc: Calculus;
  /** Parse a struct sequent with the signature of the logic. */
  readonly S: (text: string) => Sequent;
  /** A hypothesis (never part of a closed proof). */
  readonly hyp: (text: string) => Proof;
  /**
   * Apply rule `ruleId` (or the display rule `ruleId:i>j`) with the given conclusion and proofs of
   * its premises, in order. The substitution is found by matching the conclusion.
   */
  readonly by: (ruleId: string, conclusion: string, ...premises: Proof[]) => Proof;
  /** Move a proof to a display-equivalent sequent (throws when none is found within `depth`). */
  readonly to: (proof: Proof, target: string, depth?: number) => Proof;
  /** Cut on the formula `A` (text): `X ⇒ A`, `A ⇒ Y` give `X ⇒ Y`. */
  readonly cut: (conclusion: string, A: string, left: Proof, right: Proof) => Proof;
  /** Every sequent display-equivalent to `text` within `depth` steps (the relation is symmetric). */
  readonly equivalents: (text: string, depth?: number) => Sequent[];
  /** Can `to` get from `from` to `target`? (no proof needed) */
  readonly displayEquivalent: (from: string, target: string, depth?: number) => boolean;
};

type Edge = { readonly rule: string; readonly subst: Subst; readonly from: Sequent };

export function displayKit(id: string): DisplayKit {
  const logic = reg.logic(id);
  const calc = logic.calculus;
  const S = (text: string): Sequent =>
    parseSequent(text, calc.signature, calc.format.ctx, undefined, { struct: true });
  const displayRules = [...calc.rules.values()].filter((r) => /^dp\d+[a-z]*:\d+>\d+$/.test(r.id));

  const by = (ruleId: string, conclusion: string, ...premises: Proof[]): Proof => {
    const goal = S(conclusion);
    const ids = calc.rules.has(ruleId)
      ? [ruleId]
      : [...calc.rules.keys()].filter((k) => k.startsWith(`${ruleId}:`));
    if (ids.length === 0) throw new Error(`no rule ${ruleId}`);
    for (const rid of ids) {
      const rule = calc.rules.get(rid);
      if (rule === undefined) continue;
      for (const cand of ruleCandidates(calc, rule, goal)) {
        if (cand.unbound.length > 0 || cand.premises.length !== premises.length) continue;
        if (cand.premises.every((q, i) => equalSequent(q, (premises[i] as Proof).conclusion))) {
          return infer(calc, rid, cand.subst, premises);
        }
      }
    }
    throw new Error(`no instance of ${ruleId} with conclusion ${conclusion} and those premises`);
  };

  /** Backward breadth-first search from `target` to `from` over the display rules. */
  const path = (from: Sequent, target: Sequent, depth: number): Edge[] | null => {
    const fromKey = sequentKey(from);
    const limit = sequentKey(from).length + sequentKey(target).length + 60;
    const seen = new Map<string, Edge | null>([[sequentKey(target), null]]);
    let frontier: Sequent[] = [target];
    for (let d = 0; d < depth; d++) {
      const next: Sequent[] = [];
      for (const cur of frontier) {
        for (const rule of displayRules) {
          for (const cand of ruleCandidates(calc, rule, cur)) {
            const prem = cand.premises[0];
            if (prem === undefined) continue;
            const k = sequentKey(prem);
            if (seen.has(k) || k.length > limit) continue;
            seen.set(k, { rule: rule.id, subst: cand.subst, from: cur });
            if (k === fromKey) {
              const out: Edge[] = [];
              let at: Sequent = prem;
              for (;;) {
                const e = seen.get(sequentKey(at));
                if (e === null || e === undefined) return out;
                out.push(e);
                at = e.from;
              }
            }
            next.push(prem);
          }
        }
      }
      frontier = next;
    }
    return null;
  };

  const to = (proof: Proof, target: string, depth = 8): Proof => {
    const goal = S(target);
    if (equalSequent(proof.conclusion, goal)) return proof;
    const edges = path(proof.conclusion, goal, depth);
    if (edges === null) throw new Error(`no display path to ${target}`);
    let p = proof;
    for (const e of edges) p = infer(calc, e.rule, e.subst, [p]);
    return p;
  };

  const cut = (conclusion: string, A: string, left: Proof, right: Proof): Proof => {
    const goal = S(conclusion);
    const rule = calc.rules.get('cut');
    if (rule === undefined) throw new Error('no cut');
    const formula = parseFormula(A, calc.signature);
    for (const cand of ruleCandidates(calc, rule, goal)) {
      const subst: Subst = { ...cand.subst, f: new Map([...cand.subst.f, ['A', formula]]) };
      try {
        return infer(calc, 'cut', subst, [left, right]);
      } catch {
        // try the next match
      }
    }
    throw new Error(`cut on ${A} does not give ${conclusion}`);
  };

  const equivalents = (text: string, depth = 5): Sequent[] => {
    const start = S(text);
    const limit = sequentKey(start).length + 60;
    const seen = new Map<string, Sequent>([[sequentKey(start), start]]);
    let frontier: Sequent[] = [start];
    for (let d = 0; d < depth; d++) {
      const next: Sequent[] = [];
      for (const cur of frontier) {
        for (const rule of displayRules) {
          for (const cand of ruleCandidates(calc, rule, cur)) {
            const prem = cand.premises[0];
            if (prem === undefined) continue;
            const k = sequentKey(prem);
            if (seen.has(k) || k.length > limit) continue;
            seen.set(k, prem);
            next.push(prem);
          }
        }
      }
      frontier = next;
    }
    return [...seen.values()];
  };

  return {
    logic,
    calc,
    S,
    hyp: (text) => assume(calc, S(text)),
    by,
    to,
    cut,
    equivalents,
    displayEquivalent: (from, target, depth = 8) => {
      const a = S(from);
      const b = S(target);
      return equalSequent(a, b) || path(a, b, depth) !== null;
    },
  };
}

/**
 * Generalised identity (DSP-04): a proof of `A ⇒ A` for an arbitrary formula, by induction on `A`,
 * with only the atomic identity and the connective rules of the calculus (no cut). `star` writes the
 * structural star of the logic (postfix in Belnap, prefix in Wansing); `commuteRight` adds the rule
 * (P)r that scheme A of Wansing needs for the implication. The biconditional is not
 * handled: its left rule as printed in Wan98 (Table II, p. 38) does not prove `A ≡ B ⇒ A ≡ B`.
 */
export function genericIdentity(
  kit: DisplayKit,
  f: Formula,
  star: (t: string) => string,
  commuteRight = false,
): Proof {
  const sig = kit.calc.signature;
  const txt = (g: Formula): string => `(${printFormula(g, sig, 'unicode')})`;
  const gen = (g: Formula): Proof => genericIdentity(kit, g, star, commuteRight);
  const { by, to } = kit;
  const unary = (g: Formula & { kind: 'app' }): Formula => {
    const a = g.args[0];
    if (a === undefined) throw new Error('arity');
    return a;
  };
  if (f.kind === 'atom') return by('id', `${txt(f)} ⇒ ${txt(f)}`);
  if (f.kind === 'const') {
    if (f.id === 'top') return by('top_L', '⊤ ⇒ ⊤', by('top_R', 'I ⇒ ⊤'));
    if (f.id === 'bot') return by('bot_R', '⊥ ⇒ ⊥', by('bot_L', '⊥ ⇒ I'));
    throw new Error(`constant ${f.id}`);
  }
  if (f.kind !== 'app') throw new Error(`formula kind ${f.kind}`);
  const t = txt(f);
  if (f.op === 'neg') {
    const a = unary(f);
    const s = to(gen(a), `${star(txt(a))} ⇒ ${star(txt(a))}`);
    return by('neg_R', `${t} ⇒ ${t}`, by('neg_L', `${t} ⇒ ${star(txt(a))}`, s));
  }
  if (f.op === 'box') {
    const a = unary(f);
    const s = by('box_L', `${t} ⇒ •${txt(a)}`, gen(a));
    return by('box_R', `${t} ⇒ ${t}`, to(s, `•${t} ⇒ ${txt(a)}`));
  }
  if (f.op === 'dia') {
    const a = unary(f);
    const s = by('dia_R', `*•*${txt(a)} ⇒ ${t}`, gen(a));
    return by('dia_L', `${t} ⇒ ${t}`, s);
  }
  if (f.op === 'dsp_pbox') {
    const a = unary(f);
    const s = by('pbox_L', `${t} ⇒ *•*${txt(a)}`, gen(a));
    return by('pbox_R', `${t} ⇒ ${t}`, s);
  }
  if (f.op === 'dsp_pdia') {
    const a = unary(f);
    const s = by('pdia_R', `•${txt(a)} ⇒ ${t}`, gen(a));
    return by('pdia_L', `${t} ⇒ ${t}`, to(s, `${txt(a)} ⇒ •${t}`));
  }
  const [a, b] = f.args;
  if (a === undefined || b === undefined) throw new Error('arity');
  const pa = gen(a);
  const pb = gen(b);
  if (f.op === 'and') {
    const s = by('and_R', `${txt(a)} ∘ ${txt(b)} ⇒ ${t}`, pa, pb);
    return by('and_L', `${t} ⇒ ${t}`, s);
  }
  if (f.op === 'or') {
    const s = by('or_L', `${t} ⇒ ${txt(a)} ∘ ${txt(b)}`, pa, pb);
    return by('or_R', `${t} ⇒ ${t}`, s);
  }
  if (f.op === 'imp') {
    const s0 = by('imp_L', `${t} ⇒ ${star(txt(a))} ∘ ${txt(b)}`, pa, pb);
    // scheme A (Wansing) does not commute the succedent: rule (P)r does it
    const s = commuteRight ? by('P_r', `${t} ⇒ ${txt(b)} ∘ ${star(txt(a))}`, s0) : s0;
    return by('imp_R', `${t} ⇒ ${t}`, to(s, `${t} ∘ ${txt(a)} ⇒ ${txt(b)}`));
  }
  throw new Error(`connective ${f.op}`);
}

/**
 * Bounded backward search (P5.3c): is `goal` derivable with at most `depth` rule applications on
 * any branch? It tries every rule of the calculus (display and reduction rules included, cut
 * excluded) whose premises are all fixed by the conclusion, and prunes sequents whose printed key
 * is longer than `limit` characters. A `false` only says "not found within `depth`"; it proves
 * nothing about derivability. Returns the number of sequents explored with the answer.
 */
export function boundedSearch(
  kit: DisplayKit,
  goal: string,
  depth: number,
  limit = 90,
): { readonly found: boolean; readonly explored: number } {
  const { calc } = kit;
  const rules = [...calc.rules.values()].filter((r) => r.structural?.kind !== 'cut');
  const memo = new Map<string, boolean>();
  let explored = 0;
  const prove = (s: Sequent, d: number): boolean => {
    if (d <= 0) return false;
    const key = `${sequentKey(s)}#${d}`;
    const hit = memo.get(key);
    if (hit !== undefined) return hit;
    memo.set(key, false); // a cycle at the same depth cannot help
    explored++;
    let ok = false;
    for (const rule of rules) {
      for (const cand of ruleCandidates(calc, rule, s)) {
        if (cand.unbound.length > 0) continue;
        if (cand.premises.length === 0) {
          ok = true;
          break;
        }
        if (cand.premises.some((q) => sequentKey(q).length > limit)) continue;
        if (cand.premises.every((q) => prove(q, d - 1))) {
          ok = true;
          break;
        }
      }
      if (ok) break;
    }
    memo.set(key, ok);
    return ok;
  };
  const found = prove(kit.S(goal), depth);
  return { found, explored };
}
// ------------------------------------------------------------------ Wansing, chapter 11 (P5.3c)

/** A hand proof with the sequent it must prove (the facts and the derived tests share them). */
export type Hand = { readonly goal: string; readonly proof: Proof };

/** Every node of a proof tree (the proof itself and the proofs of its premises, recursively). */
export function proofNodes(p: Proof, out: Proof[] = []): Proof[] {
  out.push(p);
  p.premises.forEach((q) => proofNodes(q, out));
  return out;
}

/** Theorems of DL3 (Wan98 ch. 11, p. 180), cut-free; `∘ᵢ` is the intensional composition. */
export function dl3Hand(k: DisplayKit): Record<string, Hand> {
  const idp = k.by('id', 'p ⇒ p');
  const idq = k.by('id', 'q ⇒ q');
  const idr = k.by('id', 'r ⇒ r');
  const hand = (goal: string, proof: Proof): Hand => ({ goal, proof });
  // I1: p ⊃ (q ⊃ p)
  const i1 = k.by(
    'imp_R',
    'I ⇒ p ⊃ (q ⊃ p)',
    k.by('Ip_lli', 'I ∘ᵢ p ⇒ q ⊃ p', k.by('imp_R', 'p ⇒ q ⊃ p', k.by('M_lri', 'p ∘ᵢ q ⇒ p', idp))),
  );
  // I2: (p ⊃ q) ⊃ ((q ⊃ r) ⊃ (p ⊃ r))
  const a1 = k.by('imp_L', 'q ⊃ r ⇒ *q ∘ᵢ r', idq, idr);
  const a2 = k.to(a1, 'q ⇒ r ∘ᵢ *(q ⊃ r)');
  const a3 = k.by('imp_L', 'p ⊃ q ⇒ *p ∘ᵢ (r ∘ᵢ *(q ⊃ r))', idp, a2);
  const a4 = k.to(a3, '(p ∘ᵢ (p ⊃ q)) ∘ᵢ (q ⊃ r) ⇒ r');
  const a5 = k.by('A_l_mi', 'p ∘ᵢ ((p ⊃ q) ∘ᵢ (q ⊃ r)) ⇒ r', a4);
  const a6 = k.by('P_li', '((p ⊃ q) ∘ᵢ (q ⊃ r)) ∘ᵢ p ⇒ r', a5);
  const a7 = k.by('imp_R', '(p ⊃ q) ∘ᵢ (q ⊃ r) ⇒ p ⊃ r', a6);
  const a8 = k.by('imp_R', 'p ⊃ q ⇒ (q ⊃ r) ⊃ (p ⊃ r)', a7);
  const a9 = k.by('Ip_lli', 'I ∘ᵢ (p ⊃ q) ⇒ (q ⊃ r) ⊃ (p ⊃ r)', a8);
  const i2 = k.by('imp_R', 'I ⇒ (p ⊃ q) ⊃ ((q ⊃ r) ⊃ (p ⊃ r))', a9);
  // contraposition: (¬p ⊃ ¬q) ⊃ (q ⊃ p)
  const sp = k.to(idp, '*p ⇒ *p');
  const sq = k.to(idq, '*q ⇒ *q');
  const n1 = k.by('neg_R', '*p ⇒ ¬p', sp);
  const n2 = k.by('neg_L', '¬q ⇒ *q', sq);
  const b1 = k.by('imp_L', '¬p ⊃ ¬q ⇒ **p ∘ᵢ *q', n1, n2);
  const b2 = k.to(b1, '(¬p ⊃ ¬q) ∘ᵢ q ⇒ p', 10);
  const b3 = k.by('imp_R', '¬p ⊃ ¬q ⇒ q ⊃ p', b2);
  const b4 = k.by('Ip_lli', 'I ∘ᵢ (¬p ⊃ ¬q) ⇒ q ⊃ p', b3);
  const contra = k.by('imp_R', 'I ⇒ (¬p ⊃ ¬q) ⊃ (q ⊃ p)', b4);
  // the combinatorial ∧ and ∨ (p. 177)
  const c1 = k.by('and_L1', 'p ∧ q ⇒ p', idp);
  const c2 = k.by('and_L2', 'p ∧ q ⇒ q', idq);
  const c3 = k.by('imp_R', 'I ⇒ (p ∧ q) ⊃ p', k.by('Ip_lli', 'I ∘ᵢ (p ∧ q) ⇒ p', c1));
  const d1 = k.by('or_R1', 'p ⇒ p ∨ q', idp);
  const d2 = k.by('or_R2', 'q ⇒ p ∨ q', idq);
  const d3 = k.by('or_L', 'p ∨ q ⇒ p ∨ q', d1, d2);
  const d4 = k.by('imp_R', 'I ⇒ p ⊃ (p ∨ q)', k.by('Ip_lli', 'I ∘ᵢ p ⇒ p ∨ q', d1));
  const e = k.by('and_R', 'p ∧ q ⇒ p ∧ q', c1, c2);
  return {
    I1: hand('I ⇒ p ⊃ (q ⊃ p)', i1),
    I2: hand('I ⇒ (p ⊃ q) ⊃ ((q ⊃ r) ⊃ (p ⊃ r))', i2),
    contraposition: hand('I ⇒ (¬p ⊃ ¬q) ⊃ (q ⊃ p)', contra),
    'and-elim': hand('I ⇒ (p ∧ q) ⊃ p', c3),
    'and-intro': hand('p ∧ q ⇒ p ∧ q', e),
    'or-intro': hand('I ⇒ p ⊃ (p ∨ q)', d4),
    'or-elim': hand('p ∨ q ⇒ p ∨ q', d3),
  };
}

/** The sequent `B ⇒ *I ∘ᶜ A ∘ᶜ (*A ∘ᵢ B)` quoted on p. 180, with A = p and B = q (a premise shape of Mix). */
export function dl3Quoted(k: DisplayKit): Hand {
  const a = k.by('M_rli', 'q ⇒ *p ∘ᵢ q', k.by('id', 'q ⇒ q'));
  const goal = 'q ⇒ (*I ∘ᶜ p) ∘ᶜ (*p ∘ᵢ q)';
  return { goal, proof: k.by('M_rlc', goal, a) };
}

/**
 * One instance of the rule (Mix) of DL3 (Wan98 p. 178), with every unused slot equal to I and
 * Z = Z′ = I. Its premises are `I ⇒ …` with the pair `*A`, `A` in the slots X₃ and Y₁ (first
 * premise A = p, second A = q), built from the identity and weakenings.
 */
export function dl3Mix(k: DisplayKit): Hand {
  const premise = (a: string): Proof => {
    const s1 = k.by('Ip_lli', `I ∘ᵢ ${a} ⇒ ${a}`, k.by('id', `${a} ⇒ ${a}`));
    const s2 = k.to(s1, `I ⇒ ${a} ∘ᵢ *${a}`);
    const s3 = k.by('P_ri', `I ⇒ *${a} ∘ᵢ ${a}`, s2);
    const s4 = k.by('M_rli', `I ⇒ (*I ∘ᵢ *I) ∘ᵢ (*${a} ∘ᵢ ${a})`, s3);
    const s5 = k.by('A_r_pi', `I ⇒ ((*I ∘ᵢ *I) ∘ᵢ *${a}) ∘ᵢ ${a}`, s4);
    const s6 = k.by('M_rri', `I ⇒ (((*I ∘ᵢ *I) ∘ᵢ *${a}) ∘ᵢ ${a}) ∘ᵢ I`, s5);
    const S = `((((*I ∘ᵢ *I) ∘ᵢ *${a}) ∘ᵢ ${a}) ∘ᵢ I) ∘ᵢ I`;
    const s7 = k.by('M_rri', `I ⇒ ${S}`, s6);
    const s8 = k.by('M_rlc', `I ⇒ I ∘ᶜ (${S})`, s7);
    return k.by('M_rrc', `I ⇒ (I ∘ᶜ (${S})) ∘ᶜ I`, s8);
  };
  const goal =
    'I ⇒ (((I ∘ᶜ (((*I ∘ᵢ *I) ∘ᵢ p) ∘ᵢ q)) ∘ᶜ (((*I ∘ᵢ *I) ∘ᵢ I) ∘ᵢ I)) ∘ᶜ (((*p ∘ᵢ *q) ∘ᵢ I) ∘ᵢ I)) ∘ᶜ I';
  return { goal, proof: k.by('Mix', goal, premise('p'), premise('q')) };
}

/** Theorems of DS5 (Wan98 p. 181): K, T and 4 for the diamond (rules (rT) and (r4)). */
export function ds5Hand(k: DisplayKit): Record<string, Hand> {
  const idp = k.by('id', 'p ⇒ p');
  const idq = k.by('id', 'q ⇒ q');
  const PQ = '(□(p ⊃ q) ∘ □p)';
  const s3 = k.by('M_ll', `${PQ} ⇒ •p`, k.by('box_L', '□p ⇒ •p', idp));
  const s4 = k.to(s3, `•${PQ} ⇒ p`);
  const s5 = k.by('imp_L', `p ⊃ q ⇒ *•${PQ} ∘ q`, s4, idq);
  const s6 = k.by('box_L', `□(p ⊃ q) ⇒ •(*•${PQ} ∘ q)`, s5);
  const s7 = k.by('M_lr', `${PQ} ⇒ •(*•${PQ} ∘ q)`, s6);
  const s8 = k.to(s7, `•${PQ} ∘ •${PQ} ⇒ q`);
  const s9 = k.by('C_l', `•${PQ} ⇒ q`, s8);
  const s10 = k.by('box_R', `${PQ} ⇒ □q`, s9);
  const s11 = k.by('imp_R', '□(p ⊃ q) ⇒ □p ⊃ □q', s10);
  const s12 = k.by('Ip_ll', 'I ∘ □(p ⊃ q) ⇒ □p ⊃ □q', s11);
  const kAx = k.by('imp_R', 'I ⇒ □(p ⊃ q) ⊃ (□p ⊃ □q)', s12);
  // T for the diamond: p ⇒ ◇p
  const t = k.by('rT', 'p ⇒ ◇p', k.by('dia_R', '*•*p ⇒ ◇p', idp));
  // 4 for the diamond: ◇◇p ⇒ ◇p
  const f1 = k.by('r4', '*••*p ⇒ ◇p', k.by('dia_R', '*•*p ⇒ ◇p', idp));
  const f2 = k.by('dia_L', '◇p ⇒ *•*(◇p)', k.to(f1, '*•*p ⇒ *•*(◇p)'));
  const four = k.by('dia_L', '◇◇p ⇒ ◇p', k.to(f2, '*•*(◇p) ⇒ ◇p'));
  return {
    K: { goal: 'I ⇒ □(p ⊃ q) ⊃ (□p ⊃ □q)', proof: kAx },
    T: { goal: 'p ⇒ ◇p', proof: t },
    '4': { goal: '◇◇p ⇒ ◇p', proof: four },
  };
}

/** Theorems of DLC (Wan98 p. 183): identity and K for the intuitionistic implication ⊃ₕ (rule (rP)). */
export function dlcHand(k: DisplayKit): Record<string, Hand> {
  const idp = k.by('id', 'p ⇒ p');
  const idq = k.by('id', 'q ⇒ q');
  const self = k.by('himp_R', 'I ⇒ p ⊃ₕ p', k.by('M_lli', '•I ∘ᵢ p ⇒ p', idp));
  const w = k.by('himp_R', 'p ⇒ q ⊃ₕ p', k.by('M_lri', '•p ∘ᵢ q ⇒ p', k.by('rP', '•p ⇒ p', idp)));
  const kAx = k.by(
    'himp_R',
    'I ⇒ p ⊃ₕ (q ⊃ₕ p)',
    k.by('M_lli', '•I ∘ᵢ p ⇒ q ⊃ₕ p', w),
  );
  const mp = k.by('himp_L', 'p ⊃ₕ q ⇒ •(*p ∘ᵢ q)', idp, idq);
  return {
    identity: { goal: 'I ⇒ p ⊃ₕ p', proof: self },
    K: { goal: 'I ⇒ p ⊃ₕ (q ⊃ₕ p)', proof: kAx },
    'himp-left': { goal: 'p ⊃ₕ q ⇒ •(*p ∘ᵢ q)', proof: mp },
  };
}

/**
 * I4 of Lukasiewicz's L3, `I ⇒ ((A⊃B)⊃B) ⊃ ((B⊃A)⊃A)` with A = p, B = q (Wan98 Thm. 11.4(i), p. 180).
 * The 15 lines of docs/fichas/display.md (C3.3) with the justifications rebuilt by us [D]: the source
 * omits steps. Names: P1 = (A⊃B)⊃B, P2 = B⊃A, T the theorem, Z = *A ∘ᵢ B, S = *I ∘ᶜ A ∘ᶜ Z and
 * W = (I ∘ᶜ *T) ∘ᶜ *Z. Only display postulates, the rules of DL3 and no cut are used.
 */
export function dl3I4(k: DisplayKit): Hand {
  const P1 = '((p ⊃ q) ⊃ q)';
  const P2 = '(q ⊃ p)';
  const T = `(${P1} ⊃ (${P2} ⊃ p))`;
  const Z = '(*p ∘ᵢ q)';
  const S = `((*I ∘ᶜ p) ∘ᶜ ${Z})`;
  const V = `((I ∘ᶜ *${T}) ∘ᶜ *${T})`;
  const idp = k.by('id', 'p ⇒ p');
  const idq = k.by('id', 'q ⇒ q');
  // line 1: *A ⇒ A⊃B (weakening) and B ⇒ S
  const l1a = k.by(
    'imp_R',
    '*p ⇒ p ⊃ q',
    k.to(k.by('M_rri', 'p ⇒ **p ∘ᵢ q', k.to(idp, 'p ⇒ **p')), '*p ∘ᵢ p ⇒ q'),
  );
  const l1b = dl3Quoted(k).proof;
  // line 2: ⊃⇒; line 3: weakening by B⊃A
  const l2 = k.by('imp_L', `${P1} ⇒ **p ∘ᵢ ${S}`, l1a, l1b);
  const l3 = k.by('M_lri', `(${P1} ∘ᵢ ${P2}) ⇒ **p ∘ᵢ ${S}`, l2);
  // line 4: *S ∘ᵢ P1 ∘ᵢ P2 ⇒ A
  const l4a = k.to(l3, `(${P1} ∘ᵢ ${P2}) ∘ᵢ *${S} ⇒ p`);
  const l4b = k.by('P_li', `*${S} ∘ᵢ (${P1} ∘ᵢ ${P2}) ⇒ p`, l4a);
  const l4 = k.by('A_l_pi', `(*${S} ∘ᵢ ${P1}) ∘ᵢ ${P2} ⇒ p`, l4b);
  // lines 5 and 6: *S ⇒ T and *T ⇒ S
  const l5 = k.by(
    'imp_R',
    `*${S} ⇒ ${T}`,
    k.by('imp_R', `*${S} ∘ᵢ ${P1} ⇒ ${P2} ⊃ p`, l4),
  );
  const l6 = k.to(l5, `*${T} ⇒ ${S}`);
  // line 7: W' = I ∘ᶜ (*T ∘ᶜ *Z) ⇒ A
  const l7a = k.to(l6, `*${T} ∘ᶜ *${Z} ⇒ *I ∘ᶜ p`);
  const l7b = k.by('P_rc', `*${T} ∘ᶜ *${Z} ⇒ p ∘ᶜ *I`, l7a);
  const l7c = k.to(l7b, `(*${T} ∘ᶜ *${Z}) ∘ᶜ I ⇒ p`);
  const l7 = k.by('P_lc', `I ∘ᶜ (*${T} ∘ᶜ *${Z}) ⇒ p`, l7c);
  // line 8: weakened by P1, P2 and closed with ⇒⊃ twice: W ⇒ T (W = (I ∘ᶜ *T) ∘ᶜ *Z)
  const W = `((I ∘ᶜ *${T}) ∘ᶜ *${Z})`;
  const l7d = k.by('A_l_pc', `${W} ⇒ p`, l7);
  const l8a = k.by('M_lri', `${W} ∘ᵢ ${P1} ⇒ p`, l7d);
  const l8b = k.by('M_lri', `(${W} ∘ᵢ ${P1}) ∘ᵢ ${P2} ⇒ p`, l8a);
  const l8 = k.by(
    'imp_R',
    `${W} ⇒ ${T}`,
    k.by('imp_R', `${W} ∘ᵢ ${P1} ⇒ ${P2} ⊃ p`, l8b),
  );
  // line 9: V ⇒ Z with V = (I ∘ᶜ *T) ∘ᶜ *T
  const l9a = k.to(l8, `I ⇒ (${T} ∘ᶜ ${Z}) ∘ᶜ ${T}`);
  const l9b = k.by('A_r_mc', `I ⇒ ${T} ∘ᶜ (${Z} ∘ᶜ ${T})`, l9a);
  const l9c = k.by('P_rc', `I ⇒ (${Z} ∘ᶜ ${T}) ∘ᶜ ${T}`, l9b);
  const l9 = k.to(l9c, `${V} ⇒ ${Z}`);
  // line 10: V ⇒ A⊃B; line 11: V ∘ᵢ P1 ⇒ B; line 12: (V ∘ᵢ P1) ∘ᵢ P2 ⇒ A
  const l10a = k.to(l9, `p ∘ᵢ ${V} ⇒ q`);
  const l10 = k.by('imp_R', `${V} ⇒ p ⊃ q`, k.by('P_li', `${V} ∘ᵢ p ⇒ q`, l10a));
  const l11 = k.to(k.by('imp_L', `${P1} ⇒ *${V} ∘ᵢ q`, l10, idq), `${V} ∘ᵢ ${P1} ⇒ q`);
  const l12 = k.to(
    k.by('imp_L', `${P2} ⇒ *(${V} ∘ᵢ ${P1}) ∘ᵢ p`, l11, idp),
    `(${V} ∘ᵢ ${P1}) ∘ᵢ ${P2} ⇒ p`,
  );
  // line 13: V ⇒ T; line 14: I ⇒ T ∘ T ∘ T; line 15: two contractions
  const l13 = k.by(
    'imp_R',
    `${V} ⇒ ${T}`,
    k.by('imp_R', `${V} ∘ᵢ ${P1} ⇒ ${P2} ⊃ p`, l12),
  );
  const l14 = k.to(l13, `I ⇒ (${T} ∘ᶜ ${T}) ∘ᶜ ${T}`);
  const l15a = k.by('C_rc', `I ∘ᶜ *${T} ⇒ ${T}`, k.to(l14, `I ∘ᶜ *${T} ⇒ ${T} ∘ᶜ ${T}`));
  const goal = `I ⇒ ${T}`;
  const l15 = k.by('C_rc', goal, k.to(l15a, `I ⇒ ${T} ∘ᶜ ${T}`));
  return { goal, proof: l15 };
}
