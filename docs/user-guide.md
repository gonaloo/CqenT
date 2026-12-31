# CqenT quick guide

CqenT (pronounced *sequent*) is an interactive proof assistant for sequent calculi of
substructural, non-monotonic, paraconsistent and metainferential logics. This is the short
English guide to version 1.0.0; the full guide is in Spanish: [guia-de-usuario.md](guia-de-usuario.md).
The interface itself is available in Spanish and English (ES/EN buttons in the header).

Originally created by Gonzalo Pablo Figueroa De la Fuente. The "About" window always shows the
logo and that notice; keeping it is a condition of the license (section 7(b), `ADDITIONAL-TERMS.md`).

## The pages

| Page | What it does |
|---|---|
| Prover | Pick a logic, type a goal (`⇒ p ∨ ¬p`, or ASCII `=> p \/ ~p`), click a formula and choose a rule, or let the search try |
| Builder | Assemble derivations or arguments piece by piece; every step is checked by the kernel |
| Where is it valid? | One inference or metainference against every logic, with counter-models, proofs and reasons |
| Switches | Turn structural rules on and off (identity, Cut, weakening, contraction, exchange) |
| Paradoxes | Finite systems of self-referring sentences: fixed points, revision, acceptable assignments |
| YAML editor | Write your own logics (format in [logic-format.md](logic-format.md)) |

## Reading the answers

- **Proof verified by the kernel**: only the small verifier in `core/kernel` can say this.
- **Not derivable** and **invalid** always come with their origin (exhaustive search, cited
  theorem or equivalence, counter-model).
- **Unknown (search limit)** is never a negative answer; it states its reason.
- **Vacuous** (no valuation satisfies the truth constraints) never counts as valid.
- A semantics that **only refutes** can rule a sequent out but never validates it.

A verified proof can be exported to LaTeX (`bussproofs` or `ebproof`) or JSON. If it uses Cut in
classical LK, "Eliminate Cut" shows the elimination step by step.

## Notation by family

| Family | How to write it |
|---|---|
| Truth and names | declare names in the "Names" panel, e.g. `λ := ¬T λ` |
| Hilbert systems and natural deduction | `⊢ p ⊃ p` (ASCII `\|-`, `->`); free formulas are asked for |
| Modal | `□p ⇒ p` (or `box p => p`) |
| Hypersequents | `⇒ p → q ‖ ⇒ q → p` (ASCII `\|\|`) |
| Display and bunches | structures on the sides; bunches use `;` and `,`, as in `p ; q ⇒ p ∘ q` |
| First order | `∀x P(x) ⇒ ∃x P(x)` (or `forall`, `exists`) |
| KLM | `p \|∼ q` (ASCII `\|~`); the knowledge base enters as hypotheses |

Translations between logics and the ST/TS duality are part of the engine
(`logics/translations.yaml`, `core/transform`); this version has no page for them.

## Bounds

Beyond these the answer is "unknown": 14 atoms for matrices and metainferences; 3 worlds and 3
atoms for the modal Kripke refuter; domains of at most 3 elements in first order; 4 atoms and 4
states in the shipped KLM logics; frames of at most 4 points for bunches (besides the frame
catalogue). See [limitations.en.md](limitations.en.md) for what is not covered.
