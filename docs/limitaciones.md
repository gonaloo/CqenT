# Limitaciones conocidas de CqenT

Este documento lo genera `scripts/limitations.mjs` (`pnpm limitations`); no se edita a mano. Dice lo que la app no cubre y por qué. Las referencias como «R9.2» o «3.2» identifican anexos y secciones del plan de trabajo interno del proyecto (no publicado).

## 1. Resumen

CqenT no muestra como válido lo que no puede demostrar o decidir: fuera de sus cotas responde «desconocido» o avisa. Cuentas por tema:

| Tema | Para v1.2 | Sin fuente o solo documentado | Pendientes | Lógicas parciales |
| --- | --- | --- | --- | --- |
| Lógicas subestructurales, lineales y Lambek | 7 | 2 | 12 | 25 |
| Matrices, multivaluadas y paraconsistentes | 1 | 2 | 15 | 10 |
| Metainferencias | 1 | 1 | 29 | 0 |
| Verdad transparente y paradojas | 2 | 2 | 12 | 12 |
| Hilbert y deducción natural | 0 | 0 | 18 | 38 |
| Bunches y lógicas relevantes | 0 | 0 | 5 | 15 |
| Display, hipersecuentes y modales | 5 | 0 | 11 | 22 |
| Primer orden y KLM | 5 | 1 | 7 | 4 |

## 2. Para v1.2 o después

Decisiones del plan que dejan algo fuera de esta versión.

### Lógicas subestructurales, lineales y Lambek

- Mapa de inclusión entre lógicas. (R7.5, V39)
- Modo docente con ejercicios. (R7.5, V39)
- Exportación a SVG, `registry.json` como paquete de lógicas publicado y capturas visuales de la interfaz. (R7.5, V39)
- Búsqueda de pruebas en LJ y deducir `complete` en el editor de cálculos propios. (R7.5, V39)
- Filas de resultados «por traducción citada» (V29) en la tabla y el teorema 3 de BRT15 (MET-06-20). (R9.2)
- Hueco de «contexto de secuentes» en el Constructor: la regla de `fre22-mr` queda escrita de forma fija, con nota en su `scope`. (R10.4)
- Contrastar las referencias marcadas «sin verificar» (p. ej. el título de BPS20). (R9.3)

### Matrices, multivaluadas y paraconsistentes

- Lógicas mixtas con CL como estándar. (R7.5, V39, D12)

### Metainferencias

- Cálculos S⁺/S⁻ de nivel 2 o más en la interfaz, y validez absolutamente global de segundo nivel (absGlobal2). (R7.5, V39)

### Verdad transparente y paradojas

- Dos hechos sobre paradojas (VER-LZ11-04 y VER-KRI75-13) quedan pendientes y se reabren en v1.2. (R8.2)
- La verdad transparente es solo proposicional y no se combina con las lógicas híbridas. (V4, V17)

### Display, hipersecuentes y modales

- Cálculos de n lados en la interfaz. (R11, P5.5)
- El rótulo [D] sale del `scope` de cada lógica; todavía no hay una marca por regla. (R12.1.3)
- (A⊃ₕB)∨(B⊃ₕA) en DLC: la fuente lo afirma (Wan98, Teor. 11.14) y la búsqueda no lo halló. (R12.2.2)
- Las traducciones de hipersecuentes a estructuras de Wan98 (ρ, η, ζ; DSP-44). (R12.2.3)
- GL3 de Wansing, la presentación de Goré con comunicación y la regla (K⊢WI) de Belnap no se registran. (R6.2, D6, D10, D3)

### Primer orden y KLM

- Cuantificadores en tres lados y los teoremas de Zardini con reglas infinitarias (3.7, 3.10 y 3.12). (R7.1, 10-11)
- La regla Loop de KLM solo se genera para k = 2 y k = 3. (R7.1, 8A-4)
- Las propiedades NR, DR y RM de una relación no tienen pantalla en la interfaz. (R7.1, 8B-8)
- Los refutadores de primer orden, preferencial y de KLM monótono en el panel semántico del Demostrador. (R14.4)
- La búsqueda de pruebas en `fo-lhj` y `fo-lhk` (hace falta casar reglas con A[t/x]). (R14.4)

## 3. Sin fuente o solo documentado

### No es posible con las fuentes disponibles

- El sistema IKT^tf completo de Zardini (2014), con LVal y RVal, y la corrección y completitud de NC y VNC^p (Rosenblatt 2017 y 2019). (3.2)
- Cálculos de Prijatelj para Łₙ con n ≥ 4, completitud de 3WK (Bonzio y Pra Baldi), la matriz de 8 valores de Anderson y Belnap y las LFI completas más allá de mbC. (3.2)
- Un cálculo de secuentes para FDE. (3.2)
- Los cálculos G1c y G2 de Troelstra y Schwichtenberg, Makinson (2005), las obras previas de Golan y las reglas originales de LK y LJ de Gentzen III. (3.2, R7)

### Solo documentado, sin implementar

- Semánticas no veritativo-funcionales (fases, espacios coherentes, Routley-Meyer, Urquhart y otras), redes de prueba y resolución. (3.3)
- Yablo infinita, estabilidad por etapas, Cₙ de Gupta y Belnap, el cálculo funcional de Bochvar, Russell y Weyl y la teoría ingenua de conjuntos. (3.3)
- Metainferencias transfinitas (Scambler) y Golan CM salvo lo que cabe en S±. (3.3)
- Leitgeb (2005), Gabbay (1985), las reglas especiales de Jebelean y el capítulo de Negri y von Plato sobre pasar de axiomas a reglas. (3.3)

## 4. Reglas y lecturas propias [D]

Elementos de las lógicas de la Tanda 5 que la fuente no imprime así: son reconstrucciones o lecturas nuestras, y la interfaz las rotula [D].

- GLC y GS5 (`hyper-glc`, `hyper-gs5`): las reglas booleanas y estructurales internas se reconstruyen a partir de LJ y LK; la fuente solo imprime las modales, la partición y la comunicación. (R11.6)
- LKT: incluir la regla izquierda (□⇒) es lectura nuestra. (R11.6)
- DLC: identificar la regla (r.3) con la (.3) de la definición de la fuente es lectura nuestra. (R11.6)
- `lr-plus`: la regla `dist_comma` es derivada (no está en la fuente; se sigue de contracción y adelgazamiento). La contracción no se usa en la búsqueda. (R11.3, R11.6)
- `dl-lr`: las reglas del tensor `lr_tensor` se leen de la formulación de LR⁺ de Dunn y Restall. (R11.6)

## 5. Cotas de los refutadores

Más allá de estas cotas la app no enumera: responde «desconocido» o avisa, y nunca «válido» por omisión.

- Matrices y metainferencias: hasta 14 átomos distintos en un secuente (se recorren todas las valuaciones).
- Validez clásica usada para comprobar reglas: hasta 14 átomos.
- Validez absolutamente global: el conjunto potencia de valuaciones se recorre hasta 2 átomos (y hasta 16 valuaciones con fórmulas no atómicas); por encima se decide como validez local (PD23, hecho 2.2.15).
- Puntos fijos de oraciones: hasta 10 nombres (12 en la teoría de la revisión).
- Primer orden: modelos finitos con dominio |D| ≤ 3 y hasta 200 000 estructuras; no hay teorema de completitud, así que sin contramodelo la respuesta es «desconocido» y la búsqueda devuelve «probado» o «desconocido».
- Modales (semántica de Kripke): hasta 3 mundos y 3 átomos.
- KLM: las lógicas incluidas (`klm-*`) buscan contramodelos de hasta 4 estados y 4 átomos. El máximo que admite el motor es de 5 estados, pero ninguna lógica incluida lo usa. En C, CL, P y CM la búsqueda nunca dice «válido».
- KLM C y CL (`klm-c`, `klm-cl`): solo refutan con modelos preferenciales y simples (no recorren los acumulativos generales); en lo demás la respuesta es «desconocido».
- Tabla «¿en qué lógicas vale?»: las lógicas KLM responden con la base K vacía y para secuentes con un antecedente y un consecuente.
- Columna BP21 de la tabla: usa validez local, solo en las filas semánticas y hasta 8 átomos.
- Marcos ternarios (bunches `bn-*`): en la tabla, hasta 3 puntos, 1500 nodos y 2000 valuaciones; solo refutan y, al agotarse, la respuesta es «desconocido».

## 6. Resultados de la literatura pendientes

Casos registrados como pendientes (`todo`) en los tests, por tema y archivo, con su identificador y motivo.

### Lógicas subestructurales, lineales y Lambek

#### `tests/facts/elimination.facts.test.ts` (3)

- `MET-02-17`: TB25 Cor. 3.3.30, p. 88: local validity in the local range vs absolute global validity (needs the absolute global ranges)
- `MET-03-16`: TB25 Facts 4.2.12-4.2.13, pp. 116-117: ranges of absolute global validity (needs absolute global ranges)
- `MET-03-18`: TB25 Fact 4.2.1, pp. 110-111: structural incompleteness of LK^{-i}, LK^{-i}_{+E} (needs derivability from hypotheses)

#### `tests/facts/gentzen2.facts.test.ts` (1)

- `GEN-3WK-02`: TB25 Ex. 52 and SZMMD Obs. 1-2, p. 9: wST coincides with CL on inferences; Kw3 has no tautologies (not re-read, plan P1.3a)

#### `tests/facts/substructural.facts.test.ts` (1)

- `SUB-AFF-07`: Pao02 cut elimination for LA (the sheet marks it as not verified)

#### `tests/facts/substructural2.facts.test.ts` (7)

- `SUB2-LC-03c`: Pao02 Prop. 2.18 (x)-(xii), p. 60: B ⇒ A∨¬A, B; D, A∧(B∨C) ⇒ (A∧B)∨(A∧C), D; D, (A∨B)∧(A∨C) ⇒ A∨(B∧C), D (the source proves only (v) and (viii); P1.3b: neither the Cut-free search, even with BC enabled in it (depth 14), nor a hand derivation found one; the partial step ⇒ A∨¬A, A∨¬A is DERIVED-LC-X2; pending)
- `SUB2-LG-02c`: Pao02 Prop. 2.19 (vii)-(ix), p. 61: ⇒ A∨¬A; A∧(B∨C) ⇒ (A∧B)∨(A∧C); (A∨B)∧(A∨C) ⇒ A∨(B∧C) (the source proves only (iv); P1.3b: neither the Cut-free search, even with BC enabled in it (depth 14), nor a hand derivation found one; the partial step ⇒ A∨¬A, A∨¬A is DERIVED-LC-X2; pending)
- `SUB2-CLM-03`: TB25 Facts 5.2.34-5.2.35, p. 184: additive and multiplicative rules for ∧, ∨, ⊤, 0 together make LC, RC, LW, RW derivable (needs CLL with both rule sets for the same connective: not a registered system)
- `SUB2-CLNW-06c`: DaRe21 Rem. 3.3 (iii), p. 376: the metarule (⇒ φ → ψ and ⇒ φ give ⇒ ψ) is not derivable. Pending: it is a claim of derivability from hypotheses (core/search/hyp.ts, stage 2); on the pool the rule is admissible (DERIVED-CLNW-06c)
- `SUB2-LRI-03`: DR02 §4.6, pp. 90-92: subformula property and decidability by the full variant →⊢′ (its conclusion is any contraction of the context: no finite description in the format; P4.3a declares only the shared instance, SUB2-LRI-06)
- `SUB2-LRI-04`: DR02 §4.6, p. 90: Curry's lemma on the length of contracted derivations (not a property of the data)
- `SUB2-LRI-05`: DR02 §4.6, p. 89: LR→ is equivalent to the Hilbert system HR→ (cross-check with the Hilbert logics of P1.5)

### Matrices, multivaluadas y paraconsistentes

#### `tests/facts/matrices.facts.test.ts` (8)

- `MAT-FDE-09`: DR02 p. 56 Theorem: FDE is the calculus R_fde (R_fde is not in the project)
- `MAT-L4-07`: Mal04 pp. 13-14, Defs. 4.5-4.8: W_Delta and W_Nabla are intensional q-consequences (relations of sec. 2, not a validity of a sequent)
- `MAT-B3-07/${n}`: Boc81 p. 98, formula ${n}: not verified by the reader (parse of dots and bars in the image)
- `MAT-LN-06`: TB25 p. 189: Cut is not eliminable in the calculus of L_n (non-derivability without Cut is not decidable here)
- `MAT-LN-08`: TB25 p. 189: L_n admits no transparent truth predicate (needs T)
- `MAT-DC-09`: dC74 Thm. 2, p. 499: the schema uses the equivalence ∼, which the pages read do not define
- `MAT-DC-10`: dC74 Thm. 2, p. 499: the schema uses the equivalence ∼, which the pages read do not define
- `MAT-DC-15`: dC74 Thm. 2, p. 499: the schema uses the equivalence ∼, which the pages read do not define

#### `tests/facts/nmatrix.facts.test.ts` (7)

- `NM-10`: AL05 Props. 3.9-3.10, p. 249: C_min has no finite weakly characteristic matrix (non-existence theorem)
- `NM-16`: AL05 Prop. 3.14, p. 251: a characteristic Nmatrix of L_r^n / L_l^n has at least n values (needs the calculi G_r^n, G_l^n: annex R1, item 8)
- `NM-18`: AL05 Prop. 3.11, p. 249: Ł3 has no bivalued weakly characteristic Nmatrix (non-existence theorem)
- `NM-19`: AL05 Thm. 3.15, p. 251: the consequence of a finite Nmatrix is finitary (compactness; not a finite check)
- `NM-20`: AL05 Exs. 4.3 and 4.6, p. 253: the canonical rules of ∧ are coherent (canonical calculi are not part of P1.1)
- `NM-21`: AL05 §4.2, p. 259: tonk is incoherent (canonical calculi are not part of P1.1)
- `NM-23`: AL05 Thm. 4.7, p. 254: equivalence of cut elimination, consistency, coherence and 2-Nmatrix (canonical calculi)

### Metainferencias

#### `tests/facts/meta-extra.facts.test.ts` (29)

- `MET-20-01`: Fre22 Thm. 1, p. 1458: the internal contractions are derivable. Contexts are sets (D15): [A, A] is [A], so there is nothing to derive (scope of fre22-m)
- `MET-20-02`: Fre22 Thm. 2, p. 1459: (ID) on atoms suffices. (ID) is a rule of fre22-m for every σ; the result is not a limitation of this calculus
- `MET-20-03`: Fre22 Thms. 3-6, pp. 1460-1461: the elimination rules (pE, cE) are not in the calculus (scope.omitted of fre22-m)
- `MET-20-10`: Fre22 Thm. 8, p. 1466 (completeness of M*+): the search does not use (DIL), (Dil) or (CASES), so it is not complete for M*+; the decision procedure of the proof (open branch to exact counterexample) is not implemented
- `MET-20-11`: Fre22 Thms. 9-10, p. 1469: admissibility of CUT and CASES in M*+ is a statement on all derivations; no decision procedure in the project
- `MET-20-12`: Fre22 Prop. 2, p. 1469: it needs the elimination rules (pE, cE), which are not in the calculus
- `MET-20-15`: Fre22 Lemma 1, p. 1471: it belongs to S_FDE (§4), which is not in the project (scope.omitted)
- `MET-20-16`: Fre22 n. 5, p. 1462: the modus ponens metarule is written with →, which the language does not have; with → as ¬A∨B it is left unproved (decision R5)
- `MET-20-17`: Fre22 Def. 7, p. 1465: the global notion has a damaged text in the source and is not claimed (decision R5: local only)
- `MET-21-02`: Fje22 Thm. 3.10: it is the soundness and completeness of the calculus; MET-21-01 checks it on a pool, not on every sequent
- `MET-21-03`: Fje22 Thm. 3.8, Lemmas 3.4-3.5: admissibility of Cut, weakening and contraction and the invertibility are statements on all derivations; the search is invertible by design, no test of admissibility here
- `MET-21-11`: Fje22 Props. 3.18-3.19: they need the translation of BRT15 and DP22 as a rule of double bar; covered for inferences by the bridges of P4.1b
- `MET-21-16`: Fje22 Prop. 4.8, p. 1339: the second sequent of the proposition is read ambiguously (Dudas 5); MET-21-15 checks both forms for λ
- `MET-21-17`: Fje22 Prop. 5.8, p. 1341: it is about EHST (the label ω), which is not registered (decision R5)
- `MET-21-19`: Fje22 Thm. 5.13, p. 1342: it is about EHST (ω), which is not registered (decision R5)
- `MET-21-20`: Fje22 p. 1341 (example): covered by MET-21-18, its base case
- `MET-24-03`: Tei21 p. 341: uniform substitution is only globally valid; the instance of the case (1) is MET-24-02
- `MET-24-05`: Tei21 Fact 3.1, p. 343: a theorem on every sound and complete calculus; no decision procedure of admissibility in the project
- `MET-24-07`: Tei21 p. 344: an argument (a merely admissible rule is not stable), not a fact to compute
- `MET-24-08`: Tei21 p. 344: it is attributed to Humberstone 1996, which is not in the folder
- `MET-24-09`: Tei21 p. 345: attributed to Rip18, which is not in the folder; the argument is the monotony of ⊆ on classes of models
- `MET-24-11`: Tei21 p. 346: Nec needs the modal operators ◇ and □, which the signature of the project does not have for the meta level
- `MET-24-15`: Tei21 p. 346: a remark on sufficient conditions, with no result to compute
- `MET-GOL-06`: G23 Thms. 6, 8, 9, pp. 11-12: the calculi CL^∞, ST^∞ and L_m^∞ are not in the project (V34: docs/golan-cm.md); the semantics they are complete for is the one of st-hierarchy and ts-hierarchy
- `MET-GOL-07`: G23 Thm. 10, p. 16: admissibility of Tran in L_n^∞ is a statement on the calculi, which are not in the project (V34)
- `MET-GOL-08`: G23 p. 16: the properties of lower are cited from [1, 14], not proved in G23; the project tests the lowering of BPS20 in MET-23-03
- `MET-GOL-09`: G23 Lemma 11 and Cors. 12-13, p. 19: statements on CM_ω as a calculus (V34, docs only); VER-G23-11 tests its semantic side
- `MET-GOL-10`: G23 Thm. 14, p. 20: soundness and completeness of the calculus CM_ω (V34, docs only)
- `MET-GOL-13`: G23 p. 12: Sub is derivable from Tran but weaker; a statement on the calculi of G23 (V34, docs only)

### Verdad transparente y paradojas

#### `tests/facts/sentences.facts.test.ts` (3)

- `VER-RRM13-03`: RRM13 pp. 6-7: Yablo sobre omega nombres (infinito)
- `VER-LZ11-04`: LZ11 pp. 473-474: par (1), (2) con corta/larga (tratamiento informal)
- `VER-YAB85-04`: Yab85 pp. 340-341: suposicion soportable (indice infinito)

#### `tests/facts/truth-meta.facts.test.ts` (6)

- `VER-BM13-02`: BM13 §2, p. 5: the pseudo modus ponens version is a natural-deduction derivation (no sequent calculus of this stage has the axiom)
- `VER-BM13-05`: BM13 p. 13: the v-liar is a conditional statement of the paper (it needs Priest's Val-I and Val-E, exhaustion): no test
- `VER-TB25-07`: TB25 p. 210: LPC (predicate C) is the optional logic of the end of P2.3: not registered, no test
- `VER-TB25-08`: TB25 p. 210: the conditional of ⇒ C(⌜⊤⌝, ⌜φ⌝) → φ is not among the connectives of Def. 6.2.1 (ficha §7)
- `MET-GOL-11`: G23 pp. 17, 19-20: CM blocks the liar because Cut is only an axiom of level 2: the derivation needs Tran as an axiom (V34: Golan CM stays in docs)
- `MET-GOL-12`: G23 p. 11, derivation (3): Meta-Cut in CL^∞ needs Tran₁ᶜ (V34, docs only)

#### `tests/facts/truth.facts.test.ts` (3)

- `VER-Z11-13`: Zar11 Cor. 3.20, p. 519: IKW^X with X = all formulas is classical logic (the comparison over a pool needs Cut in the search)
- `VER-DR21-06`: DaRe21 Prop. 4.5, p. 384: the form of the sequents derivable without Cut^A (a test over a pool of derived sequents is derived work)
- `VER-DR21-07`: DaRe21 Cor. 4.6, p. 385: every ⇒ δ1, δ2 derivable is LPTT-valid (needs the LPTT semantics: Rem. 3.11 has no complete semantics for CLNW)

### Hilbert y deducción natural

#### `tests/facts/hilbert-nd.facts.test.ts` (18)

- `HIL-DR-06`: DR02 p. 9: E→ does not prove the Demodaliser A→((A→A)→A); the source gives no countermodel (AB vol. I is not in the folder)
- `HIL-DR-09`: Tro92 p. 22: A→(B→A) is not a theorem of R→; no countermodel in the source
- `HIL-DR-10`: DR02 note 2, p. 9: Prefixing is derivable in the variant {Suffixing, Contraction, 4a, 4b}; that variant is not registered
- `HIL-DR-11`: DR02 p. 9: (1) is a theorem of the variant {(2′), (3), (4a), (4b)}; that variant is not registered
- `HIL-AB-03b`: DR02 p. 14: Mingle and Expansion (A→B)→(A→(A→B)) are interderivable (no hand-written derivation yet)
- `HIL-PA-05`: Pao02 Prop. 2.26, p. 71: HR^ND proves F77, F78, F85, F87 (no hand-written derivation yet; derived pool check only)
- `HIL-PA-06`: Pao02 Prop. 2.27, p. 71-72: HA proves F88 A→(¬A→B), F98; F1 is superfluous in HA
- `HIL-PA-07`: Pao02 Props. 2.28-2.29, p. 72: HC proves F99; HG proves F106, F110
- `HIL-PA-08`: Pao02 Props. 2.31-2.32, p. 72: HRM proves F114; HLuk proves F117
- `HIL-PA-F38`: Pao02 Props. 2.25-2.34: F38-F128 not transcribed whole from the image of pp. 71-73 (sheet, doubt 1)
- `HIL-TR-05`: Tro92 p. 64: K = A⊸(B⊸A) is not a theorem of H-ILL (BCI vs BCK); the source gives no countermodel
- `HIL-TR-03`: Tro92 Lemma 7.6, p. 66: deduction theorem for H-ILL/H-CLL (general statement; not a finite test)
- `HIL-DC-02b`: dC74 Thm. 2, p. 499: the three schemas with the equivalence ∼ ((A∼¬A)⊃B, (A∼¬A)⊃¬B, A∼¬¬A): ∼ is not defined in the pages read
- `HIL-DC-06`: dC74 Thm. 5, p. 500: A∨¬*A, ¬*(A&¬*A), ... are theorems of C1 (the source gives no derivation; uses ∼ in part)
- `HIL-DC-07`: dC74 Thm. 15, p. 501: Peirce is not valid in C_omega; the matrix of Thm. 2 validates it, no countermodel in the source
- `HIL-DC-08`: dC74 Thms. 7-8, pp. 500-501: A & ¬*A trivialises C1; C_omega is not finitely trivialisable (hypotheses, not in max_left: 0)
- `HIL-MBC`: AC18 p. 113: mbC is classical positive logic + A∨¬A + ∘A→(A→(¬A→B)); the review does not give the full axioms (missing_sources, V33)
- `HIL-NV-05b`: NvP01 p. 12 and Gen35 pp. 407-408: A ∨ ¬A is not derivable in NJ (nj has no equivalent_to: its contexts are sets; the refutation is checked on lhj, HIL-GE-03)

### Bunches y lógicas relevantes

#### `tests/facts/bunch.facts.test.ts` (5)

- `BUN-GEN-03`: Res99 Thm. 2.38, p. 38: Cut admissibility; needs the transformation of the book on proofs of ND with bunches, not coded (plan P5.4b: todo)
- `BUN-LR-04`: DR02 p. 100 [F]: LR+ ⊢ ⇒A iff A is a theorem of R (A without R negation); documentation only (plan P5.4c)
- `BUN-LR-05`: DR02 p. 101 [F]: the Cut of LR+ needs t; documentation only, lr-plus omits Cut (plan P5.4c)
- `BUN-LR-06`: DR02 p. 101 and n. 43 [F]: no Kripke lemma in LR+; documentation only (plan P5.4c)
- `BUN-LR-07`: AB92 sec. 61.5, p. 287 [F]: cut elimination for LR+□; documentation only (plan P5.4c)

### Display, hipersecuentes y modales

#### `tests/facts/display-bm-lr.facts.test.ts` (3)

- `DSP-53`: Pao02 p. 135 (∅ ⇒ (A∧(B∨C)) → ((A∧B)∨(A∧C))): needs the distribution rule (D.), which the ficha does not transcribe
- `DSP-51`: Pao02 Prop. 4.7, pp. 134-135 (completeness of LR for R, Restall 1998): a metatheorem; the semantics of R is not in the engine
- `DSP-52`: Pao02 Prop. 4.8, p. 135 (Simcut is eliminable in LR): a metatheorem; the engine has no cut elimination for struct calculi

#### `tests/facts/display-wan98-11.facts.test.ts` (4)

- `DSP-40`: Wan98 Thm. 11.6, p. 180 (strong completeness for L3): a metatheorem; the semantic reading is in tests/derived
- `DSP-42`: Wan98 Thm. 11.10, p. 183 (DS4.3 = DS5 without (rB), with (r.3)): a completeness theorem, proved in the source through Thm. 4.23 (Kracht); not rebuilt
- `DSP-43`: Wan98 p. 182 ((A⊃ₕB) ∨ (B⊃ₕA)): not derived. With the additive ∨ rules of the sheet no derivation is found (bounded search, depth 11); the sheet does not give the ∨ rules of DLC with (r.3), and the presentation of Goré with communication is a different calculus (C3.1)
- `DSP-44`: Wan98 Thms. 11.18, 11.20, 11.24 (ρ, η, ζ of Defs. 11.15, 11.19, 11.21, from hypersequents to structures): the translations are in the sheet (C3.5), but the project has no translation from hypersequents to struct sequents (core/transform has formula maps and two-sided or one-sided targets only) and GL3 is not a logic of the library (only hyper-glc and hyper-gs5); writing them would be a special case

#### `tests/facts/display.facts.test.ts` (4)

- `DSP-13`: Bel82 pp. 397-398 (I_b ⇒ A in DL{r,b} versus CR): the note added in proof corrects it (plan decision D2)
- `DSP-12`: Bel82 pp. 396-397 (DL is conservative over DL{b} and DL{r,b}): a metatheorem; documentation only
- `DSP-16`: Bel82 p. 397 (open problem: R without boolean negation): no test can be written
- `DSP-33`: Wan98 Obs. 3.11, p. 40 (unicity of the modal and tense connectives): a metatheorem; it needs a second copy of each connective

### Primer orden y KLM

#### `tests/facts/fo.facts.test.ts` (3)

- `FO-G3I-03 (G3i)`: NvP01 Thm. 4.3.5: underivable in G3i by a hand argument on an infinite search; no terminating search nor Kripke semantics
- `FO-G3I-04 (G3i)`: NvP01 Thm. 4.3.6: underivable in G3i by a hand argument on an infinite search; no terminating search nor Kripke semantics
- `FO-G3I-05`: NvP01 Thm. 4.3.7, pp. 78-80: three classically valid formulas underivable in G3i; a hand argument, no classical countermodel

#### `tests/facts/klm.facts.test.ts` (3)

- `KLM-P-02`: KLM90 p. 25: derivacion sintactica de Loop en P (la fuente la deja al lector)
- `KLM-P-08-pos`: KLM90 §5.5: derivaciones de las consecuencias positivas de Nixon
- `KLM-P-09-pos`: KLM90 §5.5: derivaciones de f |∼ ¬p, b |∼ ¬p, b∨p |∼ f y b∨p |∼ ¬p

#### `tests/unit/fo-model.test.ts` (1)

- `FO-G3C-09`: every sequent derivable in G3c holds in small domains (espera P6.1a2)

## 7. Alcance de cada lógica

Lógicas definidas solo en parte, con lo omitido y las fuentes que faltan.

### Lógicas subestructurales, lineales y Lambek

#### Lógica básica B (completa) (`basic-b`)

- Sistema B completo; sin las extensiones BL…BLRS, que la fuente solo nombra.
- Omitido: BL, BR, BS, BLR, BLS, BRS, BLRS.

#### Lógica básica B⁰ (parcial) (`basic-b0`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo B⁰: sin → ni ← (falta el conectivo de exclusión) y sin las extensiones BL…BLRS, que la fuente solo nombra.
- Omitido: → and ← of B; →O and ←O; BL, BR, BS, BLR, BLS, BRS, BLRS.

#### Cálculo desnudo (BC) (`bc`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- La fuente no dice qué reglas estructurales tiene BC (estabilidad.md, duda 1): se toman identidad general, debilitamiento, contracción y Cut, con las que la descripción de Tei21 (solo se prueban los secuentes con una fórmula en ambos lados) es verdadera. Sin semántica: no es una lógica de matrices. La completitud de la búsqueda sin Cut es del proyecto [D].
- Omitido: a semantics.

#### G0c (Negri y von Plato) (`g0c`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo la parte proposicional de G0c. GN y GM (§5.2, multiplicidades arbitrarias) son solo documentación.
- Omitido: GN; GM; quantifiers.

#### G0i (Negri y von Plato) (`g0i`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo la parte proposicional de G0i. GN y GM (§5.2, multiplicidades arbitrarias) son solo documentación.
- Omitido: GN; GM; quantifiers.

#### G3ip + Gem-at (clásica, un consecuente) (`g3ip-gem`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo la parte proposicional. La búsqueda no usa Gem-at; el verificador y el Constructor sí.
- Omitido: quantifiers (Thm. 5.4.15).

#### G3ip + Raa-at (lógica estable) (`g3ip-raa`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo la parte proposicional.
- Omitido: quantifiers.

#### G3ip + Wem-at (ley débil del tercero excluido) (`g3ip-wem`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo la parte proposicional. La búsqueda no usa Wem-at; el verificador y el Constructor sí.
- Omitido: quantifiers.

#### G3ipm (Negri y von Plato, multiconsecuente) (`g3ipm`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo la parte proposicional de G3im.
- Omitido: quantifiers.

#### G3LC (lógica de Dummett, Negri y von Plato) (`g3lc`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo la parte proposicional; la regla Dmt-at sobre átomos (que la fuente muestra insuficiente, p. 161) no entra. SR⊃ sigue la lectura D3 de la ficha, no un texto de la fuente.
- Omitido: Dmt-at; quantifiers.

#### G4ip (Dyckhoff) (`g4ip`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo la parte proposicional.
- Omitido: quantifiers.

#### LK⁻ⁱ₊ᴇ₋ɪ (sin Identidad ni introducciones, con eliminaciones) (`lk-i-e-i`)

- Solo las reglas estructurales (sin Id) y las once eliminaciones. La teoría de metainferencias (Thm. 4.2.17: ts en V^Sch) no se declara con rule_derivability: TS sobre V^Sch no es una lógica registrada.
- Omitido: rule_derivability hacia ts sobre V^Sch (Thm. 4.2.17).

#### wTS: contraparte no reflexiva de CL (`lnr-cl`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- q-matriz ⟨WK, {1, ½}, {1}⟩ (premisas: valores no rechazados). Mismas anti-inferencias válidas que CL; Identidad inválida. Las inferencias válidas no se afirman: el teorema es sobre anti-inferencias.
- Omitido: constantes; clases infinitas de matrices.

#### K3^nr: contraparte no reflexiva de K3 (`lnr-k3`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- q-matriz ⟨SK[e], {1, e}, {1}⟩. Elección nuestra [D].
- Omitido: constantes.

#### Ł3^nr: contraparte no reflexiva de Ł3 (`lnr-l3`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- q-matriz ⟨Ł3[e], {1, e}, {1}⟩. Elección nuestra [D].
- Omitido: constantes.

#### LP^nr: contraparte no reflexiva de LP (`lnr-lp`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- q-matriz ⟨SK[e], {1, ½, e}, {1, ½}⟩. Elección nuestra [D].
- Omitido: constantes.

#### wST: contraparte no transitiva de CL (`lnt-cl`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- p-matriz ⟨WK, {1}, {1, ½}⟩ con WK = B[½] generada por infect. Mismas inferencias que CL, Cut localmente inválida. Solo para lógicas dadas por matrices finitas (ficha D1).
- Omitido: constantes; clases infinitas de matrices (Wójcicki).

#### K3^nt: contraparte no transitiva de K3 (`lnt-k3`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- p-matriz ⟨SK[e], {1}, {1, e}⟩. Las cuatro lógicas del ejemplo son elección nuestra [D].
- Omitido: constantes.

#### Ł3^nt: contraparte no transitiva de Ł3 (`lnt-l3`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- p-matriz ⟨Ł3[e], {1}, {1, e}⟩. Elección nuestra [D].
- Omitido: constantes.

#### LP^nt: contraparte no transitiva de LP (`lnt-lp`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- p-matriz ⟨SK[e], {1, ½}, {1, ½, e}⟩. Elección nuestra [D].
- Omitido: constantes.

#### LR→ (fragmento implicacional de R) (`lr-impl`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Sin la variante de decisión completa (→⊢′, p. 90) ni la propiedad de subfórmula (p. 92): la variante cambia →⊢ y la contracción por una regla cuya conclusión es cualquier contracción del contexto, y esa regla no tiene descripción finita en el formato. Decisión: se declara solo su instancia de contexto compartido (imp_L_shared, derivada, con search: false) y la búsqueda sigue con contracción acotada y complete: false.
- Omitido: decision variant →⊢′ (p. 90).

#### N-CLL (deducción natural lineal clásica) (`n-cll`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor; proposicional con exponenciales. ? y + no son primitivos (se definen por De Morgan, Tabla 7).
- Omitido: cuantificadores; ? y + como conectivos primitivos; búsqueda de pruebas.

#### N-ILLe (deducción natural lineal intuicionista) (`n-ille`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor; proposicional con exponenciales (sin cuantificadores ni términos lambda lineales, §6.6-6.7).
- Omitido: cuantificadores; términos lambda lineales (§6.6-6.7); búsqueda de pruebas.

#### NJ (deducción natural intuicionista, estilo de secuentes) (`nj`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor. La tabla de reglas en forma de secuente es lectura del proyecto salvo &I y ∨E (NvP01 p. 10); sin la formulación de eliminaciones generales ni el cálculo con descargas múltiples marcadas.
- Omitido: eliminaciones generales (NG); árbol con marcas de descarga; primer orden; búsqueda de pruebas.

#### Not-And (Jebelean) (`not-and`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo ¬ y ∧; los demás conectivos de Jeb20 §3.3 no se implementan.
- Omitido: connectives of Jeb20 §3.3.

### Matrices, multivaluadas y paraconsistentes

#### 3WK (tres lados, Kleene débil) (`3wk`)

- Con la errata de 1∨ corregida; sin completitud citada (Bonzio y Pra Baldi, inédito).
- Fuentes que faltan: Bonzio and Pra Baldi (completeness of 3WK).

#### Matriz de refutación de da Costa para C₁ (`c1-matrix`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo refuta: no hay semántica característica de C₁. La equivalencia ∼ de dC74 no está definida en las páginas leídas (los hechos que la usan quedan pendientes).
- Omitido: equivalencia ∼ de dC74 Thm. 2; completitud.

#### FDE (implicación de primer grado) (`fde`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Designados {T, B} por decisión del proyecto (V18); Bel77 define la consecuencia por el orden del retículo. Sin cálculo de secuentes: ninguna fuente de la carpeta lo da.
- Omitido: cálculo de secuentes.

#### M (French 2022) (`fre22-m`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Contextos como CONJUNTOS (D15): la fuente usa multiconjuntos, así que (CONTR) externo y las cuatro contracciones internas (derivables, Teor. 1) no se listan y se pierde la fidelidad de la presentación (p. ej. la observación de la p. 1459 sobre [A,A] frente a [A]). Solo la noción local (Defs. 5-6); la global (Def. 7, p. 1465) tiene el texto dañado y no se afirma. (ID) y (CUT) externos, (DIL), (Dil) y (CASES) son reglas del cálculo pero la búsqueda no las usa (Teors. 9-10: Cut y CASES son admisibles en M*+). La metarregla de modus ponens de la nota 5 no se prueba. Sin las reglas de eliminación (pE, cE) ni cálculo S_FDE (§4).
- Omitido: CONTR and internal contractions (sets); elimination rules pE and cE; the global notion (Def. 7); S_FDE (§4); modus ponens of note 5.

#### M_R (French 2022; ST) (`fre22-mr`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- M más el (Id) interno; semántica de las tetravaluaciones reflexivas (sin B, Def. 4). Equivale esencialmente a ST (Teor. 13 y p. 1474). Mismas pérdidas que fre22-m (conjuntos, solo local).
- Omitido: CONTR and internal contractions (sets); elimination rules pE and cE; the global notion (Def. 7); S_FDE (§4); modus ponens of note 5.

#### M_T (French 2022; TS) (`fre22-mt`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- M más el (Cut) interno; semántica de las tetravaluaciones transitivas (sin N, Def. 4). Equivale esencialmente a TS (Teor. 13 y p. 1474). Mismas pérdidas que fre22-m (conjuntos, solo local).
- Omitido: CONTR and internal contractions (sets); elimination rules pE and cE; the global notion (Def. 7); S_FDE (§4); modus ponens of note 5.

#### Ł₃ (Łukasiewicz trivaluada; cálculo derivado) (`ln3`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Cálculo derivado [D]: contracción acotada 3→2 (la fuente imprime 2→1: errata de índice) y axiomas (a)-(e). Sin reglas para ⊃ ni constantes (la Def. 5.3.1 no les da valor). Corrección y completitud no probadas en la fuente (Prijatelj 1996). Errata del índice: docs/errata-matrices.md.
- Omitido: reglas de ⊃; constantes 1, ⊥, 0, ⊤.
- Fuentes que faltan: Prijatelj 1996.

#### Ł₄ (Łukasiewicz de cuatro valores) (`ln4`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo semántica. El cálculo de Ł_n con n > 3 no está en la fuente (remite a Prijatelj 1996).
- Omitido: cálculo de secuentes.
- Fuentes que faltan: Prijatelj 1996.

#### Ł₅ (Łukasiewicz de cinco valores) (`ln5`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo semántica. El cálculo de Ł_n con n > 3 no está en la fuente (remite a Prijatelj 1996).
- Omitido: cálculo de secuentes.
- Fuentes que faltan: Prijatelj 1996.

#### S0 (Goddard y Routley) (`s0`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Los átomos terminados en _d son las variables distinguidas (solo t y f); los demás toman f, n y t. SZMMD define la consecuencia de S0 solo entre fórmulas con variables distinguidas (Obs. 5) y no declara conjunto de designados: aquí se preserva t (lectura de Thm. 10). Sobre fórmulas con variables ordinarias el resultado no es de la fuente; S0 no es invariante por sustitución.
- Omitido: consecuencia sobre fórmulas con variables ordinarias.

### Verdad transparente y paradojas

#### CLNWTT (Da Ré) (`clnwtt`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Fragmento proposicional, sin semántica completa (DaRe21 Rem. 3.11; Prop. 4.5 solo caracteriza la forma de los secuentes sin Cut^A). Las inversas de LTr y RTr (doble raya) se generan con `derive.inverses`.
- Omitido: quantifiers; a complete semantics.

#### G3c con modelos VNC^p (TB25) (`g3c-vncp`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Sin T: TB25 no define el predicado de verdad en estos modelos (la atribución a Rosenblatt es de §6.2.3.3, p. 210). Con T solo como prueba derivada de VER-DUAL-03. ⋀∅ y ⋁∅ valen la unidad del pliegue (convención del proyecto).
- Omitido: the truth predicate; quantifiers.

#### IK (Zardini) (`ik`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Fragmento proposicional: sin cuantificadores ni reglas ω, sin semántica (Zar11 §5).
- Omitido: ∀, ∃ and the ω-rules (infinite premises).

#### IKT con t y f (Zardini 2019) (`ikt-tf`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Fragmento proposicional de IKT^tf. Falta Zardini 2014 (IKT^tf completo, eliminación de S con t y f): la eliminación de S con t y f no se verifica aquí.
- Omitido: ∀, ∃ and the ω-rules (infinite premises).
- Fuentes que faltan: Zar14.

#### LKR (French) (`lkr`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Reconstrucción: Fre16 remite las reglas de ∧ y ∨ a G1c (TS00, no consultado), así que se usan las de LK del proyecto sin identidad; además de la contracción (WL y WR de Fre16) hay debilitamiento explícito, que Fre16 no lista. Sin semántica (conjetura abierta, Fre16 p. 121). Sin Bew (metasecuentes anidados, §7).
- Omitido: Bew (nested metasequents); a semantics; quantifiers.
- Fuentes que faltan: TS00.

#### LKR+ (French) (`lkr-plus`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Como lkr, con las inversas de las reglas de ¬, ∧R, ∨L, ⊃R y de T. Faltan las inversas de ∧L, ∨R y ⊃L de G1c de Fre16: las reglas de LK del proyecto para esos conectivos no son invertibles (D21). Sin semántica (conjetura de Fre16 p. 121).
- Omitido: the inverses of ∧L, ∨R and ⊃L of G1c; Bew (nested metasequents); a semantics; quantifiers.
- Fuentes que faltan: TS00.

#### LKR con Val (French) (`lkr-val`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Como lkr, con las reglas VL y VR de Fre16 p. 116, que el autor toma de Zardini (fuente secundaria: Zardini 2013/2014 no está en la carpeta). Sin Bew.
- Omitido: Bew (nested metasequents); a semantics; quantifiers.
- Fuentes que faltan: TS00; Zar14.

#### NC (Rosenblatt) con T (`nc`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Fragmento proposicional. Sin la prueba de corrección y completitud de NC (Rosenblatt 2017, no consultado). La condición de átomos de Ros21 Def. 2 se aplica también a los átomos T n (lectura del proyecto). ⋀∅ y ⋁∅ valen la unidad del pliegue (convención del proyecto: las fuentes no la fijan).
- Omitido: quantifiers; the proof of soundness and completeness of NC.
- Fuentes que faltan: Rosenblatt2017.

#### ST con T, sistema conjuntivo negado (R12 §4.3) (`r12-nc`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Fragmento proposicional con ¬ y ∧ solamente: R12 omite las reglas de ∨, ⊃ y ∃ (se obtienen por dualidad, p. 367). Sin = ni cuantificadores.
- Omitido: the rules of ∨, ⊃ and ∃ (R12 omits them); ∀ and =.

#### ST con T en 3SK (R12, sistema disyuntivo) (`st-3sk-t`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Fragmento proposicional. Las reglas de ∨ son de TB25, no de R12 (R12 las omite). Sin = ni cuantificadores.
- Omitido: ∀, ∃ and =; the rules of ∨ in R12 (it omits them).

#### ST con T (dos lados, Ripley 2013) (`st-t`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Fragmento proposicional: sin = ni cuantificadores. ∧ es primitivo con las reglas de G3c (en la fuente es definible).
- Omitido: ∀, ∃ and =; ∧ as a defined connective.

#### STTV (Bezerra y Erenfryd) (`sttv`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Sin semántica (ninguna fuente de la carpeta la da). La autorreferencia de TB25 (átomos Var* intersustituibles) se modela con nombres. Sin Zardini 2014 (donde están LVal y RVal de IKT+Val).
- Omitido: a semantics; IKT+Val; VP+ (TB25 p. 218); quantifiers.
- Fuentes que faltan: Zar14.

### Hilbert y deducción natural

#### E (Anderson-Belnap, Hilbert) (`ab-e`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor; E como sistema de teoremas (E1-E14, →E y &I), con □A := (A→A)→A solo dentro de E7. La asignación de números E1 y A2/A3 está deducida de la fuente, no impresa.
- Omitido: presentación de Fitch (FE); constantes t, f, T, F (postulados adicionales de la p. xxv); derivaciones desde hipótesis; búsqueda de pruebas.

#### EM (Anderson-Belnap, Hilbert) (`ab-em`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor; EM como sistema de teoremas.
- Omitido: presentación de Fitch (FEM); constantes t, f, T, F; derivaciones desde hipótesis; búsqueda de pruebas.

#### R (Anderson-Belnap, Hilbert) (`ab-r`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor; R como sistema de teoremas. Los axiomas de R se toman de AB92 p. xxiv (y DR02 p. 8), no de Tro92 p. 22 (errata, docs/errata-hilbert.md). t es la constante 1.
- Omitido: presentación de Fitch (FR); constantes f, T, F (postulados adicionales de la p. xxv); derivaciones desde hipótesis; búsqueda de pruebas.

#### R□ (Anderson-Belnap, Hilbert) (`ab-r-box`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor; R□ como sistema de teoremas (□I solo sobre teoremas).
- Omitido: presentación de Fitch (FR□); constantes f, T, F; derivaciones desde hipótesis; búsqueda de pruebas.

#### RM (Anderson-Belnap, Hilbert) (`ab-rm`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor; RM como sistema de teoremas (R1-R13 sin fusión ni t, más Mingle).
- Omitido: presentación de Fitch (FRM); fusión y t (extensión conservadora); derivaciones desde hipótesis; búsqueda de pruebas.

#### T (Anderson-Belnap, Hilbert) (`ab-t`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor; T como sistema de teoremas (A1-A14, →E y &I). Sin la presentación de Fitch.
- Omitido: presentación de Fitch (FT); constantes t, f, T, F y □ (postulados adicionales de la p. xxv); derivaciones desde hipótesis; búsqueda de pruebas.

#### C_ω (da Costa, Hilbert) (`c-omega`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor; C_ω proposicional como sistema de teoremas.
- Omitido: cálculos de predicados; derivaciones desde hipótesis; búsqueda de pruebas.

#### C₁ (da Costa, Hilbert) (`c1`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor; C₁ proposicional como sistema de teoremas. La fuente es expositiva («ni rigurosa ni completa», p. 497).
- Omitido: cálculos de predicados C*ₙ y C=ₙ; derivaciones desde hipótesis; búsqueda de pruebas.

#### C₂ (da Costa, Hilbert) (`c2`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor; el caso n = 2 de la familia Cₙ (la fuente da el esquema general para 1 < n < ω).
- Omitido: los demás Cₙ (n ≥ 4); cálculos de predicados; derivaciones desde hipótesis; búsqueda de pruebas.

#### C₃ (da Costa, Hilbert) (`c3`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor; el caso n = 3 de la familia Cₙ.
- Omitido: los demás Cₙ (n ≥ 4); cálculos de predicados; derivaciones desde hipótesis; búsqueda de pruebas.

#### E→ (Hilbert, fragmento implicacional de E) (`e-imp`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor. Se usa la axiomatización a la carta del Teor. 2 (con Restricted Assertion); la de la p. 9 con Specialised Assertion (4a) es equivalente según la fuente y su esquema es derivable aquí (tests derived).
- Omitido: conectivos distintos de →; derivaciones desde hipótesis; búsqueda de pruebas; Restricted Permutation (su esquema no está escrito en las páginas leídas).

#### LHJ de primer orden (Gentzen, intuicionista, Hilbert) (`fo-lhj`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador, sin búsqueda: el término de A[t/x] de los esquemas 2.51 y 2.52 se da, no se deduce.
- Omitido: derivaciones desde hipótesis; búsqueda de pruebas.

#### LHK de primer orden (Gentzen, clásico, Hilbert) (`fo-lhk`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador, sin búsqueda (LHJ de primer orden más A ∨ ¬A).
- Omitido: derivaciones desde hipótesis; búsqueda de pruebas.

#### H-CLL (Troelstra, Hilbert) (`h-cll`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: derivabilidad con hipótesis (Def. 7.4). Proposicional, con exponenciales; sin cuantificadores.
- Omitido: cuantificadores; búsqueda de pruebas.

#### H-ILL (Troelstra, Hilbert) (`h-ill`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: derivabilidad con hipótesis (Def. 7.4). Proposicional, con exponenciales; sin cuantificadores (axiomas (15), (16) y sus reglas).
- Omitido: cuantificadores; búsqueda de pruebas.

#### HA (Paoli, lógica afín con debilitamiento, Hilbert) (`ha`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: derivabilidad con hipótesis (Def. 2.31) y teoremas.
- Omitido: derivabilidad débil (Defs. 2.32-2.42); búsqueda de pruebas; teoremas F35-F128 como hechos salvo los transcritos de la imagen.

#### HC (Paoli, Hilbert) (`hc`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: derivabilidad con hipótesis (Def. 2.31) y teoremas.
- Omitido: derivabilidad débil (Defs. 2.32-2.42); búsqueda de pruebas; teoremas F35-F128 como hechos salvo los transcritos de la imagen.

#### HG (Paoli, Hilbert) (`hg`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: derivabilidad con hipótesis (Def. 2.31) y teoremas.
- Omitido: derivabilidad débil (Defs. 2.32-2.42); búsqueda de pruebas; teoremas F35-F128 como hechos salvo los transcritos de la imagen.

#### HK (Paoli, clásica, Hilbert) (`hk`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: derivabilidad con hipótesis (Def. 2.31) y teoremas.
- Omitido: derivabilidad débil (Defs. 2.32-2.42); búsqueda de pruebas; teoremas F35-F128 como hechos salvo los transcritos de la imagen.

#### HL (Paoli, lógica lineal, Hilbert) (`hl`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: derivabilidad con hipótesis (Def. 2.31) y teoremas.
- Omitido: derivabilidad débil (Defs. 2.32-2.42); búsqueda de pruebas; teoremas F35-F128 como hechos salvo los transcritos de la imagen.

#### HL^A (Paoli, afín, Hilbert) (`hl-a`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: derivabilidad con hipótesis (Def. 2.31) y teoremas.
- Omitido: derivabilidad débil (Defs. 2.32-2.42); búsqueda de pruebas; teoremas F35-F128 como hechos salvo los transcritos de la imagen.

#### HL^B (Paoli, con unidades aditivas, Hilbert) (`hl-b`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: derivabilidad con hipótesis (Def. 2.31) y teoremas.
- Omitido: derivabilidad débil (Defs. 2.32-2.42); búsqueda de pruebas; teoremas F35-F128 como hechos salvo los transcritos de la imagen.

#### HL^E (Paoli, con exponenciales, Hilbert) (`hl-e`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: derivabilidad con hipótesis (Def. 2.31) y teoremas.
- Omitido: derivabilidad débil (Defs. 2.32-2.42); búsqueda de pruebas; teoremas F35-F128 como hechos salvo los transcritos de la imagen.

#### HLuk (Paoli, Łukasiewicz infinitovaluada, Hilbert) (`hluk`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: derivabilidad con hipótesis (Def. 2.31) y teoremas.
- Omitido: derivabilidad débil (Defs. 2.32-2.42); búsqueda de pruebas; teoremas F35-F128 como hechos salvo los transcritos de la imagen.

#### HLuk₃ (Paoli, Łukasiewicz trivaluada, Hilbert) (`hluk3`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: derivabilidad con hipótesis (Def. 2.31) y teoremas.
- Omitido: derivabilidad débil (Defs. 2.32-2.42); búsqueda de pruebas; teoremas F35-F128 como hechos salvo los transcritos de la imagen.

#### HPL₂ (Paoli, Hilbert) (`hpl2`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: derivabilidad con hipótesis (Def. 2.31) y teoremas. El caso n = 2 de la familia HPLₙ.
- Omitido: derivabilidad débil (Defs. 2.32-2.42); búsqueda de pruebas; teoremas F35-F128 como hechos salvo los transcritos de la imagen.

#### HPL₃ (Paoli, Hilbert) (`hpl3`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: derivabilidad con hipótesis (Def. 2.31) y teoremas. El caso n = 3 de la familia HPLₙ.
- Omitido: derivabilidad débil (Defs. 2.32-2.42); búsqueda de pruebas; teoremas F35-F128 como hechos salvo los transcritos de la imagen.

#### HR (Paoli, relevante R, Hilbert) (`hr`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: derivabilidad con hipótesis (Def. 2.31) y teoremas.
- Omitido: derivabilidad débil (Defs. 2.32-2.42); búsqueda de pruebas; teoremas F35-F128 como hechos salvo los transcritos de la imagen.

#### HR^ND (Paoli, Hilbert) (`hr-nd`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: derivabilidad con hipótesis (Def. 2.31) y teoremas.
- Omitido: derivabilidad débil (Defs. 2.32-2.42); búsqueda de pruebas; teoremas F35-F128 como hechos salvo los transcritos de la imagen.

#### HRM (Paoli, Hilbert) (`hrm`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: derivabilidad con hipótesis (Def. 2.31) y teoremas.
- Omitido: derivabilidad débil (Defs. 2.32-2.42); búsqueda de pruebas; teoremas F35-F128 como hechos salvo los transcritos de la imagen.

#### HRM^ND (Paoli, Hilbert) (`hrm-nd`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: derivabilidad con hipótesis (Def. 2.31) y teoremas.
- Omitido: derivabilidad débil (Defs. 2.32-2.42); búsqueda de pruebas; teoremas F35-F128 como hechos salvo los transcritos de la imagen.

#### HRMI (Paoli, Hilbert) (`hrmi`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: derivabilidad con hipótesis (Def. 2.31) y teoremas. HRMI no es extensión de HL (le falta R2) y la fuente no la trata más (p. 70); la derivabilidad con hipótesis (solo modus ponens) es lectura del proyecto.
- Omitido: derivabilidad débil (Defs. 2.32-2.42); búsqueda de pruebas; teoremas F35-F128 como hechos salvo los transcritos de la imagen.

#### HRW (Paoli, Hilbert) (`hrw`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: derivabilidad con hipótesis (Def. 2.31) y teoremas.
- Omitido: derivabilidad débil (Defs. 2.32-2.42); búsqueda de pruebas; teoremas F35-F128 como hechos salvo los transcritos de la imagen.

#### LHJ (Gentzen, intuicionista, Hilbert) (`lhj`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor; la parte proposicional de LHJ. Falta el cálculo de predicados (esquemas 2.51, 2.52 y reglas de ∀ y ∃).
- Omitido: esquemas y reglas de cuantificadores; derivaciones desde hipótesis; búsqueda de pruebas.

#### LHK (Gentzen, clásico, Hilbert) (`lhk`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor; la parte proposicional de LHK (LHJ más A ∨ ¬A).
- Omitido: esquemas y reglas de cuantificadores; derivaciones desde hipótesis; búsqueda de pruebas.

#### R→ (Hilbert, fragmento implicacional de R) (`r-imp`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: R→ se axiomatiza como sistema de teoremas (sin derivaciones desde hipótesis). Es el fragmento implicacional supuesto de R (DR02 p. 7).
- Omitido: conectivos distintos de →; derivaciones desde hipótesis; búsqueda de pruebas.

#### T→ (Hilbert, fragmento implicacional de T) (`t-imp`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: T→ como sistema de teoremas (la fuente cita a AB 1975 §8.3.2 para la equivalencia de las variantes).
- Omitido: conectivos distintos de →; derivaciones desde hipótesis; búsqueda de pruebas.

#### TW→ (Hilbert, fragmento implicacional de TW) (`tw-imp`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el verificador y el Constructor: TW→ (= P-W, T-W) como sistema de teoremas.
- Omitido: conectivos distintos de →; derivaciones desde hipótesis; búsqueda de pruebas.

### Bunches y lógicas relevantes

#### BCK (lógica afín positiva) (`bn-bck`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Deducción natural de consecuciones con bunches (Res99 cap. 2, Tabla 2.4). Sin búsqueda de pruebas: verifica derivaciones dadas; la no derivabilidad se certifica por marcos ternarios (solidez, Teor. 11.20), nunca la validez.
- Omitido: negación y modalidades (cap. 3 de Res99); Cut como regla: es admisible (Teor. 2.38), no se declara; búsqueda de pruebas: ninguna (deducción natural sin propiedad de subfórmula); solo se verifican derivaciones dadas.

#### BSub (lógica básica de bunches, sin reglas estructurales) (`bn-bsub`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Deducción natural de consecuciones con bunches (Res99 cap. 2, Tabla 2.4). Sin búsqueda de pruebas: verifica derivaciones dadas; la no derivabilidad se certifica por marcos ternarios (solidez, Teor. 11.20), nunca la validez.
- Omitido: negación y modalidades (cap. 3 de Res99); Cut como regla: es admisible (Teor. 2.38), no se declara; búsqueda de pruebas: ninguna (deducción natural sin propiedad de subfórmula); solo se verifican derivaciones dadas.

#### DBSub (BSub con coma extensional) (`bn-dbsub`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Deducción natural de consecuciones con bunches (Res99 cap. 2, Tabla 2.4). Sin búsqueda de pruebas: verifica derivaciones dadas; la no derivabilidad se certifica por marcos ternarios (solidez, Teor. 11.20), nunca la validez.
- Omitido: negación y modalidades (cap. 3 de Res99); Cut como regla: es admisible (Teor. 2.38), no se declara; búsqueda de pruebas: ninguna (deducción natural sin propiedad de subfórmula); solo se verifican derivaciones dadas.

#### E⁺ (entailment positivo) (`bn-e`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Deducción natural de consecuciones con bunches (Res99 cap. 2, Tabla 2.4). Sin búsqueda de pruebas: verifica derivaciones dadas; la no derivabilidad se certifica por marcos ternarios (solidez, Teor. 11.20), nunca la validez. Discrepancia de Res99: el rótulo y la p. 41 atribuyen a rPu que valga t→A ⇒ A, pero por las definiciones de las pp. 31-32 rPu da A ⇒ t→A y t→A ⇒ A pide rPo. Se implementa lo impreso (rPu) y se anota; ver BUN-E-01.
- Omitido: negación y modalidades (cap. 3 de Res99); Cut como regla: es admisible (Teor. 2.38), no se declara; búsqueda de pruebas: ninguna (deducción natural sin propiedad de subfórmula); solo se verifican derivaciones dadas.

#### J (lógica intuicionista, BCWK) (`bn-j`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Deducción natural de consecuciones con bunches (Res99 cap. 2, Tabla 2.4). Sin búsqueda de pruebas: verifica derivaciones dadas; la no derivabilidad se certifica por marcos ternarios (solidez, Teor. 11.20), nunca la validez. La regla CI no está en la Tabla 2.4 para esta lógica: A ⇒ (A→B)→B no se deriva (marco ternario LZ, Teor. 11.20; ficha marcos-ternarios §7.3); con CI sí (variante definida en el test, no registrada). La negación ∼A := A→⊥ no se declara como abreviatura.
- Omitido: negación y modalidades (cap. 3 de Res99); Cut como regla: es admisible (Teor. 2.38), no se declara; búsqueda de pruebas: ninguna (deducción natural sin propiedad de subfórmula); solo se verifican derivaciones dadas.

#### L (cálculo de Lambek asociativo) (`bn-l`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Deducción natural de consecuciones con bunches (Res99 cap. 2, Tabla 2.4). Sin búsqueda de pruebas: verifica derivaciones dadas; la no derivabilidad se certifica por marcos ternarios (solidez, Teor. 11.20), nunca la validez.
- Omitido: negación y modalidades (cap. 3 de Res99); Cut como regla: es admisible (Teor. 2.38), no se declara; búsqueda de pruebas: ninguna (deducción natural sin propiedad de subfórmula); solo se verifican derivaciones dadas.

#### LI (Lambek con identidad) (`bn-li`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Deducción natural de consecuciones con bunches (Res99 cap. 2, Tabla 2.4). Sin búsqueda de pruebas: verifica derivaciones dadas; la no derivabilidad se certifica por marcos ternarios (solidez, Teor. 11.20), nunca la validez.
- Omitido: negación y modalidades (cap. 3 de Res99); Cut como regla: es admisible (Teor. 2.38), no se declara; búsqueda de pruebas: ninguna (deducción natural sin propiedad de subfórmula); solo se verifican derivaciones dadas.

#### MALL⁺ (lineal positiva multiplicativa-aditiva) (`bn-mall`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Deducción natural de consecuciones con bunches (Res99 cap. 2, Tabla 2.4). Sin búsqueda de pruebas: verifica derivaciones dadas; la no derivabilidad se certifica por marcos ternarios (solidez, Teor. 11.20), nunca la validez.
- Omitido: negación y modalidades (cap. 3 de Res99); Cut como regla: es admisible (Teor. 2.38), no se declara; búsqueda de pruebas: ninguna (deducción natural sin propiedad de subfórmula); solo se verifican derivaciones dadas.

#### Lógica mínima de Johansson (BCWK[∧,∨,→]) (`bn-min`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Deducción natural de consecuciones con bunches (Res99 cap. 2, Tabla 2.4). Sin búsqueda de pruebas: verifica derivaciones dadas; la no derivabilidad se certifica por marcos ternarios (solidez, Teor. 11.20), nunca la validez.
- Omitido: negación y modalidades (cap. 3 de Res99); Cut como regla: es admisible (Teor. 2.38), no se declara; búsqueda de pruebas: ninguna (deducción natural sin propiedad de subfórmula); solo se verifican derivaciones dadas.

#### R⁺ (lógica relevante positiva) (`bn-r`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Deducción natural de consecuciones con bunches (Res99 cap. 2, Tabla 2.4). Sin búsqueda de pruebas: verifica derivaciones dadas; la no derivabilidad se certifica por marcos ternarios (solidez, Teor. 11.20), nunca la validez. La regla CI no está en la Tabla 2.4 para esta lógica: A ⇒ (A→B)→B no se deriva (marco ternario LZ, Teor. 11.20; ficha marcos-ternarios §7.3); con CI sí (variante definida en el test, no registrada).
- Omitido: negación y modalidades (cap. 3 de Res99); Cut como regla: es admisible (Teor. 2.38), no se declara; búsqueda de pruebas: ninguna (deducción natural sin propiedad de subfórmula); solo se verifican derivaciones dadas.

#### RM⁺ (R⁺ con mingle) (`bn-rm`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Deducción natural de consecuciones con bunches (Res99 cap. 2, Tabla 2.4). Sin búsqueda de pruebas: verifica derivaciones dadas; la no derivabilidad se certifica por marcos ternarios (solidez, Teor. 11.20), nunca la validez.
- Omitido: negación y modalidades (cap. 3 de Res99); Cut como regla: es admisible (Teor. 2.38), no se declara; búsqueda de pruebas: ninguna (deducción natural sin propiedad de subfórmula); solo se verifican derivaciones dadas.

#### T⁺ (ticket entailment positivo) (`bn-t`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Deducción natural de consecuciones con bunches (Res99 cap. 2, Tabla 2.4). Sin búsqueda de pruebas: verifica derivaciones dadas; la no derivabilidad se certifica por marcos ternarios (solidez, Teor. 11.20), nunca la validez. Rótulo reconstruido: la Tabla 2.4 imprime «DBBlP′W» y P′ no está definido en el libro; se toman las reglas B, Bp, lPu, lPo, W (R6.2 D1 del plan v1.1).
- Omitido: negación y modalidades (cap. 3 de Res99); Cut como regla: es admisible (Teor. 2.38), no se declara; búsqueda de pruebas: ninguna (deducción natural sin propiedad de subfórmula); solo se verifican derivaciones dadas.

#### TW⁺ (ticket entailment positivo sin contracción) (`bn-tw`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Deducción natural de consecuciones con bunches (Res99 cap. 2, Tabla 2.4). Sin búsqueda de pruebas: verifica derivaciones dadas; la no derivabilidad se certifica por marcos ternarios (solidez, Teor. 11.20), nunca la validez. Rótulo reconstruido: la Tabla 2.4 imprime «DBBlP′» y P′ no está definido en el libro; se toman las reglas B, Bp, lPu, lPo (R6.2 D1 del plan v1.1).
- Omitido: negación y modalidades (cap. 3 de Res99); Cut como regla: es admisible (Teor. 2.38), no se declara; búsqueda de pruebas: ninguna (deducción natural sin propiedad de subfórmula); solo se verifican derivaciones dadas.

#### HST (Fjellstad) (`hst`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Equivalencia con G3SKω [D], no afirmada por Fje22: la comparación de las reglas de Def. 3.2 con g3sk-omega y g3sk-half es de la ficha (hst.md, duda 1), y Fje22 no cita a CTL22. Lenguaje reducido a ¬, ∨ y λ (∧ y ⊃ son abreviaturas en la fuente). Sin EHST (la etiqueta ω solo traslada la del nivel: ver encode.label_from) y sin las semánticas de rebanada con árbol de etiquetas arbitrario más allá de lo que ya da g3sk-omega.
- Omitido: EHST (ωL, ωR); ∧ and ⊃ as primitives.

#### LR⁺ (Gentzen de R⁺, Dunn-Restall) (`lr-plus`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Gentzen de LR⁺ (DR02 §4.9) con permutación implícita (`ac: multiset`), contracción de `;` y de `,` y adelgazamiento solo con `,`. Diferencias con la fuente: (1) el antecedente nunca es vacío: `t ⇒ A` hace de `⇒ A` (AB92 §61; el formato no tiene un vacío sin reglas de unidad) y el axioma `⇒ t` es la identidad `t ⇒ t`; (2) el Cut de DR02, que sustituye varias ocurrencias y usa `t` si el antecedente es vacío, no se declara (la búsqueda es sin corte). [D]: la regla `dist_comma` es derivada, no está en la fuente. BUN-LR-04 a 07 solo en documentación.
- Omitido: Cut de DR02 (varias ocurrencias; con t si el antecedente es vacío); antecedente vacío (se usa t ⇒ A); negación de R.

### Display, hipersecuentes y modales

#### DK (lógica display de Wansing para K) (`dk`)

- Cálculo display sin semántica asociada en CqenT (completitud fuerte respecto de K, Cor. 3.18, no se verifica).
- Omitido: semantics.

#### DKt (lógica display de Wansing para Kt) (`dkt`)

- Cálculo display sin semántica asociada en CqenT (la completitud respecto de Kt, Teor. 3.17, no se verifica). Corte (admisible, Teor. 3.14) fuera de la búsqueda.
- Omitido: semantics.

#### DL modal de Belnap, sistema B (Brouwer) (`dl-bm`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Familia modal de Belnap con los postulados del sistema B (común: KI, KI⊢WI, C∘, W∘, I*+, I*−; además I−, CI/I, W, Brw; p. 402). Sin semántica de estructuras relacionales (K, D, R): solidez afirmada y completitud no demostrada en la fuente (p. 401). Los demás sistemas modales de la familia (normal, M, S4, S5, S2, S3, intuicionista, deóntica) y (K⊢WI) quedan fuera.
- Omitido: semantics; otros sistemas modales de la familia; (K⊢WI), p. 385.

#### LR (cálculo display de Paoli para la lógica relevante R) (`dl-lr`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Cálculo display LR de Paoli (R sin la implicación intuicionista, que solo aparece como \ entre estructuras). Las reglas operacionales de LR⁺ (∧R, ∨R, →R, ⊗R) se leen de DR02 §4.9 (las del tensor, lectura nuestra [D]); (⊕R) está corregida (X en la conclusión, plan D9). Falta la regla de distribución (D.) que Pao02 cita en p. 135 y la ficha no transcribe: la segunda prueba de DSP-53 queda pendiente. La buena formación por tipos (antecedente/consecuente) se comprueba al instanciar una regla (`sort`, R11); un objetivo mal tipado escrito a mano no se rechaza al hacer match. Sin semántica (completitud respecto de R, Prop. 4.7, no se verifica). Sin eliminación del corte (Prop. 4.8) en el motor.
- Omitido: semantics; regla (D.) de distribución; eliminación del corte (Prop. 4.8).

#### DL{r} (lógica display relevante de Belnap) (`dl-r`)

- Solo la familia r de Belnap (reglas estructurales I+, I-, I*+, I*-, B, C, W). Sin semántica de marcos ternarios: la relación con R (DSP-13) queda sin probar (nota «Añadido en prueba», p. 398).
- Omitido: semantics.

#### DL{r,b} (display: familia relevante con negación booleana) (`dl-rb`)

- Dos familias de Belnap, r y b (sec. 5.2). Los conectivos y operadores de la segunda llevan el índice b. Sin semántica: la relación con CR/RC (DSP-13) queda sin probar.
- Omitido: semantics.

#### DLC (lógica display de Wansing para LC) (`dlc`)

- La regla (r.3) = X⇒Y ; •X⇒Y ; *•*X⇒Y / •*•*X⇒Y (Def. 11.9 y Tabla V) está incluida [D]: identificarla con la (.3) de la Def. 11.12 es lectura nuestra (la definición solo nombra (.3)). Solo ∘ᵢ (lectura de ⊃ₕ, p. 177), sin ∘ᶜ; (I) son (I±)ll y (I±)rl. No se usa la presentación de Goré con comunicación. (A⊃ₕB) ∨ (B⊃ₕA) no se deriva con las reglas ∨ de la ficha. Sin semántica asociada.
- Omitido: semantics.

#### DS5 (lógica display de Wansing para S5) (`ds5`)

- Cálculo display sin semántica asociada en CqenT (la completitud respecto de S5, Teor. 11.8, no se verifica). Corte fuera de la búsqueda. Las reglas (rT), (r4) y (rB) son de un solo sentido; la alternativa 5′ de la p. 181 está en ds5-5. B se deriva sin corte y 5 con corte (a mano, verificados por el núcleo).
- Omitido: semantics.

#### DS5 con 5′ (variante de Wansing para S5) (`ds5-5`)

- Alternativa de la p. 181: (rT) y 5′ en lugar de (r4) y (rB), en un solo sentido. B y 5 se derivan sin corte (a mano, verificados por el núcleo). Cálculo display sin semántica asociada en CqenT (la completitud respecto de S5 no se verifica). Corte fuera de la búsqueda.
- Omitido: semantics.

#### HFLe (hipersecuentes para FLe) (`hfle`)

- Constantes según el Anexo R1: el 0 de CGT08 es el id bot (Γ ⇒ / Γ ⇒ 0) y su ⊥ es el id zero; · es la fusión. Contexto lateral aditivo y axiomas con contexto (Fig. 1). Componentes de una conclusión (el stoup de la Def. 5.1). Sin semántica: la de FLe-álgebras (Lema 8.1, Teor. 8.3 y 8.5) no está implementada; sus teoremas de solidez y completitud quedan como enunciados.
- Omitido: semántica algebraica (Lema 8.1); regla (wnm) (Ej. 6.5).

#### HFLe+(com) (`hfle-com`)

- HFLe más (com). CGT08 nota 1 de la Fig. 2: (com) equivale a la prelinealidad solo con debilitamiento (FLew); aquí no hay debilitamiento y (com) equivale a la linealidad con ∧1 (P′₃). HFLewc+(com) es el cálculo sin corte para Gödel (HYP-16, afirmación de la fuente).
- Omitido: semántica algebraica (Lema 8.1); regla (wnm) (Ej. 6.5).

#### GLC (hipersecuentes para LC) (`hyper-glc`)

- Los componentes tienen una sola conclusión (Wan98 p. 174, como LJ). Wansing imprime solo la partición intuicionista y la comunicación; las reglas booleanas y estructurales internas (con corte y contracción izquierda) son la reconstrucción del lector [D] por un lift aditivo de las reglas de LJ, con contexto lateral aditivo. Sin constantes. Semántica: solo refutador por la matriz de Gödel de tres valores, un modelo de LC (sound_only: no prueba nada; la cadena de tres elementos no es completa para LC). Completitud y eliminación del corte: no probadas en la fuente (cita a Avron).
- Omitido: completitud y eliminación del corte (Avron, no está en la biblioteca); constantes ⊤ y ⊥.
- Fuentes que faltan: Avron 1991b.

#### GS5 (hipersecuentes para S5) (`hyper-gs5`)

- □ primitivo y ◇A := ¬□¬A. Wansing imprime solo (⇒□), (□⇒) y la partición modalizada; las reglas booleanas y estructurales internas son la reconstrucción del lector [D] por un lift aditivo de las reglas de LK, con contexto lateral aditivo. Sin semántica (la sección no la da); la no validez en S4 de HYP-15 se prueba con el refutador de modal-s4. La regla (⇒□) no es débilmente explícita (Wan98 p. 172).
- Omitido: completitud y eliminación del corte (Avron, no está en la biblioteca).
- Fuentes que faltan: Avron 1991b.

#### LŁuk3′ (hipersecuentes para Ł₃) (`hyper-lluk3`)

- Lenguaje de Pao02 (¬, →, ⊗, ⊕ = ⅋ del proyecto, ∧, ∨, 1, 0 = ⊥ del proyecto). Contexto lateral multiplicativo; Id, 1R y 0L sin contexto lateral, como los imprime la fuente. Sin contracción interna. Semántica exacta: un hipersecuente vale si, en toda valuación de Ł₃, algún componente tiene traducción ⊗Γ → ⊕Δ de valor 1 (Def. 4.6, Prop. 4.4: la ⇒ de la Prop. 4.4 no se prueba en la fuente). GL3 de Wansing (lenguaje ⊃, ¬, ∧, ∨) queda fuera de v1.1. Mx (Mix) y las demás reglas externas se prueban con el kernel, pero la búsqueda hacia atrás de Mx es costosa y no completa.
- Omitido: GL3 (Wan98 p. 173); completeness proof (Pao02 Prop. 4.4, only cited).

#### LRM (hipersecuentes para RM) (`hyper-lrm`)

- LRMI con RM1 y RM2 cambiadas por Com y sin la restricción Γ ∪ Δ ≠ ∅ en ∨L y ∧R (Def. 4.8, p. 126). Conserva Split: es la lectura literal de la Def. 4.8, que no lo menciona (relectura L5.2a: certeza media; la derivación de MR de la p. 126 no lo usa). Fácil de revertir quitando hyper-pao02-split. Sin corte; sin semántica.
- Omitido: completitud respecto de RM (Avron 1987, no está en la biblioteca).
- Fuentes que faltan: Avron 1987.

#### LRMI (hipersecuentes para RMI) (`hyper-lrmi`)

- Como LLuk3′ salvo: contracción interna CL, CR en lugar de debilitamientos; ∨L y ∧R exigen Γ ∪ Δ ≠ ∅; Mx se reemplaza por RM1, RM2 y Split (Def. 4.7, p. 126). Sin corte (cálculo sin corte de Avron, citado sin prueba). Sin semántica: la fuente no enuncia completitud ni traducción para RMI en esa sección.
- Omitido: completitud respecto de RMI (Avron 1991b, no está en la biblioteca).
- Fuentes que faltan: Avron 1991b.

#### K (cálculo de secuentes modal) (`modal-k`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo el cálculo con □ primitivo y ◇A := ¬□¬A. Cada regla modal lleva contexto lateral (debilitamiento ya aplicado; con contexto vacío es la regla impresa). La solidez respecto de los marcos de Kripke no figura en las fuentes disponibles: el refutador es una ayuda no certificada, y la ausencia de contramodelo no prueba validez. La completitud sin corte no se afirma (complete: false).
- Omitido: cuantificadores; otras lógicas modales de la p. 6 (KD, KB, S4Grz, S4.3, KD45).
- Fuentes que faltan: Kripke 1963; Ohnishi y Matsumoto 1957-59.

#### K4 (cálculo de secuentes modal) (`modal-k4`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- LK4: (⇒□)₂ [Wan98 p. 5]. Contexto lateral y refutador como en K (no certificado).
- Omitido: cuantificadores.
- Fuentes que faltan: Kripke 1963; Ohnishi y Matsumoto 1957-59.

#### S4 (cálculo de secuentes modal) (`modal-s4`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- LS4: (⇒□)₀ con Γ vacío y (□⇒)₀ [Wan98 p. 5]. Contexto lateral y refutador como en K (no certificado).
- Omitido: cuantificadores.
- Fuentes que faltan: Kripke 1963; Ohnishi y Matsumoto 1957-59.

#### S5 (cálculo de secuentes modal) (`modal-s5`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- LS5: (⇒□)₀ y (□⇒)₀ [Wan98 p. 5]. Marco: relación de equivalencia. Contexto lateral y refutador como en K (no certificado).
- Omitido: cuantificadores.
- Fuentes que faltan: Kripke 1963; Ohnishi y Matsumoto 1957-59.

#### S5 con ◇ primitivo (`modal-s5d`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- S5 con ◇ primitivo y □A := ¬◇¬A, con (⇒◇)₀ y (◇⇒)₀ [Wan98 p. 5]. La nota 4 (p. 5) advierte que con estas reglas no se prueba la dualidad entre □ y ◇ (MOD-16, sin test). Refutador no certificado.
- Omitido: cuantificadores.
- Fuentes que faltan: Kripke 1963; Ohnishi y Matsumoto 1957-59.

#### T = KT (cálculo de secuentes modal) (`modal-t`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- LKT: (⇒□)₁ con (□⇒)₀. El texto reemplaza (⇒□)₀ por (⇒□)₁ y no repite la regla izquierda: incluirla es lectura nuestra [D] (ficha modal, duda 2). Contexto lateral y refutador como en K (no certificado).
- Omitido: cuantificadores.
- Fuentes que faltan: Kripke 1963; Ohnishi y Matsumoto 1957-59.

### Primer orden y KLM

#### G0c de primer orden (Negri y von Plato) (`fo-g0c`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- G0c de primer orden de Negri y von Plato; no es LK de Gentzen 1935, cuyas reglas están en los Abschnitte II–III, fuera de la carpeta. Sin decisión: el refutador solo busca modelos finitos clásicos con 1 ≤ |D| ≤ 3, y no encontrar contramodelo no prueba nada.
- Omitido: GN; GM.

#### G0i de primer orden (Negri y von Plato) (`fo-g0i`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- G0i de primer orden de Negri y von Plato; no es LJ de Gentzen 1935, cuyas reglas están en los Abschnitte II–III, fuera de la carpeta. Sin decisión: el refutador solo busca modelos finitos clásicos con 1 ≤ |D| ≤ 3, y no encontrar contramodelo no prueba nada.
- Omitido: GN; GM.

#### LPQ (lógica de la paradoja de primer orden, Priest) (`fo-lpq`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Solo semántica: Priest no da un cálculo de secuentes para LPQ (III.16). El refutador exige |D| ≥ 1 y mira modelos finitos (hasta 3); no encontrar contramodelo no prueba validez.
- Omitido: sequent calculus; constants and function symbols.

#### KLM CL (CT; acumulativo con bucles) (`klm-cl`)

- Fragmento: la definición cubre solo una parte de la lógica de la fuente.
- Loop es una familia de reglas, una por k: solo se incluyen k = 2 y k = 3. Universo: todas las valuaciones; la base K entra como hipótesis; la búsqueda no usa LLE, RW ni Loop.
- Omitido: Loop (k > 3).
