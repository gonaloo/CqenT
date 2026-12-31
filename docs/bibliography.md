# Bibliografía de CqenT

Las siglas son las que usan `docs/logic-format.md`, los metadatos de cada
lógica (`sources:` en `logics/*.yaml`) y los títulos de los tests de `tests/facts/`.
CqenT implementa ideas y definiciones matemáticas de estas obras; no reproduce su texto.
Los PDF no se distribuyen con el repositorio: `Fuentes/` es la carpeta local del autor con las copias
consultadas, y las «fichas» y el «plan» que se mencionan son notas de trabajo internas, no publicadas.

Contrastada en C4 (2026-12-21) con la portada o primera página de cada PDF de `Fuentes/`. Convención: un dato sin marca
está leído en el propio PDF; «(sin verificar)» indica que no figura en el PDF y viene de la cita en otra fuente de la
carpeta (que se nombra) o de memoria. Las siglas alternativas que usan fichas, tests y YAML son alias de la principal
(ver «Alias de siglas», al final).

## Fuente de referencia

- **PD23** — F. Pailos y B. Da Ré, *Metainferential Logics*, Trends in Logic 61, Springer (Springer Nature Switzerland),
  2023. ISBN 978-3-031-44381-7 (eBook). doi:10.1007/978-3-031-44381-7. Edición de referencia (no se usan borradores).
  La numeración de niveles de CqenT (decisión D9) es la del capítulo 2.
- **TB25** — P. Teijeiro y E. A. Barrio (eds.), *Metainferences in Substructural Logics*, Synthese Library 528 (Studies in
  Epistemology, Logic, Methodology, and Philosophy of Science), Springer Nature Switzerland, 2026. ISBN 978-3-032-05449-4
  (eBook). doi:10.1007/978-3-032-05449-4. Confirmado en la página de derechos del PDF (la portada ordena los editores
  Teijeiro, Barrio). El capítulo 4 (J. S. Toranzo Calderón y M. Zirattu, §4.5) aporta 3SK y 3WK; el cap. 5 es de
  M. Álvarez Lisboa, Y. Buzoku y M. Rubin.

## Cálculos clásicos e intuicionistas

- **Gen35** (= **Gen35b**) — G. Gentzen, "Untersuchungen über das logische Schließen II", *Mathematische Zeitschrift* 39
  (1935), 405–431. El ejemplar `BF01201363` contiene el Abschnitt IV (aplicaciones del Hauptsatz, pp. 405–417) **y** el
  Abschnitt V (cálculos LHJ/LHK y equivalencias con NJ/NK y LJ/LK, pp. 417–431); la descripción previa («solo el
  apartado IV») era incompleta.
- **Gen35a** — G. Gentzen, "Untersuchungen über das logische Schließen I", *Mathematische Zeitschrift* 39 (1935), 176–210.
  Contiene los Abschnitte II (cálculos LJ/LK) y III (Hauptsatz). Está en `Fuentes/PPN266833020_0039.pdf` como tomo completo
  escaneado (783 págs.; página impresa = página del PDF − 5), **sin capa de texto**: solo se leyeron a ojo la portada, la
  Übersicht (pp. 176–177) y la p. 209 (`docs/fichas/inventario-otros.md`). Los resultados de LK/LJ se apoyan en NvP01 y Gen35b.
- **NvP01** — S. Negri y J. von Plato, *Structural Proof Theory*, Cambridge University Press, 2001 (la copia es la impresión
  digital de 2008). Cálculos G3cp y G3ip (caps. 2 y 3).
- **Res99** (`Res00` en tests y fichas antiguas) — G. Restall, *An Introduction to Substructural Logics*, Routledge, 1.ª ed., 2000. La página
  de derechos dice «First published 2000» (© 2000); la ficha de catalogación y el prefacio dicen 1999, de ahí la sigla
  `Res99`, que se conserva por compatibilidad con los ids de hechos (bunches 10.2-8). Se cita como Restall (2000).
  ISBN 0-415-21533-1 (tapa dura).

## Lógicas subestructurales

- **Pao02** — F. Paoli, *Substructural Logics: A Primer*, Trends in Logic 13, Kluwer Academic Publishers, 2002 (la copia es la
  reimpresión en rústica de la 1.ª ed.). LK, LJ, LL, LA, LR_ND, Lambek y el fragmento Ł3 de la lectura por pliegues.
- **Gir87** — J.-Y. Girard, "Linear logic", *Theoretical Computer Science* 50 (1987), 1–102 (North-Holland).
- **Tro92** — A. S. Troelstra, *Lectures on Linear Logic*, CSLI Lecture Notes 29, CSLI Publications (Stanford), 1992.
- **Lam58** — J. Lambek, "The mathematics of sentence structure", *American Mathematical
  Monthly* 65(3) (1958), 154–170.
- **DR02** — J. M. Dunn y G. Restall, "Relevance Logic", en D. Gabbay y F. Guenthner (eds.), *Handbook of Philosophical
  Logic*, 2.ª ed., vol. 6, Kluwer, 2002 (sin verificar: la copia `rle.pdf` no lleva portada de la edición; año y volumen
  son los habituales de la cita).

## Lógicas metainferenciales y sus cálculos

- **DP22** — B. Da Ré y F. Pailos, "Sequent-Calculi for Metainferential Logics", *Studia
  Logica* 110 (2022), 319–353. doi:10.1007/s11225-021-09967-w.
- **CTL22** — P. Cobreros, E. La Rosa y L. Tranchini, "Higher-level Inferences in the
  Strong-Kleene Setting: A Proof-theoretic Approach", *Journal of Philosophical Logic* 51
  (2022), 1417–1452. doi:10.1007/s10992-021-09639-z.
- **R12** (alias `Rip12`) — D. Ripley, "Conservatively extending classical logic with transparent truth",
  *Review of Symbolic Logic* 5(2) (2012), 354–378. doi:10.1017/S1755020312000056.
- **G23** — R. Golan, "On the Metainferential Solution to the Semantic Paradoxes", *Journal
  of Philosophical Logic* (recibido 5-10-2021, aceptado 25-9-2022). doi:10.1007/s10992-022-09688-y. La primera página del
  PDF no trae volumen ni páginas (sin verificar); se fecha en 2022 y la sigla `G23` se conserva por compatibilidad.

## Material de apoyo (solo orientación; no se usó para resultados)

- T. Jebelean, *Introduction to Sequent Calculus*, tutorial, 2020 (sigla `Jeb20`, ver abajo).
- **TS00** — A. S. Troelstra y H. Schwichtenberg, *Basic Proof Theory*, 2.ª ed., Cambridge Tracts in Theoretical Computer
  Science 43, Cambridge University Press, 1996, 2000. Solo la vista previa (front-matter).
- **Gal08** — N. Galatos, diapositivas «Residuated lattices», SSAOS, Trest, 2008 (`Residuated_Lattices_…`). El subtítulo
  del nombre de archivo no figura en la primera diapositiva (sin verificar).
- `BOOK_Metainferential_Theories.pdf` es un borrador previo de PD23: **no se usa**; la edición de referencia es la publicada.
- `bussproofs.zip` y `ebproof.zip` son paquetes LaTeX de la exportación, no fuentes bibliográficas.
- `s1079898600000895.pdf`: reseñas de una revista de la ASL (doi:10.1017/S1079898600000895), con la de Metcalfe, Olivetti
  y Gabbay, *Proof Theory for Fuzzy Logics*, Springer, 2009. Ninguna ficha ni lógica la cita.

## Fuentes agregadas en v1.1

- **AL05** — A. Avron e I. Lev, "Non-deterministic Multiple-valued Structures", *Journal of
  Logic and Computation* 15(3) (2005), 241–261. doi:10.1093/logcom/exi001.

### Sistemas Hilbert y deducción natural (P1.5)

- **AB92** — A. R. Anderson, N. D. Belnap y J. M. Dunn, *Entailment: The Logic of Relevance and
  Necessity*, vol. II, Princeton University Press, 1992; «Summary Review of Volume I»,
  pp. xxiii–xxvii (sistemas T, E, R, EM, RM y R□ en forma Hilbert, p. xxiv–xxv). Año 1992 (sin verificar en la copia: no
  conserva la página de derechos; coincide con la cita de DR02).
- **dC74** — N. C. A. da Costa, «On the theory of inconsistent formal systems», *Notre Dame
  Journal of Formal Logic* 15(4) (1974), 497–510. Sistemas C₁, Cₙ y C_ω (pp. 498–501).
- **Gen35b** — es la obra **Gen35** de arriba (Gentzen, *Untersuchungen über das logische
  Schließen II*); el Abschnitt V (equivalencia de LHJ, NJ y LJ, y de LHK, NK y LK) está en las
  pp. 417–429. Los metadatos usan la sigla `Gen35`.
- **AC18** — H. Antunes y V. Ciccarelli, reseña de W. Carnielli y M. Coniglio, *Paraconsistent
  Logic: Consistency, Contradiction and Negation*, *Manuscrito* 41(2) (2018), 111–122. Solo
  describe mbC (p. 113) sin dar todos los axiomas: mbC queda en `missing_sources` (V33).
- Las siglas **DR02**, **Pao02**, **Tro92** y **NvP01** son las de arriba; se usan las pp. 7–15
  de DR02, el cap. 2 §3–§4 de Pao02, los caps. 6 y 7 de Tro92 y §1.2, §8.1 y §8.6 de NvP01. La
  errata de Tro92 p. 22 está en `docs/errata-hilbert.md`.

## Fuentes agregadas en v1.1 (matrices, P1.4)

- **Bel77** — N. D. Belnap, «A useful four-valued logic», en J. M. Dunn y G. Epstein (eds.), *Modern Uses of
  Multiple-Valued Logic*, Reidel, 1977, 5–37. Parte I, pp. 13–16. La tabla de la negación de p. 13 es una errata
  (ver `docs/errata-matrices.md`).
- **AB92** (sigla ya definida arriba) — para las matrices se usan §34.1 (p. 34), §74.11 (pp. 469–470: cadenas de
  Sugihara) y §§80–81 (pp. 492 y 513).
- **Mal04** — G. Malinowski, «Inferential Intensionality», *Studia Logica* 76 (2004), 3–16. q-matrices y
  el álgebra L de cuatro elementos (§§3–4, pp. 9–14).
- **Boc81** — D. A. Bochvar, «On a three-valued logical calculus and its application to the analysis of the
  paradoxes of the classical extended functional calculus», trad. M. Bergmann, *History and Philosophy of
  Logic* 2 (1981), 87–112 (original de 1937). §2, pp. 91–99.
- **SZMMD** — D. Szmuc y T. M. Ferguson, *Meaningless Divisions* (preprint; el PDF `SZMMDv1` no trae año ni revista:
  sin verificar si se publicó y dónde). Conectivos externos (Fig. 2, p. 12), Kw₃, PWK, S0, wST y wSTE (§§3–4, pp. 6–25).
- **dC74** (sigla ya definida arriba) — para la matriz se usa el Teorema 2 (p. 499): tres valores que refutan quince
  esquemas en C₁.
- **Pri79** — G. Priest, «The logic of paradox», *Journal of Philosophical Logic* 8 (1979), 219–241. §III,
  pp. 226–229.

## Variantes de Gentzen y subestructurales de la Tanda 1 (v1.1, P1.3a)

- **DaRe21** (alias `DR21`) — B. Da Ré, «Structural Weakening and Paradoxes», *Notre Dame Journal of Formal Logic* 62(2)
  (2021), 369–398. Cálculo `S_CL` y CLNW (Defs. 2.1 y 3.1, pp. 371 y 374), Prop. 3.8 (p. 377) y Rems. 3.3–3.15
  (pp. 376–383). El doi 10.1215/00294527-2021-0018 que da una ficha no figura en el PDF (sin verificar).
- **Jeb20** — T. Jebelean, *Introduction to Sequent Calculus*, tutorial, RISC-Linz (Johannes Kepler University), 4 de mayo de
  2020. Cálculo Not-And (§3.2, pp. 11–17).
- **NvP01** (sigla ya definida arriba) — además de G3cp y G3ip: G0i y G0c (§5.1), G3ipm (§5.3), Gem-at (§5.4),
  G4ip (§5.5), Wem-at y Raa-at (§§7.1–7.2). G3LC (§7.3) se implementa en P4.3a; GN y GM (§5.2) no se implementan
  (solo documentación).
- **Pao02**, **Tro92**, **TB25**, **DR02** (siglas ya definidas) — LLΛ, LC, LG, LRM_ND, LCM y LPL_n (Pao02
  §2.5–§2.6), FL_σ y lógica básica B⁰ (Pao02 Ap. B.2–B.3), CL_if, CL*_if y CLL_if (Tro92 cap. 4), CL^M, CL^→ y el
  cálculo de la p. 185 (TB25 §5.2.4.3, Rubin et al.), 3WK (TB25 §4.5) y LR→ (DR02 §4.6).

## Cálculos con reglas de eliminación y erratas (v1.1, P1.3b)

- **TB25** (sigla ya definida) — LK⁻ᶜ₊ᴇ (Def. 3.2.3, p. 62), LK⁻ⁱ y LK⁻ⁱ₊ᴇ (Defs. 4.1.1–4.1.2, p. 106), LK⁻ⁱ₊ᴇ₋ɪ
  (Def. 4.1.3, p. 107); Ejs. 25 y 34 (pp. 63 y 73), Fact 3.3.3 (p. 72), rangos locales (Facts 3.3.10–3.3.11, 4.2.7–4.2.9,
  pp. 75–77 y 113–115) y los teoremas de derivabilidad por validez local (Teors. 3.3.29, 3.3.31, 4.2.15–4.2.17,
  pp. 84, 88 y 119–121; páginas impresas, las de `docs/fichas/schutte-eliminacion.md`).
- **DaRe21** (sigla ya definida) — erratas de las Obs. 3.3 (i) y 3.14 (pp. 376 y 382), con el cálculo de la Def. 2.1
  (p. 371) como referencia: `docs/errata-gentzen.md`.

## Verdad transparente y autorreferencia (v1.1, P2.1)

Fuentes de las tablas de nombres de `logics/names/`.

- **Zar11** — E. Zardini, "Truth without Contra(di)ction", *Review of Symbolic Logic* 4(4) (2011), 498–535.
  doi:10.1017/S1755020311000177.
- **Rip13** — D. Ripley, "Paradoxes and Failures of Cut", *Australasian Journal of Philosophy* 91(1) (2013), 139–164.
  doi:10.1080/00048402.2011.630010. El PDF es la versión en línea de enero de 2012 (paginada 1–26); volumen y páginas de 2013
  tomados de la cita de Rip13 en dos fuentes de la carpeta (sin verificar en el propio PDF).
- **Fre16** — R. French, "Structural Reflexivity and the Paradoxes of Self-Reference", *Ergo* 3(5) (2016), 113–131.
  doi:10.3998/ergo.12405314.0003.005.
- **Ros21** — L. Rosenblatt, "On structural contraction and why it fails", *Synthese* 198 (2021), 2695–2720.
  doi:10.1007/s11229-019-02241-6.
- **BM13** — J. Beall y J. Murzi, "Two Flavors of Curry's Paradox", *Journal of Philosophy* 110(3) (2013), 143–165.
  doi:10.5840/jphil2013110336. El PDF es un borrador del 27-11-2011; volumen, páginas y doi vienen de la cita en TB25
  (sin verificar en el PDF).
- **MP14** — E. Mares y F. Paoli, "Logical Consequence and the Paradoxes", *Journal of Philosophical Logic* 43(2–3) (2014),
  439–469. El PDF es una preimpresión del 15-6-2012 sin esos datos; volumen y páginas vienen de la cita en TB25
  (sin verificar en el PDF).
- **RRM13** — L. Rabern, B. Rabern y M. Macauley, "Dangerous Reference Graphs and Semantic Paradoxes", *Journal of
  Philosophical Logic* 42(5) (2013), 727–765. doi:10.1007/s10992-012-9246-2.
- **LZ11** — D. López de Sa y E. Zardini, "No-no. Paradox and consistency", *Analysis* 71(3) (2011), 472–478.
  doi:10.1093/analys/anr044.
- **Kri75** — S. Kripke, "Outline of a Theory of Truth", *Journal of Philosophy* 72(19) (1975), 690–716.
- **GB93** — A. Gupta y N. Belnap, *The Revision Theory of Truth*, MIT Press (Bradford Books), 1993. Solo se dispone de una
  copia de texto con errores de OCR: se cita como «GB93 (OCR)» y lo calculado y no leído va marcado [D] en la ficha.
- **Yab85** — S. Yablo, "Truth and Reflection", *Journal of Philosophical Logic* 14(3) (1985), 297–349.

## Cálculos y semánticas con T (v1.1, P2.2)

Además de las siglas de P2.1 (Zar11, Rip13, Fre16, Ros21, BM13, MP14, RRM13, LZ11, Kri75), de R12, PD23, G23, DaRe21
y TB25 (definidas arriba):

- **Zar19** — E. Zardini, "Instability and Contraction", *Journal of Philosophical Logic* 48 (2019), 155–188.
  doi:10.1007/s10992-018-9483-0. §6, pp. 183–184: IKT proposicional con `t` y `f` (`ikt-tf`); Teor. 2, p. 185.
- **BRT15** — E. Barrio, L. Rosenblatt y D. Tajer, "The Logics of Strict-Tolerant Logic", *Journal of Philosophical Logic*
  44(5) (2015), 551–571. doi:10.1007/s10992-014-9342-6. ST⁺ y sus metainferencias (Defs. 1–10, pp. 553–565).
- **BPS20** — E. Barrio, F. Pailos y D. Szmuc, "A Hierarchy of Classical and Paraconsistent Logics", *Journal of
  Philosophical Logic* 49(1) (2020), 93–120. doi:10.1007/s10992-019-09513-z. Título sin verificar (puesto de memoria; se contrasta
  con el PDF `s10992-019-09513-z` en v1.2). Def. 3.7 (`lower`), Lema 4.15 y Teor. 4.16 (pp. 103–111): la bajada de nivel como traducción
  (`logics/translations.yaml`, P4.1b).
- **DARMD** — B. Da Ré, F. Pailos, D. Szmuc y P. Teijeiro, "Metainferential Duality" (preprint; el PDF `DARMDv1` no trae año,
  revista ni doi: sin verificar si se publicó y dónde). Defs. 16, 18 y 20 (p. 20): τ₁, la metainferencia-correlato y la dual
  por traducción.
- **CERvR20** — P. Cobreros, P. Égré, D. Ripley y R. van Rooij, "Inferences and Metainferences in ST", *Journal of
  Philosophical Logic* 49 (2020), 1057–1077. doi:10.1007/s10992-020-09560-x. Parte proposicional con `⊤`, `⊥` y `λ`.

## Metasecuentes y Val (v1.1, P2.3)

Sin siglas nuevas: se usan las de arriba. Dónde se usa cada una:

- **Fre16** — §4, p. 120: metasecuentes (`S ⇒ s` es válido en LKR si `s` se deriva con hojas en `S`: `core/search/hyp.ts`); p. 121: LKR+
  (las inversas, `derive: inverses`); p. 116: las reglas VL y VR de Val (de Zardini 2013/2014, **fuente secundaria**: ver
  «Obras no consultadas»). Lógicas `lkr`, `lkr-plus` y `lkr-val`. La errata D20 de la p. 121 está en `docs/errata-gentzen.md`.
- **BM13** — §4, pp. 10–13: VP y VD (principios de validez), el v-Curry y el v-mentiroso. Ruleset `val-rules`.
- **TB25** — §6.2, pp. 198–206 y p. 218: STTV (`sttv` = LK sin Cut + T + VP + VD), la intersustitutividad de los átomos `Var*`
  (aquí, nombres: `logics/names/sentences.yaml`, `tb25-var-star`) y las derivaciones de Curry y v-Curry de las pp. 201–202 y 206.
  LPC (Def. 6.2.1, pp. 209–210) **no** se implementó (opcional del plan; necesita el predicado `C` y a Nicolai y Rossi 2023).
- **MP14** (preimpresión de 2012) — §3.3, §5.1 y §5.3: consecuencia interna y externa en LL, el contramodelo de los enteros de la nota 15.
  No hay lógica `ll-val`: la fuente no da un cálculo para `Val`; los hechos se prueban sobre `ll`. La semántica informacional (pp. 26–28)
  queda en documentación.
- **CERvR20** — Teor. 1, p. 1065: la validez global-sustitucional de una metainferencia en ST⁺ se decide con la sustitución de sus
  letras por `⊤`, `λ`, `⊥` (`SchemaOptions.pool` de `core/meta/schemas.ts`).
- **G23** — Defs. 1–3 y Teor. 4 (índice `Lₙ₊₁ = STₙ`, nota R4 del plan), derivación (9), p. 17.

## Fuentes citadas por fichas, tests y YAML que faltaban (C4)

Siglas que aparecían en `docs/fichas/`, `tests/facts/` o `logics/*.yaml` sin entrada aquí. Todas están en `Fuentes/`.

- **Bel82** — N. D. Belnap, "Display Logic", *Journal of Philosophical Logic* 11(4) (1982), 375–417 (`BF00284976`).
  Cálculo de display (§§2–4 leídos; §6 no leído).
- **Wan98** — H. Wansing, *Displaying Modal Logic*, Trends in Logic 3, Kluwer Academic Publishers, 1998 (ISBN
  978-94-017-1280-4, eBook). Cap. 3 leído; los caps. 4 (salvo C1–C8), 5–10, 12 y 13 no.
- **CGT08** — A. Ciabattoni, N. Galatos y K. Terui, "From axioms to analytic rules in nonclassical logics", *Logic in Computer
  Science* (LICS 2008). Datos de actas (editor, páginas) sin verificar: el PDF `lics08` no los trae.
- **Gab85** — D. M. Gabbay, "Theoretical foundations for non-monotonic reasoning in expert systems", en K. R. Apt (ed.), *Logics
  and Models of Concurrent Systems*, NATO ASI Series F 13, Springer, 1985, pp. 439–457 (serie, volumen, editor y año del pie del
  PDF; título de la cita en TB25; el texto es OCR ruidoso).
- **KLM90** — S. Kraus, D. Lehmann y M. Magidor, "Nonmonotonic Reasoning, Preferential Models and Cumulative Logics",
  *Artificial Intelligence* 44(1–2) (1990), 167–207 (sin verificar: la copia no trae revista, volumen ni páginas).
  **Aclaración sobre la copia:** el archivo `0202021v1` es la versión arXiv cs/0202021v1 (cs.AI, 18-2-2002), publicada años
  después del artículo; su paginación y la numeración de secciones, lemas y teoremas pueden diferir de la revista. Las
  referencias de `tests/facts/` («Lema 15, pp. 22–23», etc.) son a **la copia arXiv**, no a las páginas de la revista.
- **Mak05** — D. Makinson, *Bridges from Classical to Nonmonotonic Logic*, 2005 (editorial y serie sin verificar: el PDF no
  las trae). El PDF es solo portada, índice y prefacio (9 páginas): no se extrajeron resultados.
- **Lei05** — H. Leitgeb, "What Truth Depends On", *Journal of Philosophical Logic* 34 (2005), 155–192.
  doi:10.1007/s10992-004-3758-3.
- **Fre22** — R. French, "Metasequents and Tetravaluations", *Journal of Philosophical Logic* 51 (2022), 1453–1476.
  doi:10.1007/s10992-021-09623-7.
- **Fje22** — A. Fjellstad, "Metainferential Reasoning on Strong Kleene Models", *Journal of Philosophical Logic* 51 (2022),
  1327–1344. doi:10.1007/s10992-021-09627-3.
- **Sca20a** — C. Scambler, "Classical Logic and the Strict Tolerant Hierarchy", *Journal of Philosophical Logic* 49 (2020),
  351–370. doi:10.1007/s10992-019-09520-0.
- **Sca20b** — C. Scambler, "Transfinite Meta-inferences", *Journal of Philosophical Logic* 49 (2020), 1079–1089.
  doi:10.1007/s10992-020-09548-7.
- **Szm24** — D. Szmuc, "Non-transitive counterparts of every Tarskian logic", *Analysis* 84(2) (2024), 320–326 (revista y
  páginas de la cita en TB25; el PDF `0FE3CF8A-…` es un manuscrito sin esos datos: sin verificar en el PDF). La Def. 1 y la
  Def. 3 usan conclusión múltiple; TB25 la restringe a una.
- **Pai20** — F. Pailos, "A Fully Classical Truth Theory Characterized by Substructural Means", *Review of Symbolic Logic*
  13(2) (2020), 249–268. doi:10.1017/S1755020318000485. La copia es el manuscrito aceptado; volumen y páginas vienen de las
  citas en PD23 y Fje22. Está en la carpeta, aunque ninguna ficha la lee todavía.
- **CERvR12** — P. Cobreros, P. Égré, D. Ripley y R. van Rooij, "Tolerant, Classical, Strict", *Journal of Philosophical
  Logic* 41(2) (2012), 347–385. doi:10.1007/s10992-010-9165-z. No confundir con CERvR20.
- **Tei21** — P. Teijeiro, "Strength and Stability", *Análisis Filosófico* 41(2) (2021), 337–349. doi:10.36446/af.2021.459.
- **BP21** — E. Barrio y F. Pailos, "Why a Logic Is Not Only Its Set of Valid Inferences", *Análisis Filosófico* 41(2) (2021),
  261–272. doi:10.36446/af.2021.461.

## Obras no consultadas

Obras que una fuente de la carpeta cita para algo que se usa aquí y que **no están** en la carpeta (o que están sin texto
utilizable, como Gen35a). No se usaron para ningún resultado; las lógicas que dependen de ellas llevan la sigla en
`scope.missing_sources` y la interfaz lo dice.

- **Zar14** — E. Zardini, "Naive truth and naive logical properties", *Review of Symbolic Logic* 7(2) (2014), 351–384 (datos
  de la cita en TB25): IKT^tf completo y la eliminación de S con `t` y `f` (Zar19 p. 184 remite a su p. 365). Afecta a `ikt-tf`
  (y a `sttv`, P2.3). Zardini 2013/2014 también contiene las reglas de validez originales (LVal, RVal) que Fre16 reproduce.
- **Zardini 2013** — "Naive modus ponens", *Journal of Philosophical Logic* 42, 575–593, y "It is not the case that [P and 'It is
  not the case that P' is true] nor is it the case that [P and 'P' is not true]", *Thought* 1, 309–319 (datos de la lista de
  referencias de TB25; sin verificar).
- **TS00** — A. S. Troelstra y H. Schwichtenberg, *Basic Proof Theory*, 2000 (G1c, p. 52): de ahí toma Fre16 las reglas de ∧ y ∨ de
  LKR. Solo hay la vista previa (front-matter). Afecta a `lkr` y `lkr-plus` (P2.3).
- **Gentzen 1935, Abschnitte II–III** (Gen35a, arriba): el escaneo está en `Fuentes/` pero sin capa de texto y no se leyó regla
  por regla. Cualquier regla de NJ/NK/LJ/LK atribuida a Gentzen se apoya en NvP01 o en Gen35b.
- **Nicolai y Rossi 2023** — G3c con el predicado de consecuencia `C` (TB25 Def. 6.2.1). Afecta a `lpc` (P2.3).
- **Rosenblatt 2017** — prueba de corrección y completitud de NC (Ros21 pp. 2710–2711 la omite). Afecta a `nc` (sigla `Rosenblatt2017`).
- **Cobreros et al. 2013** — "Reaching transparent truth", *Mind*: validez global de metainferencias en ST⁺.
- **Kremer 1988**, **Leitgeb 1999** — citados por R12 y RRM13 para consecuencias no compactas y para el punto fijo.
- **French y Ripley 2019** ("Valuations: bi, tri and tetra", *Studia Logica*), **Pynko 1995**, **Humberstone 1988** y
  **Field 2008**: citadas por Fre22, Fre16 y Rip13 (tetravaluaciones, lógica heterogénea, predicado de validez); sin PDF.
- **Da Ré y Fiore 2025**, **Da Ré, Szmuc, Chemla y Égré 2024a** y **Da Ré, Szmuc y Corbalán 2024b**: citadas por TB25; sin PDF.
- **Metcalfe, Olivetti y Gabbay 2009** y otras reseñas: solo la reseña de `s1079898600000895`, sin uso.

## Alias de siglas

Una sigla por obra; las alternativas que aparecen en el repositorio son alias de la principal.

| Alias | Sigla principal | Dónde aparece |
|---|---|---|
| `Res00`, `Res` | Res99 | descripciones de tests (`Res00`), fichas (`[Res]`); los YAML citan `Res99` desde P5.0b |
| `Pao`, `NvP` | Pao02, NvP01 | fichas |
| `Gen35b` | Gen35 | fichas |
| `DR21` | DaRe21 | fichas |
| `Rip12` | R12 | fichas de nombres |
| `KLM` | KLM90 | fichas de KLM |
| `Lambek58` | Lam58 | tests |
| `FR16`, `KRI75`, `ROS21`, `YAB85`, `BOC81`, `CERVR20`, `LEI05` | Fre16, Kri75, Ros21, Yab85, Boc81, CERvR20, Lei05 | ids de hechos (mayúsculas) |
| `Rosenblatt2017` | (obra no consultada) | `scope.missing_sources` |
