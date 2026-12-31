# Errata de las fuentes de los sistemas Hilbert

Notas sobre erratas o ambigüedades que afectan a los datos de `logics/hilbert-*.yaml` (P1.5).
No se copia texto de las fuentes: solo se dice dónde está el problema y qué se usa en su lugar.

## Tro92 p. 22: segundo axioma de «Implication» de R

En la axiomatización de R que Troelstra atribuye a Dunn 1986 (Lectures on Linear Logic, §2.8,
pp. 22–23), el segundo axioma de la implicación sale impreso (leído sobre la imagen del PDF) como
`(B→C)→((A→C)→(A→C))`. Ese esquema no es el de prefijado ni el de sufijado: el consecuente repite
`A→C` y no usa `B`. Se trata de una errata de impresión.

**Qué se usa en CqenT.** Los axiomas de R salen de dos fuentes que coinciden entre sí:

- DR02 (Dunn y Restall, *Relevance Logic*), §1.3, p. 8: prefijado `(A→B)→((C→A)→(C→B))` (2) y
  sufijado `(A→B)→((B→C)→(A→C))` (2′), con contracción (3) y permutación (4), o las variantes
  del Teor. 1 (`r-imp`);
- AB92 (*Entailment II*, «Summary Review of Volume I»), p. xxiv: R1–R13 (`ab-r`), con el sufijado
  como R2.

Tro92 p. 22 se cita solo para decir que `A→(B→A)` queda excluido como teorema de R (no se
reconstruye con él ningún axioma). Los hechos `HIL-DR-09` y `HIL-AB-*` no dependen de ese pasaje.

## Otras ambigüedades de la ficha de trabajo sobre Hilbert y deducción natural

- **Distribución.** AB92 p. xxiv y DR02 p. 11 escriben la forma recortada
  `A∧(B∨C)→(A∧B)∨C`; Pao02 Def. 2.24 (F28) escribe `A∧(B∨C)→(A∧B)∨(A∧C)`. Son dos esquemas
  distintos: cada sistema conserva el de su fuente (`ab-r` y los demás de AB92 la forma recortada;
  `hr`, `hrw` y las extensiones de Paoli, F28′ y F28″). `tests/derived/hilbert-nd.derived.test.ts`
  comprueba que las tres formas valen en el retículo distributivo sobre un pool de instancias; no
  se prueba la interderivabilidad completa (no hay un demostrador Hilbert en el repositorio).
- **Numeración de E1 y A2/A3 de AB92.** La asignación está deducida de la ficha (DR02 p. 9–10),
  no impresa en la fuente.
- **HL^A de Paoli.** Corresponde a LL^A (Def. 2.8, que contiene contradicciones explícitas), no a
  LA; por eso `hl-a` no declara `equivalent_to`. HA sí corresponde a LA (Def. 2.12).
