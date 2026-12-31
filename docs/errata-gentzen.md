# Errata de las fuentes de las variantes de Gentzen y los subestructurales

Notas sobre erratas que afectan a los datos y a los hechos de `logics/clnw.yaml` y a
`tests/facts/substructural2.facts.test.ts` (P1.3a y P1.3b). No se copia texto de las fuentes: solo se dice
dónde está el problema, cómo se comprobó y qué se usa en su lugar.

## DaRe21, Obs. 3.3 (i) y Obs. 3.14: dos afirmaciones de no derivabilidad que el propio cálculo contradice

**Fuente.** B. Da Ré, «Structural Weakening and Paradoxes», *Notre Dame Journal of Formal Logic* 62(2) (2021),
369–398 (sigla `DaRe21` en `docs/bibliography.md`). El cálculo de CLNW es el de la Def. 2.1 (p. 371): las reglas
estructurales y operacionales de `S_CL` sin debilitamiento, con identidad atómica, Cut de contexto compartido y
contracción; el condicional es la abreviatura `φ → ψ := ¬φ ∨ ψ` (p. 372).

**Qué se comprobó.** Las reglas de `logics/rulesets/clnw.yaml` se contrastaron regla por regla con la imagen de
la p. 371 (no con el texto extraído, que pierde los símbolos) y coinciden con la Def. 2.1. Con ese cálculo:

1. **Obs. 3.3 (i)** (p. 376) dice que el modus ponens en forma de teorema, `⇒ (φ ∧ (φ → ψ)) → ψ`, no es
   derivable. Sí lo es: la derivación usa R∨, L∧, L∨, L¬, R¬ y una contracción derecha, y la verifica el núcleo
   (`tests/derived/gentzen2.derived.test.ts`, `DERIVED-CLNW-PMP`). El secuente tiene una sola fórmula, de modo que
   no contradice la Prop. 3.8 (p. 377), que acota a dos las fórmulas de un secuente derivable.
2. **Obs. 3.14** (p. 382) dice que la distribución `p ∨ (q ∧ r) ⇒ (p ∨ q) ∧ (p ∨ r)` y su forma de teorema no son
   derivables, y de ahí concluye que hay tautologías clásicas sin derivación en CLNW. La distribución sí es
   derivable, con reglas operacionales solamente (∨L, ∧R, ∨R, ∧L; `DERIVED-CLNW-DIST`). Lo que no es derivable es
   la **recíproca** `(p ∨ q) ∧ (p ∨ r) ⇒ p ∨ (q ∧ r)` (`DERIVED-CLNW-09b`).

**Cómo se decide la recíproca.** La Prop. 3.8 limita a dos las fórmulas de todo secuente derivable y la Obs. 3.2
(p. 375) da la eliminación del Cut. Una derivación sin Cut del secuente solo pasa entonces por secuentes de a lo
sumo dos fórmulas, todas subfórmulas del objetivo: un universo finito. `tests/helpers/clnw-exhaustive.ts` satura ese
universo con las reglas del cálculo (menos Cut) y concluye que la recíproca, y su forma de teorema, no se derivan. El
ayudante concuerda con la búsqueda acotada sobre un pool (`DERIVED-CLNW-EXH`). La recíproca no derivable es, por lo
demás, lo esperable de un fragmento aditivo sin debilitamiento.

**Consecuencia para el proyecto.**

- `SUB2-CLNW-06` conserva solo lo que la fuente afirma correctamente: (ii) `φ, φ → ψ ⇒ ψ` no es derivable (tres
  fórmulas) y la Obs. 3.4. La parte (i) pasa a derived. La parte (iii) (la metarregla `⇒ φ → ψ ; ⇒ φ / ⇒ ψ` no es
  derivable) es un enunciado de derivabilidad desde hipótesis: queda como `todo` (`SUB2-CLNW-06c`) hasta que exista
  `core/search/hyp.ts`; en un pool la regla es admisible (`DERIVED-CLNW-06c`), lo que no la desmiente.
- `SUB2-CLNW-09` sale de `tests/facts/` (no queda ni como `todo`): contradice el cálculo.
- **No se afirma la tesis general** de la Obs. 3.14 (que haya tautologías clásicas sin derivación en CLNW). Con las
  dos instancias que da la fuente descartadas, la cuestión queda abierta: ni se afirma ni se niega.
- Los hechos que sí dependen de la Prop. 3.8 (`SUB2-CLNW-01`, `-03`, `-05`, `-07`, `-10`, `-11`) no cambian.

## Fre16 p. 121 (D20): un metasecuente cuya conclusión no es un secuente

La fuente ilustra las metarreglas de eliminación con el metasecuente `{p ≻ q, p ≻ q → r} ⇒ p → r` (en la notación del
proyecto). Su conclusión, `p → r`, es una **fórmula**, no un secuente: el miembro derecho de `⇒` tiene que ser un secuente. La
lectura que sigue el proyecto es `{p ≻ q, p ≻ q → r} ⇒ p ≻ r`, que es la forma de la metarregla (de `p ≻ q` y `p ≻ q → r`,
`p ≻ r`: un modus ponens sobre el secuente) y la que Fre16 dice que LKR no valida y LKR+ sí.

- **Qué se prueba.** `VER-FR16-06(a)` (`tests/facts/truth-meta.facts.test.ts`): en LKR, `core/search/hyp.ts` no encuentra una
  derivación de `p ≻ r` desde `p ≻ q` y `p ≻ q → r`; y la asignación `p = ½, q = 1, r = ½, q → r = 1` es un modelo de las reglas de LKR
  en la lectura TS (cada instancia de regla con premisas satisfechas tiene la conclusión satisfecha, sobre las fórmulas del problema),
  en el que las hipótesis valen y `p ≻ r` no. Es un método [D] (comprobación finita sobre el universo de fórmulas del problema, no una
  prueba de corrección: las fórmulas fuera del universo no se valoran). Con la inversa de `→R`, `VER-FR16-07` lo deriva en LKR+.
- **Qué no se afirma.** No se atribuye a Fre16 ninguna lectura de `p → r` como secuente de otra forma (por ejemplo `≻ p → r`).

## Lo que no es una errata

Las diferencias entre las fichas de `lector-fuentes` y los cálculos (alcance de NvP Teor. 7.2.3, Peirce con
Raa-at, `0 ⇒ ⊥` en CL_if) se resolvieron en las notas de trabajo internas del proyecto (fichas y planes, no publicados) (decisión R2), no aquí: no son errores
de la fuente impresa.
