# Erratas y lecturas de las fuentes de matrices (P1.4)

Notas de la tarea P1.4 sobre errores de imprenta o de notación que el proyecto corrige. Cada caso dice
qué imprime la fuente, qué usa el proyecto y dónde se prueba. No se copia texto de las fuentes.

1. **Negación de FDE en Belnap 1977, p. 13.** La tabla impresa lleva `¬N = B` y `¬B = N`. No es monótona
   respecto del orden de aproximación de A4 (en el que el propio texto se apoya), y contradice a AB92 p. 34,
   pp. 492 y 513 y a DR02 §3.3, que dejan fijos N y B. El proyecto usa la negación corregida
   (`logics/matrices/fde.yaml`; decisión V18). Prueba: `MAT-FDE-10` (`tests/derived/matrices.derived.test.ts`).
2. **Índice de la contracción acotada de Łukasiewicz, TB25 p. 188.** La regla impresa `LCⁿ` contrae n copias en
   n−1 y «determina Ł_{n+1}». Con la matriz de la Def. 5.3.1 eso es insano (para Ł₃, `p, p ⇒ p ∘ p` es válido y
   `p ⇒ p ∘ p` no lo es con `v(p) = ½`). La regla sana para Ł_k contrae k copias en k−1 (Ł₃: 3 → 2), como en
   Pao02 Def. 2.17. El cálculo `ln3` usa `contraction_*: {bound: 2}` (3 → 2) y está marcado como derivado [D].
   Pruebas: `MAT-LN-09-*` (por valuación y por validez), incluida una derivación a mano que usa la regla.
3. **Esquema de Ł_n en TB25 p. 188.** El esquema impreso (`(φ → (φ →ₙ₋₁ ψ)) → (φ →ₙ₋₂ ψ)`) es inválido pero no es el
   ajustado: el que falla justo en Ł_n es `(φ →ₙ₋₁ ψ) → (φ →ₙ₋₂ ψ)` (`φ →ₖ ψ` = k copias de φ). Los dos ejemplos
   concretos del texto (`MAT-LN-01` y `MAT-LN-02`) son hechos; el esquema exacto es derivado (`MAT-LN-03`).
4. **Notación de Bochvar 1937 (traducción de 1981).** La traducción llama «logical sum» a `∩` y «logical
   product» a `∪`, al revés del uso habitual. Las tablas del proyecto siguen la definición D₁ (`∪ := ∼(∼a ∩ ∼b)`).
   El `↓` de Bochvar significa «sin sentido» (en el proyecto, `meaningless`, `↑`); el `↓` de Szmuc y Ferguson
   significa «con sentido» (`meaningful`).
5. **Glifo `⊃` en los rulesets.** No es una errata de una fuente sino una trampa del formato: en una lógica con `aimp`
   el glifo `⊃` de un ruleset (que escribe `imp` con ese glifo) pasa a ser `aimp`. Ver `docs/logic-format.md` §9.8.
