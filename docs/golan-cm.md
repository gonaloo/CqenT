# CM y los cálculos de Golan (solo documentación, V34)

Fuente: R. Golan, «On the Metainferential Solution to the Semantic Paradoxes», *Journal of Philosophical Logic* (en línea, 2022),
doi:10.1007/s10992-022-09688-y (sigla `G23` en el proyecto; las páginas son las del PDF, que no trae paginación de revista).
Esta nota resume, con palabras propias, qué hay en el proyecto de ese artículo y qué no.

## Qué se implementa

La semántica. Las lógicas `Lₘ` de la jerarquía (con `L₁ = ST` y `Lₘ = ST_{m-1}` de PD23) son las jerarquías de estándares que ya
existen (`st-hierarchy`, `ts-hierarchy`), y CM es su unión: `omega` en `core/meta/levels.ts` (el `ST_ω` de PD23). Con ella se prueban los hechos
VER-G23-07 a 11 y MET-GOL-02, 04 y 05 (`tests/facts/truth-meta.facts.test.ts` y `tests/facts/meta-extra.facts.test.ts`). La validez de
G23 es la **local**; el cálculo `g3sk-omega` la decide.

## Qué queda en la documentación

Los cálculos `CL^∞`, `ST^∞`, `Lₘ^∞` y `CM_ω` (Defs. 5 y 7, Teors. 6, 8, 9, 14). Cada nivel tiene un juego fijo de cinco esquemas sobre
metainferencias de ese nivel: transitividad (`Tran`, en premisas y en conclusiones), debilitamiento (`Weak`), reflexividad (`Ref`), axiomas
auxiliares (`Aux`) y sustitución (`Sub`). `Lₘ` cambia `Tran` por `Sub` en un solo nivel; `CM_ω` conserva `Tran` solo como axioma del nivel siguiente
(`Tran^axiom`), de modo que Cut aparece solo como axioma de nivel 2. Eso bloquea la derivación del mentiroso (MET-GOL-11) y la del Meta-Cut
(MET-GOL-12), que necesitan `Tran` como regla.

No caben en la generación de `S⁺` y `S⁻` de `core/meta/sxy.ts` por tres razones:
1. **Otra noción de validez.** `S⁺_{X/Y}` y `S⁻_{X/Y}` derivan lo globalmente válido; los cálculos de G23 son sólidos y completos para la local, y las dos
   difieren (el caso `⇒p / ⇒q` de Tei21, MET-24-02).
2. **Otra construcción.** `sxy.ts` levanta las reglas del nivel `n-1` al nivel `n`; G23 da, en cada nivel, un juego fijo de esquemas.
3. **Falta de formato.** `Aux` pide «todo secuente derivable en el nivel `n-1` es axioma en el nivel `n`» (una condición de derivabilidad que el núcleo
   no verifica, y `core/kernel` no se toca), `Tran^axiom` pide un indicador de rol «solo como axioma» y `Tranₙᶜ` es variádica sobre secuentes.

Si se quisiera aun así un generador, esa lista es lo que habría que añadir al formato; no se ha decidido. Los resultados MET-GOL-06, 07, 09, 10 y 13
son enunciados sobre esos cálculos y figuran como `todo` en `tests/facts/meta-extra.facts.test.ts`.
