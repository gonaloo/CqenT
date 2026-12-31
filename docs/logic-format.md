# Formato de definición de lógicas de CqenT

Las lógicas son datos: se agregan con un archivo YAML en `logics/`, no con código especial en
el motor. Si algo no se puede expresar aquí, se extiende el formato (y este documento, y
`logics/schema.json`, y al menos un ejemplo).

Un archivo puede tener varios documentos separados por `---`. Todo documento lleva `cqent: 1`
y `kind`. El cargador (`loader/load.ts`) valida cada documento contra `logics/schema.json`
(Ajv) y falla con un mensaje que nombra el archivo, el número de documento y la ruta del error.
`core/definitions/compile.ts` hace después las comprobaciones semánticas (conectivos
desconocidos, interruptores incoherentes, tablas mal formadas, etc.).

Todo archivo YAML nuevo lleva las dos líneas de cabecera SPDX y de copyright (como comentarios).

## 1. Documentos

| `kind` | Campos |
|---|---|
| `vocabulary` | `connectives: [{id, arity, fixity, prec, unicode, aliases[], latex, latex_variants{}}]`, `predicates?`, `structural_operators?` (§11.4) |
| `matrix` | `id, name?, domain[], constants{}, ops{}, nondeterministic?, source?` |
| `ruleset` | `id, format, context_compat[], lift?, rules[]` (`format` incluye `hyper` y `struct`; ver §11) |
| `logic` | `id, name{es,en}, sources[], extends?, language{}, sequent{}, include[], switches{}, rules[], admissible[], equivalent_to[], bridges[], semantics?, search?, encode?, latex{macros}, tags[]`. El `id` es `[a-z0-9][a-z0-9_+-]*` (puede empezar con un dígito: `3sk`). |
| `translation` | `id, name{es,en}, type: maps\|descent\|correlate, from?, to?, maps?, clauses?, constants?, sequent?, fold?, steps?, sources[]`; ver §10.3. |
| `semantic-base`, `family`, `schemas` | Lógicas metainferenciales generadas desde plantillas; ver §8. |

### 1.1 Vocabulario (`logics/connectives.yaml`)

Un único vocabulario para todo el proyecto. Cada lógica elige conectivos por `id`.

- `fixity`: `prefix`, `postfix`, `infixl`, `infixr` o `infixn`; `prec` mayor = liga más fuerte.
  Los conectivos de aridad 0 son constantes.
- `unicode` es el glifo por defecto; `aliases` son las formas ASCII o alternativas que acepta el
  analizador (`~`, `/\`, `\/`, `->`, `T`, `F`, `1/2`, `λ`, etc.).
- `latex_variants` da el LaTeX de los glifos alternativos que una lógica puede elegir con
  `language.display`.
- Los ids son fijos: el motor conoce `neg` (negación primitiva) y `lneg` (negación de átomos de
  la lógica lineal de un lado). Ver §4.

Precedencia de las definiciones del proyecto, de mayor a menor: prefijos y postfijos (`¬ ! ? ^⊥`),
luego `∧ & ⊗ •`, luego `∨ ⊕ ⅋`, luego `⊃ → ⊸` (asocian a la derecha), luego `/` y `\`. Mezclar
operadores de igual precedencia pero distinta asociatividad exige paréntesis.

Constantes (decisión D6): notación de Girard en todas partes. `1` es la unidad de `⊗`, `⊥` la de
`⅋`, `⊤` la de `&`/`∧` y `0` la de `⊕`/`∨`. En LK y LJ, `⊥` y `⊤` son el falso y el verdadero
clásicos, con axiomas con contexto (`⊥, Γ ⇒ Δ` y `Γ ⇒ Δ, ⊤`); con debilitamiento equivalen a las
de Girard. Conviene tenerlo presente al comparar lógicas en la tabla «¿en qué lógicas vale?».

### 1.2 Matrices (`logics/matrices/*.yaml`)

```yaml
kind: matrix
id: sk
domain: ["0", "½", "1"]        # en orden numérico ascendente
constants: { top: 2, bot: 0, half: 1 }   # índices del dominio
ops:
  neg: [2, 1, 0]
  and: [[0, 0, 0], [0, 1, 1], [0, 1, 2]] # tabla anidada; primer argumento = capa externa
```

- Las tablas se indexan por posición en `domain`. La aridad de una operación es la profundidad
  de anidamiento de su tabla; el tamaño total debe ser `|domain|^aridad`.
- Con `nondeterministic: true` las celdas son conjuntos de índices no vacíos (`[[1], [0, 1]]`): Nmatrices
  [AL05 Def. 3.1]. Una lógica que usa una Nmatriz declara `semantics.valuations` (§9.10); se escribe como
  conjunto aun la celda unitaria (`[1]`). El compilador ordena cada conjunto y quita repetidos.
- Los nombres de operación son ids de conectivos (`neg`, `and`, `or`, `imp`…) y las constantes
  son ids de constantes (`top`, `bot`, `half`).

### 1.3 Ruleset (`logics/rulesets/*.yaml`)

Un conjunto de reglas reutilizable. `format` debe coincidir con el formato de la lógica que lo
incluye y `context_compat` debe contener su tipo de contexto.

Campos de una regla:

| Campo | Significado |
|---|---|
| `id` | identificador (`[A-Za-z][A-Za-z0-9_]*`) |
| `label` | `{unicode, latex}` para la interfaz y la exportación |
| `premises` | lista de secuentes patrón (cadenas) o `{each: {bind, over}, seq}` (premisas variádicas) |
| `conclusion` | secuente patrón |
| `when` | condiciones en texto (ver §3) |
| `role` | `axiom`, `operational` o `structural` |
| `structural` | `{kind: identity \| cut \| weakening \| contraction \| exchange \| other, slot?}` |
| `switch` | `nombre` o `nombre=valor`: la regla entra solo si el interruptor tiene ese valor |
| `connective` | la regla se descarta si ese id no está en el lenguaje de la lógica |
| `invertible` | la búsqueda puede comprometerse con esta regla sin retroceder |
| `search` | `false`: la búsqueda nunca usa la regla (el verificador y el Constructor sí); `true`: la búsqueda usa una regla estructural sin `slot`; ver §9.3 |
| `source` | `{ref, where}` (sigla de `docs/bibliography.md`) |

Un `ruleset` puede incluir reglas de contracción acotada: `A{n+1}` es una cuenta simbólica que se
evalúa con la cota del interruptor (`contraction_left: {bound: n}`).

Sintaxis de los patrones:

- Mayúsculas latinas (`A B C P Q`, con `′` o dígitos): metavariables de fórmula.
- Mayúsculas griegas (`Γ Δ Π Σ Θ Λ Ω Ξ`): metavariables de contexto. Un mismo nombre en dos
  premisas significa contexto **compartido**; nombres distintos, contextos **separados**.
- Minúsculas griegas (`π δ σ χ`): metavariables de secuente.
- `A{n}`: n copias. `A^⊥`: dual de A (solo con `language.duals`, ver §4).
- Flechas: `⇒` (o `=>`), `⇏` (`=/>`), `⊢` (`|-`, un lado), `Γ | Σ | Δ` (tres lados),
  `s:Γ` (etiquetado), `[ … ; … ] ⇒ₙ [ … ]` (nivel n).
- Etiquetados: un ítem es `etiqueta:cuerpo` (`s:A`, `x̄:A` o `~x:A` con la barra, `st:(Γ ⇒ Δ)` para una
  inferencia, `l:Γ` para un contexto de inferencias con la etiqueta `l`). Una inferencia puede
  llevar su etiqueta como índice de su flecha principal: `(Γ ⇒^{xy} Δ)` (ASCII `=>^xy`) es el ítem
  `xy:(Γ ⇒ Δ)`. Si además hay un prefijo, deben coincidir (si no, error). El índice solo se admite en
  la inferencia más externa del ítem. La etiqueta de una inferencia de nivel n es un árbol de
  profundidad n+1 (`(ts)(st)`: par de las etiquetas de premisas y conclusiones, decisión D22).
  Una inferencia vacía `⇒` es siempre un secuente de dos lados: el secuente etiquetado vacío no se
  puede escribir en el texto. Un nivel pegado a la flecha ASCII (`=>1`)
  solo cuenta como nivel si algún lado va entre `[ ]` o ambos lados están vacíos; si no, el
  dígito es la constante 1 (`p =>1` es `p ⇒ 1`). Se acepta también `=>_n` y `=>_{n}`, que son
  siempre niveles.

#### Limitaciones de la versión 1

- `l:Γ` (contexto de inferencias con etiqueta, `lcvar`) solo se admite en **premisas**. En la conclusión de una
  regla el emparejamiento lanza `MatchError` («Labelled context variables are not matched in a conclusion
  pattern»).
- El secuente etiquetado vacío (sin ítems) no se puede escribir en texto: `⇒` es siempre un secuente de dos
  lados. Se construye con `labelled(ctx, [], [])` (`core/sequents/construct.ts`); la interfaz lo construye cuando el objetivo es `⇒`
  y la lógica es de secuentes etiquetados (`ui/prover/goal.ts`).
- `negAtom`, `literal` y `noComplementary` (§3) exigen que la signatura tenga `language.atom_negation` o un
  conectivo `neg`; si no, la compilación falla con `DefinitionError` (regla y lógica indicadas).

### 1.4 Lógicas

```yaml
cqent: 1
kind: logic
id: lk
name: { es: "LK (Gentzen)", en: "LK (Gentzen)" }
sources: [{ ref: Pao02, where: "Def. 1.3, pp. 6-7" }]
language:
  connectives: [neg, and, or, imp]
  constants: [top, bot]
  display: { imp: "⊃" }
sequent: { format: two-sided, context: multiset }
include: [structural-2s, gentzen-2s]
switches: { identity: "on", cut: split, weakening_left: "on", … }
rules: [ … reglas propias … ]
equivalent_to: [{ logic: g3cp, source: { ref: NvP01, where: "ch. 3" } }]
semantics: { kind: standard, matrix: cl2, standard: { prem: { values: ["1"] }, conc: { values: ["1"] } } }
search: { strategy: backward, complete: false, contraction_budget: 2, depth: 40 }
```

(Atención: en YAML hay que escribir `"on"` y `"off"` entre comillas; sin ellas son booleanos.)

- **`language`**: `connectives` y `constants` son ids del vocabulario. `display: {id: glifo}` cambia
  el glifo mostrado (el anterior pasa a alias). `abbreviations: {id: "cuerpo"}` (o
  `{params, body}`) hace que el conectivo se expanda al leer la entrada, por ejemplo
  `imp: "¬A ∨ B"`. `duals` y `atom_negation`: ver §4.
- **`sequent`**: `format` ∈ `two-sided`, `one-sided`, `three-sided`, `labelled`, `antisequent`,
  `meta`; `context` ∈ `sequence`, `multiset`, `set`. Restricciones opcionales: `min_left`,
  `max_left`, `min_right`, `max_right`, `level`, `max_conclusions`. El núcleo las comprueba en cada paso.
  `arrow` (`⇒` por defecto, `⊢` o `|∼`) es el glifo que separa los lados de un secuente de dos lados; ver §9.1.
- **`include`**: rulesets, en orden. Después se agregan `rules`; una regla con el mismo `id` que una
  del ruleset la reemplaza.
- **`extends`**: se parte de la lógica padre. Los mapas se fusionan con prioridad del hijo; las
  listas y los escalares se reemplazan. Así `lj.yaml` solo dice `sequent: {max_right: 1}` y
  `switches: {contraction_right: "off"}`. Para borrar la semántica heredada se escribe
  `semantics: { kind: none }`.
- **`admissible`**: reglas admisibles (informativo). **`equivalent_to`**: lógicas que derivan los
  mismos secuentes, con su fuente; ver §5.
- **`latex.macros`**: macros que se añaden al preámbulo exportado. **`tags`**: agrupación.

## 2. Interruptores estructurales

| Interruptor | Valores |
|---|---|
| `identity` | `on`, `off` |
| `cut` | `off`, `split` (contextos separados), `shared` (contexto compartido) |
| `weakening_left`, `weakening_right` | `on`, `off` |
| `contraction_left`, `contraction_right` | `on`, `off`, `{bound: n}` (contracción acotada, n ≥ 1) |
| `exchange_left`, `exchange_right` | `on`, `off` (solo secuencias); `implicit` (multiconjuntos y conjuntos) |

Lo que no se menciona vale `off` (y `implicit` para el intercambio con multiconjuntos y
conjuntos). Un valor incoherente (por ejemplo `exchange_left: "on"` con multiconjuntos, o
`implicit` con secuencias) es un error de definición.

Una regla con `switch: identity` entra si `identity` vale `on`; con `switch: "cut=split"`, si
`cut` vale `split`; con `switch: "contraction_left=bounded"`, si vale `{bound: n}`.

Con eso se obtienen las variantes: `st-lk` es `lk` con `cut: "off"`; `ts-lk` es `lk` con
`identity: "off"`; `lj` es `lk` con `max_right: 1` y sin contracción derecha; etc.

## 3. Condiciones (`when`)

Se escriben como texto y se evalúan sobre la sustitución propuesta para la regla:

| Condición | Significado |
|---|---|
| `atom(P)`, `negAtom(P)`, `literal(P)`, `const(P)` | la fórmula ligada a `P` es de esa clase |
| `is(P, clase\|clase)` | pertenece a alguna de las clases; clases: `atom`, `negAtom`, `literal`, `const`, `pred`, `pred:id`, `const:id`, `negConst:id`, `head:id` (V9: la identidad de una lógica con T escribe `is(P, atom\|pred)`; `atom(P)` no cambia de significado) |
| `each(Γ, clase\|clase)` | todas las fórmulas del contexto son de esa clase |
| `nonempty(Γ)`, `empty(Γ)` | tamaño del contexto |
| `disjoint(Γ, Δ)` | sin fórmulas en común |
| `noComplementary(Γ)` | sin pares `A` y `¬A` (o `p` y `p^⊥`) |
| `contains(Γ, A)`, `lacks(Γ, A)` | pertenencia de una fórmula |
| `notEmptySequent(π)` | el secuente ligado a `π` no es vacío |
| `axiomInstances(Σ, calculo)` | `Σ` es exactamente el conjunto de instancias de axiomas del subcálculo (los testigos viajan en la sustitución; el núcleo no hace matching) |
| `not(…)`, `any(…, …)` | combinadores |

Detalles sobre la negación:

- **`neg` es un id fijo del vocabulario** (decisión D7). La clase `{negConst: c}` significa la
  fórmula `neg(c)`, es decir, la negación primitiva aplicada a la constante `c`.
- **`negAtom`** es la fórmula `lneg(p)` (negación de un átomo en forma normal negativa de la lógica
  lineal de un lado), definida por `language.atom_negation`. Si la lógica no declara
  `atom_negation` (los cálculos de Kleene S±), es `neg(p)`. **`literal`** es un átomo o un átomo
  negado.
- **`notEmptySequent(π)`** usa `∅₀ = (⇒)` y `∅ₙ₊₁ = ([] ⇒ₙ₊₁ [∅ₙ])` [DP22 p. 336; PD23 p. 97]: el
  secuente `[] ⇒₁ []` no es `∅₁`.
- **`noComplementary`** busca pares `A` / `neg(A)` y, si hay `atom_negation`, `p` / `lneg(p)`.

## 4. Dualidad (lógica lineal de un lado)

`language.duals` es un mapa simétrico entre ids (`tensor↔par`, `with↔plus`, `one↔bot`,
`top↔zero`, `bang↔whynot`) y `language.atom_negation` es el id del postfijo que niega átomos
(`lneg`). Con eso `A^⊥` en un patrón se evalúa al instanciar: sobre un átomo es `lneg(p)`; sobre
`lneg(p)` es `p`; sobre una fórmula compuesta se aplican las leyes de De Morgan de la tabla. La
coincidencia hacia atrás (`core/rules/match.ts`) invierte la operación: `A^⊥` contra `f` ligue
`A` al dual de `f`. Los usan `mall`, `cll` y `cll-wc` (ruleset `cll-1s`). En un patrón de un lado, `A^⊥` aparece
en Identidad (`⊢ A^⊥, A`) y en Cut. Las abreviaturas pueden usar `A^⊥`: `⊸` se define con
`lolli: { params: [A, B], body: "A^⊥ ⅋ B" }`, y el analizador la expande al leer (el resultado
nunca contiene `⊸`).

**Lógica lineal de un lado.** En el formato `one-sided` todo vive en un solo lado, así que los
interruptores de la derecha gobiernan las reglas: `weakening_right` (regla `W`) y
`contraction_right` (reglas `C`, `Cn`); los de la izquierda no tienen efecto. Las reglas de
los exponenciales (`whynot_W`, `whynot_C`, `bang_P`) están en `cll-1s` guardadas por su
conectivo: sin `bang` y `whynot` en el lenguaje (MALL) desaparecen. La promoción usa la
condición `each(Γ, head:whynot)`. En una lógica `one-sided` declarar `weakening_left` o `contraction_left` (distinto de `off`), o un `exchange_*` distinto de `implicit`, es un error de definición.
Una regla `structural` con `slot: items` es para la búsqueda un
debilitamiento o una contracción del lado único.

### 4.1 Antecedente no vacío (Lambek)

`sequent.min_left: 1` (y `max_right: 1`) hace que el núcleo rechace en cada paso un secuente con
antecedente vacío. Con eso las restricciones «Γ no vacío» de [Lam58 p. 165] no necesitan
condiciones en las reglas: una regla cuya conclusión o premisa tenga antecedente vacío no se
puede aplicar. `lambek` usa secuencias y `lambek-p` multiconjuntos (intercambio implícito).
Convención de [Lam58] (decisión D5): `A/B, B ⇒ A` y `B, B\A ⇒ A`; `over` tiene los argumentos
`[A, B]` y `under` `[B, A]`, en el orden en que se escriben.

## 5. Búsqueda, semántica y equivalencias

`search`:

| Campo | Significado |
|---|---|
| `strategy` | `backward` |
| `complete` | la búsqueda exhaustiva sin Cut decide la lógica. Solo entonces un fracaso se informa como **refutado** (`exhaustive-cut-free`); si no, `unknown`. Con reglas de contracción activas la exploración nunca es exhaustiva. **`complete: true` exige `complete_source`** (el esquema lo impone) y solo es correcto si el debilitamiento puede llevarse a las hojas (lo único que la búsqueda hace con él); eso falla con reglas que restringen el contexto (`max_right`, condiciones `empty()`, axiomas sin contexto que no admiten sobrantes), donde un "refutado" podría ser falso. |
| `complete_source` | cita (texto) que justifica la completitud de la búsqueda; obligatoria si `complete: true`. |
| `incomplete_source` | cita (texto) opcional que explica por qué la búsqueda **no** se sabe completa; la interfaz la muestra con el resultado «desconocido» (`no-completeness-theorem`). |
| `contraction_budget` | copias extra que la contracción puede introducir en una rama (defecto 2) |
| `depth` | profundidad máxima |
| `not_invertible` | ids de reglas que la lógica no puede tratar como invertibles aunque el ruleset las marque (LJ: `neg_L`) |
| `loop_modulo_contraction` | el control de bucles identifica secuentes que difieren solo en fórmulas repetidas (válido cuando la contracción es admisible, como en G3) |

Orden de la búsqueda: axiomas (también un axioma más debilitamientos); la primera regla
invertible aplicable, sin retroceso; las demás reglas con retroceso, precedidas por 0, 1,… hasta
`contraction_budget` contracciones de la fórmula principal (y, en reglas con contextos separados,
de fórmulas del contexto). Las reglas con variables sin ligar (Cut) no se usan. Toda derivación
encontrada se reconstruye con `infer` del núcleo.

`equivalent_to: [{logic, source}]` declara con cita que otra lógica deriva los mismos secuentes.
Si esa lógica declara una búsqueda completa y refuta el objetivo, la lógica original queda
**refutada por equivalencia citada** (decisión D23); la interfaz lo muestra así. LK y LJ de
Gentzen dependen de G3cp y G3ip para los resultados negativos.

`semantics`:

- `{kind: standard, matrix: id, standard: {prem: {values: […]}, conc: {values: […]}}, default_notion?}`:
  un par de estándares de nivel 0 sobre una matriz (los valores son nombres del dominio). Un
  secuente `Γ ⇒ Δ` es válido si toda valuación que designa (según `prem`) todas las fórmulas de Γ
  designa (según `conc`) alguna de Δ. Si no, se devuelve la valuación contramodelo, enumerando los
  átomos en orden alfabético y los valores en orden del dominio, con el primer átomo variando más
  lento.
- `{kind: none}` elimina la semántica heredada.
- `{kind: fold-reading, matrix, left_fold, right_fold, imp, empty_left, empty_right, designated[], sound_only: true}`
  (decisión T3, [Pao02 p. 57]): el secuente `A₁,…,Aₙ ⇒ B₁,…,Bₘ` se lee como la fórmula
  `(A₁ ∘ … ∘ Aₙ) → (B₁ ∙ … ∙ Bₘ)`, donde `left_fold` y `right_fold` son operaciones de la matriz
  (`tensor`, `par`), `imp` su implicación y `empty_left` / `empty_right` las constantes de los
  lados vacíos. Es una lectura **correcta pero no completa**: solo sirve para **refutar** (un
  secuente cuya lectura no es designada para alguna valuación no es derivable). Por eso el campo
  `sound_only: true` es obligatorio. El compilador exige que la matriz interprete todos los
  conectivos y constantes del lenguaje (`ll` y `la` usan `l3` con `tensor`, `par`, `one`,
  `zero`). La búsqueda adjunta la valuación al informar «refutado»; el resultado de
  `core/semantics/fold-reading.ts` es `{refuted: true, v}` o `{refuted: false}`, nunca «válido».
- `{kind: three-sided, matrix, slots: {zero[], half[], one[]}}` (3SK, lectura disyuntiva
  [TB25 Defs. 4.5.1-4.5.3]): `Γ | Σ | Δ` lo satisface una valuación si algún elemento de Γ toma un valor
  de `slots.zero`, o algún elemento de Σ uno de `slots.half`, o algún elemento de Δ uno de `slots.one`
  (para 3SK: `["0"]`, `["½"]`, `["1"]`). Válido: lo satisface toda valuación.
- `{kind: labelled, matrix, labels: {s[], t[]}}` (G3SK, G3SKω [CTL22 Defs. 2-3]): los valores designados de
  las etiquetas `s` y `t`. `v ⊩_{ll'} (Γ ⇒ Δ)` si, al satisfacer `v` todo elemento de Γ según `l`, satisface
  alguno de Δ según `l'`; un secuente etiquetado lo satisface `v` por la misma regla sobre sus ítems.
  Ambas semánticas se evalúan con `core/semantics/sequent-sem.ts` (no son un `SemLogic`:
  `CompiledLogic.seqSem`); la búsqueda adjunta su contramodelo y lanza `SearchInconsistencyError` si
  refuta algo que la semántica valida.
- `{kind: p_matrix | q_matrix, …}`, `{kind: fold, …}`, `sound_only`, `semantic_source` y la restricción
  `atom_values` de las matrices: ver §9.2 y §9.4–§9.6.
- `valuations: {base: atoms | legal | uniform}` (en `standard`, `p_matrix` y `q_matrix`): el espacio de
  valuaciones sobre el que se decide la validez; por defecto `atoms`. Ver §9.10.

### 5.1 Traducciones (`encode`)

`encode` dice cómo llevar una inferencia o metainferencia escrita por el usuario a los secuentes de una
presentación, para la tabla «¿en qué lógicas vale?» (`core/definitions/encodings.ts`):

| Forma | Efecto |
|---|---|
| `{from: two-sided, to: three-sided, zero: [L], half: [L, R], one: [R]}` | `Γ ⇒ Δ` pasa a `Γ' \| Σ' \| Δ'` con `L = Γ`, `R = Δ` [TB25 Def. 4.5.5]. ST: `Γ \| Γ,Δ \| Δ`; TS: `Γ \| ∅ \| Δ`; LP: `Γ \| Δ \| Δ`; K3: `Γ \| Γ \| Δ` |
| `{from: two-sided, to: labelled, left: s, right: t}` | `Γ ⇒ Δ` pasa a `s:Γ ⇒ t:Δ` (ST; TS es `t,s`, LP `t,t`, K3 `s,s`) [CTL22 Obs. 6] |
| `{from: two-sided, to: struct, left_join, right_join, unit}` | `Γ ⇒ Δ` pasa a un secuente de estructuras, cada lado unido por su operador (§11.4) |
| `{from: meta, to: labelled, label_from: st-hierarchy}` | `Π ⇒ₙ Σ` (o `Γ ⇒ Δ`) pasa a `⇒ ℓ:(Π ⇒ Σ)` con ℓ el árbol de estándares de la familia `label_from` en el nivel del objeto: una hoja `S` es `s` y una `T` es `t` (decisión D22). Solo las familias de Kleene fuerte tienen etiquetas. Una metainferencia vacía `[] ⇒ₖ []` anidada no tiene codificación |

### 5.2 Cálculos metainferenciales (datos y generación)

- `logics/s-calculi.yaml` y `logics/rulesets/s-calculi.yaml`: los cálculos de validez S⁺_X y de
  invalidez S⁻_X (X en ST, TS, K3, LP) de [DP22 §2-§3] con las constantes ⊤, ⊥ y ½; los axiomas llevan sus
  cláusulas laterales en `when`. Los contextos son multiconjuntos; las reglas de S⁺ son invertibles, y las
  de S⁻ que son una equivalencia también. `LK⁻` y `RK⁻` están, pero con `structural: {kind: other}`: la
  búsqueda no las usa (son eliminables, [DP22 Hecho 3.6]).
- `core/meta/sxy.ts` genera **en memoria** los cálculos S⁺_{X/Y} y S⁻_{X/Y} de cualquier nivel a partir de los de
  nivel n−1 [PD23 Defs. 8.2.4-8.2.17]: cada regla `R` de nivel n−1 se vuelve una regla entre metasecuentes de
  nivel n (`tp_R` = τ⁺, `tm_R` = τ⁻, `rp_R` = τ^{R+}, `rm_R` = τ^{R−}, `axpm_A` = τ⁺⁻), más `wup`, `wdown`,
  `win`, `awup`, `awdown` (los debilitamientos). El formato es `meta`, conjunto, `maxConclusions: 1`; los
  secuentes anidados conservan el contexto de los cálculos de nivel 0 (multiconjuntos). Los axiomas de S⁻ usan
  `axiomInstances` con `Calculus.subcalculi` (los testigos viajan en `Subst.w`). `core/search/tactics/sxy.ts`
  construye las pruebas siguiendo la prueba de completitud de DP22.
- `logics/3sk.yaml` y `{st,ts,lp,k3}-3sk.yaml`: 3SK [TB25 Def. 4.5.4] sobre conjuntos (decisión D15), con
  las tres Cut como reglas que la búsqueda no usa; `logics/g3sk.yaml`, `g3sk-half.yaml` (con la constante ½),
  `{st,ts,lp,k3}-g3sk.yaml`, `g3sk-omega.yaml` y `ts-g3sk-omega.yaml`: G3SK y G3SKω [CTL22]. Las reglas de
  G3SK están en `rulesets/g3sk.yaml` porque las listas `rules` de un `extends` reemplazan a las del padre.
  El secuente cuasi-inicial `t:P ⇒ s:P` no es una regla: `core/search/tactics/g3sk.ts` lo usa solo para
  leer un contramodelo.
- `core/search/compare.ts` (`whereValid`) une las filas semánticas y las de cálculo: una lectura de pliegue
  (`fold-reading`) no produce nunca una fila «válido» (solo refuta); un conectivo o constante fuera de la
  signatura da «fuera del lenguaje» (`status: 'out-of-language'`), no «inválido»; las híbridas (Kleene fuerte
  y débil mezclados) responden sobre todas las instancias y llevan la nota `D16`; con la noción `global` se
  agregan las 16 filas de S⁺_{X/Y} de nivel 1.

## 6. Cómo se arma el cálculo

`compileLogic` (en `core/definitions/compile.ts`):

1. Resuelve `extends`.
2. Construye el formato de secuente y la signatura (conectivos, constantes, `display`,
   abreviaturas, duales).
3. Resuelve los interruptores y valida sus valores.
4. Reúne las reglas de `include` y de `rules`.
5. Descarta las reglas cuyo `connective` no está en el lenguaje y las cuyo `switch` no coincide.
6. Analiza las reglas restantes con la signatura de la lógica (un error nombra la lógica y la
   regla) y marca como no invertibles las de `search.not_invertible`.
7. Construye la semántica, si la hay.

El resultado (`CompiledLogic`) contiene el `Calculus` que verifica el núcleo, la semántica, la
configuración de búsqueda y los metadatos. `scripts/bundle-logics.mjs` junta todos los YAML en
`logics/dist/registry.json` para la versión web.

## 7. Reconocimiento de presets y lógicas de la etapa 1

`core/definitions/switches.ts` (`recognizePresets`) compara el perfil de una lógica (formato,
tipo de contexto, restricciones `min_left`/`max_right`…, ids de conectivos y constantes, e
interruptores resueltos) con el de las lógicas registradas y devuelve los ids que coinciden. Es lo
que usa el editor de interruptores de la interfaz para mostrar el nombre reconocido.

| Archivo | Lógica | Notas |
|---|---|---|
| `ll.yaml` | LL de dos lados [Pao02 Def. 2.4] | con las cuatro unidades de Girard (Def. 2.9); semántica `fold-reading` en Ł3; búsqueda exhaustiva |
| `la.yaml` | LA = LL + WL + WR [Pao02 Def. 2.12] | `extends: ll` |
| `lrnd.yaml` | LR_ND = LL + CL + CR [Pao02 Def. 2.10] | sin `⊤` ni `0`; sin semántica; búsqueda acotada |
| `mall.yaml` | CLL de un lado sin exponenciales | búsqueda exhaustiva |
| `cll.yaml` | CLL con `!` y `?` | búsqueda acotada (indecidible, [Tro92 §3.16]) |
| `cll-wc.yaml` | MALL + W + C de un lado | colapso `⊗ ≡ &`, `⅋ ≡ ⊕` |
| `lambek.yaml`, `lambek-p.yaml` | Lambek con secuencias / multiconjuntos | `min_left: 1`, `max_right: 1` |

## 8. Lógicas metainferenciales (semántica)

Tres documentos describen las familias de [PD23]; `core/meta` los interpreta y `Registry.familyLogics()`,
`Registry.semLogic(id)` y `Registry.schemas()` los exponen. Las lógicas generadas no son documentos
`logic`: son `SemLogic` (signatura, árbol de estándares, noción por defecto, fuentes).

### 8.1 `semantic-base` (`logics/kleene.yaml`)

```yaml
kind: semantic-base
id: kleene
schemes: { strong: sk, weak: wk }                     # esquema -> id de matriz (mismo dominio)
formula_standards: { S: ["1"], T: ["1", "½"] }        # estándares de fórmulas (valores designados)
inference_standards: { ST: [S, T], TS: [T, S], LP: [T, T], K3: [S, S] }   # [premisas, conclusiones]
aliases: { SS: K3, TT: LP }
language: { connectives: [neg, and, or, imp], constants: [], abbreviations: { imp: "¬A ∨ B" } }
```

El lenguaje por defecto no tiene constantes (decisión D10); `imp` debe figurar entre los conectivos
para poder declarar su abreviatura.

### 8.2 `family`

- `generator: product`: `params` (nombre -> lista de valores) y `standard` con marcadores `{nombre}`; se
  genera una lógica por cada combinación. `standard` es `{std, scheme}` (estándar de nivel 0: un par de
  hojas) o `{prem, conc}` (par de estándares, un nivel más). El nombre es automático: `X[w]/Y[w]`.
- `generator: star-hierarchy`: `level0`, `level1` opcional (reemplaza el paso 1), `max_level`, `omega`, `name`
  con `{n}`. `L₀ = level0`, `Lₙ = (Lₙ₋₁)* / Lₙ₋₁` con `(a/b)* = b/a`. `omega`: `X_ω` evalúa un objeto
  de nivel m con `X_m`. `Registry.familyLogics({maxLevel})` sube el máximo.
- `variants: {constants: [[], [top, bot], [half]]}`: una variante por lista de constantes (sufijo `+⊤⊥`, `+½`).
- Cada hoja del árbol lleva su propia matriz (esquema fuerte o débil): D19. `star` solo intercambia subárboles.
- Ids generados: `<familia>:<nombre en minúsculas>` (p. ej. `kleene-mixed:tsw/st`, `kleene-mixed:ts/st+⊤⊥`)
  y `<familia>:<n>` / `<familia>:omega` para las jerarquías.

Numeración de niveles (D9): una inferencia es de nivel 0; `Π ⇒ₙ Σ` tiene elementos de nivel n−1; la
estándar de una lógica de nivel n es un árbol de profundidad n+1. Un objeto de nivel mayor que el de la
lógica se evalúa elevando con `pair(L, L)` [PD23 p. 17]; uno de nivel menor, bajando con la conclusión.
Por eso `cl.yaml` (un `logic` con `semantics: standard` sobre `cl2`) es pura en todos los niveles sin
ninguna marca adicional.

### 8.3 `schemas` (`logics/schemas/structural-1.yaml`)

`schemas: [{id, name{es,en}, level, pattern, group?, source?}]`. El patrón es un metasecuente con
metavariables (`A` fórmulas, `Γ Δ Σ Π Ξ1 Θ1…` contextos, `π` inferencias). Las entradas con el mismo
`group` se agregan en las tablas estructurales (debilitamiento izquierdo y derecho, etc.).
`Meta-Cut_j` tiene nivel j+1.

### 8.4 Nociones de validez y esquemas

`check(logic, objeto, noción)` con `local`, `global`, `global2` o `absGlobal` ([PD23 Defs. 2.2.3–2.2.9]).
`absGlobal` sobre el conjunto potencia se enumera hasta 2 átomos; con más se usa el Hecho 2.2.15 (se
informa `method: {theorem}`). `checkSchema` decide un esquema por instancias genéricas (D21): exacto para
validez local si todas las hojas usan una matriz y sus designados son cerrados hacia arriba, con el tope y sin
el fondo; si no, `exact: false` y se buscan contraejemplos en instancias aleatorias (con vocabulario lógico).
`checkSchema(..., {scope})`: `all` (por defecto) incluye instancias con vocabulario lógico; `atomic` solo instancias de letras proposicionales (lectura de [PD23 Hechos 6.4–6.5] para las híbridas), donde el criterio de exactitud no pide una sola matriz.
Los objetos `⇒` y `[] ⇒ₖ []` no los satisface ninguna valuación; los hechos de vaciedad del libro valen
para objetos que no son de ese tipo.

## 9. Extensiones del formato de la versión 1.1

Cada campo lleva su ejemplo mínimo; los tests están en `tests/unit/format-v11.test.ts`. Las
decisiones (V19, V20, V30–V32, D18) están en las notas de trabajo internas del proyecto (fichas y planes, no publicados).

### 9.1 `sequent.min_right` y `sequent.arrow`

`min_right` es el número mínimo de fórmulas del sucedente (como `max_right` pero por abajo). `arrow`
cambia el glifo que separa los lados de un secuente de **dos lados**: `⇒` (por defecto), `⊢` o `|∼`
(ASCII `|-` y `|~`). Con `arrow: "⊢"` el texto `⊢ A` es un secuente de dos lados con antecedente vacío,
no uno de un lado. Los sistemas de Hilbert y la deducción natural usan `max_left: 0, min_right: 1,
max_right: 1`; la inferencia KLM usa `1` en los cuatro límites. Es un error de definición poner `arrow`
con otro formato. El analizador (`parseSequent(texto, firma, contexto, arrow)`) y el impresor
(`printSequent(s, firma, estilo, arrow)`) reciben el glifo del formato (`calculus.format.arrow`).

```yaml
sequent: { format: two-sided, context: sequence, max_left: 0, min_right: 1, max_right: 1, arrow: "⊢" }
rules:
  - { id: MP, role: operational, label: { unicode: MP, latex: MP },
      premises: ["⊢ A", "⊢ A ⊃ B"], conclusion: "⊢ B" }   # B no está en la premisa: como Cut
```

### 9.2 `sound_only` y `semantic_source` (V19)

Son campos de cualquier `semantics`. `sound_only: true` significa que la semántica **solo refuta**:
si dice «válido» no se muestra nada (la tabla «¿en qué lógicas vale?» no lista esa fila y la búsqueda
no la usa para detectar inconsistencias). `semantic_source` (`{ref, where}`) cita la definición de la
semántica; es obligatorio en un `fold` exacto. `sound_only` y `exact` son incompatibles.

```yaml
semantics:
  kind: standard
  matrix: sk
  standard: { prem: { values: ["1"] }, conc: { values: ["1"] } }
  sound_only: true
  semantic_source: { ref: dC74, where: "Thm. 2" }
```

### 9.3 `search: false` (V32)

Campo de una regla. Saca la regla de la búsqueda hacia atrás sin quitarla del cálculo: el núcleo, el
Constructor y el Demostrador manual la siguen aplicando. Sustituye al truco `structural: {kind: other}`.
Lo llevan las reglas `LK⁻` y `RK⁻` de los cálculos S⁻, los debilitamientos de los cálculos S± generados
y las tres Cut de 3SK. (`kind: other` se conserva en esas reglas como información: ya no decide nada.)

`search: true` es el caso contrario y solo vale para una regla **estructural sin `slot`** (cualquier otro uso es un
`DefinitionError`): la búsqueda ignora esas reglas, salvo que lleven este campo, y entonces las trata como
operacionales. Lo llevan el debilitamiento equilibrado BW de LC y LG [Pao02 Def. 2.14] y las reglas mingle ML y MR de
LRM_ND y LCM [Pao02 Def. 2.16]; antes se declaraban `role: operational` solo para que la búsqueda las usara, lo que las
mostraba en el grupo equivocado de la interfaz.

```yaml
- { id: BW, role: structural, search: true, structural: { kind: other },
    label: { unicode: "BW", latex: "\\mathrm{BW}" }, premises: ["Γ ⇒ Δ"], conclusion: "A, Γ ⇒ Δ, A" }
```

```yaml
- { id: LK_m, role: structural, search: false, structural: { kind: other },
    label: { unicode: "LK⁻", latex: "LK^{-}" }, premises: ["Γ, Σ ⇏ Δ"], conclusion: "Γ ⇏ Δ" }
```

### 9.4 `kind: fold` (V20) y su alias `fold-reading`

Cada lado del secuente se pliega en una fórmula y la valuación satisface el secuente según los valores
de los dos pliegues. Campos: `matrix`; `left_fold` y `right_fold` (o `fold`, un solo operador para los
dos); `empty_left` y `empty_right` (o `empty`), las constantes del lado vacío; `items: {left, right}`,
patrones de metavariable `A` que se aplican a cada ítem antes de plegar (por ejemplo `¬A`); y **una** de
estas dos lecturas:

- lectura por implicación: `imp` y `designated`; el secuente se lee `(pliegue izq.) imp (pliegue der.)` y
  se satisface si ese valor es designado;
- lectura por condiciones: `conditions: [{if: [valores], then: [valores]}]`; para cada condición, si el
  valor del pliegue izquierdo está en `if`, el del derecho debe estar en `then`.

El lado vacío vale la **unidad del pliegue** (⋀∅ el máximo, ⋁∅ el mínimo: convención del proyecto, porque las
fuentes no la fijan): `unit: true`, o simplemente sin `empty*` en una lectura por condiciones. Es un error de
definición si la operación del pliegue no tiene unidad (`op(u, x) = op(x, u) = x`) o si se dan `unit` y `empty*`.
La unidad no necesita ser una constante de la matriz (en la matriz de pares de NC es el par (1, 1) para ∧ y (0, 0) para ∨).

Además, **una** de: `sound_only: true` (solo refuta) o `exact: true` con `semantic_source` (la lectura
**es** la semántica de la fuente y decide validez; la búsqueda lanza `SearchInconsistencyError` si refuta
algo que valida, y la tabla muestra «válido» con la cita). `fold-reading` es el alias de la lectura por
implicación con `sound_only: true` obligatorio (`ll` y `la`).

```yaml
semantics:               # Łukasiewicz: p ⇒ p ⊗ p es refutable en ½
  kind: fold
  matrix: l3
  left_fold: tensor
  right_fold: par
  imp: imp
  empty_left: one
  empty_right: bot
  designated: ["1"]
  exact: true
  semantic_source: { ref: TB25, where: "Def. 5.3.1" }
---
semantics:               # K3 (S/S) por condiciones: Γ ⇒ Δ se lee Γ ∧ ¬Δ
  kind: fold
  matrix: sk
  items: { right: "¬A" }
  fold: and
  empty: top
  conditions: [{ if: ["1"], then: ["0"] }]
  exact: true
  semantic_source: { ref: PD23, where: "Def. 2.2.3" }
```

### 9.5 `p_matrix` y `q_matrix` (D18)

Atajos de un par de estándares de nivel 0 sobre una matriz. `p_matrix` da `premises` y `conclusions`
(⟨M, Dp, Dc⟩). `q_matrix` (Malinowski) da los valores `rejected` y `accepted`: las premisas son los valores
**no rechazados**, las conclusiones los aceptados; un valor no puede ser a la vez rechazado y aceptado.

```yaml
semantics: { kind: p_matrix, matrix: sk, premises: ["1"], conclusions: ["1", "½"] }   # ST
---
semantics: { kind: q_matrix, matrix: sk, rejected: ["0"], accepted: ["1"] }           # TS
```

### 9.6 `atom_values` (matrices)

Campo de un documento `matrix`: valores (nombres del dominio) que pueden tomar los **átomos**; los
demás valores solo los alcanzan las fórmulas compuestas. Una lista vale para todos los átomos; la forma
`{default, classes}` distingue clases de átomos por `prefix` o `suffix` de su nombre (gana la primera
clase que coincide, luego `default`, luego todo el dominio). Lo aplican la validez de nivel 0 y de nivel n,
los pliegues y las semánticas de tres lados y etiquetadas.

```yaml
kind: matrix
id: sk-distinguished
domain: ["0", "½", "1"]
constants: { top: 2, bot: 0, half: 1 }
ops: { neg: [2, 1, 0] }
atom_values:
  classes: [{ suffix: "_d", values: ["0", "1"] }]   # los átomos p_d son bivalentes; p puede valer ½
```

### 9.6b `infect` (matrices, V30)

Un documento `matrix` puede ser la **extensión infecciosa** de otra matriz (TB25 Defs. 3.5.6–3.5.7): en lugar de
`domain` y `ops` lleva `infect: {base, element}`. El dominio es el de `base` más `element` (último valor), y cada
operación da `element` cuando es uno de sus argumentos y lo que da `base` en los demás casos. Las constantes son las de
`base` (una constante nunca es infecciosa). Funciona con matrices deterministas y no deterministas; `atom_values` y
`source` se pueden dar aparte. `element` no puede ser ya un valor de `base` y las cadenas de `infect` no pueden ser cíclicas
(`DefinitionError`). Con una p-matriz de designados `D` y `D ∪ {e}` se obtiene `L^nt` (TB25 Teor. 3.5.10); con una q-matriz
de premisas `D ∪ {e}` y conclusiones `D`, `L^nr` (Teor. 4.4.2). Solo vale para lógicas dadas por matrices finitas.

```yaml
kind: matrix
id: b-inf
infect: { base: cl2, element: "½" }   # WK = B[½]: dominio [0, 1, ½]
---
kind: logic
id: lnt-cl
semantics: { kind: p_matrix, matrix: b-inf, premises: ["1"], conclusions: ["1", "½"] }   # wST
```

Ejemplos: `logics/matrices/infectious.yaml` y `logics/counterparts.yaml`.

### 9.7 `rule_derivability` (V31) y `scope`

`rule_derivability: {semlogic, notion, source}` declara, con cita, que una regla (o metainferencia) es
derivable en el cálculo si y solo si es válida en la lógica semántica `semlogic` con la noción `notion`
(`local`, `global`, `global2` o `absGlobal`); la tabla lo muestra como una fila «teorema citado» (sin
prueba: es la respuesta de la semántica, con la cita). El compilador comprueba que `semlogic` sea una
lógica con semántica (registrada, o miembro de una familia generada): si no, `DefinitionError`. `scope`
describe qué parte de la fuente cubre la implementación: `es` y `en` (textos), `fragment` (si es un
fragmento), `omitted` y `missing_sources` (listas). Un `fragment: true` debe decir qué omite o qué
fuentes faltan. La ficha de la lógica en la interfaz muestra estos campos; si el texto de `scope` menciona
un archivo `docs/errata-<nombre>.md` que existe, la ficha ofrece un enlace que lo muestra.

```yaml
rule_derivability:
  semlogic: "kleene-mixed:st/st"
  notion: global
  source: { ref: TB25, where: "Thm. 3.3.31" }
scope:
  es: "Solo el fragmento proposicional."
  en: "Propositional fragment only."
  fragment: true
  omitted: ["cuantificadores"]
  missing_sources: ["Zardini 2014"]
```

### 9.8 Conectivos nuevos del vocabulario

| id | glifo | ASCII | uso |
|---|---|---|---|
| `aimp` | `⊃` | — | condicional aditivo de [TB25]; una lógica que también usa `imp` escribe `display: {imp: "→"}` |
| `ext_t`, `ext_f` | `Ⓣ`, `Ⓕ` | `ext_t`, `ext_f` | afirmación y negación externas (Bochvar, Szmuc–Ferguson) |
| `ext_and`, `ext_or` | `⊓`, `⊔` | `ext_and`, `ext_or` | conjunción y disyunción externas |
| `meaningful`, `meaningless` | `↓`, `↑` (sufijos) | `^d`, `^u` | significativo y sin sentido |
| `excl_neg` | `∼` | `excl_neg` | negación de exclusión |
| `excl` | `←` | `<-` | exclusión (dual de la implicación) de la lógica básica B (`basic-b`, [Pao02 App. B.3]) |
| `delta`, `nabla` | `△`, `▽` | `delta`, `nabla` | Δ y ∇ de Malinowski (no se usa la Δ griega: es una variable de contexto) |
| `cons` | `∘` | `cons` | operador de consistencia de las LFI |
| `box`, `dia` | `□`, `◇` | `box`, `dia` | modales |

Comprobación de `connective` en una regla operacional (anexo R4.1): si el secuente usa la flecha por defecto `⇒`, el conectivo debe ser el principal de algún patrón de fórmula de la conclusión o de una premisa (las premisas cubren las eliminaciones y los inversos); un conectivo solo anidado da `DefinitionError`. Los sistemas Hilbert/ND (flecha `⊢`) solo necesitan mencionarlo. Además, una fórmula primitiva cuyo conectivo es una abreviatura de la lógica queda fuera de su lenguaje.

En una firma, el glifo principal de un conectivo gana a los alias de los otros: por eso
`display: {imp: "→"}` junto con `aimp` deja `⊃` para `aimp` y `->` para `imp`.

**Los rulesets se leen con el vocabulario canónico.** Los patrones de un `ruleset` se analizan siempre con los
glifos de `connectives.yaml` (restringidos a los conectivos de la lógica que lo incluye), nunca con el
`display` de esa lógica: `gentzen-2s` escribe la implicación con `⊃`, y eso es `imp` también en una lógica que
muestra `imp` como `→` o que además tiene `aimp`. Las reglas propias de la lógica (su lista `rules`) se leen,
en cambio, con la firma de la lógica, `display` incluido; la lista `rules` reemplaza a la regla del ruleset con el
mismo `id` (§1.4). Consecuencias:

- Un ruleset no puede escribir un conectivo por un glifo que solo existe por `display` (`∘` para `fuse`, `→` para
  `under`): usa `•` y `\`. Si no, el patrón no se entiende y la lógica da `DefinitionError`.
- Si dos conectivos del vocabulario comparten glifo principal (`imp` y `aimp` son `⊃`), lo conserva el que se declara
  primero en el vocabulario (`imp`) y el otro no se puede escribir en un ruleset: sus reglas van en la lista `rules`
  de la lógica (así lo hacen `cll-if` y `ln3` con `aimp`).
- Una regla `operational` con `connective: X` debe mencionar a `X` (en sus premisas, su conclusión o sus
  condiciones); si no, es un `DefinitionError`. Detecta el glifo leído como otro conectivo. Una regla de teoremas de un
  sistema de Hilbert cuyo conectivo no es la raíz de la conclusión (AB92 `∘I`, Pao02 R3) cumple la condición mientras lo mencione.

### 9.9 Generadores de matrices (V30)

`scripts/gen-matrices.mjs` escribe en `logics/matrices/` las tablas grandes que generan los
generadores de `scripts/matrix-generators.mjs`: Łukasiewicz de 4 y 5 valores (`ln4`, `ln5`, con `imp` = → y
`aimp` = ⊃ [TB25 Def. 5.3.1]), las cadenas de Sugihara `sug1`, `sug2`, `sug3` [AB92 §74.11] y el Kleene débil con los
externos de Szmuc y Ferguson, `wke` y `wke-s0` (átomos `_d` distinguidos) [SZMMD Fig. 2].
Los archivos generados se versionan; `node scripts/gen-matrices.mjs --check` falla si alguno difiere de
su generador, y `tests/unit/gen-matrices.test.ts` hace la misma comprobación. No se editan a mano.

### 9.10 `semantics.valuations` y las Nmatrices (V16, V17)

Una **valuación** es un mapa parcial: los átomos por nombre y las fórmulas compuestas por su clave
(`formulaKey`); `evalFormula` consulta primero el mapa y después la tabla determinista. El campo
`valuations: {base}` de una semántica `standard`, `p_matrix` o `q_matrix` dice qué valuaciones cuentan:

| `base` | Valuaciones | Fuente |
|---|---|---|
| `atoms` (por defecto) | una asignación a los átomos, extendida por las tablas (todo lo de v1) | — |
| `legal` | toda asignación a las subfórmulas del objeto que respeta las tablas, también las no deterministas | [AL05 Def. 3.1]; [TB25 Def. 3.2.12] |
| `uniform` | las legales en que el valor de `#(φ₁…φₙ)` depende solo de los valores de los φᵢ | [TB25 Def. 3.2.16] |

- Una matriz con operaciones no deterministas **exige** `legal` o `uniform` (error de definición si no).
- `legal` y `uniform` solo valen con una matriz (V17): un `standard` de una sola matriz las cumple siempre;
  las híbridas fuerte/débil con espacios distintos de `atoms` quedan fuera.
- La validez se decide sobre las subfórmulas del objeto: como toda celda es no vacía, una valuación
  parcial legal (o uniforme) sobre un conjunto cerrado por subfórmulas se extiende a una total. El
  contramodelo da el valor de **cada subfórmula** (con una Nmatriz los átomos no bastan).
- Los esquemas metainferenciales sobre un espacio distinto de `atoms` nunca se declaran exactos (`exact:
  false`): el criterio D21 supone el orden de los valores. La validez absolutamente global sobre el
  conjunto potencia usa el Hecho 2.2.15 de [PD23] cuando hay más de 16 valuaciones.
- `valuations.fixpoint: tr` (filtro de punto fijo del predicado de verdad, V10) solo vale sobre la base `atoms` de
  una matriz determinista (V17) y exige que la lógica declare el predicado: ver §10.1. `valuations` en
  `fold`, `three-sided` o `labelled` solo admite `base: atoms` (con o sin `fixpoint`).

```yaml
# matrices/clun.yaml (extracto): CLuN [AL05 Def. 3.5]
kind: matrix
id: clun
nondeterministic: true
domain: ["f", "t"]
ops: { neg: [[1], [0, 1]] }          # ¬f = {t}, ¬t = {t, f}
---
# logics/st-sch.yaml (extracto): ST sobre las valuaciones de las tablas de Schütte [TB25 Def. 3.3.6]
kind: logic
id: st-sch
semantics:
  kind: standard
  matrix: schutte
  standard: { prem: { values: ["1"] }, conc: { values: ["1", "½"] } }
  valuations: { base: legal }        # st-sch-u: base: uniform
```

Matrices incluidas: `schutte` (TB25 Fig. 3.2) y `schutte-strong` (Fig. 4.1), `clun` (AL05 Def. 3.5),
`cmin` (Def. 3.7) y `lrn-r2`…`lrn-r4`, `lrn-l2`…`lrn-l4` (M_r^n y M_l^n, Def. 3.12; `lrn-r2` es CLuN).
Las lógicas `st-sch` y `st-sch-u` son de solo semántica. La validez ts sobre `schutte` y `schutte-strong` no
se registra como lógica (V2): se calcula con un `standard` ts dentro de los tests.

### 9.11 Lógicas de matrices de la versión 1.1

Lógicas «de solo semántica» (sin cálculo, salvo `ln3`), cada una con su `scope` y la cita de la fuente; las
tablas están en `logics/matrices/` y los hechos en `tests/facts/matrices.facts.test.ts` (los derivados, en
`tests/derived/matrices.derived.test.ts`):

| Lógica | Archivo | Semántica |
|---|---|---|
| `sugihara-1` … `sugihara-3` | `sugihara.yaml` | cadenas S₁–S₃, designados positivos [AB92 §74.11]; la consecuencia es lectura del proyecto |
| `fde` | `fde.yaml` | cuatro valores de Belnap, designados {T, B} (V18), negación corregida |
| `l3-star`, `l4`, `l4-delta`, `l4-nabla` | `malinowski.yaml` | q-matrices y álgebra L de [Mal04] (`q_matrix`) |
| `kw3`, `pwk`, `bochvar-ext`, `halden-ext`, `wst`, `wste`, `s0` | `weak-kleene.yaml` | Kleene débil con externos [SZMMD]; `wst` y `wste` son `p_matrix`; `s0` usa `atom_values` por sufijo `_d` |
| `ln3`, `ln4`, `ln5` | `ln3.yaml`, `ln4.yaml` | Łukasiewicz por pliegue exacto con condiciones [TB25 Def. 5.3.1]; `ln3` agrega un cálculo derivado [D] (LA + contracción acotada 3→2 + axiomas (a)–(e)) |
| `clun`, `cmin`, `lrn-r3`, `lrn-r4`, `lrn-l2`, `lrn-l3`, `lrn-l4` | `nmatrix-logics.yaml` | Nmatrices de [AL05] con `valuations: {base: legal}` (CLuN = L_r²) |
| `c1-matrix` | `c1-matrix.yaml` | matriz de refutación de [dC74 Teor. 2], `sound_only: true` |

El índice de la contracción acotada de `ln3` (3 copias en 2) no es el que imprime [TB25 p. 188] (2 en 1): ver
el comentario de `logics/ln3.yaml`.

### 9.12 Cálculos con reglas de eliminación (P1.3b)

El ruleset `elimination-2s` tiene las once reglas de eliminación de LK⁻ᶜ₊ᴇ [TB25 Def. 3.2.3, p. 62]; todas llevan
`search: false` (§9.3), porque agregan fórmulas hacia atrás. `logics/lk-elim.yaml` define con él tres cálculos, sin las
constantes de `lk` (el lenguaje de TB25 no las tiene):

| Lógica | Cálculo de TB25 | `rule_derivability` |
|---|---|---|
| `lk-c-e` | LK⁻ᶜ₊ᴇ: LK sin Cut, con eliminaciones (Def. 3.2.3) | `st-lk`, `local` (Teor. 3.3.31) |
| `lk-i-e` | LK⁻ⁱ₊ᴇ: LK sin Identidad, con eliminaciones (Def. 4.1.2) | `ts-lk`, `local` (Teor. 4.2.16) |
| `lk-i-e-i` | LK⁻ⁱ₊ᴇ₋ɪ: sin Identidad ni introducciones, con eliminaciones (Def. 4.1.3) | ninguna (Teor. 4.2.17 va a TS sobre V^Sch, que no es una lógica registrada) |

`st-lk` (LK⁻ᶜ) declara su `rule_derivability` hacia `st-sch` (Teor. 3.3.29). `semlogic` solo apunta a lógicas
registradas: TS sobre V^Sch y V^SSch (Teors. 4.2.15 y 4.2.17) no lo son (V2), así que `ts-lk` y `lk-i-e-i` no lo
declaran. Los rangos locales de los cinco cálculos (Facts 3.3.10, 3.3.11, 4.2.7–4.2.9) se comprueban en
`tests/facts/elimination.facts.test.ts` con `tests/helpers/ranges.ts`.

### 9.13 Premisas variádicas con `split` y `rest` (P4.3a)

La premisa `{each: {bind, over}, seq}` produce una premisa por cada elemento del contexto `over`. Dos campos opcionales de `each`
la hacen capaz de describir reglas como `SR⊃` de G3LC [NvP01 §7.3], donde cada premisa mira a una de las implicaciones principales y
al resto del consecuente:

| Campo | Significado |
|---|---|
| `split: {connective, into: [A, B, …]}` | el elemento debe ser una fórmula con ese conectivo principal; sus subfórmulas inmediatas se ligan a las variables de `into` (si el elemento no es de esa forma, la regla no instancia sus premisas) |
| `rest: {name, from, only}` | liga la variable de contexto `name` a `over` sin ese elemento, seguido de las fórmulas de `from` cuyo conectivo principal es `only` (un filtro de implicativas, por ejemplo) |

Las variables de `into` y `name` son locales de la premisa: no se cuentan como variables sin ligar de la regla. El conectivo de `split`
cuenta como principal para la comprobación de §9.8. Ejemplo (`logics/g3lc.yaml`; `Θ` son las implicaciones principales y `Δ` el resto
del consecuente, de donde se toman las implicativas):

```yaml
- id: imp_SR
  connective: imp
  role: operational
  label: { unicode: "SR⊃", latex: "SR\\supset" }
  premises:
    - each: { bind: X, over: Θ, split: { connective: imp, into: [A, B] }, rest: { name: Θ′, from: Δ, only: imp } }
      seq: "A, Γ ⇒ Θ′, B"
  conclusion: "Γ ⇒ Δ, Θ"
  when: ["nonempty(Θ)", "each(Θ, head:imp)"]
```

La implementación está en `core/rules/instantiate.ts` (`instantiatePremises`) y `core/rules/patterns.ts` (`premiseVars`). `core/search/`
y el núcleo verificador no cambian: las premisas se obtienen siempre con `instantiatePremises`. Una premisa con `split` o `rest` no se
levanta a metasecuentes (`sxy` rechaza las premisas variádicas).

## 10. Términos, nombres y los predicados T y Val (P2.1; V5–V9)

**Predicados.** El vocabulario declara `predicates` (junto a `connectives`) y una lógica elige los suyos con
`language.predicates`:

```yaml
# logics/connectives.yaml
predicates:
  - { id: tr, arity: 1, unicode: "T", aliases: ["Tr"], latex: "\\mathrm{T}" }
  - { id: val, arity: 2, unicode: "Val", aliases: [], latex: "\\mathrm{Val}" }
# una lógica
language: { connectives: [neg, and, or, imp], constants: [top, bot], predicates: [tr, val] }
```

**Sintaxis.** `T n`, `T(n)` y `Val(t, u)`; un término es un nombre declarado o una cita `⌜A⌝` (ASCII `[[A]]`).
Un nombre escrito en posición de fórmula abrevia su denotación (V6: `λ ∨ ¬λ` se lee `¬T λ ∨ ¬¬T λ`, en un paso);
como argumento de un predicado es el nombre. En los patrones de reglas, un identificador en posición de término es una
**variable de término** (`T n`), y `den(n)` es la fórmula que denota `n`, calculada al instanciar y emparejada en los dos
sentidos: con `n` ligada se compara la denotación; con `n` libre se recorren los nombres cuya denotación es la fórmula, y
la cita `⌜f⌝` de la propia fórmula.

**Colisiones (V7).** En una lógica que declara `tr`, la `T` ASCII es el predicado (el alias `T` de ⊤ desaparece: ⊤ se
escribe `⊤` o `top`). Un nombre declarado tapa un alias (`λ` deja de ser ½ en ese entorno; `½` sigue siéndolo). Es un
error (`DefinitionError`) que un nombre o un predicado se escriba como el glifo primario de un conectivo, que un nombre se
escriba como un símbolo de predicado, que un nombre contenga espacios, paréntesis, comas o comillas, que una
denotación mencione un nombre no declarado (la tabla es cerrada) o que un nombre se abrevie a sí mismo en posición de
fórmula.

**Tablas de nombres.** `kind: names` (`logics/names/*.yaml`) declara `τ`; `params` son variables de fórmula que se
dan al usarla (el `B` de Curry). Se aplican con `signatureWithNames` / `calculusWithNames` (`core/definitions/names.ts`):

```yaml
cqent: 1
kind: names
id: curry
name: { es: "Curry", en: "Curry" }
names: { c: "T c → B" }
params: [B]
sources: [{ ref: Zar11, where: "p. 503 and p. 522" }]
```

**Pares de negación (`neg_of`).** Una tabla puede declarar `neg_of: [[n, m]]`: `den(m)` es la negación de `den(n)`. Solo la
usan las variantes (b) y (c) de la supervaluación de Kri75 p. 711 (decisión R5(2)): sin ella, (b) y (c) no se pueden aplicar.

**Etiquetas (`tags`).** Una tabla puede llevar `tags: [..]`, cadenas libres. La etiqueta `sentence-system` marca los sistemas de
oraciones: el panel «Nombres» no los ofrece (se eligen en la pestaña «Paradojas», que solo lista los etiquetados).

```yaml
kind: names
id: truth-teller-pair
tags: [sentence-system]
names: { a: "T b", b: "T a" }
```

**Sistemas finitos de oraciones y `kind: truth-scheme` (P3.1b).** Una tabla de nombres cuyas denotaciones solo usan `T n`, `¬`,
`∧`, `∨`, `→`, ⊤ y ⊥ es un sistema finito de oraciones (`core/definitions/sentences.ts`, `Registry.sentenceSystem`). Sus
parámetros (`params`) y los átomos libres reciben un valor clásico 0 o 1 al leerla; si falta alguno es un `DefinitionError`.
Un documento `truth-scheme` es un modo de analizarla (`analyseSentences`, conectado a `core/semantics/sentences.ts`):

```yaml
cqent: 1
kind: truth-scheme
id: kripke-least-wk
name: { es: "Mínimo de Kripke (Kleene débil)", en: "Kripke least fixed point (weak Kleene)" }
matrix: wk              # sk | wk | classical
method: kripke-least    # acceptable | kripke-least | kripke-all | kripke-maximal | kripke-intrinsic |
                        # supervaluation | revision-n | revision-sharp | revision-star
sources: [{ ref: "GB93 (OCR)", where: "2A.4-2A.6, pp. 40-46" }]
```

`matrix` es `sk` o `wk` en los métodos `kripke-*` y `classical` en los demás (son clásicos por construcción). `variant` (`a`, `b`,
`c`) solo vale con `supervaluation` y `n` solo con `revision-n` (que lo exige); cualquier incoherencia es un `DefinitionError` al
aplicar el documento. Rótulos de exactitud: `revision-star` es la aproximación finita `Rec_Γ` (segura para refutar, completitud
no probada) y la supervaluación (b), (c) es relativa a las oraciones del sistema (R5(1), R5(2)). Las tablas de la ficha están en
`logics/names/sentence-systems.yaml` y los métodos en `logics/truth-schemes.yaml`.

### 10.1 Punto fijo, «vacuo» y los cálculos con T (P2.2; V8, V10, V12, V13, V15)

**Reglas de T como datos (V8).** Los rulesets `truth-2s` (`T_L`, `T_R`) y `truth-3s` (`T_0`, `T_h`, `T_1`, una por
posición) tienen como premisa la denotación `den(n)` del término de `T n`. Una lógica los incluye y declara
`language.predicates: [tr]`. La identidad con T se declara aparte con la clase `pred` (V9): `when: ["is(P, atom|pred)"]`
(`pred:tr` es solo el predicado `tr`). Un cálculo cuyas reglas de T son de doble raya (CLNWTT) las declara con `derive.inverses` (§10.2).

**Espacio de punto fijo (V10).**

```yaml
semantics:
  kind: standard
  matrix: sk
  standard: { prem: { values: ["1"] }, conc: { values: ["1", "½"] } }   # ST
  valuations: { base: atoms, fixpoint: tr }
```

Las valuaciones asignan un valor a los átomos y a `T n` para cada nombre `n` de la tabla de la **firma** (el lenguaje de la
consulta es ese sistema finito de nombres, V5; la tabla es cerrada bajo denotación) y a los átomos de las fórmulas y de las
denotaciones, con `v(T n) = v(τ(n))`; `T⌜A⌝` vale `v(A)` directamente [R12 Def. 3.1; Rip13 Def. 1]. Como la clausura no depende
del resto del lenguaje, la enumeración es exacta en el fragmento finito. Una consulta con nombres usa una copia de la lógica
sobre `signatureWithNames` (`calculusWithNames`). Que los nombres de la tabla cuenten aunque la fórmula no los mencione es lo que
hace «vacuo» a **todo** secuente de CL con un mentiroso [R12 p. 359]. Los `T n` toman los valores permitidos a un átomo (con
`atom_values`, los de `default`).

**«Vacuo».** Si el espacio no tiene ninguna valuación (CL de dos valores con un mentiroso [R12 p. 359]) el veredicto es
`{ valid: false, counterexample: { kind: 'vacuous' } }`: nunca cuenta como válido (tabla, mapa, ejercicios). En
`core/search/compare.ts` la fila lleva ese contramodelo; la interfaz lo rotula «vacuo».

**Tres lados.** `semantics.reading: disjunctive` (por defecto: algún elemento de cada posición vale lo de la posición) o
`negated-conjunctive` (R12 Def. 4.3: no ocurre que todo Ξ valga 0, todo Θ ½ y todo Σ 1). Se combina con
`valuations.fixpoint`.

**`family` con `truth: transparent`.** Agrega el predicado `tr` a la firma y el espacio de punto fijo a cada lógica
generada (nombre con «⁺»: `ST⁺`). Solo con estándares de una matriz (V17: sin híbridas fuerte/débil).

```yaml
cqent: 1
kind: family
id: kleene-truth
generator: product
base: kleene
params: { X: [ST, TS, LP, K3], scheme: [strong] }
standard: { std: "{X}", scheme: "{scheme}" }
truth: transparent
```

**Matrices de pares.** `nc-dual` (Ros21: seis pares por átomo, `v⁻ ≤ v⁺`) y `vnc-p` (TB25: la diagonal) se generan con
`scripts/gen-matrices.mjs`; la validez de NC y de G3c con VNC^p es un `kind: fold` exacto por condiciones sobre los pliegues
(Ros21 Def. 3, TB25 Def. 5.3.3).

**`scope.missing_sources`.** Lista las obras que la fuente cita y no están en la carpeta (`Zar14` en `ikt-tf`,
`Rosenblatt2017` en `nc`); la interfaz las muestra en la ficha de la lógica. Ver `docs/bibliography.md`, «Obras no consultadas».

**Lógicas de P2.2** (`logics/zardini.yaml`, `logics/truth.yaml`; una lógica sin fuente no se registra, V2): `ik`, `ikt`, `ikt-s`
(Def. 4.1: axioma con contexto y sin K ni S; `equivalent_to` de `ikt` por el Teor. 4.9, con `complete: true` citado), `ikw-all`
(Def. 3.18; no hay `ikw-atomic`), `ikt-tf` (Zar19), `st-t` (Rip13), `st-3sk-t` (3SK de TB25 + `truth-3s` de R12, V15), `k3t` y `lpt`
(presentaciones de tres lados por `encode`), `r12-nc` (R12 §4.3, solo ¬ y ∧), `nc` (Ros21), `g3c-vncp` (TB25, sin T) y `clnwtt`
(DaRe21). Una consulta con autorreferencia declara su tabla de nombres con `calculusWithNames` y consulta la semántica con una
copia de la lógica sobre `signatureWithNames`; el ruleset `3sk` (`logics/rulesets/3sk.yaml`) se extrajo de `logics/3sk.yaml`.

### 10.2 Metasecuentes y Val (P2.3; V11, V14, R3.7)

**`derive.inverses`.** Genera reglas a partir de las reglas de la lógica: para cada premisa de una regla operacional, la regla que va de la
conclusión a esa premisa (la «doble raya» de DaRe21 Def. 2.2; los inversos de Fre16 p. 121). Las generadas son operacionales, con
`search: false` (la búsqueda de pruebas no las usa; el verificador, el Constructor y `core/search/hyp.ts` sí) y de nombre `<id>_up`
(`<id>_up1`, `<id>_up2` si la regla tiene varias premisas), con la etiqueta de la original más «↑».

```yaml
derive:
  inverses: all                     # o una lista de ids: [T_L, T_R]
  source: { ref: DaRe21, where: "Def. 2.2, p. 372 (double line)" }   # opcional: por defecto, la fuente de la regla
```

`all` genera las inversas de **todas** las reglas operacionales para las que sea sólida por sintaxis; una lista pide las de esas reglas y
es un `DefinitionError` que alguna no lo sea. Una inversa es sólida cuando (i) cada premisa tiene los mismos contextos que la conclusión
(contextos compartidos: una regla de contextos separados no tiene inversa), (ii) ninguna variable de la premisa falta en la conclusión y
(iii) toda variable de la conclusión aparece en alguna premisa (∧L₁ olvida B: no tiene inversa). Si la conclusión de la inversa deja variables
de fórmula libres (la subfórmula que olvida, p. ej., la inversa de la primera premisa de ∧R), la búsqueda desde hipótesis las toma de las
subfórmulas del problema. Un id generado que choca con una regla existente es un error.

**Clase `built:<pred>`.** `is(P, built:val)` y `each(Γ, built:val)`: la fórmula es una predicación de `val` o está construida con
conectivos solo a partir de ellas (las «fórmulas V-lógicas» de Fre16 p. 116). Es la condición de VR.

**Rulesets de Val.** Sus términos son variables de término y sus fórmulas, las denotaciones `den(a)`, como en las reglas de T (V8): para una
cita `⌜φ⌝` es la regla de las fuentes y para un nombre declarado vale su oración, que es lo que necesita el v-Curry (`v` denota `Val(v, ⌜⊥⌝)`).
`val-rules` (TB25 p. 199; BM13 §4): `VP` (de `den(a) ⇒ den(b)` a `⇒ Val(a, b)`, contextos vacíos) y el axioma `VD`
(`den(a), Val(a, b) ⇒ den(b)`). `val-rules-fre16` (Fre16 p. 116, de Zardini: fuente secundaria): `V_L` (contextos separados) y `V_R` (con las
condiciones V-lógicas). Están en dos rulesets porque STTV (TB25) tiene VP y VD y no VL ni VR: un `include` trae un ruleset entero.
La lógica los lista en `language.predicates: [tr, val]`.

**Derivabilidad desde hipótesis** (`core/search/hyp.ts`, `deriveFromHypotheses(calc, hipótesis, objetivo)`). Un metasecuente `S ⇒ s` de Fre16 §4
es válido en un cálculo si `s` se deriva con hojas en `S`: la prueba es del núcleo (las hojas son `assume`) y lleva `hypotheses`. Una hoja puede
ser una hipótesis con debilitamientos sobre lo que no menciona. Usa las inversas generadas y el Cut del cálculo sobre las subfórmulas del
problema (a lo sumo `maxCuts` por rama, profundización iterativa). **Nunca** devuelve «refutado»: la no derivabilidad se muestra con un
teorema de completitud o con un argumento semántico aparte (p. ej. un modelo de las reglas, `tests/helpers/truth-meta.ts`).

**Lógicas de P2.3** (`logics/truth-meta.yaml`): `lkr` (Fre16: las reglas operacionales del LK del proyecto sin identidad, con Cut, debilitamiento y
contracción explícitos y las reglas de T; sin axiomas, así que no deriva nada por sí sola), `lkr-plus` (`lkr` + `derive: {inverses: all}`),
`lkr-val` (`lkr` + VL y VR) y `sttv` (TB25 §6.2: LK sin Cut + T + VP + VD). Las derivaciones de las paradojas de las fuentes (el mentiroso con
Id y Cut, el v-Curry) se arman a mano con el verificador sobre variantes que activan la identidad o el Cut (`tests/helpers/truth-meta.ts`).
No hay `ll-val`: MP14 no da un cálculo para Val (los hechos MP14 son sobre `ll`).

**Validez global-sustitucional** (`checkSchema(lógica, patrón, { notion: {kind: 'global'}, pool })`). Las letras del esquema (variables de fórmula,
contextos de fórmulas y las fórmulas de los objetos de nivel 0) se reemplazan por las fórmulas de `pool`, en todas las combinaciones, en lugar de por
átomos nuevos [CERvR20 n. 8, p. 1063]. «Válido» es **exacto** solo si se cumple el Teor. 1 de CERvR20 (p. 1065): el estándar es ST en todos los
niveles sobre una matriz de tres valores, la noción es la global y el pool trae `⊤`, `½` (λ) y `⊥`; en los demás casos es inexacto (`exact: false`).
Los contramodelos son siempre genuinos. La interfaz lo rotula «global (sustitucional)» (P2.4).

### 10.3 `kind: translation` y `bridges` (P4.1b; V29)

Una traducción es un dato: un documento `translation` que `core/transform/translate.ts` interpreta (`applyTranslation`) y
`core/definitions/translations.ts` comprueba contra los lenguajes que nombra. Hay tres tipos (`type`).

**`maps`: mapas de fórmulas, posiblemente mutuos** (las τ⁺ y τ⁻ de Girard, TB25 Defs. 5.2.6–5.2.8). `from` y `to` son lógicas
registradas (sus firmas); `maps` nombra los mapas; cada `clause` da la imagen de un conectivo primitivo de `from` bajo un mapa.
La imagen es un término: `op(t1, …)` (un conectivo de `to` con su aridad), una constante de `to`, `#i` (el argumento i sin tocar) o
`m#i` (el argumento i enviado por el mapa `m`). Los átomos quedan fijos; cada mapa debe cubrir todos los conectivos primitivos de
`from` (si no, `DefinitionError`) y las constantes se declaran en `constants` como `{ map, constant, image }` (`constant` es el id de la constante de `from`;
sin cláusula, aplicar el mapa a una constante es un `TranslateError`). `sequent` dice cómo actúa sobre `Γ ⇒ Δ`: el mapa y el envoltorio unario (`wrap`) de cada lado; si `to` es de un
lado, `negation` mueve el antecedente a la derecha y el resultado se lleva a forma normal negativa con las duales de `to`.

```yaml
cqent: 1
kind: translation
id: girard-lk-cll
name: { es: "Inmersión de Girard de LK en CLL", en: "Girard's embedding of LK into CLL" }
type: maps
from: lk
to: cll
maps: [pos, neg]
clauses:
  - { map: pos, connective: neg, image: "lneg(neg#0)" }
  - { map: neg, connective: neg, image: "lneg(pos#0)" }
  - { map: pos, connective: and, image: "with(whynot(pos#0), whynot(pos#1))" }
  # … ocho cláusulas en total (logics/translations.yaml)
sequent: { left: { map: neg, wrap: bang }, right: { map: pos, wrap: whynot }, negation: lneg }
sources: [{ ref: TB25, where: "Defs. 5.2.6-5.2.7, Thm. 5.2.8, p. 155" }]
```

**`descent`: el pliegue de secuente a fórmula, iterado** (TB25 Def. 3.4.2, BPS20 Def. 3.7, CTL22 Def. 2, BRT15 Def. 5).
`fold.empty` elige el tratamiento de los lados vacíos: `negate` (`⋁Δ` si Γ = ∅, `¬⋀Γ` si Δ = ∅, `⊥` si ambos; TB25 y BPS20 con la lectura de
la errata D4), `constants` (`⋀∅ = ⊤`, `⋁∅ = ⊥`, anidado a derecha; CTL22) o `single` (una sola conclusión: `⋀Δ ⊃ ψ` o `ψ`; BRT15).
`steps` es un entero ≥ 1 (bajadas de nivel, cada una lleva una metainferencia de nivel n a una de n−1 y una inferencia a una fórmula)
o `full` (hasta una fórmula). Una fórmula se devuelve como la inferencia `⇒ φ`. La paráfrasis del Teor. 4.16 de BPS20 usa j+1 bajadas
(`applyTranslation(spec, obj, undefined, j + 1)`).

```yaml
cqent: 1
kind: translation
id: lower-ctl22
name: { es: "Bajada de CTL22 hasta una fórmula", en: "CTL22 descent down to a formula" }
type: descent
fold: { empty: constants }
steps: full
sources: [{ ref: CTL22, where: "Def. 2 and Fact 4, p. 1432" }]
```

**`correlate`: inferencia a metainferencia** (DARMD Def. 18, con τ₂(φ) = `⇒ φ`, lectura [D] de la ficha): `Γ ⇒ Δ` pasa a
`[⇒ ⋀Γ] ⇒₁ [⇒ ⋁Δ]` (o al secuente vacío si Δ = ∅). No lleva más campos.

**`bridges` en una `logic`**: `bridges: [{translation, target, source}]` declara, con cita, que un objeto de la lógica vale si y solo
si su imagen por la traducción vale en la lógica `target` (un cálculo registrado). Si la traducción declara `from` o `to`, deben ser la
lógica y el `target`. `core/transform/bridge.ts` da `bridgeImage` (la imagen, con el contexto del destino) y `viaBridge` (la búsqueda en el
destino; sus pruebas pasan por el núcleo). Declaran puentes `lk` (`girard-lk-cll` hacia `cll`, Teor. 5.2.8) y `g3c-omega`
(`lower-ctl22` hacia `g3cp`, CTL22 Hecho 4). Todavía no hay una fila «por traducción citada» en la tabla de la interfaz.

`g3c-omega` (`logics/g3c-omega.yaml`, CTL22 §5) es G3SKω leído sobre valuaciones clásicas: la matriz es `cl2`, las dos etiquetas
designan {1} y el axioma extra `init_ts` hace que el cambio de etiqueta no importe. Como `extends` reemplaza las listas, repite las dos
reglas de flecha de G3SKω.

**Lógicas de P4.3b** (sin extender el formato):
- `fre22-m`, `fre22-mr`, `fre22-mt` (`logics/french22.yaml`, rulesets `french22-m`, `french22-id`, `french22-cut`): los cálculos de metasecuentes
  M, M_R y M_T de Fre22. Un metasecuente `Σ ⇒ σ` es `[Ξ] ⇒₁ [σ]` (formato `meta`, nivel 1, `max_conclusions: 1`). Las reglas operacionales son las
  de introducción activas en la conclusión (`c`) y en las premisas (`p`); (ID) y (CUT) externos, (DIL), (Dil) y (CASES) son reglas con
  `search: false`. Los contextos son **conjuntos** (D15): la fuente usa multiconjuntos, así que (CONTR) y las cuatro contracciones internas no
  tienen instancia y no se listan (`scope`). Semántica local sobre la matriz `fde` (cuatro valores): las premisas **aceptan** {T, B} y las
  conclusiones **rechazan** {F, B}, que como estándar de conclusión del proyecto es el complemento {T, N}; los dos conjuntos no están anidados.
  M_R y M_T usan las matrices `fde-r` (átomos sin B: tetravaluaciones reflexivas) y `fde-t` (átomos sin N: transitivas), de
  `logics/matrices/fde-restricted.yaml` (la restricción de los átomos restringe toda fórmula).
- `hst` (`logics/hst.yaml`): HST de Fje22 como `g3sk-omega` más las dos reglas de `λ` de `g3sk-half`, con el lenguaje reducido a ¬, ∨ y λ.
  La equivalencia con G3SKω es del lector [D], no afirmada por Fje22. EHST no se registra (ωL y ωR solo trasladan la etiqueta del nivel).
- `bc` (`logics/bc.yaml`): el cálculo desnudo de Tei21 p. 343 (identidad, debilitamiento, contracción y Cut, sin regla alguna para los
  conectivos); prueba exactamente los secuentes con una fórmula a ambos lados [D].
- `core/meta/classify.ts` (`classifyFormula`): la clasificación de una fórmula por lo que una lógica valida de ella (BP21 p. 267):
  tautología (`⇒ A` válido), falsedad (`A ⇒` válido), contingencia, y `trivial` si valen las dos. La columna de la tabla «¿en qué
  lógicas vale?» que la use queda para P5.5 o P6.3 (exige tocar `ui/`).

## 11. Formatos de la Tanda 5 (P5.0b; V23–V25, V35)

Documentos mínimos de ejemplo, que compilan y cuyas reglas acepta el núcleo verificador, en `tests/fixtures/tanda5/`
(`hyper.yaml`, `display.yaml`, `modal.yaml`); sus tests, uno por alta y uno por error, en `tests/unit/format-tanda5.test.ts`.
Las lógicas de las fuentes (modales, hipersecuentes, display, bunches) se escriben después, solo con estos campos.

### 11.1 Contextos mapeados `□Δ` (V23)

Sin campo nuevo: en un patrón, un conectivo unario aplicado a una variable de contexto (`□Δ`) es un ítem `mapped`. Empareja **todas**
las fórmulas del lado con esa cabeza que ningún otro ítem consuma, y liga `Δ` a la lista de sus argumentos; una `cvar` con el mismo
nombre lee el mismo ligado (`Δ, □Δ ⇒ A` de K4). La maximalidad la impone `match`; el verificador acepta cualquier instancia.

```yaml
# tests/fixtures/tanda5/modal.yaml: K con contexto lateral Σ, Θ
- { id: boxK, role: operational, connective: box, label: { unicode: "□K", latex: "\\Box K" },
    premises: ["Δ ⇒ A"], conclusion: "Σ, □Δ ⇒ □A, Θ" }
```

Una regla con ítems `mapped` no tiene inversa generada: `derive.inverses` con su id explícito es un `DefinitionError` que lo dice, y
`inverses: all` la omite. Los esquemas metainferenciales (`checkSchema`) con `mapped` dan un `SchemaError` legible.

### 11.2 Semántica `kripke` (V35)

```yaml
semantics:
  kind: kripke
  matrix: cl2                  # dos valores, determinista: las cláusulas clásicas de cada mundo
  modal: { box: box, dia: dia }   # ids de conectivos del lenguaje; dia puede ser una abreviatura
  frame: [reflexive, transitive]  # ⊆ {reflexive, transitive, symmetric, serial, euclidean}; [] es K
  max_worlds: 3                # por defecto 3
  max_atoms: 3                 # por defecto 3
  sound_only: true             # obligatorio: solo refuta
  semantic_source: { ref: Wan98, where: "Tablas VII y VIII, p. 98" }
```

Solo con `sequent.format: two-sided`. Compila a `CompiledLogic.kripke` (`KripkeSpec`), no a una lógica semántica: `hasSemLogic` es falso.
`refuteKripke(spec, secuente, signatura)` (`core/semantics/kripke.ts`) busca un contramodelo; no encontrarlo no prueba nada.

### 11.3 Hipersecuentes `hyper` (V24)

```yaml
sequent:
  format: hyper
  context: multiset                # contexto del hipersecuente (sus componentes)
  component: { context: multiset, max_right: 1 }   # formato de cada componente; max_right: 1 = una sola conclusión
  min_components: 1                # por defecto 1
```

- `ruleset.format: hyper`. Las reglas se leen con `PatOpts.hyper: true`: **un solo componente es ya un hipersecuente**, no un secuente de
  dos lados. El separador es `‖` o su ASCII `||`. Las variables de contexto de hipersecuente son `Ξ`, `Ω`, `Ψ` (alias `Xi`, `Om`, `Ps`).
  Cada patrón recuerda el contexto de sus componentes (`componentCtx`, de `sequent.component.context`).
- **Un secuente de tres lados con el medio vacío se escribe `p | | q`** (con espacio): `p || q` es el separador de hipersecuentes y deja de
  leerse como tres lados.
- EW y EC son reglas `structural` con `slot: components`. En un cálculo `hyper` los demás `slot` (`left`, `right`, …) no existen: un
  debilitamiento dentro de un componente es una regla sin `slot` (la búsqueda no absorbe sobrantes en hipersecuentes, así que un axioma con
  contexto lateral se escribe con `Ξ`); un `slot` de fórmula es un `DefinitionError`. El `slot: components` fuera de `hyper` también lo es.
- **`ruleset.lift`**: levanta las reglas de un ruleset de dos lados.

  | Campo | Valores |
  |---|---|
  | `ruleset` | id de un ruleset `two-sided` (si no lo es, `DefinitionError`) |
  | `context` | `additive`: `P₁…Pₙ / C` pasa a `Ξ‖P₁ … Ξ‖Pₙ / Ξ‖C`. `multiplicative`: `Ξ₁‖P₁ … Ξₙ‖Pₙ / Ξ₁‖…‖Ξₙ‖C` (no admite premisas `each`) |
  | `axioms` | `bare`: una regla sin premisas queda como está (un componente). `context`: pasa a `Ξ‖C` |

  Las reglas propias del ruleset (`rules`) se suman a las levantadas y, con el mismo `id`, las reemplazan. Las reglas levantadas pierden su
  `slot`; conservan `switch`, `when`, `connective`, `invertible` y `search`. Si la base ya usa `Ξ`, es un `DefinitionError`. Si `lift` no
  reproduce las reglas impresas de una fuente (Pao02 Def. 4.5), se escriben a mano.
- **`semantics: {kind: hyper, component: <fold>}`**: un hipersecuente vale si, en toda valuación, **algún componente** se satisface según
  `component`, que debe ser `fold` (o `fold-reading`; ver §9.4) con su `exact` o `sound_only`. Compila a `CompiledLogic.seqSem` con
  `kind: hyper`; `core/semantics/sequent-sem.ts` da `checkSequentSem`. Si el componente es `sound_only`, «válido» no prueba nada.

```yaml
# tests/fixtures/tanda5/hyper.yaml (extracto)
kind: ruleset
id: p50b-hyper-op
format: hyper
context_compat: [multiset]
lift: { ruleset: gentzen-2s, context: additive, axioms: bare }
rules:
  - { id: EW, role: structural, structural: { kind: weakening, slot: components },
      label: { unicode: "EW", latex: "\\mathrm{EW}" }, premises: ["Ξ"], conclusion: "Ξ ‖ Γ ⇒ Δ" }
```

### 11.4 Estructuras `struct`: display y bunches (V25)

**Operadores estructurales** (en el vocabulario, junto a `connectives`):

```yaml
kind: vocabulary
connectives: []
structural_operators:
  - { id: tst_unit, arity: 0, unicode: "I", latex: "I", fixity: nullary, prec: 0 }
  - { id: tst_star, arity: 1, unicode: "*", latex: "{}^{*}", fixity: postfix, prec: 5 }
  - { id: tst_sc, arity: 2, unicode: ";", latex: ";", fixity: infixl, prec: 1, ac: multiset }
```

Campos: `id, arity (0–2), unicode, aliases?, latex, fixity (nullary | prefix | postfix | infixl | infixr | infixn), prec, ac? (multiset | set),
sort?, arg_sorts?` (los dos últimos son de LR, P5.3c; se comprueban, ver abajo). Un `ac` es binario, asociativo y conmutativo: se aplana y se ordena al construir
la estructura (`set` también deduplica). No hay reescritura de unidades: sus leyes son reglas.
Convención de ids: los ids de operadores estructurales son globales en el registro; cada vocabulario los prefija (p. ej. `lrp_semi`, `lrp_comma` en `lr-plus`), y `tests/unit/structural-ids.test.ts` vigila que un mismo id tenga siempre la misma definición.

**`sort` y `arg_sorts` (se comprueban, C1).** Son opt-in: solo actúan en los operadores que declaran `sort`. Al instanciar un secuente `struct`
(`core/rules/instantiate.ts`, nunca en el kernel) el lado izquierdo se lee como *antecedente* y el derecho como *consecuente* (Pao02 Def. 4.13,
p. 131); las fórmulas y las unidades `both` valen en ambos. Un operador `sort: ant` (`cons`) solo puede estar en un lado antecedente (consecuente);
`sort: both` pasa el lado a sus argumentos; `sort: flip` (la estrella) los recibe en el lado contrario. Si hay `arg_sorts`, cada posición fija el
lado de su argumento (`ant`, `cons`) o lo hereda del nodo (`both`). Una instancia mal tipada es un `InstantiationError`. Ejemplo mínimo:

```yaml
structural_operators:
  - { id: t_comma, arity: 2, unicode: ",", latex: ",", fixity: infixl, prec: 2, sort: ant, arg_sorts: [ant, ant] }   # solo antecedente
  - { id: t_back, arity: 2, unicode: "\\", latex: "\\backslash", fixity: infixr, prec: 3, sort: cons, arg_sorts: [ant, cons] }   # solo consecuente
  - { id: t_star, arity: 1, unicode: "*", latex: "{*}", fixity: prefix, prec: 5, sort: flip, arg_sorts: [both] }   # invierte el lado
```

Con ellos `X, Y ⇒ Z\W` y `*(Z\W) ⇒ *(X,Y)` se aceptan; `X ⇒ Y, Z` y `X\Y ⇒ Z` se rechazan (`tests/unit/sorts.test.ts`). `logics/display-lr.yaml` es el caso real.

**En la lógica**: `language.struct_ops: [ids]` (solo con `format: struct`) y

```yaml
sequent: { format: struct }                  # context se omite (se lee multiset)
---
sequent: { format: struct, holes: true }     # permite contextos Y⟦…⟧ (ASCII Y[[…]]) en los patrones
---
sequent: { format: struct, right_formula: true }   # bunches: el consecuente es una fórmula
```

En un patrón `struct`, `X Y Z W U V` son variables de estructura y las demás mayúsculas son de fórmula; `…W` (con `ac`) liga el resto de
los hijos. Un operador cuyo glifo es el de un conectivo de la misma lógica, o de otro operador, es un `DefinitionError` (como los
predicados). Un contexto `Y⟦…⟧` sin `holes: true` también.

**`rule.equivalent`** (display): en vez de `premises` y `conclusion`, una lista de al menos dos secuentes mutuamente derivables. Compila
una regla por par ordenado `(i, j)`, `i ≠ j` (índices desde 1), con id `<id>:<i>><j>`, `role: structural`, `kind: other` y `search: false`:

```yaml
- { id: dp1, label: { unicode: "dp₁", latex: "\\mathrm{dp}_1" }, equivalent: ["X ⇒ Y*", "Y ⇒ X*"] }   # dp1:1>2 y dp1:2>1
```

**`encode: {from: two-sided, to: struct, left_join, right_join, unit}`**: `Γ ⇒ Δ` pasa a un secuente `struct` con cada lado unido por su
operador binario (anidado a la izquierda) y `unit` (un operador de aridad 0) para un lado vacío. Los tres deben ser operadores de la lógica.

**`semantics: {kind: struct-reading, …}`**: «traducción de secuente a fórmula». `X ⇒ Y` vale si `a(X) imp c(Y)` es una fórmula válida
(en `matrix`, con los valores de `standard.conc`), donde `a` y `c` son las lecturas de una estructura como antecedente y como consecuente.
Una hoja es su fórmula; cada operador de `struct_ops` lleva su lectura, con `a($i)` y `c($i)` para las lecturas del argumento `i`:

```yaml
semantics:
  kind: struct-reading
  matrix: cl2
  standard: { prem: { values: ["1"] }, conc: { values: ["1"] } }
  imp: imp
  reading:
    tst_unit: { ant: "⊤", cons: "⊥" }
    tst_star: { ant: "¬ c($1)", cons: "¬ a($1)" }
    tst_sc: { ant: "a($1) ∧ a($2)", cons: "c($1) ∨ c($2)" }
  sound_only: true            # o exact: true con semantic_source
```

Un nodo `ac` con más de dos hijos se lee anidado a la izquierda, así que la lectura de ese operador debería ser asociativa y conmutativa.
Solo `sequent.format: struct`; un operador sin lectura, una lectura de un operador ajeno o una variable que no es un argumento del
operador (`A1`, `A2`, `C1`, `C2`) son `DefinitionError`.

### 11.5 `search.strategy: none`

`search: { strategy: none }`: no se ejecuta la búsqueda de pruebas. `searchLogic` devuelve `unknown` con `detail: no-search` salvo que una
lógica de `equivalent_to` con búsqueda completa refute el objetivo. No admite `complete: true`. Sin esta opción, un cálculo `hyper` o
`struct` pasa por la búsqueda hacia atrás como cualquier otro (las reglas `structural` sin `slot`, como el debilitamiento de un
cálculo `struct`, solo entran en la búsqueda con `search: true`).

### 11.6 Detalles menores

- `kind: names` admite `tags: [..]` (§10).
- Las premisas `each` con `split` o `rest` (§9.13) comprueban que `split.connective` y `rest.only` sean conectivos del lenguaje
  (o abreviaturas): si no, `DefinitionError`.
- Una lógica que no es `struct` no puede usar `struct_ops`, `holes` ni `right_formula`; una que no es `hyper` no usa `component` ni
  `min_components`. `sequent.context` es obligatorio salvo con `struct`.

## 12. Primer orden, KLM y marcos ternarios (P6.0b; R7.2, R9.5, R12.3)

Tests: un documento mínimo por alta y uno por error, en `tests/unit/format-tanda6.test.ts`.

### 12.1 Primer orden

`connectives.yaml` declara `forall` (`∀`, ASCII `forall`) y `exists` (`∃`, `exists`) con `binder: true`. Una lógica los elige en
`language.quantifiers`, nunca en `connectives`.

```yaml
language:
  connectives: [neg, and, or, imp]
  quantifiers: [forall, exists]
  terms:                                   # opcional; cada campo tiene este valor por defecto
    variables: [x, y, z, u, v, w]          # o { names: [x, y, z], indexed: true } para admitir x1 y x′
    constants: [a, b, c, d]
    functions: { f: 1, g: 2 }              # aridad >= 1
    predicates: { P: 1, Q: 1, R: 2 }       # aridad >= 1
rules:
  - { id: R_all, role: operational, connective: forall, invertible: true, label: { unicode: "R∀", latex: "R\\forall" },
      premises: ["Γ ⇒ Δ, A[y/x]"], conclusion: "Γ ⇒ Δ, ∀x A", when: ["fresh(y)"] }
search: { instances: { term_depth: 0, per_formula: 2 } }   # term_depth 0 o 1
```

- `variables` por defecto **no** es indexada: la búsqueda que crea variables propias (`x′`, `x1`) necesita `indexed: true`, porque si no
  esas variables no son de la signatura.
- `fresh(y)`: `y` es una variable que no está libre en la conclusión de **la regla que la declara**. La condición guarda el id de esa
  regla (`scope`), así que cada regla se comprueba contra su propia conclusión.
- `invertible: true` por regla: la búsqueda se compromete con ella (`search.not_invertible` la retira).
- Las reglas escriben `∀x A` con `x` metavariable de la variable ligada: no se puede escribir una fórmula cuantificada concreta
  (`∀x P(x)`), y es `DefinitionError`. Como `P`, `Q`, `R` son predicados por defecto, las metavariables de fórmula de primer orden son
  `C`, `D`, `E` (`is(C, atomic)`).
- Son `DefinitionError`: un símbolo (variable, constante, función, predicado) escrito como `tr`/`val` (`T`, `Val`), como un conectivo de
  la lógica o como otro símbolo; una metavariable de fórmula que coincide con un predicado o símbolo de término; cuantificadores junto
  con `predicates: [tr]` o `[val]` (V4); `terms` sin `quantifiers`.
- `derive.inverses: all` omite las reglas con `A[t/x]` (su inversa no podría ligar el término).

### 12.2 `semantics.kind: fo`

```yaml
semantics:
  kind: fo
  matrix: cl2
  standard: { prem: { values: ["1"] }, conc: { values: ["1"] } }
  quantifiers: { forall: and, exists: or }   # operación binaria de la matriz, una por cuantificador
  max_domain: 3                              # por defecto 3
  max_models: 200000                         # por defecto 200000
  sound_only: true                           # obligatorio
  semantic_source: { ref: NvP01, where: "Def. 4.4.1 y Teor. 4.4.3; modelos finitos, lectura [D]" }
```

Queda en `CompiledLogic.fo`. El enumerador actual (`core/semantics/fo.ts`) es **clásico**: no lee la matriz ni el estándar.

### 12.3 KLM: `preferential` y `klm-monotone`

Exigen `sequent: { format: two-sided, arrow: "|∼" }` y una matriz bivalente determinista. Las reglas usan `when: ["valid(A ⇒ B)"]`
(tablas de verdad, a lo sumo 14 átomos).

```yaml
semantics:
  kind: preferential
  matrix: cl2
  system: p                                   # c | cl | p | cm: fija las clases permitidas
  model_kinds: [preferential, preferential-simple]
  max_states: 4                               # <= 5
  max_atoms: 3                                # <= 4
  sound_only: true
  semantic_source: { ref: KLM90, where: "Teor. 3 y Lema 24" }
---
semantics: { kind: klm-monotone, matrix: cl2, exact: true, semantic_source: { ref: KLM90, where: "Cor. 4, p. 39" } }
```

Clases permitidas: `c` y `cl`: `preferential`, `preferential-simple`, `simple-cumulative`; `p`: `preferential`,
`preferential-simple`; `cm`: `simple-cumulative`, `preferential-simple`. M no usa `preferential` sino `klm-monotone`.

### 12.4 `semantics.kind: ternary` (bunches)

Exige `sequent: { format: struct, right_formula: true }`. Dice qué ids de la lógica leen los marcos; todo id debe estar declarado por la
lógica y tener la aridad de su papel (`DefinitionError`). Solo refuta (Res99 Teor. 11.20): la tabla muestra un contramodelo o nada.

```yaml
semantics:
  kind: ternary
  structural: { seq: bn_semi, comma: bn_comma, unit: bn_zero }   # comma es opcional
  connectives: { imp: imp, lpm: bn_lpm, fuse: bn_fuse, and: and, or: or, t: bn_t, top: top, bot: bot }
  max_points: 3          # <= 4; por defecto 3
  max_nodes: 1500        # por defecto 1500
  max_valuations: 2000   # por defecto 2000
  sound_only: true
  semantic_source: { ref: Res99, where: "Teor. 11.20" }
```

## 13. Ejemplos compilables de las altas de la versión 1.1

Los bloques que empiezan con `# compila` son documentos completos. `tests/unit/format-audit.test.ts` los valida contra
`logics/schema.json` y los compila sobre la biblioteca de `logics/`, y comprueba que entre todos aparece cada alta de v1.1.
Decisión: los demás bloques YAML de este documento son fragmentos (un campo, una regla) y solo se comprueba que son YAML
válido; no se compilan sueltos. Los ids `ej-*` y `ej_*` existen solo en estos ejemplos; las citas remiten a la definición
que ilustra cada campo, y las lógicas resultantes no forman parte de la biblioteca.

### 13.1 Secuentes, búsqueda y alcance

```yaml
# compila: arrow, min_right, search: false, scope, derive, tags
cqent: 1
kind: logic
id: ej-hilbert
name: { es: "Ejemplo Hilbert", en: "Hilbert example" }
language: { connectives: [imp] }
sequent: { format: two-sided, context: sequence, max_left: 0, min_right: 1, max_right: 1, arrow: "⊢" }
rules:
  - { id: MP, role: operational, label: { unicode: MP, latex: MP }, premises: ["⊢ A", "⊢ A ⊃ B"], conclusion: "⊢ B" }
search: { strategy: none }
tags: [ejemplo]
---
cqent: 1
kind: logic
id: ej-scope
extends: lk
name: { es: "Ejemplo de alcance", en: "Scope example" }
rules:
  - { id: ej_BW, role: structural, search: false, structural: { kind: other },
      label: { unicode: "BW", latex: "\\mathrm{BW}" }, premises: ["Γ ⇒ Δ"], conclusion: "A, Γ ⇒ Δ, A" }
scope: { es: "Solo ilustra el formato.", en: "Format illustration only.", fragment: true, omitted: ["todo lo demás"] }
---
cqent: 1
kind: logic
id: ej-derive
extends: lkr
name: { es: "Ejemplo de inversas", en: "Inverses example" }
derive:
  inverses: all
  source: { ref: Fre16, where: "§4, p. 121" }
---
cqent: 1
kind: logic
id: ej-elim
extends: lk-c-e
name: { es: "Ejemplo de derivabilidad", en: "Rule derivability example" }
rule_derivability:
  semlogic: st-lk
  notion: local
  source: { ref: TB25, where: "Thm. 3.3.31" }
```

### 13.2 Semánticas y matrices

```yaml
# compila: infect, atom_values, p_matrix, q_matrix, sound_only, semantic_source, fold, valuations, fixpoint
cqent: 1
kind: matrix
id: ej-inf
infect: { base: cl2, element: "½" }
---
cqent: 1
kind: matrix
id: ej-atoms
domain: ["0", "½", "1"]
constants: { top: 2, bot: 0, half: 1 }
ops: { neg: [2, 1, 0] }
atom_values:
  classes: [{ suffix: "_d", values: ["0", "1"] }]
---
cqent: 1
kind: logic
id: ej-wst
extends: lk
name: { es: "Ejemplo p-matriz", en: "p-matrix example" }
semantics: { kind: p_matrix, matrix: ej-inf, premises: ["1"], conclusions: ["1", "½"] }
---
cqent: 1
kind: logic
id: ej-ts
extends: lk
name: { es: "Ejemplo q-matriz", en: "q-matrix example" }
semantics: { kind: q_matrix, matrix: sk, rejected: ["0"], accepted: ["1"] }
---
cqent: 1
kind: logic
id: ej-sound
extends: lk
name: { es: "Ejemplo de refutador", en: "Refuter example" }
semantics:
  kind: standard
  matrix: sk
  standard: { prem: { values: ["1"] }, conc: { values: ["1"] } }
  sound_only: true
  semantic_source: { ref: dC74, where: "Thm. 2" }
---
cqent: 1
kind: logic
id: ej-fold
extends: lk
name: { es: "Ejemplo de pliegue", en: "Fold example" }
semantics:
  kind: fold
  matrix: sk
  items: { right: "¬A" }
  fold: and
  empty: top
  conditions: [{ if: ["1"], then: ["0"] }]
  exact: true
  semantic_source: { ref: PD23, where: "Def. 2.2.3" }
---
cqent: 1
kind: logic
id: ej-fix
extends: lk
name: { es: "Ejemplo de punto fijo", en: "Fixed point example" }
language: { connectives: [neg, and, or, imp], constants: [top, bot], predicates: [tr] }
semantics:
  kind: standard
  matrix: sk
  standard: { prem: { values: ["1"] }, conc: { values: ["1", "½"] } }
  valuations: { base: atoms, fixpoint: tr }
```

### 13.3 Nombres, verdad, traducciones y puentes

```yaml
# compila: names, truth-scheme, translation (constant), bridges
cqent: 1
kind: names
id: ej-nombres
tags: [sentence-system]
name: { es: "Par de ejemplo", en: "Example pair" }
names: { a: "T b", b: "T a" }
sources: [{ ref: Kri75, where: "p. 693" }]
---
cqent: 1
kind: truth-scheme
id: ej-kripke-wk
name: { es: "Mínimo de Kripke", en: "Kripke least fixed point" }
matrix: wk
method: kripke-least
sources: [{ ref: "GB93 (OCR)", where: "2A.4-2A.6" }]
---
cqent: 1
kind: translation
id: ej-girard
name: { es: "Inmersión de ejemplo", en: "Example embedding" }
type: maps
from: lk
to: cll
maps: [pos, neg]
clauses:
  - { map: pos, connective: neg, image: "lneg(neg#0)" }
  - { map: neg, connective: neg, image: "lneg(pos#0)" }
  - { map: pos, connective: and, image: "with(whynot(pos#0), whynot(pos#1))" }
  - { map: neg, connective: and, image: "with(whynot(neg#0), whynot(neg#1))" }
  - { map: pos, connective: or, image: "with(whynot(pos#0), whynot(pos#1))" }
  - { map: neg, connective: or, image: "with(whynot(neg#0), whynot(neg#1))" }
  - { map: pos, connective: imp, image: "with(whynot(neg#0), whynot(pos#1))" }
  - { map: neg, connective: imp, image: "with(whynot(pos#0), whynot(neg#1))" }
constants:
  - { map: pos, constant: top, image: "top" }
  - { map: neg, constant: top, image: "zero" }
  - { map: pos, constant: bot, image: "zero" }
  - { map: neg, constant: bot, image: "top" }
sequent: { left: { map: neg, wrap: bang }, right: { map: pos, wrap: whynot }, negation: lneg }
sources: [{ ref: TB25, where: "Defs. 5.2.6-5.2.7" }]
---
cqent: 1
kind: logic
id: ej-puente
extends: lk
name: { es: "Ejemplo de puente", en: "Bridge example" }
bridges:
  - { translation: ej-girard, target: cll, source: { ref: TB25, where: "Thm. 5.2.8" } }
```

### 13.4 Premisas variádicas, Kripke, hipersecuentes y estructuras

```yaml
# compila: each, split, rest, kripke, hyper, components
cqent: 1
kind: logic
id: ej-split
extends: g3lc
name: { es: "Ejemplo de premisas variádicas", en: "Variadic premises example" }
rules:
  - id: imp_SR
    connective: imp
    role: operational
    label: { unicode: "SR⊃", latex: "SR\\supset" }
    premises:
      - each: { bind: X, over: Θ, split: { connective: imp, into: [A, B] }, rest: { name: Θ′, from: Δ, only: imp } }
        seq: "A, Γ ⇒ Θ′, B"
    conclusion: "Γ ⇒ Δ, Θ"
    when: ["nonempty(Θ)", "each(Θ, head:imp)"]
---
cqent: 1
kind: logic
id: ej-kripke
extends: lk
name: { es: "Ejemplo modal", en: "Modal example" }
language: { connectives: [neg, and, or, imp, box, dia], constants: [top, bot] }
rules:
  - { id: ej_boxK, role: operational, connective: box, label: { unicode: "□K", latex: "\\Box K" },
      premises: ["Δ ⇒ A"], conclusion: "Σ, □Δ ⇒ □A, Θ" }
semantics:
  kind: kripke
  matrix: cl2
  modal: { box: box, dia: dia }
  frame: [reflexive, transitive]
  max_worlds: 3
  sound_only: true
  semantic_source: { ref: Wan98, where: "Tablas VII y VIII, p. 98" }
---
cqent: 1
kind: ruleset
id: ej-hyper-ew
format: hyper
context_compat: [multiset]
lift: { ruleset: gentzen-2s, context: additive, axioms: bare }
rules:
  - { id: EW, role: structural, structural: { kind: weakening, slot: components },
      label: { unicode: "EW", latex: "\\mathrm{EW}" }, premises: ["Ξ"], conclusion: "Ξ ‖ Γ ⇒ Δ" }
---
cqent: 1
kind: logic
id: ej-hyper
name: { es: "Ejemplo de hipersecuentes", en: "Hypersequent example" }
language: { connectives: [neg, and, or, imp] }
sequent: { format: hyper, context: multiset, component: { context: multiset }, min_components: 1 }
include: [ej-hyper-ew]
```

```yaml
# compila: structural_operators, sort, arg_sorts, struct, holes, right_formula, struct-reading, ternary, equivalent
cqent: 1
kind: vocabulary
connectives: []
structural_operators:
  - { id: ej_comma, arity: 2, unicode: "⨾", latex: ",", fixity: infixl, prec: 2, sort: ant, arg_sorts: [ant, ant] }
---
cqent: 1
kind: logic
id: ej-struct
name: { es: "Ejemplo de operador con lado", en: "Sorted operator example" }
language: { connectives: [neg], struct_ops: [ej_comma] }
sequent: { format: struct }
rules:
  - { id: ej_dp, label: { unicode: "dp", latex: "dp" }, equivalent: ["X ⇒ Y", "Y ⇒ X"] }
---
cqent: 1
kind: logic
id: ej-display
extends: dl-b
name: { es: "Ejemplo de lectura estructural", en: "Structural reading example" }
semantics:
  kind: struct-reading
  matrix: cl2
  standard: { prem: { values: ["1"] }, conc: { values: ["1"] } }
  imp: imp
  reading:
    dsp_unit: { ant: "⊤", cons: "⊥" }
    dsp_star: { ant: "¬ c($1)", cons: "¬ a($1)" }
    dsp_comp: { ant: "a($1) ∧ a($2)", cons: "c($1) ∨ c($2)" }
  exact: false
  sound_only: true
  semantic_source: { ref: Bel82, where: "sec. 5.1, p. 396" }
---
cqent: 1
kind: logic
id: ej-bunch
extends: bn-bsub
name: { es: "Ejemplo de bunches", en: "Bunch example" }
sequent: { format: struct, holes: true, right_formula: true }
semantics:
  kind: ternary
  structural: { seq: bn_semi, unit: bn_zero }
  connectives: { imp: imp, lpm: bn_lpm, fuse: bn_fuse, and: and, or: or, t: bn_t, top: top, bot: bot }
  max_points: 3
  sound_only: true
  semantic_source: { ref: Res99, where: "Teor. 11.20" }
```

### 13.5 Primer orden y KLM

```yaml
# compila: quantifiers, terms, indexed, fresh, invertible, search.instances, fo
cqent: 1
kind: logic
id: ej-fo
name: { es: "Ejemplo de primer orden", en: "First-order example" }
language:
  connectives: [neg, and, or, imp]
  quantifiers: [forall, exists]
  terms:
    variables: { names: [x, y, z], indexed: true }
    constants: [a, b]
    functions: { f: 1 }
    predicates: { P: 1 }
sequent: { format: two-sided, context: multiset }
rules:
  - { id: ej_ax, role: axiom, label: { unicode: Ax, latex: Ax }, conclusion: "C, Γ ⇒ Δ, C", when: ["is(C, atomic)"] }
  - { id: ej_Rall, role: operational, connective: forall, invertible: true, label: { unicode: "R∀", latex: "R\\forall" },
      premises: ["Γ ⇒ Δ, A[y/x]"], conclusion: "Γ ⇒ Δ, ∀x A", when: ["fresh(y)"] }
search: { strategy: backward, complete: false, instances: { term_depth: 1, per_formula: 2 } }
semantics:
  kind: fo
  matrix: cl2
  standard: { prem: { values: ["1"] }, conc: { values: ["1"] } }
  quantifiers: { forall: and, exists: or }
  max_domain: 2
  sound_only: true
  semantic_source: { ref: NvP01, where: "Def. 4.4.1" }
```

```yaml
# compila: preferential, system, valid, klm-monotone
cqent: 1
kind: logic
id: ej-klm
extends: klm-c
name: { es: "Ejemplo KLM", en: "KLM example" }
rules:
  - { id: ej_rw, role: operational, label: { unicode: RW, latex: RW },
      premises: ["C |∼ A"], conclusion: "C |∼ B", when: ["valid(A ⇒ B)"] }
semantics:
  kind: preferential
  matrix: cl2
  system: c
  model_kinds: [preferential, preferential-simple]
  max_states: 3
  sound_only: true
  semantic_source: { ref: KLM90, where: "Teor. 3" }
---
cqent: 1
kind: logic
id: ej-mono
extends: klm-m
name: { es: "Ejemplo monótono", en: "Monotone example" }
semantics: { kind: klm-monotone, matrix: cl2, exact: true, semantic_source: { ref: KLM90, where: "Cor. 4" } }
```
