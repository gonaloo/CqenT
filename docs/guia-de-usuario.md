# Guía de usuario de CqenT

CqenT (se pronuncia *sequent*) es un asistente interactivo de demostración en cálculo de
secuentes para lógicas subestructurales, paraconsistentes y metainferenciales. Esta guía
describe la interfaz de la versión 1.0.0. El formato de las definiciones está en `docs/logic-format.md` y las
fuentes en `docs/bibliography.md`.

Autor original: Gonzalo Pablo Figueroa De la Fuente. La ventana «Acerca de» (botón del
encabezado) muestra siempre el logo y el aviso «CqenT — creado originalmente por Gonzalo Pablo
Figueroa De la Fuente»; es una condición de la licencia (término 7(b), `ADDITIONAL-TERMS.md`).

## Ejecutar

```bash
pnpm install
pnpm dev          # interfaz web en http://localhost:5173
pnpm tauri dev    # aplicación de escritorio (requiere Rust)
pnpm build:web    # sitio estático en dist/
pnpm build        # web y, si hay Rust, escritorio
```

El idioma (español por defecto, o inglés) se cambia con los botones ES/EN del encabezado y se
recuerda entre sesiones. También se puede elegir el tema (sistema, claro u oscuro). Las pestañas
son Demostrador, Constructor, «¿En qué lógicas vale?», Interruptores, Paradojas y Editor YAML.

## Demostrador

1. Elija una lógica. Los selectores están agrupados por etiquetas (clásicas, intuicionistas,
   subestructurales, metainferenciales, cálculos metainferenciales, otras) y debajo se ven las fuentes
   de la lógica elegida. La **ficha de la lógica** (desplegable) dice qué parte de la fuente cubre
   la definición (`scope`: fragmento, lo omitido, las fuentes no consultadas), el teorema citado
   de derivabilidad si lo hay y, si la definición remite a una errata de las fuentes
   (`docs/errata-*.md`), un enlace que la muestra dentro de la aplicación.
2. Escriba el objetivo, por ejemplo `⇒ p ∨ ¬p` o `p ∧ q ⇒ q ∧ p`, y pulse «Comenzar». Se acepta
   Unicode y ASCII (`=>`, `/\`, `\/`, `~`). En las lógicas con otro formato de secuente (3SK,
   G3SK) se traduce un secuente de dos lados con la codificación de la lógica y se avisa.
3. Haga clic en una fórmula del objetivo abierto: aparecen las reglas que se le aplican, con las
   premisas que resultarían. Al elegir una, el árbol crece. Si una regla deja fórmulas sin
   determinar (por ejemplo la fórmula de Cut) se piden en un cuadro.
4. «Ver todas las reglas del objetivo» muestra también los axiomas y las reglas estructurales.
   «Deshacer» retrocede un paso.
5. «Buscar prueba» busca una derivación del objetivo seleccionado (o del primer objetivo
   abierto) en un proceso aparte; se puede cancelar. La prueba encontrada se incorpora al árbol
   y se reverifica paso a paso.

Hay formatos donde las fórmulas no son pulsables (etiquetados, metasecuentes): allí se usa la
lista de todas las reglas. Si una regla no se puede aplicar a mano, la interfaz dice «Sin
aplicación interactiva» en lugar de fallar.

### Los tres estados (y por qué importan)

La interfaz distingue siempre estas respuestas:

- **«Prueba verificada por el núcleo»**: aparece solo cuando el árbol está cerrado y todos sus
  pasos fueron reproducidos por el verificador pequeño (`core/kernel`), que devuelve un objeto
  de prueba. Ninguna otra parte del programa puede crearlo.
- **«No derivable»**: siempre con su origen. O bien una búsqueda exhaustiva sin Cut en una lógica
  cuya búsqueda se sabe completa, o bien una equivalencia citada (por ejemplo LK y LJ se
  refutan mediante G3cp y G3ip, con la cita de Negri y von Plato).
- **«Desconocido (límite de búsqueda)»**: se muestra con otro estilo (rayado amarillo) y nunca
  como una respuesta negativa. Siempre dice el motivo:
  - *contracción activa*: hay reglas de contracción, la exploración nunca es exhaustiva y se
    agotó el presupuesto; no se puede concluir que no sea derivable;
  - *límite de nodos* o *límite de profundidad*: la búsqueda se cortó por su tope;
  - *sin teorema de completitud*: la búsqueda terminó sin prueba, pero ninguna fuente demuestra
    que la búsqueda sin Cut sea completa para ese cálculo. Es el caso de 3SK: Teijeiro y Barrio
    (2025), p. 142, remite a Ripley (2012), cuyo Teor. 5.3 usa Cut. No encontrar una prueba no
    muestra que el secuente sea inválido.

La **semántica** se muestra aparte: «Válido (semántica)» o «Contramodelo (semántica): …». Un
contramodelo viene solo de la semántica de la lógica (o de una búsqueda completa). Algunas
lecturas, como la de Łukasiewicz de tres valores para las lógicas lineal y afín, **solo
refutan**: sirven para descartar un secuente, nunca para validarlo, y se marcan «lectura que solo
refuta».

### Exportar e importar

Con una prueba verificada: LaTeX con `bussproofs` o `ebproof` (preámbulo y cuerpo, listos para
pegar), y JSON. Los macros de cada lógica se incluyen en el preámbulo. «Importar JSON» reconstruye
la prueba pasando cada paso por el núcleo: un archivo adulterado se rechaza.

## Constructor

Una página para armar a mano árboles de deducción o argumentos, pieza por pieza. Comparte la lógica
elegida con el Demostrador. A la izquierda está el **panel de piezas**, que ofrece todo lo que tiene
la lógica elegida: átomos (p, q, r, s, más los que se añadan), conectivos y constantes de su
signatura (con sus abreviaturas y la negación de átomos, si las tiene), los símbolos de su formato de
secuente (`⇒`, `⊢`, `|`, `s:`, `[ ; ]`, `⇒ₙ`, etc.) y sus reglas, agrupadas en axiomas,
operacionales y estructurales. A la derecha se arma el trabajo.

- **Insertar piezas.** Arrastre una pieza a un secuente, o use el teclado: Tab hasta la
  pieza y Enter la inserta en el secuente activo. También se puede escribir (se leen fichas al
  pulsar espacio o Enter). ←/→ mueven el cursor; Retroceso y Supr borran la ficha anterior o
  siguiente. Una regla se arrastra a un paso, o se elige en el panel para el paso activo.
- **Axiomas en bloque.** Cada regla sin premisas (identidad, ⊥L, ⊤R, los axiomas de un sistema
  Hilbert, etc.) aparece en el panel como un bloque con su secuente completo, por ejemplo
  `A ⇒ A`; la regla ya no se repite en la lista de reglas. Las letras del esquema (A, B, Γ, Δ, π, x)
  son **huecos**. Un bloque se arrastra a un paso vacío o a un espacio libre (crea un árbol), o se
  elige con Enter para el paso activo: escribe el secuente y pone la regla en un solo paso de
  deshacer. Soltado sobre un secuente ya escrito y sin huecos, solo pone la regla si el núcleo la
  acepta; si no, el borrador no cambia y el motivo se anuncia (región `aria-live`). Un paso con
  premisas o con huecos rechaza el bloque. Soltado sobre la línea de regla de un paso, solo pone la
  regla, como una regla común; en el modo «Argumento» solo inserta las fichas. Las condiciones de la
  regla (por ejemplo «P debe ser un átomo») se muestran bajo el bloque.
  - **Rellenar huecos.** El hueco seleccionado es el que está justo antes del cursor. Escriba y pulse
    Enter, o pulse una pieza del panel, o suelte una pieza sobre el hueco: se rellenan todos los
    huecos del mismo nombre (están ligados). Un relleno compuesto de una fórmula va entre paréntesis.
    Tab y Mayús+Tab pasan al hueco siguiente o anterior. Retroceso o Supr sobre un hueco de contexto
    lo vacía y quita la coma vecina. Mientras queden huecos, el paso no se lee ni lo ve el núcleo; la
    insignia de prueba verificada solo aparece cuando el núcleo acepta el árbol completo sin
    hipótesis.
- **Árbol de deducción.** «Añadir premisa» construye hacia arriba; «Unir las raíces seleccionadas
  bajo una regla» construye hacia abajo. Una hoja sin regla es una hipótesis. Deshacer y rehacer
  (Ctrl+Z, Ctrl+Y) guardan hasta 100 estados.
- **Cada paso lo comprueba el núcleo.** El secuente debe tener el formato de la lógica (no se
  traduce). El paso se muestra **aceptado** (✓, borde sólido), **rechazado** (✗, borde doble, con el
  motivo), **indeterminado por un límite** (?, borde rayado; nunca se muestra como negativo) o
  **hipótesis** (○, borde punteado). Las premisas pueden escribirse en cualquier orden, y la
  fórmula libre de una regla como Cut se busca entre las subfórmulas de las premisas.
- **Insignias.** «Prueba verificada por el núcleo» aparece solo si todo el árbol se reproduce en el
  núcleo y no tiene hipótesis. Si quedan hojas abiertas se muestra «Derivación verificada desde N
  hipótesis», que no es una prueba de la raíz.
- **Argumento.** El modo «Argumento» toma premisas y conclusión (o una metainferencia) y las evalúa
  con la semántica de la lógica, con contramodelo si no vale. Se puede abrir en «¿En qué lógicas
  vale?» o en el Demostrador.
- **Exportar.** LaTeX y JSON de la prueba, solo para un árbol que pasa el núcleo (si tiene
  hipótesis, se avisa). «Guardar borrador» escribe un JSON propio (`cqent-draft`, versión 1); al
  importarlo se comprueba todo de nuevo.

En la aplicación de escritorio el arrastre usa el de HTML5 (`dragDropEnabled: false` en
`tauri.conf.json`).

## Nombres y verdad transparente

Las lógicas con **predicado de verdad** `T` (las que declaran uno: ST, K3, LP, IK y otras con `T`)
muestran un panel plegable **«Nombres»** en el Demostrador, el Constructor y «¿En qué lógicas
vale?». Un **nombre** es una constante que denota una fórmula: con `λ := ¬T λ`, la fórmula `T λ` dice
que λ es verdadera, y λ es el mentiroso. El nombre dentro de `T(…)` es el nombre mismo; usado como
fórmula, abrevia su denotación (`λ ∨ ¬λ` se lee `¬T λ ∨ ¬¬T λ`). Las citas `⌜A⌝` hacen de término sin
declarar nada: `T⌜A⌝` vale lo mismo que `A`.

- **Elegir tablas de la biblioteca** (mentiroso, par de mentirosos, veraz, ciclo de 3, Curry, v-Curry…).
  Una tabla con parámetro (Curry: `c := T c ⊃ B`) pide la fórmula de `B`. Se pueden juntar varias tablas.
- **Definir nombres propios**: nombre y denotación (por ejemplo `μ` y `¬T μ`). Pueden mencionar los
  nombres de las tablas elegidas.
- **Ver la denotación** de cada nombre en la lista que muestra el panel.
- **Errores explicados**: un nombre que se abrevia a sí mismo (`μ := ¬μ`: escriba `T` delante),
  un nombre repetido, una denotación que no se lee en la lógica, un parámetro vacío, un nombre
  que choca con el símbolo de un predicado o con el glifo de un conectivo. Debajo de la
  explicación va el mensaje del núcleo.

El mismo entorno de nombres vale en todas las páginas: el Demostrador lee el objetivo con los
nombres, la búsqueda y la verificación del núcleo los usan, el panel de piezas del Constructor
ofrece `T`, cada nombre (su denotación aparece al pasar el cursor) y las marcas de cita `⌜` `⌝`, y la
tabla y los contramodelos los leen con la signatura de cada lógica. Cambiar los nombres descarta la
prueba en curso del Demostrador. Un contramodelo de una lógica con `T` trae también el valor de
`T n` de cada nombre: `p=1, T λ=½`.

**«Vacuo».** Con `T` y un mentiroso, una lógica de valores clásicos (dos) no tiene ninguna
valuación que cumpla `v(T λ) = v(¬T λ)` (R12, p. 359). La tabla dice entonces
**«Vacuo»** (celda punteada, con la marca ∅): no es «válido» ni «inválido», **nunca cuenta como
válido** y se explica en el detalle. Lo mismo vale para el estado semántico del Demostrador.

**«Fuera del lenguaje».** Si la consulta usa `T` o un nombre y la lógica no tiene ese predicado
(LK, LJ, las lineales…), su fila dice «Fuera del lenguaje»: la pregunta no se plantea ahí.

**Derivar desde hipótesis.** En el Demostrador, el panel «Derivar desde hipótesis» recibe
hipótesis (un secuente por línea) y busca una derivación del objetivo seleccionado cuyas hojas sean
esas hipótesis (metasecuentes de Fre16 §4, con Cut y las reglas inversas generadas). Solo puede
contestar «se encontró» (derivación verificada por el núcleo, con la insignia «verificada desde n
hipótesis») o **«no se encontró»**: eso **nunca** se presenta como «no derivable».

## Eliminación de Cut animada

Cuando la prueba terminada y verificada usa Cut, el Demostrador ofrece el panel «Eliminar Cut». Muestra, con Anterior, Siguiente, Reproducir y Reiniciar, cada paso de la eliminación (Teijeiro y Barrio 2025, sec. 2.4): el árbol completo de ese paso, la fórmula de corte, el grado y el rango que bajan, y al final la prueba sin Cut con la misma conclusión. Cada paso lo verifica el núcleo. Solo funciona con secuentes de dos lados sobre multiconjuntos (LK clásico); en otras lógicas el panel lo dice en lugar de forzar un resultado. Para saber si una regla es derivable, admisible, ninguna de las dos o desconocida, abre la ficha de la lógica y escribe una instancia en «Estado de una regla»; la respuesta solo es «desconocido» cuando ni un teorema citado ni las tablas de LK la deciden. El estado vale para la instancia que escribiste, no para el esquema de la regla: una misma regla puede ser admisible en una instancia y no en otra.

## ¿En qué lógicas vale?

Escriba una inferencia (`p ⇒ p`) o una metainferencia (`[p ⇒ q ; q ⇒ r] ⇒₁ [p ⇒ r]`), elija el
lenguaje con que se lee, la noción de validez (local, global, global₂, absolutamente global, o la
de cada lógica) y el nivel máximo de las jerarquías, y pulse «Calcular». El cálculo corre en un
proceso aparte. Los resultados se agrupan; cada fila es una lógica y una vía (semántica o
cálculo). Colores y textos:

| Celda | Significado |
|---|---|
| Válido / Inválido | respuesta de la semántica (matrices y estándares), con contramodelo |
| Derivable | el cálculo encontró una prueba (verificada por el núcleo al abrir la fila) |
| No derivable | con su origen (búsqueda exhaustiva, equivalencia citada o decisión del cálculo) |
| Desconocido (límite de búsqueda) | con su motivo (ver arriba); no es una respuesta negativa |
| Fuera del lenguaje | el objeto usa un conectivo, un predicado (`T`) o un nombre que la lógica no tiene; no es «inválido» |
| Vacuo | no existe ninguna valuación que cumpla las restricciones de `T` para los nombres de la consulta; **nunca cuenta como válido** (ver «Nombres y verdad transparente») |
| Válido (inexacto) | solo para esquemas con noción «global (sustitucional)»: no se halló instancia que refute, pero la comprobación no es exacta en esa lógica, así que no prueba la validez |
| Derivable / No derivable (teorema citado) | fila «teorema citado» de un cálculo que declara `rule_derivability`: es derivable si y solo si es válido en una semántica, por un teorema que se cita. **No hay prueba**: la respuesta es la de la semántica y nunca lleva la insignia «verificada por el núcleo» |

Una semántica que **solo refuta** (por ejemplo la matriz de refutación de da Costa para C₁ o la
lectura de Pao02 para LL) dice «solo refuta» junto a su contramodelo y nunca «válido»: si no
encuentra contramodelo, lo dice y no concluye nada. Una lectura exacta (por ejemplo Ł₃ con la
Def. 5.3.1 de TB25) sí dice «válido» y cita la definición que la hace exacta. Los contramodelos de
las Nmatrices traen un valor por subfórmula, escrito como la fórmula: `p=½, ¬p=1`.

Si el lenguaje elegido escribe sus secuentes con otro torniquete (`⊢ A` en los sistemas Hilbert y
de deducción natural, `|∼`), la entrada se lee y se muestra con él (también se acepta `⇒`). Con
unas 180 filas conviene el **filtro por etiquetas** (bajo «Etiquetas»): una fila queda si tiene al
menos una de las etiquetas elegidas, y se combina con el filtro por grupos.

La noción **global (sustitucional)** (CERvR20 n. 8) trata la entrada como un **esquema**: se escribe
con variables de fórmula y de contexto (`[A ⇒ B ; B ⇒ C] ⇒₁ [A ⇒ C]`), cada lógica la lee en su lenguaje
y se sustituyen las constantes de ese lenguaje por las letras. «Válido» es exacto solo cuando lo
asegura el Teor. 1 de esa fuente (ST sobre tres valores con ⊤, ½ y ⊥); en los demás casos se
escribe «Válido (inexacto)». Un contraejemplo (la instancia y su valuación) es siempre genuino.

Un clic en la celda abre el detalle: contramodelo, prueba o motivo. Las filas de lógicas
**híbridas** (Kleene fuerte y débil mezclados) llevan una marca †: su veredicto vale para todas
las instancias de la entrada, no solo para las hechas de letras (los resultados del libro sobre
híbridas solo valen sobre letras; ficha, duda D16).

Si la pregunta es `⇒ A`, la columna «Clasificación de la fórmula» dice si A es tautología,
falsedad lógica, contingencia o trivial (Barrio y Pailos 2021).

La entrada con más de 10 átomos implica 3^k valuaciones y puede ser lenta o la enumeración se omite
con un aviso.

## Paradojas

La pestaña «Paradojas» analiza sistemas finitos de oraciones que hablan de la verdad de las otras o de sí mismas (el mentiroso y sus parientes, pares de veraces, ciclos, ejemplos de la literatura). Elige un sistema y un método; si el sistema tiene parámetros o átomos libres, da su valor (0 o 1): sin valor, la pestaña lo dice en lugar de calcular. Se muestran las denotaciones y las fuentes, el resultado del método (asignaciones aceptables, puntos fijos, mínimo, maximales, intrínsecos, hipótesis de revisión) y, por cada oración, si es fundada, paradójica o veraz bajo Kleene fuerte. Las definiciones de esos rótulos y su fuente están al pie de la pestaña; la clasificación de revisión (Tabla 5.1 de GB93) va aparte.

Cada resultado indica su exactitud. S_n, S# y los demás métodos son exactos. S* es una aproximación finita: segura para refutar, con completitud no probada, y una oración que esa aproximación no decide se rotula «no determinado». Las variantes (b) y (c) de la supervaluación de Kripke (1975, p. 711) son relativas al sistema, no exactas, y necesitan los pares de negación que declara la tabla. Los sistemas de esta pestaña no aparecen en el panel «Nombres».

## Interruptores

Elija una lógica base y cambie Identidad, Cut (apagado, contextos separados o compartido),
debilitamiento, contracción (también acotada), intercambio, el tipo de contexto (secuencia,
multiconjunto o conjunto) y el máximo de fórmulas a la derecha. El editor arma una definición en
memoria y muestra con qué lógica registrada coincide (por ejemplo, LK sin Cut es ST). La lógica
resultante **no hereda** equivalencias, semántica ni completitud de la búsqueda de la base. Con
«Probar secuentes» se abre un demostrador sobre ella, y «Guardar en la sesión» la registra.
Un interruptor solo tiene efecto si el conjunto de reglas de la base define esa regla.

## Editor YAML

Permite escribir definiciones de lógicas (formato en `docs/logic-format.md`). «Validar» comprueba
el documento contra el esquema (con el camino exacto de cada error) y compila las lógicas.
«Registrar en la sesión» las agrega a todos los selectores; se guardan en el almacenamiento local
del navegador. Una definición del usuario rota no tumba la aplicación: se ignora con un aviso.

## Hilbert y deducción natural

Los sistemas de tipo Hilbert (Gentzen 1935, `lhj` y `lhk`; Anderson y Belnap; da Costa; Troelstra;
entre otros) escriben solo teoremas, con el torniquete `⊢`: `⊢ p ⊃ p` (en ASCII, `|- p -> p`). El
modus ponens tiene una fórmula que no se deduce de la conclusión, así que al aplicarlo a mano se
pide en un cuadro, y «Buscar prueba» solo reconoce instancias de axiomas: un fallo es
«desconocido». En los sistemas de primer orden `fo-lhj` y `fo-lhk` no hay búsqueda; solo se
verifica la derivación que usted construya.

La deducción natural se presenta al estilo de secuentes: `nj` y `nk` (Negri y von Plato 2001),
`n-ille` y `n-cll` (Troelstra 1992). Las reglas de introducción y eliminación actúan a la derecha.
La búsqueda usa solo las introducciones, por lo que nunca refuta. El Constructor es la forma más
cómoda de armar estas derivaciones.

## Lógicas modales

Las lógicas `modal-k`, `modal-t`, `modal-k4`, `modal-s4`, `modal-s5` y `modal-s5d` son cálculos de
secuentes de dos lados sobre la lógica clásica (Wansing 1998, §1.2). Se escribe `□` o `box`, y `◇`
o `dia`; por ejemplo `□p ⇒ p` (en ASCII, `box p => p`). Cuando la búsqueda no encuentra prueba, un
refutador de Kripke puede dar un contramodelo de hasta 3 mundos y 3 átomos. Ese contramodelo se
rotula **«no certificado»**: es una ayuda para descartar, y no hallar uno no prueba validez.

## Hipersecuentes

Un hipersecuente es una colección de secuentes, separados por `‖` (en ASCII, `||`):
`⇒ p → q ‖ ⇒ q → p`. Hay cálculos para LC y S5 (`hyper-glc`, `hyper-gs5`; Wansing 1998, §11.1, con
partes reconstruidas, que la ficha de la lógica señala), para Ł₃, RMI y RM (`hyper-lluk3`,
`hyper-lrmi`, `hyper-lrm`; Paoli 2002, §4.1.2) y los de la familia FLe (`hfle`, `hfle-com`). Las
fórmulas no se pulsan: use «Ver todas las reglas del objetivo» o las reglas del Constructor. La
búsqueda tiene una profundidad acotada.

## Lógica display

Los secuentes display tienen a cada lado una **estructura**, formada con los operadores
estructurales de la lógica (la paleta del Constructor los ofrece). Las reglas de despliegue mueven
partes de un lado al otro. Están las familias de Belnap (1982) (`dl-b`, `dl-r`, `dl-rb`, `dl-bm`),
las de Wansing (1998) (`dcpl`, `dk`, `dkt`, `dlc`, `ds5`, `ds5-5`, `dl3`) y la de Paoli (2002) para
la lógica relevante R (`dl-lr`). La búsqueda es acotada: un fallo no muestra que el secuente no sea
derivable. Cada ficha de lógica dice qué se reconstruyó u omitió.

## Bunches

Las lógicas `bn-*` (Restall 2000, cap. 2 y Tabla 2.4) usan deducción natural de consecuciones
`X ⇒ A`, donde `X` es un *bunch*: un árbol armado con `;` (intensional) y `,` (extensional), por
ejemplo `p ; q ⇒ p ∘ q` (`∘` se puede escribir `%`). `lr-plus` es el cálculo de LR⁺. En las `bn-*`
**no hay búsqueda de pruebas**: el núcleo verifica la derivación que usted construya. Para mostrar
que un secuente **no** es derivable se usan marcos ternarios (Restall, Teor. 11.20, solidez): la
respuesta puede ser «no derivable» con el marco, o «desconocido», nunca «válido».

## Primer orden

Las lógicas `fo-g3c`, `fo-g3i`, `fo-g0c`, `fo-g0i` (Negri y von Plato 2001, cap. 4) y `fo-lpq`
(la lógica de la paradoja de primer orden, Priest) admiten `∀` (o `forall`) y `∃` (o `exists`),
predicados como `P(x)`, y las variables `x y z u v w` (también indexadas). No hay identidad.

- Las reglas de cuantificador piden un término (L∀, R∃) o una variable nueva (R∀, L∃). El núcleo
  comprueba la condición de variable propia.
- La búsqueda instancia un conjunto finito de términos: responde «probado» o «desconocido», nunca
  «no derivable».
- El refutador busca modelos finitos con dominio de hasta 3 elementos. Si no encuentra ninguno,
  eso no prueba validez.

## KLM (no monotonía)

`klm-c`, `klm-cl`, `klm-p`, `klm-cm` y `klm-m` son los cinco sistemas de Kraus, Lehmann y Magidor
(1990). Se escriben `p |∼ q` (en ASCII, `p |~ q`). La base de conocimiento K entra como hipótesis:
en el Demostrador, fije un objetivo y escriba un condicional por línea en el panel «Base K
(hipótesis)». La búsqueda no usa las reglas con fórmulas ausentes de la conclusión, así que un
fallo es «desconocido». El refutador preferencial solo refuta (hasta 4 átomos y 4 estados en las
lógicas incluidas); en `klm-m` la semántica decide en ambos sentidos.

## Traducciones y dualidad

El motor incluye traducciones escritas como datos (`logics/translations.yaml`): la inmersión de
Girard de LK en la lógica lineal, las bajadas de secuente a fórmula y las
metainferencias-correlato, con sus fuentes (Teijeiro y Barrio 2025; Barrio, Pailos y Szmuc 2020;
Cobreros, La Rosa y Tranchini 2022, entre otras). También calcula las duales entre ST, TS y sus
variantes. **Esta versión no tiene una página propia para aplicarlas**: son funciones de
`core/transform`, comprobadas por los tests. En la interfaz sí se eligen las contrapartes no
transitivas y no reflexivas (`lnt-*`, `lnr-*`) como cualquier otra lógica.

## Topes de los refutadores

Más allá de estas cotas la respuesta es «desconocido», nunca «válido» por omisión.

| Refutador o cálculo | Tope |
|---|---|
| Matrices y metainferencias | 14 átomos distintos (se recorren todas las valuaciones) |
| Validez clásica de secuentes | 14 átomos |
| Validez absolutamente global con fórmulas no atómicas | 16 valuaciones |
| Columna «Clasificación de la fórmula» | 8 átomos |
| Kripke (modales) | 3 mundos y 3 átomos |
| Primer orden | dominio de hasta 3 elementos y un máximo de estructuras examinadas |
| KLM preferencial | 4 átomos; 4 estados en las lógicas incluidas (el motor admite 5) |
| Marcos ternarios (bunches) | hasta 4 puntos o los marcos del catálogo, con presupuesto de nodos |
| Paradojas: asignaciones aceptables, puntos fijos, revisión | 16, 10 y 12 nombres |

La lista completa de lo que la aplicación no cubre, y por qué, está en
[limitaciones.md](limitaciones.md) (también accesible desde «Acerca de»). Las mixtas con CL, el mapa
de inclusión entre lógicas, el modo docente y la exportación a SVG quedan para versiones
posteriores.
