# Erratas probables en la literatura metainferencial

Notas del proyecto CqenT. Los enunciados se resumen con palabras propias; no se copia texto de las fuentes.
Una errata aqui es una sospecha comprobada por calculo, no una afirmacion de los autores.

## E1. Sca20a, p. 356: el numero 65 536

- **Fuente.** C. Scambler, «Classical Logic and the Strict Tolerant Hierarchy», *JPL* 49 (2020), 351-370,
  p. 356, justo despues de la Def. 10 (jerarquia de rebanadas sobre S y T).
- **Lo que dice el texto.** Menciona 65 536 nociones de 5-validez.
- **Lo que sale al contar.** Sea N_k la cantidad de nociones distintas de profundidad k, es decir, arboles
  binarios completos de profundidad k con hojas S o T (Def. 9: una rebanada V1/V2 junta un estandar de
  premisas y uno de conclusiones). Entonces N_0 = 2, y como cada nocion nueva elige un par ordenado de
  nociones del paso anterior, N_(k+1) = N_k al cuadrado. Resultan 2, 4, 16, 256 y 65 536 para k = 0, 1, 2, 3, 4.
  La cifra 65 536 corresponde a profundidad 4, que es la cantidad de 4-validez (las inferencias son de
  orden 1, o sea 1-validez, con N_1 = 4).
- **Confirmacion cruzada.** C. Scambler, «Transfinite Meta-inferences», *JPL* 49 (2020), 1079-1089, Def. 2:
  una nocion de n-validez es una sucesion de S y T de longitud 2^n, asi que hay 2^(2^n) sucesiones;
  con n = 4 son 2^16 = 65 536.
- **Origen probable.** Contar el orden desde 1 (cinco filas del arbol) en vez de la profundidad desde 0.
- **Estado.** Probable errata de numeracion; no cambia ningun resultado. No se usa como hecho.
  La cuenta esta en `tests/derived/duality.derived.test.ts` (MET-18-30 y MET-18-31).
