# Cómo auditar la solución de Erdős 592

La declaración final es [`Erdos592.erdos_592`](nucleo/Nucleo592.lean). Se ha mantenido el universo libre de [la pregunta en Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/4e127f6ac19a4dab364af1e8d6cb43a23d47067a/FormalConjectures/ErdosProblems/592.lean).

~~~lean
theorem erdos_592 (β : Ordinal.{u}) : β.card ≤ ℵ₀ →
    (OrdinalCardinalRamsey (ω ^ β) (ω ^ β) 3 ↔ erdos_592.answer β)
~~~

La respuesta se escribe en el mismo archivo con aritmética ordinal. La importación externa [SimpleGraph.lean](original/SimpleGraph.lean) contiene la definición original de los dos grafos complementarios y conserva su [licencia](original/README.md). El módulo de la pregunta con la respuesta y la prueba en blanco no se importa.

El [índice del artículo en inglés](../english/proof-map.md) enlaza cada lema con las líneas de Lean que lo justifican. También explica las convenciones de rango, los índices de los ultrafiltros y las diferencias de presentación.

## Prueba principal

| Declaración | Contenido |
|---|---|
| [`Erdos592.erdos_592`](nucleo/Nucleo592.lean) | La clasificación de todos los exponentes numerables |
| [`Erdos592.todos_los_ordinales`](nucleo/Nucleo592.lean) | La clasificación de los ordinales de partida, incluido el vacío |
| [`Erdos592.clasificacion`](nucleo/Terminos592.lean) | La misma respuesta en términos de colores, funciones crecientes y sumandos |
| [`Nucleo.Superior.cubre_todas`](nucleo/UCompleto.lean) | La cobertura de las palabras ternarias impares |
| [`Nucleo.optimo`](nucleo/Optimo592.lean) | Una cota uniforme para los registros existe con presupuesto \(D\) exactamente cuando \(15\le D\) |

Estos resultados se comprueban sin asumir la salida de ningún programa. El [registro de la declaración final](nucleo/teorema.txt) y el de [las otras formulaciones](nucleo/formulaciones.txt) dan las dependencias lógicas. [Auditoria592.lean](nucleo/Auditoria592.lean) comprueba que no se usan axiomas fuera de `propext`, `Classical.choice` y `Quot.sound`.

Como primera prueba con Lean y la biblioteca estándar, `bash comprobar_cortas.sh` verifica las [cotas exactas en uno y dos niveles](cortas/README.md) y tres ejemplos pequeños, sin Mathlib ni generadores de datos.

El [registro de la ejecución completa](nucleo/registro.txt) incluye la generación de los datos, los 537 módulos y el resultado de la auditoría de axiomas. Las [huellas de los objetos compilados](nucleo/objetos.sha256) permiten contrastar una reconstrucción local.

La [relectura conjunta](nucleo/relectura-conjunta.txt) usa `leanchecker --fresh --verbose Auditoria592`. También se hizo una [relectura del módulo principal](nucleo/relectura.txt) con `leanchecker --fresh --verbose Nucleo592`. Ambas volvieron a comprobar las dependencias desde un entorno vacío.

## Preparación del entorno

Se usaron Linux x86-64, Bash, Python 3, un compilador de C++17, Lean 4.34.1 y [Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). Las versiones están en [lean-toolchain](lean-toolchain) y [lakefile.toml](lakefile.toml). El [manifiesto de Lake](lake-manifest.json) fija también las dependencias transitivas. Las órdenes que siguen parten de la carpeta `lean`. Al usar Elan hay que tener disponible la versión indicada.

Si no se dispone de un entorno de Mathlib preparado, se puede obtener mediante Lake. Esta preparación requiere acceso a la red si las dependencias aún no están disponibles. La variable en la primera orden evita que Mathlib descargue automáticamente toda su caché. La segunda orden pide la parte necesaria.

~~~sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Clique Mathlib.SetTheory.Ordinal.Principal Mathlib.SetTheory.Cardinal.Ordinal Mathlib.Data.Nat.Pairing Mathlib.Data.Fintype.Powerset Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.Sigma Mathlib.Data.Fintype.Option Mathlib.Data.Fintype.Sum Mathlib.Order.Filter.Ultrafilter.Basic Mathlib.Data.List.Sort
bash comprobar_nucleo.sh --replay
~~~

Si ya está preparada esa revisión de Mathlib, se pueden omitir las órdenes de Lake y pasar la ruta a su raíz. Esta es la modalidad usada para la prueba local.

~~~sh
bash comprobar_nucleo.sh /ruta/a/mathlib --replay
~~~

[La guía del núcleo](nucleo/README.md) explica el procedimiento y las opciones. Es un cálculo largo. `--replay` añade una revisión desde un entorno vacío con `leanchecker --fresh`. Las opciones `--trabajos 1` y `--conservar /ruta/nueva` permiten limitar el paralelismo o conservar los archivos intermedios. Con `--continuar /ruta/anterior` se reanuda una compilación propia cuyo cálculo de datos haya terminado. La prueba de las palabras y la cota inferior pueden comprobarse sin Mathlib.

~~~sh
bash comprobar_nucleo.sh --solo-palabras
bash comprobar_minimo.sh replay
~~~

La primera de esas órdenes ya incluye la segunda prueba. La segunda orden resulta útil si solo interesa el [ejemplo de 141 letras](minimo/README.md).

La [prueba con la forma normal de Cantor de Mathlib](cantor/README.md) es un complemento opcional. Usa `Ordinal.CNF` y verifica que los coeficientes se cuentan con multiplicidad.

La [segunda implementación del comprobador](nucleo/externo/README.md) verificó los [537 módulos](nucleo/contraste.txt) de la compilación principal. Las [comprobaciones en Rust](nucleo/externo/nanoda/README.md) incluyen la [verificación de la clasificación completa](nucleo/externo/nanoda/prueba592.txt) con Nanoda.

## Vías complementarias

El [procedimiento en Python](../english/words.md) comprueba la cota superior universal por separado. Se puede ejecutar sin instalar Lean, Java o C++. El [constructor de testigos](../english/witness.py) proyecta las acciones físicas de cada solución a las tres parejas y verifica sus máximos.

La implementación en [Comprobar.lean](Comprobar.lean) verifica los lenguajes mediante autómatas y propagación unitaria. El [puente](puente/DatosConex.lean) deduce la clasificación a partir de una igualdad booleana para tres textos cualesquiera. El [registro](conjunta.txt) termina en esa implicación. Se puede reproducir por separado con `bash comprobar_todo.sh . original/SimpleGraph.lean` en un entorno preparado.

Se puede evaluar la función pura de verificación con un ejecutable o con el intérprete de Lean, sin Mathlib. Los registros del [ejecutable](datos.txt) y del [intérprete](interprete.txt) deben terminar en `true`. Para compilar el ejecutable se necesita `leanc`.

~~~sh
bash comprobar_datos.sh
bash comprobar_datos.sh interprete
~~~

La vía abreviada [`Erdos592.Nativa.erdos_592`](nativo/Solucion592.lean) utiliza `native_decide` en [DatosNativos.lean](nativo/DatosNativos.lean). **Solo esta vía confía en la evaluación nativa del verificador.** Su [registro](nativo/registro.txt) imprime la proposición adicional exacta. Un `replay` de la vía abreviada conserva ese axioma. La biblioteca compartida de esta modalidad se genera en un directorio temporal.

~~~sh
bash comprobar_solucion.sh /ruta/a/mathlib replay
~~~

Los dos programas externos de C++ y Java proporcionan [otros controles](../verificacion/comprobacion.txt). Ninguno se usa como oráculo en la demostración formal.

## Estructura matemática

### 1. Construcciones negativas

[`Necesidad.lean`](Necesidad.lean) descompone los ordinales por inducción, quitando una aparición de la mayor potencia de \(\omega\). [`Anclaje.lean`](Anclaje.lean) excluye los exponentes descomponibles a partir de 3. [`Negativo.lean`](Negativo.lean) trata los tres términos con un exponente secundario no nulo y no épsilon. [`Cuatro.lean`](Cuatro.lean) admite un prefijo arbitrario antes de los cuatro últimos términos.

Los detalles de la selección de una pareja dentro de un conjunto de tipo completo están en la [guía del cálculo ordinal](rangos.md). Los de la imposibilidad de un triángulo se describen en la [guía cronológica](cronologia.md). Los módulos `Exclusion1` a `Exclusion4` contienen términos de prueba que comprueba el núcleo. El generador no se necesita.

### 2. Rango de las partidas y pruebas de proyección

[`Procesos.lean`](Procesos.lean) define procesos bien fundados con elecciones, respuestas según un filtro, marcas y resultados. Una marca cede el turno. [`Entornos.lean`](Entornos.lean) permite evaluar un proceso frente a una operación que representa un turno del otro. Se demuestra la distribución sobre disyunciones finitas, incluida la vacía. [`Respuesta.lean`](Respuesta.lean) intercambia los dos puntos de vista y [`Equivalencia.lean`](Equivalencia.lean) identifica esta evaluación con la favorabilidad del juego.

[`Riqueza.lean`](Riqueza.lean) define el rango que se necesita para obtener una copia de \(\omega^a\). [`Reservar.lean`](Reservar.lean) y [`Crecimiento.lean`](Crecimiento.lean) mantienen simultáneamente la posibilidad de ceder el turno o seguir sin marca. Si la partida auxiliar no es favorable para el azul, se obtiene la familia roja de tipo completo. [`Aportes.lean`](Aportes.lean), [`Apertura.lean`](Apertura.lean) y [`AporteLista.lean`](AporteLista.lean) calculan ese rango para la hoja y las dos operaciones. La [normalización](Normalizacion.lean) permite dar por rojas las parejas del mismo bloque inicial.

[`Proyectar.lean`](Proyectar.lean) define cuándo las marcas de una tarea auxiliar se pueden leer dentro de un perfil. En cada operación ordinaria se fija una máscara de subtupla tras conocer la longitud del pedido. [`Subpedidos.lean`](Subpedidos.lean) demuestra que la máscara y las anotaciones se pueden elegir antes de los índices físicos. En las operaciones épsilon, [`Primeros.lean`](Primeros.lean) encuentra la primera entrada que se conserva. [`Releer.lean`](Releer.lean) y [`Selecciones.lean`](Selecciones.lean) prueban que sirven las lecturas con repetición y con cambio de grado.

### 3. Partidas simultáneas y datos finitos

El teorema [`tres_partidas`](TresPartidas.lean) combina tres planes favorables que pueden depender de las respuestas anteriores. Se necesita acoplar las dos vistas de cada vértice y entrelazar las tres historias finales. [`Ordinarias.lean`](Ordinarias.lean) y [`Frentes.lean`](Frentes.lean) comprueban los acoplamientos. En la lista épsilon, la oferta de una vista puede quedar a la espera mientras la otra decide sobre la marcha cuántos hijos privados selecciona. La coherencia de los ultrafiltros se prueba desde sus definiciones en [`Capacidad.lean`](Capacidad.lean), [`Conservacion.lean`](Conservacion.lean) y [`Recursos.lean`](Recursos.lean).

[`Transferir.lean`](Transferir.lean) reduce la conclusión ordinal a una familia de descripciones para árboles finitos. [`Armar.lean`](Armar.lean) reconstruye las descripciones a partir de un registro físico. [`RegistroFinito.lean`](RegistroFinito.lean) enlaza las seis lecturas. [`Cobertura.lean`](Cobertura.lean) resuelve las formas exteriores, las cortas y las interiores a partir de la cobertura de las palabras impares. 

### 4. Uno y dos sumandos

La prueba independiente de [`DosSumandos.lean`](DosSumandos.lean) usa [torres de altura numerable](Torres.lean) y una [posición activa](EscalaDisjunta.lean) entre varias torres. [`Sumando.lean`](Sumando.lean) obtiene el efecto de un sumando indecomponible. [`CortesDos.lean`](CortesDos.lean) prueba que cinco disposiciones de los turnos bastan. Esto elimina la hipótesis `HastaDos` de las formulaciones intermedias. Los casos iniciales figuran en [`Pequenos.lean`](Pequenos.lean).

### 5. La cobertura y el resultado final

El [argumento sobre lenguajes](nucleo/explicacion.md) llega a [UCompleto.lean](nucleo/UCompleto.lean). La propiedad que prueba es la entrada `Perfiles 15` de [ReduccionFinal.lean](ReduccionFinal.lean). Una implicación de [CambiarUniverso.lean](CambiarUniverso.lean) utiliza esta propiedad para toda potencia con exponente numerable. [Nucleo592.lean](nucleo/Nucleo592.lean) aplica la implicación a la cobertura verificada y al predicado original.

Algunos archivos conservan formulaciones intermedias con las hipótesis `Local`, `Transferencia` o `HastaDos`. La vía final pasa por `Rico` y los procesos auxiliares, y evita la premisa local de `Programa`. El archivo `TresConex.lean` permite estudiar la otra reducción. Para verificar la conclusión hay que mirar las declaraciones finales arriba indicadas.
