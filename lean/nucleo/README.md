# Prueba completa en el núcleo de Lean

La conclusión original se encuentra en [Nucleo592.lean](Nucleo592.lean). El mismo archivo prueba el caso \(\omega^{\omega^3}\), caracteriza la familia de tres términos y da la respuesta para un ordinal de partida numerable arbitrario. El registro [teorema.txt](teorema.txt) muestra la definición de los grafos, la respuesta y las dependencias axiomáticas.

~~~lean
theorem Erdos592.erdos_592 (β : Ordinal.{u}) : β.card ≤ ℵ₀ →
    (OrdinalCardinalRamsey (ω ^ β) (ω ^ β) 3 ↔ Erdos592.erdos_592.answer β)
~~~

Las únicas dependencias axiomáticas de este teorema son `propext`, `Classical.choice` y `Quot.sound`. El archivo [Auditoria592.lean](Auditoria592.lean) recorre las dependencias de doce teoremas y exige que no aparezca ningún axioma adicional. La prueba no utiliza `native_decide`. Hay una comprobación abreviada que sí lo utiliza en la carpeta [nativo](../nativo/).

El [registro completo](registro.txt) corresponde a una ejecución desde cero con `bash comprobar_nucleo.sh --conservar /ruta/nueva`, usando el entorno de Lake preparado en la carpeta de la prueba. Se generaron los datos, se elaboraron los 537 módulos y se comprobaron las dependencias de los 12 teoremas en una sola ejecución. El tiempo local fue de 7.733,4 segundos con hasta dos procesos. Esta medición excluye la preparación de Mathlib y la revisión adicional con `--replay`.

La [relectura conjunta](relectura-conjunta.txt) acabó con `leanchecker --fresh --verbose Auditoria592`. Comprueba desde un entorno vacío la clasificación, las formulaciones por colores y sumandos y la optimalidad del cálculo finito, con todas sus importaciones. En esa ejecución se interrumpió la primera fase de compilación. Tras cotejar las 537 fuentes, los 1.822 archivos de datos y los 96 módulos terminados, se elaboraron los otros 441. La relectura se hizo en una sola ejecución.

La [relectura del teorema principal](relectura.txt) se efectuó antes de agregar `Colores592`, `Terminos592` y `Auditoria592`. Esa compilación de 534 módulos terminó con `leanchecker --fresh --verbose Nucleo592`. La clasificación, que utiliza únicamente la cota superior, se conservó idéntica en las reconstrucciones posteriores.

## Leer el enunciado sin la biblioteca de grafos

En [Colores592.lean](Colores592.lean), para cada coloración binaria de los pares \(i<j\), se pide una de dos cosas.

* Una función estrictamente creciente del ordinal en sí mismo con todas las parejas de su imagen rojas.
* Tres puntos \(i<j<k\) con las tres parejas azules.

Se demuestra que este enunciado equivale al de los dos grafos complementarios. En [Terminos592.lean](Terminos592.lean) la condición sobre los tres sumandos de Cantor se expresa usando los propios sumandos. Se comprueban los ejemplos de tres unidades, \(\omega+2\) y \(e+2\) para cualquier número épsilon numerable \(e\). La salida está en [formulaciones.txt](formulaciones.txt).

## Reproducción

Se usan Bash, Python 3, un compilador de C++17, Lean 4.34.1 y la revisión de Mathlib que figura en la [guía de preparación](../README.md). Las comprobaciones se ejecutan en Linux. Se puede prescindir de Mathlib para la parte combinatoria. Desde la carpeta `lean`, con el entorno de Mathlib preparado en esa carpeta, se ejecuta

~~~sh
bash comprobar_nucleo.sh --replay
~~~

Para usar Mathlib desde otra carpeta, conservar los archivos intermedios y revisar las huellas de los datos, se puede ejecutar

~~~sh
bash comprobar_nucleo.sh /ruta/a/mathlib --conservar /ruta/nueva --replay
(cd /ruta/nueva && sha256sum -c --quiet /ruta/al/proyecto/lean/nucleo/datos.sha256)
~~~

La opción `--conservar` recibe una carpeta que el programa debe crear. Sin esta opción se usa una carpeta temporal en la caché del usuario. El programa lanza por defecto dos procesos de Lean a la vez. Para limitar el uso de memoria se puede añadir `--trabajos 1`. Es un cálculo largo. Conviene reservar al menos 20 GB de espacio de trabajo, además del entorno preparado de Lean y Mathlib. Para ver todas las opciones, ejecutar `bash comprobar_nucleo.sh --help`.

Para contrastar también la salida compilada se puede usar el [inventario de objetos](objetos.sha256). Contiene 539 archivos de los 537 módulos, incluidos dos archivos auxiliares de la definición de grafos. Tres reconstrucciones locales terminaron con los mismos objetos byte por byte. La identidad binaria puede depender de la plataforma o de cómo se elaboró un módulo. La comprobación de los términos no depende de ese inventario.

~~~sh
(cd /ruta/nueva && sha256sum -c --quiet /ruta/al/proyecto/lean/nucleo/objetos.sha256)
~~~

### Continuar una ejecución interrumpida

Si la generación de datos ya terminó y se usó `--conservar`, una comprobación posterior puede seguir con los módulos pendientes en el mismo directorio. Desde `lean` y en el mismo entorno, se cambia `--conservar` por `--continuar`.

~~~sh
bash comprobar_nucleo.sh /ruta/a/mathlib --continuar /ruta/anterior --replay
~~~

Se mantiene `--solo-palabras` si se había usado. Se puede cambiar el número de procesos. [El mecanismo de reanudación](continuidad.py) coteja las fuentes, la versión de Lean, las rutas del entorno y las huellas de los archivos generados. Solo reutiliza un módulo si ha quedado registrado su éxito, el objeto compilado coincide con el que se guardó y se pueden reutilizar sus importaciones locales. Vuelve a elaborar las declaraciones finales y su informe de axiomas. Las huellas son un control de integridad para el propio cálculo. Para comprobar fuentes recibidas de un tercero, se debe partir de una carpeta nueva. Si la ejecución se interrumpe durante la generación inicial de datos, se usa otra carpeta nueva.

### Comprobaciones parciales

El primer comando siguiente verifica solo el resultado sobre palabras, incluido el mínimo exacto de 15, y el segundo permite estudiar el ejemplo inferior por separado.

~~~sh
bash comprobar_nucleo.sh --solo-palabras
bash comprobar_minimo.sh replay
~~~

La opción `--replay` pide una segunda comprobación con `leanchecker --fresh`, partiendo de un entorno vacío. Utiliza nuevamente el núcleo de Lean. La [lista de huellas](datos.sha256) permite contrastar los 1.821 archivos de tablas, cláusulas, índices y demás datos con los de la primera ejecución, además de la función potencial del ejemplo. La validez matemática no depende de ninguna huella.

La [segunda comprobación de tipos con Lean4Lean](externo/README.md) es opcional. Permite revisar la base de dependencias y los módulos de la prueba con otra implementación del núcleo.

La [comprobación en Rust con Nanoda](externo/nanoda/README.md) autorizó únicamente los tres axiomas mencionados. Nanoda aceptó las 281.674 declaraciones de la exportación de los doce teoremas. Se pueden consultar las [definiciones, enunciados, axiomas y conclusión](externo/nanoda/prueba592.txt).

La [revisión conjunta con Lean4Lean](externo/fresco.txt) aceptó 557.103 declaraciones incluida la biblioteca. El [registro por módulo](contraste.txt) recoge otras 537 comprobaciones separadas con Lean4Lean. El valor cero en `Auditoria592` se debe a que revisa el entorno durante la elaboración sin añadir declaraciones.

## Qué se puede auditar por separado

La [explicación del argumento](explicacion.md) desarrolla la prueba sin entrar en las decisiones de programación. El [programa de preparación](verificar.py) descubre el orden de compilación por las importaciones. Los módulos de [pruebas](pruebas/) ya están escritos en Lean y vienen incluidos. Los programas del [generador](generador/) solo suministran datos candidatos para esos módulos.

| Paso | Dónde se comprueba |
|---|---|
| Leer una fila y verificar inclusiones de tablas mediante desplazamientos | [FilasK](FilasK.lean), [RepetirK](RepetirK.lean), [EmpaqueK](EmpaqueK.lean) |
| Asociar índices y transponer las posiciones de los bits | [ColumnasK](ColumnasK.lean), [TransponerK](TransponerK.lean) |
| Interpretar los autómatas y certificar \(X_q\subseteq X_r\cup X_s\) | [DiccionarioK](DiccionarioK.lean), [TernasK](TernasK.lean), [SacarK](SacarK.lean) |
| Certificar las cláusulas locales y las deducciones | [LocalesK](LocalesK.lean), [ResolucionK](ResolucionK.lean), [CadenasK](CadenasK.lean) |
| Reconstruir las tres lecturas del mismo perfil | [GuionK](GuionK.lean), [OfertasK](OfertasK.lean), [PlanoK](PlanoK.lean), [PlacasK](PlacasK.lean) |
| Comprobar los productos y la inversión de la palabra | [TramosK](TramosK.lean), [ProductosK](ProductosK.lean), [EspejoK](EspejoK.lean), [LadosK](LadosK.lean) |
| Certificar cada cláusula de perfil | [PeticionesK](PeticionesK.lean), [ClausulaPK](ClausulaPK.lean) |
| Descomponer una palabra en segmentos autorizados | [CoserK](CoserK.lean), [CabecerasK](CabecerasK.lean) |
| Agotar las listas directas y todas las palabras impares | [DirectasK](DirectasK.lean), [AgotarK](AgotarK.lean), [UCompleto](UCompleto.lean) |
| Determinar el coste uniforme óptimo | [Optimo592](Optimo592.lean) y [mínimo de la palabra testigo](../minimo/README.md) |
| Pasar de las palabras al enunciado ordinal | [ReduccionFinal](../ReduccionFinal.lean), [CambiarUniverso](../CambiarUniverso.lean), [Nucleo592](Nucleo592.lean) |

Las veinte carpetas `caso00` a `caso19` corresponden a las cabeceras en el orden de `factores.txt`. Por ejemplo, en [caso00](pruebas/caso00/), `ResCaso0` comprueba la resolución desde las cláusulas de entrada. `LocCaso0` y `LigaCaso0` validan las locales. Los módulos `ProCaso` validan las de perfil. `ConCaso0` obtiene la cobertura del producto y `UDom0` la transporta al lenguaje del dominio completo. Los restantes módulos de aplicación comprueban las listas directas y la unión final.

### Base de confianza

[LeerBrutoK.lean](LeerBrutoK.lean) convierte los datos en expresiones de Lean. [EmitirK.lean](EmitirK.lean) y [CopiasK.lean](CopiasK.lean) construyen términos de prueba a partir de ellos. Los términos que se añaden con `addDecl` son declaraciones de teoremas con sus pruebas. Los programas de C++ y Python no declaran verdades en Lean. Las comprobaciones numéricas de las máscaras usan `decide +kernel`. Aunque la numeración de los estados o una traducción de archivos cambiase, el resultado final seguiría exigiendo una prueba de cobertura de **todas** las palabras ternarias de longitud impar.

El núcleo comprueba los términos formales y los cálculos que contienen. Sigue siendo importante revisar que la formalización representa la pregunta, que los argumentos del artículo son correctos y que se atribuyen debidamente los antecedentes.
