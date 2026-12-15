# El lema de coordinación en altura tres

**Lema.** Toda palabra no vacía de longitud impar sobre \(\{1,2,3\}\) admite una coordinación de sus tres copias con a lo sumo 15 dobles. Los finales no se cuentan. La cota no depende de la longitud y es óptima.

El [certificado directo](perfiles.txt) y el [certificado por tramos](factores.txt) tienen 46.879 entradas en conjunto, contando repeticiones. La [prueba de la cobertura completa](factores.md#cobertura-de-todas-las-palabras-impares) explica cómo se combinan. Puede repetirse el cálculo con [comprobar.sh](comprobar.sh) y consultarse el [registro de ambos programas](comprobacion.txt).

El enunciado que se verifica aquí es combinatorio. La conexión con el problema de Erdős está en la [reducción](../reduccion.md). Se usan tres niveles de separación y se escribe \(w=x_1y_1\dots x_{n-1}\). La palabra vacía no interviene.

## Resultado comprobable

Cada una de las once clases de la primera tabla admite una coordinación con a lo sumo ocho dobles reales. La última columna indica el máximo que usan los testigos del certificado, sin afirmar que sea óptimo. Las clases pueden superponerse.

| Condición sobre \(w\) | Entradas del certificado | Dobles reales |
|---|---:|---:|
| \(\max X=1\) | 1 | 2 |
| \(\max X=2\) | 7 | 3 |
| \(x_1=3\) | 1 | 2 |
| \(x_{n-1}=3\) | 2 | 2 |
| Aparece el factor consecutivo \(33\) | 2 | 2 |
| \(\max X=3,\ \max Y=1\) | 9 | 4 |
| \(\max X=3,\ \max Y=2\), extremos \((1,1)\) | 300 | 8 |
| Ídem, extremos \((1,2)\) | 14 | 5 |
| Ídem, extremos \((2,1)\) | 19 | 5 |
| Ídem, extremos \((2,2)\) | 1 | 3 |
| Ambos máximos son 3, sin factor \(33\), extremos \((2,2)\) | 2 | 3 |

Los extremos son la primera y la última letra de \(X\). Fuera de estas once clases solo quedan palabras con ambos máximos iguales a 3, sin factor \(33\), y con extremos \((1,1),(1,2)\) o \((2,1)\).

### Segundo grupo

Tomemos extremos \((1,2)\) con ambos máximos iguales a 3 y sin factor \(33\). Recorremos \(w\) y, cada vez que aparece un 3, anotamos si pertenece a \(X\) o a \(Y\). Para la columna izquierda de esta tabla se usan los códigos internos del verificador.

| Código | Propiedad de la lista de procedencias | Entradas |
|---|---|---:|
| XX | Empieza y termina en \(X\), sin restricción sobre el medio | 26 |
| XY | Todas las \(X\) preceden a todas las \(Y\) | 1.178 |
| YX | Todas las \(Y\) preceden a todas las \(X\) | 115 |

En este grupo la cota común comprobada es de once dobles reales. Los ficheros de datos expresan cada clase como unión de subclases. Una expresión describe la palabra completa. En ella `a` representa una letra de \(\{1,2\}\), `?` una de \(\{1,2,3\}\) y `*uv` cero o más repeticiones de la pareja de máscaras \(u,v\). En cada repetición se eligen letras independientemente. Por ejemplo, `*a?` permite una palabra de longitud par con letras impares a lo sumo 2. El programa intersecta cada expresión con la clase, verifica su cobertura y comprueba además que la unión de las subclases agote la clase indicada.

**Simetría.** La existencia de una coordinación con \(D\) dobles es invariante al invertir \(w\). En el registro de turnos físicos, añadimos el final de cada árbol después de su última marca. Al proyectar a un par, las acciones consecutivas del mismo árbol forman un solo tramo. En el caso interior la sucesión de tramos de cada par empieza y termina en el árbol menor. Al invertir todo el registro sigue siendo así. En cada vértice las marcas corresponden a fronteras entre acciones físicas consecutivas de ese mismo vértice. La frontera pertenece al par con un compañero si hay una acción de este entre ambas. Al invertir el registro se conservan los compañeros que intervienen y, por tanto, las dobles. Reflejando el orden de los hijos de los árboles de selección, se invierten las listas de separaciones. Eso da la coordinación requerida. Esta observación se refiere a los testigos finitos del criterio, antes de aplicar el argumento de predicción.

Por simetría, el segundo grupo también cubre las clases correspondientes con extremos \((2,1)\).

### Tercer grupo

Todavía bajo las condiciones de que ambos máximos valgan 3 y de que no haya dos treses contiguos en \(w\), el verificador trata estas clases adicionales. El sufijo del código es el último elemento de \(X\) y el primero es 1.

| Código | Condición | Entradas |
|---|---|---:|
| A1 | Falta el 2 en \(X\) | 52 |
| B1, B2 | Falta el 2 en \(Y\) | 21, 4 |
| C1, C2 | Falta el 1 en \(Y\) | 63, 14 |
| D2 | La primera letra de \(X\) distinta de 1 es 3 | 2 |
| E2 | No hay un índice \(i\) con \((x_i,y_i)=(1,2)\) | 83 |
| F2 | No aparece 12 en \(X\) | 2 |
| G2 | No aparece 12 en \(Y\) | 50 |

**Alcance del primer certificado.** Una vez eliminadas estas clases y sus reflejadas, las palabras que falten usan los tres niveles en **ambas** listas, no contienen 33 en la palabra intercalada y tienen los siguientes extremos.

* Para extremos \((1,1)\) no imponemos condiciones adicionales.
* Para extremos \((1,2)\), la primera letra de \(X\) distinta de 1 es 2, aparece 12 en cada lista y hay algún \((x_i,y_i)=(1,2)\). La lista de procedencias de los treses empieza y termina en \(Y\), o tiene extremos distintos y al menos tres cambios de letra.

El segundo certificado resuelve todas estas posibilidades y se superpone a algunas clases del primero.

## Construcción de un testigo de coste acotado

El [constructor en Python](../english/witness.py) acepta la palabra intercalada completa. Desde la raíz del paquete, `python3 -B english/witness.py 12321` produce veinte acciones y verifica la proyección que se obtiene en cada una de las tres parejas. El programa elige el primer perfil adecuado que encuentra. Garantiza el límite de 15. La búsqueda del mínimo para una palabra concreta se explica a continuación.

## Mínimos para palabras concretas

[El programa de marcas](marcas.py) busca por programación dinámica sin presuponer un perfil. Se puede ejecutar con `python3 marcas.py`. El estado registra el orden de los turnos, el número de marcas ya emitidas de cada par y un indicador por par que dice si su altura pendiente ya se alcanzó. Entre dos marcas consecutivas de un par solo puede avanzar el vértice que tiene el turno en ese par. Por eso basta un indicador y se borra al consumir el símbolo correspondiente.

Se exploran ambas acciones permitidas por el orden, simple y doble. En el hueco común se usa el menor de los dos valores pendientes y se exige que cada separación que se cierra haya alcanzado su altura. Esta prueba es exacta por la regla del mínimo de la reducción. Una simple cuesta 0 y una doble real 1. La suma de las tres posiciones aumenta en cada transición, así que el mínimo se calcula sobre un grafo acíclico. Cuando termina \(C\) los pasos que faltan cuestan 0. El segundo chequeo vuelve a proyectar el registro completo por pares y toma máximos sobre las series de cada vértice.

* Con \(X=112131211\) e \(Y=11222211\) hay una coordinación de coste mínimo 5. Es la identificación de los niveles segundo y tercero del patrón de cuatro niveles analizada en [las notas de Plasma AI](https://erdosproblems.ai/wiki/research/erdos_592/pattern_level_obstruction). Esto descarta esa identificación como ejemplo sin triángulo en el modelo de formas.
* Con \(X=11212311112123122\) e \(Y=3231112321311211\) el mínimo es 11.
* Para las dos listas que siguen se examinaron 438.752 estados. El mínimo es **13**. La palabra intercalada tiene longitud 97. 

~~~sh
python3 marcas.py \
  1121123231212111112112323121221211111111221112211 \
  121211111121123312121111112111112131232111231113
~~~

El patrón original de cuatro niveles \((113141311,11222211)\) sirve de control negativo. El programa no encuentra ninguna coordinación y agota todos los estados alcanzables. Ninguna de estas comprobaciones finitas decide por sí misma la propiedad del ordinal.

### Una palabra que exige quince dobles

La siguiente pareja da una palabra intercalada de longitud 141. Su coste mínimo es **15**. El primer algoritmo examina 1.198.468 estados, obtiene ese mínimo y reconstruye un testigo. La orden se ejecuta desde la carpeta de verificación.

~~~sh
python3 marcas.py \
  11212211111111211121213231211131312111212111111111112211111112211111221 \
  2212112213121211212111111112211111121111121213213121112132131131213111
~~~

Para verificar por otra vía que un coste menor es imposible, [minimo.cpp](minimo.cpp) enumera las acciones físicas sin imponer el orden de turnos del primer algoritmo. Para cada pareja apunta cuántos tramos se han abierto y si el último alcanzó su altura. Guarda también qué actor actuó en último lugar en el registro común. Al elegir un actor diferente y una altura entre 1 y 3 se comprueban sus dos parejas. Se ensayan todas las opciones.

En una pareja se inicia el tramo siguiente si cambia el actor proyectado o si es su primera aparición en la cinta. El actor de cada tramo está determinado por la paridad de su índice. Se prohíbe pasar al siguiente si no se alcanzó el máximo exigido. Dentro del tramo se prohíbe sobrepasarlo. Los dos primeros y los dos últimos tramos tienen valor libre. Al terminar se comprueba que los tres pares hayan agotado sus cintas y satisfecho todos sus máximos.

Cada acción inicia uno o dos tramos, pues la pareja formada con el actor anterior inicia uno. Los tres contadores nunca decrecen y alguno crece. La tabla se recorre en orden lexicográfico y en cada estado se guarda el mínimo coste parcial. El coste de transición es el número de tramos iniciados menos uno. Si \(m=|w|+4\) y se hicieron \(s\) acciones físicas, al terminar se ha sumado \(3m-s\). Al restar tres terminaciones se obtiene el coste de las dobles reales. Toda coordinación produce una de estas secuencias de acciones, de modo que un mínimo de 15 en esta tabla excluye cualquier coordinación de coste menor.

La segunda tabla recorre 720.368 estados alcanzables y da también 15. Una [tercera comprobación en el núcleo de Lean](../lean/minimo/README.md) prueba ambas desigualdades para la misma palabra mediante una función potencial y un testigo explícito de 417 acciones. La restricción de longitud del programa solo limita su uso para ejemplos concretos. Las dos verificaciones de la cota superior no tienen esa restricción. Combinada con el ejemplo, la cobertura de todas las palabras establece que 15 es la mejor cota uniforme posible para este criterio.

## Definición de los perfiles

Cada par \(AB,AC,BC\) lee su propia copia de \(44wF\). Los dos cuatros corresponden a la primera marca de cada árbol, sin separación exigida por detrás. Cada letra de \(w\) indica la altura del hueco que se cierra al emitir la siguiente marca de ese árbol en ese par. \(F\) es el final sin marca. Su valor de comparación también es 4. Los valores 4 no exigen que la altura real de un hueco llegue a 4. Esa altura nunca supera 3.

Una fase empieza con el orden de turnos \((a,b,c)\) y contiene una alternancia no vacía de acciones en el par activo \(ab\), comenzando por \(a\). La última acción es doble y la emite \(d\in\{a,b\}\). Escribimos \(o\) para el otro vértice de ese par. El nuevo orden es \((o,c,d)\). Al principio el orden es \((A,B,C)\). La última fase acaba con la doble artificial de \(C\), que consume los dos símbolos finales de este vértice.

Para cada fase se especifican dos cotas \(p_a,p_b\) en \(\{1,2,3,4\}\) y una bandera \(g\in\{0,1\}\). Los siguientes requisitos son suficientes.

1. En el par \(dc\), la letra consumida por la doble tiene valor \(p_d\) o es libre. En el par \(oc\), el valor pendiente es al menos \(p_o\). Si \(g=1\), este valor pendiente es exactamente \(p_o\) o es libre.
2. Cada letra no libre leída por \(v\) en el par activo tiene valor a lo sumo \(p_v\). Se exceptúa la primera de la fase cuando la bandera de la fase anterior vale 1.
3. Si \(p_d<4\), el actor \(d\) lee en el par activo de la fase algún valor al menos \(p_d\). Si \(g=1\) y \(p_o<4\), se exige lo mismo a \(o\) respecto de \(p_o\).
4. Ningún final se consume antes de la fase terminal. En esta última, el emisor \(d=C\) consume ambos finales y \(g=0\). De la parte que aún falta de \(AB\), el primer valor debe satisfacer el requisito 1 si lo hubiera. El resto queda libre.

Las reglas no requieren comparar símbolos de palabras distintas. La letra pendiente del par \(oc\) es la primera que se leerá en la siguiente fase, salvo en la terminación. Por eso cada par puede comprobar sus condiciones separadamente.

**Justificación.** Mientras \(c\) espera, el valor pendiente de cada vértice en su par con \(c\) permanece fijo, hasta la doble. En una acción de \(v\) ponemos en el orden común la menor de las dos alturas en contacto, truncada a 3. Al tratarse de la primera marca del vértice no hay hueco previo que asignar. En los demás casos, la regla 2 y la regla 1 garantizan que cada separación exigida por el par activo alcance su altura al cerrarse, con la única excepción anunciada por la bandera.

Para el valor pendiente que se cierra en la doble, la regla 3 garantiza una acción anterior o simultánea que alcanza la altura exigida. Si se pasa una bandera, esa misma regla garantiza que el primer valor de la siguiente fase ya alcanzó su altura, justificando la excepción. Un valor libre puede proporcionar altura a la otra vista sin exigir nada por su cuenta. Si el primer evento físico de un vértice carece de hueco, ambos valores son libres, por lo que ese evento no se necesita para satisfacer una exigencia real.

Al terminar \(C\), el par \(AB\) puede continuar con toda la altura que precise porque las otras listas ya han terminado. El criterio del máximo entre marcas de [la sección 3.1](../reduccion.md) concluye la construcción. Cada fase, salvo la última, usa una doble real. Es una condición suficiente y la verificación no requiere que sea necesaria.

### Descripción por tramos

Hay una manera de registrar todas las alturas en una sola lista. A cada acción física, incluido el final de un vértice, se le asigna una altura entre 1 y 3. En cada par se elimina el tercer vértice y se agrupan las acciones consecutivas del mismo vértice, tomando su máximo. La lista resultante alterna desde el menor del par. Las alturas de las dos primeras y las dos últimas acciones proyectadas son libres. Las demás dan exactamente \(w\).

Para verlo, en cada vértice se asocia la altura de su acción a la separación inmediatamente anterior a la marca que emite. Al reunir acciones sucesivas de una misma procedencia se están uniendo los huecos entre dos cierres consecutivos de esa vista. El primer tramo no tiene separación anterior. La última acción del vértice es su final. Cada frontera entre dos acciones de un mismo vértice pertenece a una o a las dos vistas, porque entre ellas hay al menos una acción de otro vértice. De ahí que el número de dobles reales sea la suma de las cantidades de marcas de las tres parejas menos el número de marcas físicas distintas.

Esta descripción permite separar la prueba matemática de la lectura de datos. En [TresLecturas.lean](../lean/TresLecturas.lean), cada una de las tres cintas acepta un perfil sin consultar las otras dos. Para el tramo activo se conserva la alternancia, la última identidad y las pruebas sobre las cotas. La vista pasiva de la doble consume un símbolo y la otra vista pasiva comprueba el valor que tiene pendiente. Es lo que hace el autómata al retener el requisito hasta el comienzo de la fase siguiente.

El formato de los datos representa el final de \(C\) con una última fase especial. Para obtener el registro de Lean se agrega una fase con cotas libres que lee el resto de \(AB\) hasta el final de \(B\), y se termina con la acción de \(A\). En las otras vistas solo quedan símbolos finales libres. Si una línea tiene \(k\) ternas, el registro ampliado tiene \(k+2\) fases, y al descontar los tres finales quedan \(k-1\) dobles reales. El [teorema por_perfil](../lean/TresLecturas.lean) comprueba la suficiencia de las fases ampliadas, también por reflexión.

## Qué comprueba el programa

[El certificado](perfiles.txt) tiene un encabezado por clase y una línea por perfil. En cada terna de caracteres la letra indica quién da la doble. La mayúscula activa la bandera. Las dos cifras son las cotas de los vértices activos en orden alfabético. La letra final debe ser una c minúscula. Por ejemplo, la línea `a44b44c34` indica tres fases y dos dobles reales.

[El verificador](cobertura.cpp) construye para cada par un autómata no determinista. Durante una fase activa guarda el turno y dos indicadores que dicen qué máximos ya alcanzó. Puede escoger en qué acción cerrar la fase, pero solo si se cumplen sus requisitos. En las fases en que solo participa en la doble consume una letra y, cuando el par queda a la espera, no avanza. Las condiciones pendientes se imponen al primer símbolo que se lea de ese par. Se anteponen los dos símbolos libres y se exige aceptar al leer \(F\).

La construcción por subconjuntos permite pasar a autómatas deterministas. La intersección de los tres lenguajes es el conjunto de palabras que admite el perfil. Se parte del lenguaje completo de cada clase y se resta el lenguaje de cada perfil indicado. El producto guarda solo estados alcanzables. La minimización agrupa estados por aceptación y luego refina según las clases de sus tres sucesores hasta que se estabilicen. Las colisiones de la tabla de búsqueda se resuelven comparando las firmas completas.

La última condición es que no quede ningún estado alcanzable de aceptación. Así se certifica la clase entera, incluso para longitudes sin cota. El límite de 128 estados del autómata no determinista atañe a la representación de un perfil concreto. Si se supera, el verificador devuelve un error.

## Reproducción

Desde esta carpeta, con un compilador de C++17, se puede ejecutar

```sh
c++ -O3 -std=c++17 cobertura.cpp -o /tmp/verificar-592
/tmp/verificar-592 perfiles.txt
```

El programa debe informar 358 entradas en el primer grupo y 1.968 en total, con un máximo de once dobles. Un archivo truncado, un perfil ilegal o una clase sin cobertura se rechazan. El programa verifica los lenguajes del certificado. La interpretación de las transiciones se justifica arriba. La [formalización local de las alturas](../lean/Alturas.lean) comprueba la compatibilidad de las dos vistas de un vértice dadas las reglas de sus fases. El [verificador independiente](independiente.md) vuelve a leer ambos certificados con otra implementación.
