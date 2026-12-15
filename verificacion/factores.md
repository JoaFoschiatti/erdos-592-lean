# Comprobación por tramos de longitud arbitraria

Este segundo certificado usa las mismas [reglas de perfiles](lecturas.md). Su finalidad es resolver clases de palabras para las que la resta repetida de autómatas completos resulta costosa. La búsqueda usa un solucionador de satisfacibilidad. El verificador no necesita ese programa ni confía en su respuesta.

## Lectura de la cabecera

En un caso \((l,t,m)\) se estudian palabras de longitud impar sobre \(\{1,2,3\}\), sin dos treses consecutivos, con primera letra \(1\) y última \(l\). Se distinguen \(k=|t|\) apariciones de 3 y se escribe
\[
 w=U_0\,3\,U_1\,3\,\cdots\,3\,U_k.
\]
La letra \(t_i=0\) indica que el \(i\)-ésimo 3 distinguido está en una posición de \(X\), impar al numerar desde uno. El valor 1 indica una posición de \(Y\), par. Cada tramo es no vacío, empieza y termina en 1 o 2 y tiene la paridad de longitud que determinan los extremos. El dígito \(m_j\) permite otros treses en \(U_j\) de acuerdo con la tabla.

| Dígito | Treses permitidos |
|---|---|
| 0 | Ninguno |
| 1 | Solo de \(X\) |
| 2 | Solo de \(Y\) |
| 3 | Ambos |

Dadas las paridades de los treses distinguidos, las condiciones en los tramos son independientes. Las listas de procedencias de los treses se escriben con las letras \(X,Y\). El superíndice \(+\) significa una o más repeticiones.

| Cabecera | Lista de procedencias | Perfiles | Máximo de dobles |
|---|---|---:|---:|
| 1 01 102 | \(X^*XYY^*\) | 513 | 12 |
| 1 010 1001 | \(X^*XYXX^*\) | 156 | 10 |
| 1 0110 10301 | \(X^*XY(X\mid Y)^*YXX^*\) | 284 | 10 |
| 1 101 2002 | \(Y^*YXYY^*\) | 3654 | 12 |
| 1 1001 00102 | \(YXX^*XYY^*\) | 2715 | 15 |
| 1 110011 0201020 | \(YY^*YXX^*XYY^*Y\) | 12599 | 15 |
| 1 10101 013010 | \(YX^*X(X\mid Y)^*YXX^*Y\) | 2322 | 12 |
| 1 1101011 02031020 | \(YY^*YX(X\mid Y)^*YX^*XYY^*Y\) | 7121 | 14 |
| 1 110101 0203010 | \(YY^*YX(X\mid Y)^*YXX^*Y\) | 5788 | 15 |
| 1 0101 12010 | \(X^*XY^*YXX^*Y\) | 764 | 13 |
| 1 11010 020301 | \(YY^*YX(X\mid Y)^*YXX^*\) | 2518 | 15 |
| 1 010101 0123100 | \(XX^*YY^*X(X\mid Y)^*YX^*XY\) | 547 | 13 |
| 2 101 2002 | \(Y^*YXYY^*\) | 197 | 11 |
| 2 0101 10302 | \(X^*XY(X\mid Y)^*XYY^*\) | 125 | 13 |
| 2 1010 21021 | \(Y^*YX^*XYY^*XX^*\) | 369 | 12 |
| 2 101010 2102121 | \(Y^*YX^*XYY^*XX^*YY^*XX^*\) | 684 | 13 |
| 2 10101010 210231021 | \(Y^*YX^*XYY^*X(X\mid Y)^*YX^*XYY^*XX^*\) | 536 | 14 |
| 2 1001 20102 | \(Y^*YXX^*XYY^*\) | 1269 | 14 |
| 2 10101 213010 | \(Y^*YX^*X(X\mid Y)^*YXX^*Y\) | 1128 | 13 |
| 2 101011 2130120 | \(Y^*YX^*X(X\mid Y)^*YXX^*YY^*Y\) | 1622 | 14 |

En cada fila el superíndice * permite cero o más repeticiones del símbolo o del grupo anterior. La primera expresión equivale a \(X^+Y^+\). Basta distinguir el último \(X\) y el primer \(Y\). La simetría por reflexión de [lecturas](lecturas.md) añade los casos reflejados. Las clases se refieren solo a las apariciones de 3, independientemente del número de letras 1 y 2 que se intercalen.

El programa comprueba qué listas quedan fuera de la unión mediante un autómata binario. Tras leer un prefijo de la lista de procedencias conserva, por cada cabecera, el conjunto de cantidades posibles de treses ya distinguidos. Una nueva letra puede permanecer en el tramo en curso si su máscara la admite, o bien servir de siguiente 3 distinguido si su procedencia es la correcta. También se guarda si se vieron las dos procedencias. Para extremos \((1,1)\) se incluyen las cabeceras reflejadas. Para \((1,2)\) se agregan los casos XX, XY e YX del primer certificado. La búsqueda recorre todos los estados alcanzables e informa si hay alguno en que aparezcan ambas letras y no acepte ninguna cabecera.

## Por qué una refutación demuestra cobertura

En cada caso supongamos que una combinación de los tramos no admite ninguno de los perfiles indicados. Para cada variable booleana \(P_i\) se da un índice de tramo \(j\) y un autómata finito. El valor de \(P_i\) es verdadero si ese autómata acepta \(U_j\). Un literal \(i\) representa \(P_i\) y un literal \(-i\) representa su negación. Una cláusula es la disyunción de sus literales. Se comprueban tres clases de afirmaciones.

1. Una cláusula local usa un solo índice de tramo. Del lenguaje permitido para ese tramo se eliminan los que satisfacen un literal, sucesivamente. Si no queda ninguna palabra, la cláusula es válida para todas las elecciones.
2. Una cláusula de perfil tiene únicamente literales negativos. Para que todos fuesen falsos, cada tramo tendría que cumplir simultáneamente todos los predicados indicados para ese tramo. Se comprueba que el producto de estos lenguajes implica la aceptación del perfil en los tres pares. Para ello se calculan los estados alcanzables del autómata de cada par al leer un tramo permitido desde cualquiera de los estados actuales. Se intercala el símbolo 3 entre tramos. Si al final todos los estados posibles son de aceptación, la hipótesis de ausencia de cobertura obliga a que la cláusula se cumpla.
3. Para una cláusula deducida se suponen falsos todos sus literales. Se visita en orden la cadena indicada de cláusulas anteriores. Hasta la última, cada una debe tener un solo literal libre y los demás falsos. Se impone verdadero ese literal. La última debe tenerlos todos falsos. La contradicción demuestra la cláusula deducida.

El signo de virgulilla al comienzo de un perfil pide comprobarlo sobre la palabra invertida. La [simetría de las coordinaciones](lecturas.md) conserva el número de dobles, por lo que esta variante también sirve para excluir el producto indicado. El verificador de C++ parte de los estados que rechazan y recorre hacia atrás el autómata del par mientras lee los tramos en su orden habitual. Si alcanza el estado inicial, alguna palabra invertida sería rechazada y la regla se invalida. El de Java invierte el orden de los tramos y también el lenguaje de cada uno, y realiza la prueba directa.

El último paso obtiene la cláusula vacía. Por tanto, no existe la combinación supuesta. Toda palabra de la clase tiene alguno de los perfiles comprobados, directamente o por reflexión. El número de dobles se acota por el máximo de los perfiles usados.

## Cobertura de todas las palabras impares

El primer certificado tiene 1.968 entradas. Las veinte cabeceras del segundo aportan 44.911. Los programas comprueban 46.879 entradas en total, contando los usos repetidos de un perfil. El máximo de dobles reales es 15. Explicamos también a mano por qué bastan estas familias.

Después de los primeros once casos quedan únicamente los dos máximos iguales a 3, sin factor 33 y con extremos \((1,1)\), \((1,2)\) o \((2,1)\). La reflexión permite limitarse a los dos primeros. La lista de procedencias de los treses contiene las dos letras. Llamamos grupo a una serie maximal de letras iguales.

**Extremos \((1,1)\).** Podemos invertir la lista sin cambiar los extremos.

* Si la lista empieza y termina en \(X\), distinguimos si hay una sola \(Y\) o varias. En el segundo caso señalamos la primera y la última \(Y\) y la \(X\) adyacente por fuera de cada una. Son las filas de tipos 010 y 0110.
* Si empieza en \(X\) y termina en \(Y\), dos grupos dan el tipo 01. A partir de cuatro grupos, si el último tiene al menos dos letras, al invertir se obtiene el tipo 11010. Si la \(Y\) final es única en su grupo, usamos 0101 para cuatro grupos y 010101 para seis o más.
* Si empieza y termina en \(Y\), una sola \(X\) da el tipo 101. Para tres grupos con varias \(X\), se usa 1001, invirtiendo si hace falta, cuando un extremo es unitario. Si ambos son múltiples, se usa 110011.
* Quedan las listas que empiezan y terminan en \(Y\) y tienen al menos cinco grupos. Para dos extremos unitarios usamos 10101 y para uno solo 110101, con ese extremo a la derecha. Si ambos son múltiples, la fila 1101011 con permisos 02031020 cubre
\[
             Y^{\ge 2}X(X\mid Y)^*YX^+Y^{\ge 2}.
\]
En efecto, se señala la primera \(X\) y la última \(Y\) anterior al último grupo de \(X\). Entre ellas no se requiere nada. Esto incluye todas las longitudes de los grupos y todas las cantidades de grupos intermedios.

**Extremos \((1,2)\).** Si los dos grupos extremos son de \(X\), o si hay solo dos grupos, se aplica el segundo grupo de pruebas del certificado directo. Cuando la lista empieza en \(X\) y termina en \(Y\) con al menos cuatro grupos, sirve 0101. Cuando empieza en \(Y\) y termina en \(X\), los tipos 1010, 101010 y 10101010 cubren cuatro, seis y al menos ocho grupos. Para dos extremos de \(Y\), los tres grupos se resuelven con 101 o 1001 según haya una o varias \(X\). Si hay cinco grupos o más, distinguimos si el último es unitario o múltiple y usamos 10101 o 101011, respectivamente.

El autómata binario de C++ visita 29 y 18 estados para los dos casos de extremos, respectivamente. No hay ninguno que contenga ambas procedencias y quede sin cubrir. El programa de Java hace la comprobación directamente en el alfabeto de tres letras. Parte de todas las palabras impares, resta los lenguajes verificados e intersecta el resto con su reflejado. El resultado es vacío.

Esto demuestra el [lema de coordinación](lecturas.md) con \(D=15\). El [registro de ambos programas](comprobacion.txt) contiene las cantidades por cabecera.

## Datos y ejecución

El [verificador](factores.cpp) comparte con el primer programa las definiciones de [autómatas y lecturas](automatas.hpp). En [los datos](factores.txt), cada línea que empieza por el signo de arroba da el tramo, el número de variable, el número de estados y por cada estado su indicador de aceptación y sus tres destinos. Los estados se numeran desde cero y el inicial es cero. Una línea con signo más es una cláusula local. Una que comienza por un perfil es una cláusula de ese perfil. Una línea con la letra r contiene la cláusula deducida, un cero, los números de antecedentes y otro cero. Se numeran desde uno todas las cláusulas de un caso, en orden de aparición. Cada caso termina con la palabra «fin».

Desde esta carpeta, con un compilador C++17, se puede ejecutar

~~~sh
c++ -std=c++17 -O3 factores.cpp -o /tmp/factores-592
/tmp/factores-592 factores.txt
~~~

Los parámetros y las cantidades impresas deben coincidir con la tabla. El programa verifica todas las cabeceras suministradas. La última prueba usa también los casos del primer certificado, que debe verificarse por separado.
