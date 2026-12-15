# Por qué una copia grande tiene suficientes elecciones

Esta guía relaciona las secciones 5 a 10 de [la demostración negativa](../negativo.md) con diez módulos de Lean. El cálculo formal permite una unidad de holgura en algunos exponentes. Se conserva toda la separación necesaria para los tres patrones.

## El predicado de rango

En [Rango.lean](Rango.lean), escribimos \(G(a,S)\) para Alta r a S, donde \(r\) es el orden estricto. El conjunto \(S\) es no vacío y, para cada \(b<a\) y cada número natural \(m\), contiene \(m\) bloques sucesivos \(S_i\) tales que \(G(b,S_i)\). Ser sucesivos solo exige que todos los elementos de un bloque precedan a todos los del siguiente. No hace falta que sean intervalos.

En conjuntos bien ordenados, \(G(a,S)\) expresa que el tipo de \(S\) es al menos \(\omega^a\). Las dos implicaciones que se necesitan se comprueban sin escoger una representación canónica del orden.

* Si se tiene una aplicación estrictamente creciente de los ordinales menores que \(\omega^a\) en \(S\), se cumple \(G(a,S)\). Es Copia.alta.
* Si \(G(a,S)\) y se numeran los elementos de \(S\) de forma estrictamente creciente por ordinales menores que \(\mu\), entonces \(\omega^a\le\mu\). Es Alta.cota.

Alta.dos_colores permite pasar a una de dos partes sin perder rango. Alta.suma_numerable permite pasar del rango \(a+1\) al rango \(a\) en una de las fibras de una aplicación no decreciente a los naturales.

## El producto y el papel de los bloques intermedios

El lema Alta.producto dice que, si \(G(a+b,S)\), una proyección no decreciente cuyo orden de destino es asimétrico y cuyas fibras carecen de rango \(a\) ha de tener imagen de rango \(b\). La inducción en \(b\) pasa de \(2m\) bloques a \(m\). Se toma la imagen de uno de cada dos. Si dos de esas imágenes tuvieran un extremo común, el bloque intermedio estaría contenido en una fibra y le daría rango \(a\).

En cota_producto se considera una familia \(F\) de listas de \(m\) factores en orden lexicográfico. El predicado \(p(j,A)\) pide \(j\) grupos en el conjunto \(A\) de valores de un factor. Si se pueden realizar \(j\) grupos en el primer factor y \(t\) en las continuaciones de cada uno de los valores utilizados, se obtienen \(j+t\) en la familia completa. Esta operación se llama Grupos.anexar. Un primer factor fijo puede aportar cero grupos.

Sean \(N,R\) ordinales con \(R>0\) y \(Rn+N=N\) para todo entero no negativo \(n\). Supongamos que no realizar \(j+1\) grupos en un factor excluye el rango \(Nj+R\) para \(0\le j\le k\). Entonces no realizar \(k+1\) en \(F\) excluye el rango
\[
                    Nk+R(m+1).
\]
El argumento conserva la dependencia de las continuaciones respecto del prefijo. Se separan los posibles primeros factores según el máximo \(t\) de grupos que permiten después. En esa clase se excluyen \(k-t+1\) grupos en el primer factor y \(t+1\) en las colas. La inducción y Alta.producto dan el resultado.

## De una etiqueta a la siguiente

[Propagacion.lean](Propagacion.lean) aplica ese lema a un Esquema. Para usarlo en el texto escrito se toma \(C(d)=C_{\theta+d}\), con \(\theta\) en el comienzo de la banda y \(d\) en la banda. Las obligaciones del modelo tienen interpretaciones concretas.

* El primer entero es una cabecera no decreciente. Pedir cero grupos en un conjunto unitario siempre es posible.
* Fijada la cabecera \(m\) en un sucesor, las palabras se proyectan de forma estrictamente creciente a las listas de sus \(m\) hijos. Si Grupos tuviera éxito, concatenar sus elecciones y anteponer la cabecera daría el requisito en la familia original.
* En un límite y fijada la cabecera, quitarla identifica la fibra con una subfamilia de una etiqueta menor. Anteponer de nuevo la cabecera conserva las elecciones.

Los módulos de la última sección verifican las propiedades del esquema para los códigos y los requisitos recursivos utilizados aquí.

Para el paso de bifurcación se usa \(k=1\). Un grupo pide el requisito débil y dos piden el más fuerte. Se puede obtener la bifurcación en un solo hijo, o bien usando dos hijos que aporten un grupo cada uno. La cota se expresa como ausencia de rango \(A\omega(1+d)+1\). Para las agrupaciones por bloques se obtiene ausencia de rango \(Nk+R\omega^d+1\) al evitar \(k+1\) grupos. El coste de cada hijo en este último cálculo es \(R\omega^d+1\). Una suma de orden \(\omega\) de esos costes tiene el mismo supremo que sin el sumando 1.

## Cierre de la inducción

En [Iteracion.lean](Iteracion.lean), Perdida significa que hay un único umbral de rango estrictamente menor que \(\omega^\theta\) cuya presencia ya basta para obtener el requisito en cualquier subfamilia. Perdida.realiza lo aplica en particular a una copia completa de \(H(\theta)\).

* transferencia lleva esa pérdida estricta al sumando siguiente, para cualquier cantidad fija de grupos.
* un_grupo da la cota uniforme para empezar las bifurcaciones en una banda superior.
* bifurcaciones permite repetir el refuerzo un número finito cualquiera de veces si \(0<\xi<\omega^\xi\). Se empieza por \(A_0=\omega^\theta+1\) y se pone \(A_{j+1}=A_j\omega\cdot\omega^\xi+1\). El resultado margen_iterado garantiza \(A_j<\omega^{\theta+\omega^\xi}\).

Finalmente, [Elecciones.lean](Elecciones.lean) trata el caso base de listas finitas de números naturales. Bosque expresa la buena fundación del árbol de prefijos y la ausencia de prolongaciones de una palabra completa. El teorema hay_cortes obtiene \(n\) elecciones sin condiciones de altura en toda subfamilia de rango al menos \(n\).

## Aplicación a los tres sistemas

[Codigos.lean](Codigos.lean) define por inducción las palabras de una etiqueta ordinal. Para las cotas superiores se permite un espacio ambiente más amplio. Puede aparecer el cero y no se pide crecimiento estricto de los enteros. Los resultados sobre subfamilias valen, en particular, al restringirnos a palabras crecientes de enteros positivos. El archivo prueba el análisis único, la conservación del orden al tomar la lista de hijos con la cabecera fijada, la buena fundación del árbol de prefijos y la cota Tope.

[Sistemas.lean](Sistemas.lean) define dos operaciones. Reunir distribuye grupos entre los hijos y permite omitir hijos. Reforzar exige dos copias débiles en hijos distintos o una copia fuerte dentro de un hijo. En un límite, ambas operaciones conservan la cabecera y pasan a la etiqueta menor que ella determina. El lema generar convierte las propiedades de cierre en el esquema de las cotas anteriores. El intervalo de índices de Esquema permite exigir únicamente el paso de dos grupos cuando se está creando una bifurcación.

[Tres.lean](Tres.lean) verifica que se pueden separar las bandas mediante traslación de las funciones de descenso. Para una copia de tipo completo dentro de los códigos prueba los siguientes enunciados.

| Teorema | Condición adicional | Recurso obtenido |
|---|---|---|
| primer_sistema | \(0<\xi<\omega^\xi\) | Dos grupos de tres bloques con cuatro bifurcaciones sucesivas en cada bloque. |
| segundo_sistema | \(0<\eta<\omega^\eta\) | Tres grupos con tres bifurcaciones sucesivas. En cada punta hay tres elecciones en un mismo bloque inferior. |
| tercer_sistema | \(0<\zeta<\omega^\zeta\) | Cinco bifurcaciones superiores. En cada punta hay dieciséis bloques con dieciséis elecciones en cada uno. |

Las conclusiones consisten en árboles binarios completos de las alturas indicadas, no en una sola cadena de bifurcaciones. Las hipótesis comunes son el orden no creciente de los tres exponentes, un descenso que respeta las fronteras y una aplicación estrictamente creciente del ordinal completo dentro de la subfamilia considerada. Para estos teoremas no hace falta la cofinalidad de las sucesiones. La cofinalidad se usa al dar al orden físico el tipo de orden exacto.

## Copia inicial y umbrales

[Copias.lean](Copias.lean) construye una aplicación estrictamente creciente desde el ordinal completo a los códigos con enteros estrictamente crecientes por encima de un umbral arbitrario. En el producto se usan cocientes y restos ordinales. Para la suma se asigna cada índice al primer tamaño de cabecera permitido cuyo bloque puede albergarlo.

[Cofinales.lean](Cofinales.lean) verifica el teorema representacion. La hipótesis de numerabilidad se expresa mediante una enumeración que contiene todos los ordinales inferiores. Los máximos parciales permiten escoger un descenso cofinal en cada límite. Al trasladarlo a los intervalos se conservan la cofinalidad y las fronteras.

[Umbral.lean](Umbral.lean) demuestra que en cualquier copia completa se puede obtener otra por encima de una cota prefijada para la cabecera. Esto justifica la elección del segundo sistema después de haber elegido el prefijo del primero.

Estas verificaciones cubren la representación y la existencia de los sistemas. [La guía principal](README.md) explica cómo los módulos siguientes obtienen las listas de cortes y enlazan las extracciones con el teorema negativo final.
