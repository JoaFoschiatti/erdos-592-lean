# Reducción a tres sumandos

Sea \(\beta\) un ordinal numerable, \(\alpha=\omega^\beta\) y
\[
            H(\gamma)=\omega^{\omega^\gamma}.
\]
En \(\alpha\to(\alpha,3)^2\) la primera alternativa pide un conjunto rojo **del mismo tipo de orden** que \(\alpha\), con el orden heredado. En esta nota se recogen los casos clásicos para precisar dónde intervienen las otras demostraciones. Los argumentos que siguen para los casos conocidos se incluyen para facilitar la comprobación y no llevan una pretensión de prioridad.

## 1. Los exponentes 0, 1 y 2

Para \(\beta=0\) basta un vértice. Para \(\beta=1\) se aplica el teorema infinito de Ramsey. Para \(\beta=2\) representamos \(\omega^2\) como las parejas \((i,j)\) de naturales con \(i<j\), en orden lexicográfico.

Supongamos que no hay triángulo azul. Aplicamos Ramsey a las cuaternas de naturales en orden creciente. El color de la cuaterna es la lista de los tres colores que aparecen al dividirla en dos parejas. En un conjunto infinito homogéneo, el color de dos parejas disjuntas solo depende de la disposición de sus cuatro elementos. Las tres disposiciones tienen color rojo. En efecto, numerando de 1 a 6 seis naturales crecientes de ese conjunto, cada fila da tres parejas que entre sí presentan siempre la misma disposición.

| Disposición | Primera pareja | Segunda | Tercera |
|---|---|---|---|
| Separadas | \((1,2)\) | \((3,4)\) | \((5,6)\) |
| Encajadas | \((1,6)\) | \((2,5)\) | \((3,4)\) |
| Cruzadas | \((1,4)\) | \((2,5)\) | \((3,6)\) |

Se aplica Ramsey otra vez, a las ternas \(i<j<k\), para fijar el color del par de vértices \((i,j),(i,k)\). También debe ser rojo, como se ve tomando tres vértices con la misma primera coordenada. Dividimos el conjunto infinito restante en conjuntos infinitos disjuntos \(I,J_0,J_1,\ldots\). Para el \(s\)-ésimo elemento \(i_s\) de \(I\), conservamos las parejas \((i_s,j)\) con \(j\in J_s\) y \(j>i_s\). La familia es roja y tiene tipo \(\omega^2\).

## 2. Exponentes aditivamente descomponibles a partir de 3

Recordemos la reducción de [Galvin y Larson, *Pinning countable ordinals*](https://doi.org/10.4064/fm-82-4-357-361). Para el caso que nos interesa basta construir una aplicación de \(\omega^\beta\) en \(\omega^3\) que envíe todo subconjunto de tipo completo en un subconjunto de tipo \(\omega^3\). La aplicación no necesita preservar el orden.

### La coloración de las ternas

Representamos \(\omega^3\) por las ternas estrictamente crecientes de naturales en orden lexicográfico. Para dos ternas \(a<b\), el par es azul exactamente cuando
\[
                 a_1<a_2<b_1<a_3<b_2<b_3 .
\]
No puede haber un triángulo azul \(a<b<c\), pues se tendría
\(a_3<b_2<c_1<a_3\). En todo conjunto de tipo \(\omega^3\) hay infinitos valores de la primera coordenada con infinitos valores de la segunda que a su vez permiten infinitos valores de la tercera. En efecto, si solo hubiese finitas primeras coordenadas así, después de ellas cada sección tendría tipo menor que \(\omega^2\) y la suma de esas secciones tendría tipo a lo sumo \(\omega^2\). Las secciones iniciales, finitas en número, tampoco bastarían para completar \(\omega^3\).

Elegimos \(a_1,a_2,b_1,a_3,b_2,b_3\) en ese orden, siempre por encima de las elecciones anteriores y conservando las infinitas opciones necesarias para cada paso posterior. Esto da un par azul.

### La aplicación a \(\omega^3\)

Si \(\beta\ge3\) no es una potencia de \(\omega\), escribimos \(\beta=a+b\), donde \(b\) es el último término individual de la forma normal de Cantor, contando sus repeticiones. Entonces \(a\ge b>0\). El espacio de partida tiene bloques de tipo \(\omega^a\) indexados por \(\omega^b\), pues
\[
           \omega^\beta=\omega^a\cdot\omega^b .
\]
Usaremos como destino el producto lexicográfico de tres copias de los naturales, que tiene tipo \(\omega^3\). Siempre se puede pasar de él al modelo de las ternas crecientes por un isomorfismo de orden.

* Si \(b=1\), tenemos \(a\ge2\). La primera coordenada de la imagen es el índice de bloque. Dividimos cada bloque en una sucesión de orden \(\omega\) de intervalos de tipo menor que \(\omega^a\), posible por cofinalidad numerable. La segunda coordenada es el índice del intervalo y la tercera es una numeración inyectiva dentro de él. Un subconjunto de tipo \(\omega^{a+1}\) tiene infinitas secciones de tipo \(\omega^a\). De lo contrario, tras un segmento inicial de finitos bloques completos quedaría una sucesión de tipos menores que \(\omega^a\), cuya suma es a lo sumo \(\omega^a\). En cada sección de tipo \(\omega^a\) hay infinitos intervalos con infinitos puntos, pues una cola de intervalos que solo aporta cantidades finitas de puntos suma a lo sumo \(\omega<\omega^a\). Esto da tipo \(\omega^3\) en la imagen.
* Si \(b>1\), el término \(b\) es infinito. Partimos el orden de los índices \(\omega^b\) en intervalos sucesivos \(I_0,I_1,\ldots\), cada uno de tipo menor que \(\omega^b\). Las coordenadas de la imagen son el número del intervalo, una numeración inyectiva de los índices dentro de ese intervalo y una numeración inyectiva de los puntos del bloque. Si la imagen no tuviese tipo \(\omega^3\), salvo en finitos intervalos solo habría finitos bloques que aportasen infinitos puntos. En cada uno de esos intervalos ordinarios los bloques que solo aportan finitos puntos dan en conjunto tipo a lo sumo \(\omega\cdot\omega^b=\omega^b\le\omega^a\). Los demás bloques son finitos en número y cada uno aporta tipo a lo sumo \(\omega^a\). Por tanto el intervalo aporta tipo menor que \(\omega^{a+1}\). A partir del último intervalo excepcional la cola aporta, dejando fuera ese intervalo, tipo a lo sumo \(\omega^{a+1}<\omega^{a+b}\). El segmento inicial omitido también tiene tipo menor que \(\omega^{a+b}\), porque abarca menos de \(\omega^b\) bloques. La suma de dos tipos menores no llega a \(\omega^{a+b}\), lo que contradice el tipo completo.

Se usó que una unión finita de subconjuntos de tipos menores que \(\omega^u\) tiene tipo menor que \(\omega^u\), y que una suma de orden \(\omega\) de esos tipos tiene tipo a lo sumo \(\omega^u\). Una demostración está al final de la [sección 5 de la nota negativa](negativo.md).

Transportamos la coloración de las ternas por la aplicación anterior. Un triángulo azul daría un triángulo azul en su imagen y una copia roja completa daría un conjunto rojo de tipo \(\omega^3\). Ambas opciones son imposibles.

La [prueba formal de esta reducción](lean/Anclaje.lean) usa una variante en que las tres coordenadas \(f,g,h\) se eligen por separado. En vez de pasar a ternas crecientes, para \(x<y\) se pide
\[
             f(x)+g(x)<f(y)<h(x)<f(y)+g(y).
\]
Una primera coordenada no decreciente basta para recuperar el orden de los dos puntos. Las elecciones sucesivas son posibles porque se pueden obtener valores arbitrariamente grandes de \(f\), fijar uno de ellos con valores arbitrariamente grandes de \(g\) y fijar ambos manteniendo valores de \(h\) sin cota. La incompatibilidad de las tres desigualdades de un triángulo es inmediata.

## 3. Potencias de \(\omega\) en el exponente

Para los exponentes restantes ponemos \(\beta=\omega^\gamma\), de modo que \(\alpha=H(\gamma)\). Si \(\gamma=0\) ya se aplicó la sección 1. Para \(\gamma>0\) escribimos la forma normal de Cantor expandida
\[
              \gamma=\omega^{\xi_1}+\dots+\omega^{\xi_m},
              \qquad \xi_1\ge\cdots\ge\xi_m.
\]
[Schipperus, *Countable partition ordinals*](https://doi.org/10.1016/j.apal.2009.12.007) da la relación positiva para \(m=1,2\) y la negativa para \(m\ge4\). El exponente que en ese trabajo se denota por \(\beta\) es aquí \(\gamma\). Para el lado negativo también se puede usar la [sección 12 de la nota negativa](negativo.md). Queda así el problema de decidir el signo para \(m=3\).

## 4. Un lema de normalización para las demostraciones positivas

Si \(\tau=\omega^u\) es numerable, entonces
\[
                        \tau\cdot\tau\longrightarrow(\tau,3)^2.
\]
Basta la siguiente prueba, que también está [verificada en Lean](lean/Normalizacion.lean). Supongamos que no hay triángulo azul. Distribuimos los vértices en \(\tau\) bloques de tipo \(\tau\), ordenados sucesivamente. Los vecinos azules de un punto forman un conjunto rojo. Por tanto, si en cualquier bloque uno de esos conjuntos ya contiene una copia de \(\tau\), terminamos.

En otro caso se puede escoger un punto de cada bloque que forme parejas rojas con los anteriores. Aquí es importante elegir **según una enumeración por naturales** de los índices, que puede ser distinta del orden de los bloques. En cada paso solo se han elegido finitos puntos. Sus vecindades azules en el bloque nuevo son una unión finita de conjuntos de tipo menor que \(\tau\), que no agota el bloque por la propiedad de las potencias de \(\omega\) de la sección 2. Al devolver los elegidos al orden de sus bloques se obtiene la copia roja.

Sea ahora \(H(\theta)\) numerable y supongamos que se desea un bloque rojo de tipo \(\omega^{u_j}\) por cada \(j<\omega\), donde \(u_j<\omega^\theta\). Se reservan en sucesión intervalos de tipos \(\omega^{u_j+u_j}\). Cada exponente \(u_j+u_j\) es menor que \(\omega^\theta\). Cada suma parcial cabe en \(H(\theta)\) y la suma de orden \(\omega\) es a lo sumo \(H(\theta)\). Aplicar el lema dentro de cada intervalo da las copias rojas requeridas. Los colores entre bloques se heredan de la coloración original.

## Formulación para un ordinal numerable arbitrario

Para clasificar directamente los ordinales numerables \(\alpha\) con \(\alpha\to(\alpha,3)^2\), basta considerar las potencias de \(\omega\) y el ordinal cero. Si \(\alpha>0\) no es una potencia de \(\omega\), su forma normal de Cantor permite escribirlo como suma de dos ordinales estrictamente menores que él. Coloreamos de rojo cada intervalo correspondiente a un sumando y de azul las parejas entre los dos intervalos. El grafo azul es bipartito y toda copia roja queda en un solo intervalo. El cero cumple la relación por la copia vacía.

Esta es la formulación de la cuestión que recoge J. A. Larson en [*Infinite combinatorics*, p. 150 de su PDF](https://people.clas.ufl.edu/jal/files/jal30g.pdf#page=150). El [argumento de los dos intervalos](lean/OrdenTotal.lean) y su traducción a grafos también se han verificado en Lean.
