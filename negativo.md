# Una coloración para una familia de exponentes con tres sumandos

**Borrador de investigación, sin arbitraje externo.** La conclusión para los tres sumandos se ha comprobado en Lean en el teorema [negativo_tres](lean/Negativo.lean). La [guía de comprobación](lean/README.md) explica la formulación exacta y cómo reconstruir la prueba. La sección 12 es una comprobación adicional para un resultado anterior y se distingue del enunciado formal principal.

## 1. Enunciado

Para todo ordinal numerable \(\delta\) escribimos
\[
 H(\delta)=\omega^{\omega^\delta}.
\]
Sea
\[
 \gamma=\lambda+\mu+\nu,\qquad
 \lambda=\omega^\xi,\quad \mu=\omega^\eta,\quad \nu=\omega^\zeta,
 \qquad \xi\ge\eta\ge\zeta.
\]

**Proposición.** Si \(0<\xi<\omega^\xi\), entonces
\[
                         H(\gamma)\not\to(H(\gamma),3)^2.
\]
En particular, se obtiene una coloración para \(\gamma=\omega+2\). El argumento admite \(\eta=0\) y \(\zeta=0\). No se obtiene una conclusión de esta proposición si \(\xi=0\) o si \(\xi\) es un punto fijo de \(\rho\mapsto\omega^\rho\).

Las secciones 9 y 10 demuestran la misma conclusión si \(0<\eta<\omega^\eta\) o \(0<\zeta<\omega^\zeta\), incluso cuando \(\xi=\omega^\xi\).

La estrategia sigue la idea de usar un patrón de entrelazado de [Schipperus](https://doi.org/10.1016/j.apal.2009.12.007). Los datos adicionales son desigualdades de alturas **dentro** del primer sumando. Para obtener el patrón en todo subconjunto de tipo completo, se usan familias de prefijos con elecciones ilimitadas y una estimación de su tipo de orden. Esta estimación se demuestra aquí. No se necesita la afirmación sobre libertad de secuencias de un modelo externo.

## 2. El orden que vamos a colorear

Para cada límite no nulo \(\delta\le\gamma\) fijamos una sucesión no decreciente \(\delta[m]\), \(m\ge 1\), cofinal en \(\delta\). Dentro de los intervalos \((\theta,\theta+\kappa]\) con
\[
 (\theta,\kappa)=(0,\lambda),\quad(\lambda,\mu),\quad
 (\lambda+\mu,\nu)
\]
se toma \((\theta+\rho)[m]=\theta+\rho[m]\) para \(\rho\) límite, con una sucesión cofinal en \(\rho\). Esto asegura que los descensos desde un intervalo no salten por encima de su extremo inferior. El parámetro \(\rho\) es único por el crecimiento estricto de la suma en el argumento derecho.

Construimos familias \(C_\delta\) de palabras finitas, estrictamente crecientes, de enteros positivos. Se permite fijar una cota inferior antes de empezar y cada entero elegido debe superar todos los anteriores y esa cota. Cada palabra se lee en preorden como un árbol plano con un entero por nodo. La etiqueta ordinal del nodo es la de la tarea que se abre allí.

* En \(C_0\) se escribe un entero y se termina.
* En \(C_{\rho+1}\) se escribe un entero \(m\) y se escriben a continuación \(m\) palabras de \(C_\rho\), en orden.
* En \(C_\delta\) para \(\delta\) límite se escribe \(m\) y luego una palabra de \(C_{\delta[m]}\).

Las etiquetas ordinales disminuyen estrictamente a lo largo de cada rama del árbol plano. El código se analiza de manera única y ninguna palabra completa es prefijo propio de otra de la misma familia. Tampoco hay una sucesión infinita de enteros con todos sus prefijos prolongables. En efecto, en el bosque de tareas pendientes sumamos, en orden decreciente, un término \(\omega^\rho\) por cada tarea de etiqueta \(\rho\). Cada entero reemplaza uno de esos términos por una suma finita de términos menores, o lo suprime.

El orden lexicográfico de \(C_\delta\) tiene tipo \(H(\delta)\) para cualquier cota inicial. Esto se prueba por inducción. Para cero hay infinitas posibilidades. En el sucesor el bloque con primera entrada \(m\) tiene tipo \(H(\rho)^m\), por el análisis único y la independencia del tipo de orden respecto de la cota. La suma de esos tipos sobre los \(m\) permitidos es \(H(\rho+1)\). En un límite se suman tipos \(H(\delta[m])\) no decrecientes y cofinales en \(H(\delta)\).

### Altura de una separación

Un corte se sitúa **antes** de una coordenada. Las bandas 1, 2 y 3 corresponden a las etiquetas ordinales en
\[
 [0,\lambda],\qquad (\lambda,\lambda+\mu],\qquad
 (\lambda+\mu,\gamma].
\]
Además del número de banda guardamos una prioridad dentro de la palabra. Si la palabra tiene longitud \(N\), el nodo de índice \(j\) en el recorrido en preorden, numerando desde cero, tiene prioridad \(N-j\). Un ancestro propio tiene mayor prioridad que cualquier descendiente. En subárboles disjuntos tienen mayor prioridad los nodos del subárbol que está a la izquierda.

Asociamos a cada coordenada de la palabra un valor, que consiste en la banda y la prioridad, en orden lexicográfico.

* Provisionalmente, a la coordenada de índice \(j\) le damos el valor \((1,N-j)\).
* Cuando dos hijos consecutivos de un nodo se separan, en la última coordenada del primer hijo ponemos la banda y la prioridad del **padre**. Son las fronteras entre hijos, en el orden de lectura del árbol. Una coordenada no puede ser frontera de dos de estos pares. En efecto, si una subpalabra termina en una frontera de su padre, ya no hay otra subpalabra dentro de ella a la que dar paso allí.

La primera y la última coordenada de la palabra completa se reservarán para los tramos libres. En el cálculo interno de los subárboles no se hace esta reserva. Para dos cortes en \(s<t\), la altura \(d(s,t)\) es el máximo de los valores en las coordenadas \(s,s+1,\ldots,t-1\). En particular, para tres cortes se cumple
\[
 d(s,u)=\max\{d(s,t),d(t,u)\}\qquad(s<t<u).
 \tag{1}
\]
Esta identidad se sigue de la unión de intervalos. Si los cortes están dentro de hijos distintos de un mismo nodo, se atraviesa al menos una de sus fronteras. Los demás valores del intervalo pertenecen a ese nodo o a descendientes suyos, con banda a lo sumo igual y prioridad a lo sumo igual. Por tanto la separación es exactamente el valor del nodo. Si los cortes están en un mismo hijo, el intervalo no contiene la frontera que sigue al hijo.

En la palabra completa sustituimos el primer y el último valor por el valor libre \((4,N)\). Las separaciones entre dos cortes que se usan en la coloración no se modifican, pues el primer corte viene después de un prefijo no vacío y el último está situado a más tardar antes de la última coordenada. El valor libre sirve para describir los máximos de los tramos inicial y final.

## 3. La coloración

Trabajamos en \(C_\gamma\). Dos palabras \(U<V\) solo pueden formar un par azul si sus conjuntos de enteros son disjuntos. Leemos la unión en orden numérico, conservando el nombre de la palabra de procedencia de cada entero. Dividimos en tramos maximales del mismo nombre. Pedimos que la lista de tramos sea
\[
 U_0,V_0,U_1,V_1,\ldots,U_9,V_9,U_{10}.
\]
Marcamos en cada palabra el comienzo de cada tramo suyo salvo el inicial. En \(U\) resultan diez cortes y en \(V\) nueve. Denotamos por \(x_1,\ldots,x_9\) y \(y_1,\ldots,y_8\) las alturas entre sus cortes consecutivos, respectivamente. Pedimos que sus **bandas**, en ese orden, sean
\[
 X=111232111,\qquad Y=21111112.
 \tag{2}
\]
Finalmente pedimos estas cuatro cadenas de desigualdades entre las prioridades, todas en la banda 1,
\[
 \begin{array}{ll}
 x_3>x_1>x_2, & x_7>x_9>x_8,\\
 y_4>y_3>y_2, & y_5>y_6>y_7.
 \end{array}
 \tag{3}
\]
Un par es azul si y solo si satisface todos esos requisitos. Los demás pares son rojos.

## 4. Exclusión de triángulos

Si \(A<B<C\) forman un triángulo azul, los tres conjuntos de enteros son disjuntos. El orden numérico de sus primeras entradas es \(A,B,C\), y el de las últimas es \(C,B,A\). Esto se deduce de la lectura exigida a cada par. En la unión de los tres conjuntos agrupamos de nuevo los enteros consecutivos de igual procedencia en tramos maximales.

Al acabar un tramo global de un vértice que vuelve a aparecer, se obtiene un corte justo antes de su siguiente tramo. El corte se ve en el par con otro vértice si y solo si ese otro tiene algún entero entre los dos tramos. Se ve en uno o en ambos pares. La última aparición de un vértice es su terminación, sin corte.

### Orden de los turnos

En todo momento se ordenan los vértices que quedan por la posición de su siguiente tramo. Si el orden es \(a,b,c\), al acabar un tramo no terminal de \(a\) hay dos opciones. Aparece otra vez después de \(b\) y antes de \(c\), lo que da un corte simple para \(b\) y orden \(b,a,c\). O aparece después de los dos, lo que da un corte doble y orden \(b,c,a\). Al terminar, se elimina al primero. Con dos vértices queda una sola opción de corte. La lectura comienza en \(A,B,C\).

En la proyección a un par, los cortes alternan desde el menor. La primera aparición de un corte de cada vértice en ese par no cierra ninguna separación. La lista completa de bandas de las separaciones que se cierran, una vez omitidos esos dos primeros cortes, es
\[
        x_1 y_1 x_2 y_2\cdots x_8 y_8 x_9
        \quad\longmapsto\quad 12111121312111121 .
\]
Así hay 19 cortes en cada par. El final del mayor en el par solo se admite una vez que los 19 cortes se han leído.

### Requisitos impuestos por un entrelazado

Cada vértice tiene dos vistas de su lista de cortes globales. En una vista, el intervalo entre dos de sus cortes consecutivos cubre uno o más huecos globales del mismo vértice. Por (1) la altura exigida es el máximo de las alturas de esos huecos. En cada hueco global, cada una de las dos vistas impone su separación pendiente como cota superior, salvo al principio y al final de su lista, donde no hay cota.

Para una separación \(i\) de la primera vista miramos todas las cotas de la otra vista con las que estuvo en contacto. Si alguna es libre o de banda mayor, no extraemos ningún requisito para \(i\). Si todas son de banda menor, la lectura es imposible por (1). En el caso restante, llamamos \(N(i)\) al conjunto de cotas en contacto de la misma banda. Necesariamente
\[
                    i\ \le\ \max N(i)
 \tag{4}
\]
en los valores de la palabra. La misma regla vale al intercambiar las vistas. Una separación pendiente conserva todos sus contactos hasta que se cierra.

El [programa de enumeración](verificacion/patron.py) recorre los dos cambios de orden, el cambio único cuando quedan dos vértices y las terminaciones. Tras la prueba de bandas quedan 288 lecturas. Para cada una encuentra dos separaciones \(i,j\) de vistas opuestas en un mismo vértice. La tabla da la primera contradicción que selecciona el programa. En cada fila \(i,N(j)\) son de la misma vista y \(j,N(i)\) de la otra.

| \(i\) | \(N(j)\) | \(j\) | \(N(i)\) | Lecturas |
|---|---|---|---|---:|
| \(x_1\) | \(x_2\) | \(x_3\) | \(x_1\) | 40 |
| \(x_9\) | \(x_8\) | \(x_7\) | \(x_9\) | 40 |
| \(y_3\) | \(y_2\) | \(x_7\) | \(x_9\) | 32 |
| \(y_4\) | \(y_3\) | \(x_7\) | \(x_9\) | 72 |
| \(y_5\) | \(y_6\) | \(x_3\) | \(x_1\) | 72 |
| \(y_5\) | \(y_7\) | \(x_3\) | \(x_1\) | 32 |

En todas las filas, (3) da \(i>\max N(j)\) y \(j>\max N(i)\). Por (4) se tendría
\[
              i\le\max N(i)<j\le\max N(j)<i,
\]
lo cual es imposible. En las dos primeras filas los dos símbolos \(x_1\), respectivamente \(x_9\), pertenecen a vistas distintas. La prueba solo compara alturas dentro de una vista mediante (3). Los pasos entre vistas provienen de (4).

El código usa la biblioteca estándar de Python y se puede ejecutar, desde la carpeta de esta nota, con

~~~sh
python3 verificacion/patron.py
~~~

La enumeración no pone límite a la longitud de las palabras ordinales. Sus estados se refieren a los 19 cortes prescritos en cada par de un supuesto triángulo.

### Verificación independiente

Se puede prescindir de la enumeración por turnos para la contradicción. [La prueba por intervalos de tiempo](lean/cronologia.md) establece condiciones necesarias para un triángulo directamente a partir de las últimas coordenadas de los tramos. Los [teoremas comprobados en Lean](lean/Triangulos.lean) excluyen esas condiciones para este patrón y los de las secciones 9 y 10.

## 5. Elecciones sucesivas de coordenadas

Fijemos una familia de palabras \(S\) y un requisito sobre \(r\) posiciones en una palabra. Diremos que \(S\) *realiza* ese requisito si existe el siguiente sistema de elecciones.

* Se fija primero un prefijo, posiblemente vacío.
* Para el siguiente corte se dispone de un conjunto infinito de opciones para la coordenada inmediatamente posterior al corte. Tras elegir una opción se añade esa coordenada y se fija una continuación finita, posiblemente vacía, que lleva al corte siguiente o al final.
* Después de cada elección se repite la regla con las elecciones que queden. Todas las hojas del sistema dan palabras de \(S\) y satisfacen el requisito en los \(r\) cortes indicados.

Las opciones y las continuaciones pueden depender de las anteriores. En particular la siguiente coordenada puede superar cualquier umbral natural fijado tras las elecciones previas. Si se conservan solo algunos de los \(r\) cortes por sus índices, se sigue disponiendo de un sistema de elecciones. Basta fijar cualquier opción legal en los pasos omitidos.

Usaremos tres propiedades elementales. Podemos anteponer un prefijo fijo. Podemos agregar una continuación cualquiera, incluso distinta para cada palabra final, siempre que se conserve la interpretación de los cortes. Y en un producto lexicográfico de códigos con análisis único podemos concatenar dos sistemas. En efecto, si la proyección a la primera parte realiza el primer requisito y la fibra de cada una de sus palabras realiza el segundo, se añade al final de cada primera palabra el prefijo del segundo sistema y se prosigue con sus elecciones. En la aplicación a subárboles, los índices de los nodos de un subárbol ya terminado no cambian al añadir los siguientes. Las prioridades internas aumentan todas en la misma cantidad y se conservan las comparaciones. Las separaciones internas no usan la frontera que sigue al subárbol.

Usaremos también la siguiente cota en productos finitos. Si para cada prefijo de \(i-1\) factores el conjunto de posibles factores en el lugar \(i\) tiene tipo a lo sumo \(\omega^{a_i}\), el tipo de la familia entera es a lo sumo
\[
                         \omega^{a_m+\cdots+a_1}.
 \tag{5}
\]
Se suman las cotas de las fibras finales en orden lexicográfico, comenzando por el último factor. Esto admite restricciones que dependan del prefijo.

Recordemos que un conjunto bien ordenado de tipo \(\omega^\sigma\) no es unión finita de subconjuntos de tipo menor. Por ejemplo, se deduce por inducción sobre \(\sigma\). En el sucesor se usa una sucesión de bloques del tipo anterior y una clase que cubre ese tipo en infinitos bloques. En el límite numerable se toman bloques de tipos cofinales y se hace lo mismo. Por tanto una unión finita de clases de tipo menor que \(\omega^\sigma\) tiene tipo menor que \(\omega^\sigma\), aunque estén intercaladas. Una suma en sucesión de orden \(\omega\) de tipos menores que \(\omega^\sigma\) tiene tipo a lo sumo \(\omega^\sigma\), por sus sumas parciales.

## 6. Bifurcaciones en el primer sumando

Para \(\delta\le\lambda\) definimos requisitos \(P_j\) para posiciones en \(C_\delta\). \(P_0\) es una coordenada cualquiera. \(P_{j+1}\) exige dos grupos sucesivos con \(P_j\), cada uno dentro de un hijo distinto de un mismo nodo de etiqueta sucesora. El nodo puede estar en cualquier parte del árbol. Los dos hijos no tienen que ser consecutivos. Es un requisito sobre las posiciones en cada palabra obtenida, y se permiten distintos testigos según las elecciones anteriores.

**Lema 1.** Si las subfamilias que no realizan \(P_j\) en todos los \(C_\delta\), \(\delta\le\lambda\), tienen tipo a lo sumo \(\omega^A\), con \(A>0\), entonces las que no realizan \(P_{j+1}\) en \(C_\delta\) tienen tipo a lo sumo
\[
                \omega^{E_\delta},
       \qquad E_\delta=A\cdot\omega\cdot(1+\delta).
\]

**Demostración.** Inducimos sobre \(\delta\), para todas las cotas inferiores de las coordenadas. En cero es inmediato. En un límite se fija el primer entero, se aplica la hipótesis de inducción y se suma sobre los enteros posibles. Los exponentes obtenidos son estrictamente menores que \(E_\delta\).

Para el sucesor \(\delta+1\), fijemos la primera coordenada \(m\). Quedan \(m\) palabras de \(C_\delta\). Para cada prefijo de factores completos que admite prolongación, anotamos 1 si en los factores restantes se puede realizar \(P_j\) dentro de uno de ellos, y 0 en caso contrario. Se considera el sistema de elecciones dentro de la fibra del prefijo. El indicador no puede aumentar al fijar el factor siguiente y es cero al final.

Dividimos las palabras del bloque en las finitas clases dadas por la secuencia de indicadores. En una clase y con un prefijo fijo, si el indicador no cambia, la proyección al siguiente factor no realiza \(P_j\). Cuando el indicador era cero, esto se deduce directamente. Cuando era uno, de lo contrario podríamos realizar \(P_j\) en ese factor y concatenar con otro \(P_j\) en los factores siguientes, usando para cada valor elegido la fibra original. Se obtendría \(P_{j+1}\) en la raíz, en contra de la hipótesis. Si el indicador baja, la proyección en todo caso no realiza \(P_{j+1}\), pues podríamos completar sus palabras de forma arbitraria y realizarlo dentro de ese único hijo.

Por (5), cada clase tiene tipo a lo sumo \(\omega^{E_\delta+A\cdot m}\). En efecto, hay como máximo una bajada y los términos \(A\) que precedan a \(E_\delta\) en la suma son absorbidos por su factor inicial \(A\cdot\omega\). Como
\[
 E_\delta+A\cdot m<E_\delta+A\cdot\omega=E_{\delta+1},
\]
la unión finita dentro del bloque sigue siendo menor que \(\omega^{E_{\delta+1}}\). La suma sobre \(m\) prueba el lema. \(\square\)

Una familia que no realiza \(P_0\) es finita. Si fuese infinita, su árbol de prefijos tendría un nodo con infinitas continuaciones inmediatas, pues no tiene ramas infinitas. Esas continuaciones realizan \(P_0\). Así podemos empezar el lema con \(A=1\). Cuatro aplicaciones, usando \(1+\lambda=\lambda\), dan para toda familia de \(C_\lambda\) que no realiza \(P_4\) la cota
\[
           \omega^{R},\qquad
           R=(\omega\cdot\lambda)^4
             =\omega^{(1+\xi)\cdot4}<\omega^\lambda .
 \tag{6}
\]
La última desigualdad usa \(0<\xi<\lambda=\omega^\xi\) y que \(\lambda\) es aditivamente indescomponible. En particular se obtiene una pérdida uniforme en el exponente. Esta es la parte de la demostración que no se extiende automáticamente a un punto fijo.

## 7. Separar grupos en un sumando superior

Sea \(\theta>0\) el comienzo de uno de los dos intervalos superiores y sea \(\kappa\) su longitud, es decir, \((\theta,\kappa)=(\lambda,\mu)\) o \((\lambda+\mu,\nu)\). Llamamos *bloques de base* de una palabra de \(C_{\theta+\delta}\), \(0\le\delta\le\kappa\), a los subárboles cuyas raíces tienen etiqueta \(\theta\). Están ordenados y son disjuntos. Cada camino pasa por uno por la elección de las sucesiones cofinales.

Supongamos que \(P\) es un requisito en \(C_\theta\) y que toda subfamilia que no lo realiza tiene tipo a lo sumo \(\omega^R\), donde
\[
                  0<R<N=\omega^\theta .
\]
Denotemos por \(P^{[k]}\) el requisito de realizar \(k\) grupos sucesivos con \(P\) en \(k\) bloques de base distintos. Para \(k=0\) basta que la familia sea no vacía.

**Lema 2.** Si una familia de \(C_{\theta+\delta}\) no realiza \(P^{[k]}\), \(k\ge1\), tiene tipo a lo sumo
\[
 \omega^{N\cdot(k-1)+F_\delta},
 \qquad F_\delta=R\cdot\omega^\delta .
 \tag{7}
\]

**Demostración.** Para el mayor exponente \(\sigma\) de la forma normal de Cantor de \(R\) tenemos \(\sigma<\theta\) y
\[
 \sigma+\kappa\le\theta .
\]
En efecto, en \(\theta\) el último sumando es aditivamente indescomponible y al menos \(\kappa\). Si \(\sigma\) ya pertenece a ese sumando final, se usa la indescomponibilidad de este, permitiendo la igualdad cuando se añade todo el sumando. Si \(\sigma\) es anterior, basta la monotonía de la suma en su argumento izquierdo. De ahí
\(F_\kappa=\omega^{\sigma+\kappa}\le N\) y \(F_\delta<N\) para \(\delta<\kappa\).

Inducimos en \(\delta\) simultáneamente para todos los \(k\). Para \(\delta=0\), hay un solo bloque de base. Si \(k=1\) se aplica la hipótesis sobre \(P\). Si \(k\ge2\) basta el tipo total \(\omega^N\). En un límite se procede como en el lema 1, por crecimiento estricto de \(F_\delta\).

En el sucesor \(\delta+1\), fijemos \(m\) y consideremos los \(m\) factores de \(C_{\theta+\delta}\). En cada prefijo completo de factores que tiene prolongación anotamos el mayor \(d\) para el cual la fibra restante realiza \(d\) grupos con \(P\) en bloques de base distintos. Siempre \(0\le d\le k-1\), pues de otro modo bastaría anteponer el prefijo. El valor no aumenta y termina en cero.

Partimos de nuevo según la secuencia finita de valores de \(d\). Si el siguiente factor reduce \(d\) a \(d-t\), la proyección a ese factor en la clase, con el prefijo anterior fijo, no puede realizar \(P^{[t+1]}\). Si lo hiciese se podría concatenar con \(d-t\) grupos en la fibra original de cada elección de ese factor, obteniendo \(d+1\) grupos. Por la hipótesis de inducción la proyección tiene tipo a lo sumo \(\omega^{N\cdot t+F_\delta}\).

Los descensos \(t\) suman a lo sumo \(k-1\). En la suma de exponentes de (5), cada término no nulo \(N\cdot t\) absorbe toda suma finita previa de \(F_\delta\), porque \(F_\delta<N\) y \(N\) es aditivamente indescomponible. La cota para el exponente de cada clase es, por tanto,
\[
 N\cdot(k-1)+F_\delta\cdot m
      <N\cdot(k-1)+F_\delta\cdot\omega
      =N\cdot(k-1)+F_{\delta+1}.
\]
La unión finita de las clases y la suma de los bloques prueban (7). \(\square\)

En particular, al llegar a \(\delta=\kappa\) la familia que no realiza \(P^{[k]}\) tiene tipo a lo sumo \(\omega^{N\cdot k}\), estrictamente menor que \(H(\theta+\kappa)\). La cota \(N\cdot k\) del exponente permite volver a aplicar el lema en el sumando siguiente.

## 8. El patrón aparece en toda copia completa

Sea \(S\subseteq C_\gamma\) de tipo \(H(\gamma)\). Aplicamos el lema 2 primero con \(\theta=\lambda\), \(\kappa=\mu\), \(P=P_4\), \(k=3\), usando (6). La segunda aplicación usa \(\theta=\lambda+\mu\), \(\kappa=\nu\), el requisito anterior de tres grupos y \(k=2\). Resulta que \(S\) realiza un sistema con dos grupos superiores, cada uno con tres bloques de \(C_\lambda\) y en cada uno de estos el patrón binario \(P_4\).

Los 16 cortes de \(P_4\) permiten extraer cualquier forma binaria plana de altura a lo sumo cuatro. Basta encajar los dos subárboles en las dos mitades, por inducción, y para una hoja tomar un solo corte. En cada bifurcación, la altura entre cortes de mitades distintas es estrictamente mayor que las alturas internas de cualquiera de ellas. Solo se necesitan las comparaciones entre ancestros y descendientes.

* Para \(X\), en el primer grupo superior tomamos cuatro cortes de un bloque de \(C_\lambda\) y uno de otro posterior. En el segundo grupo hacemos lo inverso. Para los cuatro primeros usamos la forma \(((1,(2,3)),4)\), y para los cuatro últimos su reflejo \((1,((2,3),4))\), numerándolos localmente. Dan las dos cadenas de \(X\) en (3).
* Para \(Y\) usamos un solo grupo superior y tomamos \(1,7,1\) cortes en sus tres bloques. En los siete cortes centrales usamos la forma
\[
           \bigl(((1,2),3),\ (4,(5,(6,7)))\bigr).
\]
La separación entre 3 y 4 domina todas las demás. A la izquierda crecen las separaciones hasta llegar a ella y a la derecha decrecen. Se cumplen las dos cadenas de \(Y\).

Como los grupos de base distintos se separan en la banda inmediatamente superior o más arriba, según el grupo superior que los contiene, las bandas son exactamente (2). Cada primera posición elegida está precedida al menos por la coordenada de la raíz del árbol completo.

Tomemos el sistema para \(X\) y fijemos el prefijo no vacío anterior a su primer corte. Sea \(D\) el máximo de ese prefijo. La subfamilia de \(S\) con primera coordenada mayor que \(D\) sigue teniendo tipo \(H(\gamma)\). Solo se han descartado finitos bloques iniciales, cada uno de tipo estrictamente menor, y \(H(\gamma)\) es aditivamente indescomponible. En esa subfamilia tomamos el sistema para \(Y\) y fijamos el prefijo anterior a su primer corte.

Tenemos ya los tramos \(U_0,V_0\). Elegimos ahora la coordenada siguiente del sistema para \(X\) por encima de todo lo escrito, y añadimos la continuación hasta su segundo corte. Luego hacemos lo mismo en el otro sistema. Alternamos así y completamos con el último tramo del primero. Cada conjunto de opciones es infinito y cada continuación es creciente. Los tramos de las dos palabras son disjuntos y están en el orden requerido. Las palabras pertenecen a \(S\) y forman un par azul.

Por la sección 4 no hay triángulo azul. Acabamos de probar que tampoco hay un subconjunto rojo de tipo \(H(\gamma)\). Esto demuestra la proposición. La exclusión del triángulo se puede comprobar tanto mediante la enumeración de la sección 4 como mediante los términos de prueba de Lean. \(\square\)

## 9. Una variante para el segundo sumando

Hay una segunda coloración que da
\[
              H(\gamma)\not\to(H(\gamma),3)^2
               \quad\text{si}\quad 0<\eta<\omega^\eta,
 \tag{8}
\]
sin imponer la desigualdad estricta \(\xi<\omega^\xi\). Así se incluyen casos en que el primer exponente es un punto fijo.

**El patrón.** Mantenemos la regla de alturas de la sección 2. Pedimos nueve cortes en el menor y ocho en el mayor, con tramos alternados desde el menor hasta el menor, y
\[
 X=11233211,\qquad Y=2212122,\qquad
 y_4>y_2>y_1,\qquad y_4>y_6>y_7 .
\]
Las dos desigualdades corresponden a separaciones de la banda 2. Se mantiene la exigencia de disjunción de los enteros. Esta regla por sí sola define los pares azules de la segunda coloración, independientemente de la de la sección 3.

La misma enumeración de la sección 4, con 17 cortes por par, deja 280 lecturas antes de usar las desigualdades internas. Las contradicciones certificadas son las siguientes.

| \(i\) | \(N(j)\) | \(j\) | \(N(i)\) | Lecturas |
|---|---|---|---|---:|
| \(y_2\) | \(y_1\) | \(y_6\) | \(y_7\) | 80 |
| \(y_4\) | \(y_1,y_2\) | \(y_6\) | \(y_7\) | 60 |
| \(y_4\) | \(y_6,y_7\) | \(y_2\) | \(y_1\) | 60 |
| \(y_6\) | \(y_7\) | \(y_2\) | \(y_1\) | 80 |

De nuevo (4) es imposible en cada fila. El [mismo programa](verificacion/patron.py) comprueba las dos tablas.

**Elecciones en el bloque inferior.** En una familia de palabras sin prefijos propios entre palabras completas y cuyo árbol de prefijos no tiene ramas infinitas, si el tipo es al menos \(\omega^l\) se pueden hacer \(l\) cortes sin restricciones adicionales. Se consideran las continuaciones de cada prefijo en su orden lexicográfico. Se demuestra por inducción en \(l\), empezando con una familia no vacía cuando \(l=0\).

Para \(l>0\), si infinitos hijos del prefijo actual tienen continuaciones de tipo al menos \(\omega^{l-1}\), la primera elección se hace entre esos hijos y se usa la inducción en cada uno. Si solo hay finitos hijos así, los demás aportan en conjunto tipo a lo sumo \(\omega^{l-1}\), por la cota de sumas de la sección 5. Alguno de los hijos excepcionales tiene que conservar tipo al menos \(\omega^l\), por la propiedad de las uniones finitas. Se fija ese hijo sin gastar un corte y se repite el argumento. No se puede descender indefinidamente en el árbol de prefijos. Esta prueba se verifica en [Elecciones.lean](lean/Elecciones.lean).

En particular, para \(C_\lambda\) la ausencia de tres cortes da tipo menor que \(\omega^3\), con \(3<N=\omega^\lambda\), pues \(\eta>0\). Llamemos \(Q_0\) al requisito de tres cortes en un mismo bloque de \(C_\lambda\) dentro de \(C_{\lambda+\delta}\), con \(\delta\le\mu\). Por el lema 2 para \(k=1\), con \(R=3\), la ausencia de \(Q_0\) da uniformemente tipo a lo sumo \(\omega^N\).

**Bifurcaciones en el bloque intermedio.** Definimos \(Q_{j+1}\) usando dos grupos con \(Q_j\) en hijos distintos de un nodo de etiqueta sucesora estrictamente superior a \(\lambda\). El lema 1 se aplica, con la inducción sobre \(\delta\) en \(C_{\lambda+\delta}\). Al comenzar, \(\delta=0\) da tipo total \(\omega^N\), dentro de la cota del lema porque ahora \(A\ge N\). En el paso de sucesor se usan exactamente el mismo indicador y las mismas dos cotas, y en los límites no se salta por debajo de \(\lambda\). Tras tres aplicaciones, una familia de \(C_{\lambda+\mu}\) que no realice \(Q_3\) tiene tipo a lo sumo \(\omega^{R'}\), con
\[
             R'=N\cdot(\omega\cdot\mu)^3
                =\omega^{\lambda+(1+\eta)\cdot3}
                <\omega^{\lambda+\mu}.
\]
El lema 2, aplicado ahora al último sumando con \(k=3\), da en toda familia de tipo completo tres grupos superiores con \(Q_3\) en cada uno.

Para \(X\) usamos los tres grupos. Del primero tomamos tres cortes en un bloque inferior y uno en otro. Del segundo tomamos un solo corte. Del tercero tomamos uno en un bloque y tres en otro. Para \(Y\) basta un grupo superior. Dentro de él escogemos seis bloques inferiores en la forma binaria
\[
                   (((1,2),3),(4,(5,6))).
\]
Se encaja en las tres bifurcaciones de \(Q_3\). Tomamos respectivamente \(1,1,2,2,1,1\) cortes de esos bloques. La raíz de la forma separa en \(y_4\), y en los dos lados se obtienen las desigualdades exigidas. El mismo procedimiento de elegir los dos prefijos y alternar las extensiones, explicado en la sección 8, construye un par azul en cada conjunto de tipo completo. Esto prueba (8). \(\square\)

## 10. Una variante para el último sumando

Una tercera coloración da
\[
               H(\gamma)\not\to(H(\gamma),3)^2
               \quad\text{si}\quad 0<\zeta<\omega^\zeta.
 \tag{9}
\]
En esta variante importa también el orden entre bifurcaciones incomparables. La prioridad de la sección 2 garantiza que, entre dos subárboles disjuntos, todos los nodos del primero tienen mayor prioridad que todos los del segundo. Cada palabra recibe sus prioridades independientemente del compañero de cada par.

Pedimos ahora dieciséis cortes en la palabra menor y quince en la mayor. Siguen exigiéndose disjunción de los enteros y alternancia de los tramos desde el menor hasta el menor. Las bandas y las prioridades superiores requeridas son
\[
\begin{array}{ll}
 X=113133211233311, & x_5>x_3>x_6>x_{13}>x_{12}>x_{11},\\
 Y=12222233212121, & y_8>y_7 .
\end{array}
\tag{10}
\]
Las desigualdades se refieren solo a la banda 3, y no comparan datos de palabras distintas. Como en el caso anterior, se usa esta regla sola para definir los pares azules.

### Exclusión del triángulo

En esta banda también basta comparar dos desigualdades de la forma (4). El [programa para los cuatro patrones](english/check_patterns.py) conserva el orden de los turnos, la posición en cada una de las tres listas y los contactos de las separaciones pendientes. Una cota libre o de banda superior basta para suspender el control de prioridad en esa separación. Si todos los contactos eran de bandas menores, se descarta la lectura. En otro caso, al cerrar una separación de la banda 3 se guarda (4) y se la compara con las desigualdades ya guardadas de la otra vista del mismo vértice.

Se descarta una rama cuando \(i>\max N(j)\) y \(j>\max N(i)\). Por ejemplo, \(x_3\le y_7\) e \(y_8\le x_6\) contradicen (10). Al sumar las cantidades de continuaciones de los dos movimientos posibles se cuentan \(6\,780\,032\) lecturas con las bandas solas, hasta que \(C\) pueda terminar. La prueba de prioridades las elimina todas. La suma de los índices aumenta en cada paso.

El [segundo programa](verificacion/superior.py) da otro control. Intercala las dos listas de prioridades superiores de cada vértice, admitiendo empates entre vistas. Hay \(8\,989\), \(85\) y \(13\) órdenes posibles en \(A,B,C\), respectivamente. Al cerrar una separación, elimina cada orden en que ningún contacto permita alcanzar el máximo exigido. Ninguno de sus \(66\,938\) estados permite terminar a \(C\).

~~~sh
python3 english/check_patterns.py
python3 verificacion/superior.py
~~~

### Aparición en toda copia de tipo completo

Se necesitan dieciséis cortes cualesquiera en el mismo bloque de \(C_\lambda\). Por la estimación de la sección 9, evitar ese requisito da tipo menor que \(\omega^{16}\). Aquí \(\zeta>0\) asegura que \(16<\omega^\lambda\). Aplicamos el lema 2 con \(\theta=\lambda,\ \kappa=\mu,\ k=16\). Obtenemos un requisito \(T\) de dieciséis bloques inferiores con dieciséis cortes en cada uno. No realizarlo en \(C_{\lambda+\mu}\) da tipo a lo sumo \(\omega^{R}\), con \(R=\omega^\lambda\cdot16<\omega^{\lambda+\mu}\).

Sea \(N=\omega^{\lambda+\mu}\). Para \(0\le\delta\le\nu\) el requisito \(T_0\) pide \(T\) en un solo bloque de \(C_{\lambda+\mu}\) dentro de \(C_{\lambda+\mu+\delta}\). El lema 2 para \(k=1\) da la cota uniforme \(\omega^N\) al evitar \(T_0\). Formamos \(T_{j+1}\) con dos grupos \(T_j\) en hijos distintos de una bifurcación de la banda superior. Como en la sección 9 se aplica el lema 1 empezando con \(A=N\). Cinco aplicaciones dan para la ausencia de \(T_5\) una cota \(\omega^{R'}\) con
\[
                  R'=N\cdot(\omega\cdot\nu)^5
                     =\omega^{\lambda+\mu+(1+\zeta)\cdot 5}
                     <\omega^{\gamma}.
\]
Por tanto toda familia del tipo completo realiza \(T_5\).

Para \(X\) se eligen siete bloques de \(C_{\lambda+\mu}\), en la forma binaria
\[
                   \bigl((1,2),\ (3,(((4,5),6),7))\bigr).
\]
En ellos se toman \(3,2,1,5,1,1,3\) cortes. El orden en preorden de las bifurcaciones es precisamente \(x_5,x_3,x_6,x_{13},x_{12},x_{11}\). Para \(Y\) se eligen tres bloques en la forma \(((1,2),3)\), con \(7,1,7\) cortes. La bifurcación de \(y_8\) precede a la de \(y_7\). Estas formas tienen altura a lo sumo cinco.

En cada uno de esos bloques, las letras 2 de (10) separan grupos que se toman en distintos bloques de \(C_\lambda\). Las letras 1 se realizan dentro de un solo bloque de \(C_\lambda\). El requisito \(T\) proporciona suficientes bloques y cortes. Se conservan los índices necesarios y se alternan las extensiones de las dos palabras como en la sección 8. Así se obtiene un par azul en todo conjunto del tipo completo, lo que prueba (9). \(\square\)

## 11. Alcance conjunto

Las tres coloraciones se usan como alternativas. Si uno de los exponentes \(\xi,\eta,\zeta\) es positivo y no es un punto fijo de la exponenciación de base \(\omega\), se aplica la sección correspondiente. Para cualquier ordinal \(\rho\) se tiene \(\rho\le\omega^\rho\), por inducción. Por eso la condición anterior equivale a que alguno de los exponentes satisfaga \(0<\rho<\omega^\rho\).

Dentro de la clase de tres sumandos, los argumentos negativos de esta nota dejan únicamente las ternas en las que **cada** exponente es cero o un número épsilon. La terna \((0,0,0)\) corresponde a \(\gamma=3\). El primer caso distinto de esa terna es \((\varepsilon_0,0,0)\), que da \(\gamma=\varepsilon_0+2\). La [transferencia de la parte positiva](epsilon.md) trata esas ternas por otro método.

## 12. Comprobación adicional para cuatro o más sumandos

El resultado negativo para cuatro o más sumandos ya se debe a [Schipperus](https://doi.org/10.1016/j.apal.2009.12.007). Damos una derivación breve con los lemas anteriores. Sirve también para comprobar el método en una clase de signo conocido.

Sea \(\gamma=\lambda_1+\cdots+\lambda_m\) una forma normal de Cantor expandida, con \(m\ge4\) y potencias de \(\omega\) en orden no creciente. Pongamos
\[
       \theta=\lambda_1+\cdots+\lambda_{m-3},\qquad
       \gamma=\theta+\kappa_2+\kappa_3+\kappa_4 .
\]
Se usa el mismo orden \(C_\gamma\). Las sucesiones cofinales respetan ahora las fronteras entre los cuatro términos escritos en la última expresión. La primera banda comprende todas las alturas entre 0 y \(\theta\), inclusive. Cada banda siguiente comprende las alturas por encima del extremo anterior y hasta el nuevo extremo, inclusive.

Un par azul tiene coordenadas disjuntas y tramos alternados desde el menor hasta el menor. Pedimos seis cortes en el menor y cinco en el mayor, y las bandas
\[
                            X=11421,\qquad Y=1323 .
\]
No se imponen comparaciones más finas. El [programa de marcas](verificacion/marcas.py) agota 764 estados sin encontrar coordinación para estas dos listas. También se puede usar la [cuarta exclusión en Lean](lean/Exclusion4.lean), con el mismo significado de los tiempos de los tramos y con el valor libre 5. Por tanto no hay triángulo azul.

~~~sh
python3 verificacion/marcas.py 11421 1323
~~~

Para ver la existencia de un par azul en toda copia, se empieza por exigir seis cortes cualesquiera en \(C_\theta\). Por el argumento de la sección 9, la ausencia de esas elecciones da tipo menor que \(\omega^6\), y \(6<\omega^\theta\). Se aplica tres veces el lema 2, cada vez con \(k=6\), añadiendo respectivamente \(\kappa_2,\kappa_3,\kappa_4\). La prueba del lema solo requiere que el último sumando de lo ya construido sea al menos el que se añade. El exponente de la cota al terminar cada aplicación está por debajo del exponente del orden completo correspondiente.

Así hay seis grupos de nivel superior, con seis subgrupos en cada uno, y seis bloques de \(C_\theta\) en cada subgrupo, cada uno con seis cortes. En esta disposición se realiza cualquier lista de hasta seis cortes con separaciones en las cuatro bandas. Se parte la lista en las separaciones de banda 4 para asignar grupos distintos, después en las de banda 3 para asignar subgrupos y en las de banda 2 para asignar bloques. Dentro de un bloque todas las separaciones son de banda 1. Esto realiza las dos listas indicadas. Al alternar las extensiones como en la sección 8 se obtiene el par azul.

El [teorema negativo_cuatro en Lean](lean/Cuatro.lean) comprueba el argumento completo para este patrón y permite cualquier prefijo ordinal anterior a los cuatro últimos términos. Allí se usan cotas más pequeñas. Basta disponer de tres cortes por bloque, dos bloques por subgrupo, tres subgrupos por grupo y dos grupos. En efecto, las cantidades de cortes del menor se reparten como \([[[3]],[[1,2]]]\) y las del mayor como \([[[2],[1,1],[1]]]\).

## Referencias y alcance

El problema está en [P. Erdős, 1987, p. 223](https://www.renyi.hu/~p_erdos/1987-28.pdf#page=1). Los antecedentes sobre patrones entrelazados y grupos de coordenadas son [R. Schipperus, 2010](https://doi.org/10.1016/j.apal.2009.12.007) y [C. Darby, 1999, resumen de la notación](https://erdosproblems.ai/wiki/library/set_theory/darby_1999_negative_partition_relations_ordinals/definitions). La cuestión de por qué hace falta fijar bien el espacio de palabras aparece en las [notas de Plasma AI](https://erdosproblems.ai/wiki/research/erdos_592/pattern_level_obstruction). El código elegido aquí incluye los parámetros de todos los nodos y tiene el orden lexicográfico de las palabras mismas. Esta propiedad se usa tanto en las cotas de producto como al separar los primeros tramos.
