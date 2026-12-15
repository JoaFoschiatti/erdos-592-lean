# Transferencia del criterio finito a los sumandos que son números épsilon

**Borrador de investigación, sin arbitraje externo.** Se usa el [lema de coordinación](verificacion/lecturas.md), con certificados para todas las palabras impares. Solo se acota el coste del testigo. La longitud de la palabra es arbitraria.

Para una lista de tres sumandos en orden no creciente escribimos
\[
  \gamma=\lambda_1+\lambda_2+\lambda_3,\qquad
  H(\gamma)=\omega^{\omega^\gamma}.
\]
En esta nota cada \(\lambda_i\) es \(1\) o un número épsilon numerable, es decir, un ordinal \(e\) tal que \(e=\omega^e\). La [nota sobre las coloraciones negativas](negativo.md) trata los demás sumandos de la forma \(\omega^\xi\) con \(0<\xi<\omega^\xi\).

**Teorema.** Para las tres operaciones indicadas se cumple
\[
                    H(\gamma)\longrightarrow(H(\gamma),3)^2.
 \tag{1}
\]

Usamos el siguiente hecho combinatorio, comprobado por los [dos certificados](verificacion/factores.md). Para toda palabra de longitud impar positiva en \(\{1,2,3\}\), repetida en los tres pares, existe una coordinación con a lo sumo \(D=15\) dobles en el sentido de la [sección 2 de la reducción finita](reduccion.md). La prueba solo usa que \(D\) sea finito e independiente de la palabra.

La diferencia entre una operación finita y una de longitud épsilon es que en esta última hay que permitir que el número de hijos seleccionados se vaya decidiendo durante la partida. Usaremos los cambios de compañero, cuyo número es acotado, para distinguir unas pocas posiciones dentro de una lista de longitud variable.

## 1. Los órdenes y sus bloques

Se construyen sucesivamente cuatro órdenes \(W_0,W_1,W_2,W_3\). El inicial es el de los enteros positivos. En cada paso se escribe \(B=W_{i-1}\) para el conjunto de hijos posibles y \(b=\operatorname{ot}(B)=\omega^a\) para su tipo. Por inducción, \(a=\omega^\theta\) donde \(\theta\) es la suma de los términos anteriores, con \(\theta=0\) en el primer paso.

* Para un sumando 1, se elige \(M\ge1\) y después \(M+1\) hijos de \(B\) con índices \(0,\ldots,M\). Se compara primero \(M\) y después los hijos en orden lexicográfico. El tipo resultante es \(b^\omega=H(\theta+1)\).
* Para un sumando épsilon \(e\), se empieza con un residuo \(r=e\). En cada residuo positivo se escribe un entero \(n\ge0\) y después un hijo \(v\in B\). Se prosigue con residuo \(r[n]\) y se termina al alcanzar cero. Para un sucesor se usa el predecesor cualquiera que sea \(n\). Para un límite se fija una sucesión estrictamente creciente cofinal por debajo de él. Se puede poner \(0[n]=0\) al evaluar prefijos, aunque la lista termina al llegar a cero. Se comparan lexicográficamente los datos \(n,v,n',v',\ldots\).

En realidad solo se necesitan el descenso estricto en un residuo positivo y la propiedad
\[
    t<r,\quad N<\omega\quad\Longrightarrow\quad
          \exists n>N\quad t\le r[n]<r .
\]
Así se puede usar cualquier escalera de [la formalización](lean/Listas.lean). Si el residuo es sucesor, su predecesor aparece infinitas veces. En un límite se pueden exigir valores cofinales después de cualquier umbral.

En el segundo caso el tipo al empezar con residuo \(r\) es \(\omega^{(a+1)r}\). Para cero la lista es vacía. Para un primer entero fijo \(n\) el tipo es \(\omega^{(a+1)r[n]+a}\), y la suma sobre \(n\) da la fórmula. Para \(r=t+1\) se suman infinitos términos máximos \(\omega^{(a+1)t+a}\) e intercalados otros a lo sumo iguales. Para un límite los exponentes son cofinales por debajo de \((a+1)r\), y toda suma parcial es menor que la potencia correspondiente al límite. Así, en \(e\) el exponente es
\[
 (a+1)e=ae=a\omega^e=\omega^{\theta+e}.
\]
Los códigos físicos son palabras finitas de enteros, con análisis único en su orden de lectura. No hay sucesión infinita de coordenadas con todos sus prefijos prolongables. Esto se comprueba por inducción en las operaciones. Para una lista de longitud épsilon, cada hijo se termina y el residuo decrece estrictamente al pasar al siguiente.

Podemos suponer que los pares del mismo bloque inicial de \(W_3\), determinado por \(M\) o por \(n\), son rojos. En efecto, en los dos modelos el bloque tiene tipo \(\omega^u\) con \(u<\omega^\gamma\). Si no hay triángulo azul, el [lema de normalización](casos_conocidos.md) permite asignar a cada bloque una copia roja de ese tipo en un intervalo de tipo \(\omega^{u+u}\). Caben todos los intervalos en sucesión dentro de \(H(\gamma)\). Transportamos los colores entre las copias.

## 2. Ultrafiltros con un número finito de niveles

Se trabaja en ZFC. [La formalización en Lean](lean/README.md) comprueba los lemas de capacidad y coherencia y el argumento de la opción ordinaria. Un conjunto es grande para un ultrafiltro si pertenece a él. Un mapa transporta un ultrafiltro al de las imágenes en el sentido de preimágenes, denotado por \(f_*U\). Si \(z\) se elige con \(U\) y para cada \(z\) hay un ultrafiltro \(V_z\) sobre un mismo conjunto, definimos
\[
 A\in\lim_{z\to U}V_z
       \quad\Longleftrightarrow\quad
       \{z:A\in V_z\}\in U .
\]
Se admiten definiciones en un dominio grande. Una exigencia grande sobre el resultado de dos elecciones se puede cumplir imponiendo una exigencia grande en la primera y, según esta, una exigencia grande en la segunda. Utilizaremos repetidamente esta observación.

Fijemos una de las operaciones épsilon de la sección 1 y un ultrafiltro \(\mathcal E\) sobre \(B\). Más adelante será el ultrafiltro ya construido para los hijos. Un **prefijo completo** \(p\) de la lista consiste en cero o más parejas enteras \((n,v)\). Tiene un residuo \(r(p)\). Una **entrada** \(q=p^\frown n\) es un prefijo justo antes de un hijo, con el entero que lo anuncia ya escrito. El residuo después del hijo es \(s(q)=r(p)[n]\), independiente del hijo. La entrada está *después de \(p_0\)* si prolonga al prefijo completo \(p_0\). Se la llama posterior al umbral \(N\) desde \(p_0\) si el primer entero nuevo tras \(p_0\) supera \(N\).

Definimos por recurrencia los siguientes conjuntos.

* \(X_0\) es el conjunto de entradas. La localización de \(q\in X_0\) es \(q\).
* Para \(d\ge1\), un **estado** \(x\in S_d(p)\) es un ultrafiltro sobre \(X_{d-1}\), concentrado, para cada \(N\), en las localizaciones posteriores al umbral \(N\) desde \(p\). Se recuerda también el prefijo \(p\).
* Un elemento \(y\in X_d\), para \(d\ge1\), lleva su proyección \(z=\pi y\in X_{d-1}\) y una aplicación que asigna a cada \(v\in B\) un ultrafiltro \(y[v]\) sobre \(X_{d-1}\). Su localización es la de \(z\), que llamaremos \(q\). Exigimos para \(\mathcal E\)-casi todo \(v\) que \(y[v]\in S_d(q^\frown v)\) y, si \(d\ge2\), que \(\pi_*y[v]=z[v]\). En los hijos excepcionales se pueden usar ultrafiltros arbitrarios. Escribimos \(U(y)=\lim_{v\to\mathcal E}y[v]\).

En los estados de grado \(d\ge2\) se usa la proyección \(\pi x=\pi_*x\). Las localizaciones se conservan. En particular
\[
       U(\pi y)=\pi_*U(y)\qquad(d\ge2).
 \tag{2}
\]
Al usar un número finito de proyecciones pediremos al hijo que pertenezca al conjunto grande donde las aplicaciones de todas las entradas consideradas concuerdan con estas identidades punto a punto.

### 2.1. Capacidad

Definimos \(c(x)\ge\rho\) para estados de grado positivo por inducción en \(\rho\), sin necesidad de que exista un mayor valor. Para una entrada \(y\) de grado positivo escribimos \(c(y)\ge\rho\) si \(c(y[v])\ge\rho\) para \(\mathcal E\)-casi todo \(v\). En grado cero se usa \(c(q)=s(q)\).

Para \(x\in S_d(p)\) exigimos
\[
\begin{split}
 c(x)\ge\rho\quad\Longleftrightarrow\quad
 &\text{para cada }\tau<\rho\text{ y }A\in x\text{ existe }y\in X_d\\
 &\text{con } c(y)\ge\tau,\quad \pi y\in A,\quad A\in U(y).
\end{split}
 \tag{3}
\]
La condición para cero es automática. La definición de la derecha solo usa capacidad de niveles ordinales menores. La última exigencia permite que un punto admisible ahora no consuma necesariamente la oportunidad de elegir un punto admisible después.

**Lema 1.** Sea \(F_0(\rho)=\rho\) y \(F_d(\rho)=F_{d-1}(\omega^\rho)\) para \(d\ge1\). Si \(d\ge1\) y \(r(p)\ge F_d(\rho)\), existe un estado de \(S_d(p)\) de capacidad al menos \(\rho\). En particular en el prefijo vacío se puede obtener capacidad \(e\) en cualquier grado finito positivo.

**Prueba.** Para un \(d\) fijo llamemos malo de peso \(\tau\) a un conjunto \(A\subseteq X_{d-1}\) para el cual no hay un \(y\in X_d\) con los tres requisitos finales de (3) para ese \(\tau\). Un estado de grado \(d\) tiene capacidad al menos \(\rho\) exactamente cuando no contiene ningún conjunto malo de peso menor que \(\rho\).

Procedemos por inducción en \(d\). En grado cero basta la definición de la capacidad de una entrada. Para construir el ultrafiltro de grado \(d\ge1\) basta probar que ningún conjunto de localizaciones posteriores a un umbral desde \(p\) se cubre con finitos conjuntos malos \(A_i\) de pesos \(\tau_i<\rho\). En efecto, las condiciones de umbral son decrecientes y se puede extender la familia de estas condiciones junto con los complementos de los conjuntos malos a un ultrafiltro.

Supongamos que tenemos tal cobertura. Su complejidad es la suma natural
\[
                       C=\mathop{\#}_i\omega^{\tau_i}<\omega^\rho.
\]
La suma natural aquí significa poner los términos en orden decreciente conservando las repeticiones. Reemplazar un término por finitos términos de exponentes estrictamente menores disminuye esa suma.

Tomemos una entrada inmediata \(q=p^\frown n\) más allá del umbral, con \(s(q)\ge F_{d-1}(C)\). Existe por la desigualdad estricta \(F_{d-1}(C)<F_d(\rho)\). Si \(d=1\), tomamos \(z=q\). Si \(d>1\), por la inducción en los prefijos \(q^\frown v\) obtenemos \(z\in X_{d-1}\) localizado en \(q\), de capacidad al menos \(C\).

Explicamos un paso de descenso. Mantenemos una entrada \(z\) del grado \(d-1\), de capacidad al menos la complejidad actual, y una cobertura que alcanza a \(z\). En grados \(d>1\) podemos haber añadido una restricción \(\pi z\in D_0\), con \(D_0\in U(z)\), y la cobertura solo tiene que valer en el cono inicial bajo esa restricción. Al principio \(D_0\) es todo el espacio. Para \(d=1\) las restricciones serán solo de prolongación y umbral.

Elegimos \(i\) con \(z\in A_i\). Si \(d>1\), para casi todo \(v\) no hay estado \(w\) en \(S_d(q^\frown v)\) que simultáneamente proyecte a \(z[v]\), tenga capacidad al menos \(\tau_i\) y contenga \(A_i\). Si hubiese tales estados en un conjunto grande de hijos, eligiéndolos en ese conjunto y completando arbitrariamente en los demás hijos obtendríamos una entrada \(y\) de grado \(d\) con \(\pi y=z\), \(c(y)\ge\tau_i\) y \(A_i\in U(y)\), prohibida por la definición de \(A_i\). Para \(d=1\) el mismo argumento vale omitiendo la condición de proyección del estado. Elegimos uno de los hijos \(v\) donde no hay tal estado, reteniendo para \(d>1\) tanto \(D_0\in z[v]\) como \(c(z[v])\ge C\). Aquí y en cada repetición, \(q\) denota la localización actual de \(z\).

Para \(d>1\), la imposibilidad de extender un filtro da un \(D\in z[v]\), que podemos tomar contenido en \(D_0\), y finitos conjuntos malos \(B_j\) de pesos menores que \(\tau_i\) tales que
\[
                 A_i\cap\pi^{-1}(D)\ \subseteq\ \bigcup_j B_j .
 \tag{4}
\]
En efecto, sin esa inclusión las preimágenes de todos los miembros de \(z[v]\), junto con \(A_i\) y los complementos de todos los conjuntos malos de peso menor, tendrían la propiedad de intersección finita. Un ultrafiltro que las contuviera proyectaría a \(z[v]\) y satisfaría automáticamente las condiciones de localización y umbral, pues la proyección conserva las localizaciones. Para \(d=1\) usamos, en lugar de \(\pi^{-1}(D)\), las entradas posteriores a algún umbral desde \(q^\frown v\).

Reemplazamos \(A_i\) por los \(B_j\). La nueva complejidad \(C'\) es estrictamente menor que \(C\). Para \(d>1\), aplicamos (3) a \(z[v]\) con \(D\) y \(C'\), incluyendo en \(D\) la condición de estar después de \(q^\frown v\). Se obtiene una entrada \(z'\) de grado \(d-1\) con \(\pi z'\in D\), \(D\in U(z')\) y \(c(z')\ge C'\). La cobertura nueva alcanza a \(z'\) y a las entradas posteriores del cono que respeten \(D\). Para \(d=1\) elegimos un nuevo entero por encima del umbral en el residuo \(s(q)\ge C>C'\), dejando residuo al menos \(C'\). El nuevo cono queda dentro de todas las restricciones anteriores.

El paso puede repetirse mientras haya cobertura. Ni la cobertura vacía puede alcanzar una entrada, ni puede haber un descenso ordinal infinito de la complejidad. Esta contradicción prueba el lema, incluida la afirmación final por \(F_d(e)=e\). \(\square\)

### 2.2. Coherencia

**Lema 2.** La capacidad se conserva al proyectar a grados positivos menores. Si \(x\) es un estado de grado \(d\ge2\) con \(c(x)\ge\rho\) y \(\tau<\rho\), el conjunto de \(y\in X_{d-1}\) con \(c(y)\ge\tau\) es grande para \(x\). Si \(c(x)\ge1\), se cumple además
\[
                \lim_{y\to x} U(y)=\pi x .
 \tag{5}
\]

**Prueba.** La primera afirmación se prueba por inducción en la capacidad solicitada. Para un miembro \(A\) de \(\pi x\) se aplica (3) a \(\pi^{-1}(A)\) y se proyecta la entrada testigo usando (2) y la hipótesis de inducción. Para una entrada se proyecta en casi todos los hijos. La segunda afirmación se deduce porque cada miembro de \(x\) contiene una proyección de una entrada de capacidad al menos \(\tau\).

Si (5) falla, hay un \(A\in\pi x\) tal que
\[
                 D=\{y:\pi y\in A,\ A\notin U(y)\}\in x.
\]
Por (3) existe \(z\) con \(\pi z\in D\) y \(D\in U(z)\). Esto implica \(A\in U(\pi z)\) por (2), una contradicción. \(\square\)

Para \(1\le j<d\) denotamos por \(L_j(x)\) el ultrafiltro de \(x\) transportado a \(X_j\) por \(d-1-j\) proyecciones. En grado cero usamos la misma notación \(L_0(x)\). Si \(y\in X_j\), escribimos \(L_i(y)\) para la media de \(L_i(y[v])\) sobre los hijos, siempre que \(i<j\). Por (5), si \(x\) tiene capacidad al menos \(d\),
\[
        \lim_{y\to L_j(x)} L_i(y)=L_i(x)\qquad(0\le i<j<d).
 \tag{6}
\]
En efecto, se aplica (5) al estado proyectado a grado \(j+1\) y se proyecta el resultado. Además \(L_j(x)\)-casi toda entrada tiene capacidad al menos \(j\).

### 2.3. Terminaciones y ultrafiltro de cada orden

Por cada entrada \(q\in X_0\) fijamos una terminación completa \(b(q)\) que prolongue ese prefijo, incluido el hijo anunciado. Puede elegirse cualquiera. Para un estado positivo \(x\) tomamos
\[
                           V(x)=b_*L_0(x).
\]
Es un ultrafiltro de listas completas que prolongan su prefijo. El primer entero nuevo puede exigirse tan grande como se quiera. Las terminaciones se leerán de una sola vez, sin selecciones nuevas.

Definimos por inducción el ultrafiltro de referencia de cada \(W_i\). En \(W_0\) se usa un ultrafiltro libre sobre los enteros positivos. Para el paso ordinario primero se elige \(M\) con ese ultrafiltro y luego los \(M+1\) hijos con el del orden anterior, por cuantificadores sucesivos en su orden. Para el paso épsilon fijamos un grado finito \(K\), elegido en la sección 3, y un estado inicial \(x_*\in S_K(\varnothing)\) de capacidad al menos \(e\), dado por el lema 1. Se usa \(V(x_*)\). En adelante \(\mathcal E\) en una operación significa el ultrafiltro de referencia de sus hijos.

## 3. Datos finitos para las tres partidas

Cada selección se reduce a un árbol plano de altura tres. Los hijos de un nodo son los hijos seleccionados de la operación correspondiente, en su orden, y solo se conservan rutas que llegan a una hoja marcada. En una partida el árbol que empieza tiene el papel del menor. Se quiere que cada pareja de árboles tenga una última parte sin marcas en cada árbol. Cambiamos de árbol al marcar una hoja y al acabar. Las cantidades de marcas de los dos árboles deben ser iguales, caso exterior, o bien la del menor debe superar en uno a la del mayor, caso interior.

En el interior con al menos dos marcas en el menor fijamos para cada palabra una coordinación testigo del lema de coordinación, con las tres copias iguales. Las alturas de las separaciones se cuentan en el árbol reducido. Usamos las fases de la [reducción finita, sección 3](reduccion.md). Entre dos dobles sucesivas solo actúa mediante simples una pareja de vértices. El fin de \(C\) cierra la última de estas fases y después queda la cola de \(AB\).

En el caso exterior usamos la coordinación de la sección 5.2 de esa misma nota. En cada vértice la última marca para el compañero menor coincide con la primera para el mayor y las demás quedan a ambos lados. Con cero marcas basta terminar en orden. En el interior con una marca en el menor solo se necesita una coincidencia en \(A\). Estas opciones tienen un registro acotado y se tratan como tipos separados.

### Una guía finita de los turnos

En el registro cronológico de cada testigo llamamos *evento* a una marca simple, a una doble o a la terminación de un árbol. El evento indica qué vértice actúa y en cuáles de sus parejas cede el turno. Una terminación se anota en las dos parejas del vértice. El estado de los turnos indica qué vértices siguen activos y a quién le toca en cada pareja. Hay solo finitos estados.

Cada doble y cada terminación forman un bloque de un solo evento. Las series maximales de eventos simples forman los demás bloques. Dentro de un bloque de simples actúa una sola pareja. En efecto, ante una simple del primer vértice, actuar contra el tercero en el orden de turnos crearía un ciclo. Actúa por tanto contra el segundo, que pasa al primer lugar y tiene la misma disyuntiva. Con solo dos vértices activos la afirmación es inmediata.

También se puede leer esta propiedad en el registro físico. Si actúan tres vértices distintos consecutivos, la primera de las tres acciones es un final o es una marca para ambos compañeros, pues ambos intervienen antes de que vuelva a actuar el primero. Así, mientras sigan apareciendo simples se alternan los mismos dos actores.

Los casos breves emplean como máximo tres dobles y podemos tomar \(D\ge3\). Hay a lo sumo \(D+3\) bloques de un solo evento señalado y a lo sumo \(D+4\) bloques de simples. Su número total no supera \(2D+7\).

Guardamos una guía ordenada de los bloques. En cada uno se anota el estado al terminarlo y, para los bloques de simples, su pareja propietaria. Para los demás se anota el evento exacto. No se guarda la longitud de una alternancia. Tres testigos con la misma guía admiten un intercambio. Se toma cada bloque de simples del testigo de su pareja propietaria y cada evento común una sola vez. Como el estado de entrada y el de salida de cada bloque son los mismos, la nueva lectura respeta los turnos. Cada pareja recibe exactamente su proyección original, incluidas las terminaciones. El [teorema de intercambio](lean/Guia.lean) y la [finitud de las guías](lean/TiposFinitos.lean) comprueban este paso para los registros físicos.

### Etiquetas y direcciones

Fijemos un vértice del testigo y su árbol común. Conservamos únicamente los nodos que tienen alguna marca debajo. Pongamos
\[
                            L=2D+10,\qquad K=4L+2.
\]
Numeramos los bloques de la guía desde 0. El símbolo de una marca es el número \(i<L\) de su bloque. Para un vértice fijo, todas las marcas de un símbolo simple pertenecen a la vista con el compañero de ese bloque. En cambio, un símbolo de doble designa una sola marca de ambas vistas. A cada marca le asignamos el intervalo
\[
  [2i,2i]\quad\text{si es simple},\qquad
  [2i,2i+1]\quad\text{si es doble}.
\]
A cada nodo del árbol común, excepto la raíz, le corresponden el menor intervalo entero \([a,b]\) que contiene los intervalos de sus marcas y la **etiqueta**
\[
                            t=1+a+b .
\]
Está entre 1 y \(4L\). La dirección de una marca es la terna de etiquetas en el camino desde la raíz a esa hoja. Todas las etiquetas se calculan en el árbol común del testigo, antes de restringir a una vista.

**Lema de las etiquetas.** En cualquier profundidad fija las etiquetas son no decrecientes de izquierda a derecha. Si dos nodos distintos de esa profundidad tienen la misma etiqueta, todas sus marcas pertenecen a una misma serie de simples y a una misma vista. Por tanto, una etiqueta que aparece en las dos vistas a esa profundidad corresponde a un único nodo compartido.

**Prueba.** Los dos nodos contienen bloques disjuntos de hojas, el primero enteramente antes del segundo. Sean \([a,b]\) y \([c,d]\) sus intervalos. Se cumple
\[
                        a\le b\le c\le d.
\]
La desigualdad intermedia vale también si una serie de simples ocupa parte de ambos nodos, porque su intervalo tiene longitud cero. Si \(a+b=c+d\), los cuatro extremos coinciden. Esto excluye las dobles, y solo una serie de simples puede tener ese valor. \(\square\)

El *tipo* consta del caso inicial, la guía de los turnos y, para cada una de las dos vistas de cada vértice, el **conjunto** de parejas (dirección, símbolo). Una vista sin marcas aporta el conjunto vacío. No se registran multiplicidades. Como cada dirección tiene tres coordenadas acotadas y el alfabeto de símbolos es finito, solo hay finitos tipos. Elegimos un testigo de forma determinada para cada par de selecciones, por ejemplo el primero en una enumeración de los testigos finitos.

En una operación ordinaria se anuncian las etiquetas de todos los hijos seleccionados por la vista. En una operación épsilon se empieza en grado \(K\). Para cada etiqueta \(t\) de los hijos seleccionados de ese nodo, el primero se anuncia como **especial**, de grado \(K-t\). Los que repiten la misma etiqueta se anuncian como **ordinarios**, conservando el grado. Por el lema, un hijo compartido siempre es especial. Al cambiar de etiqueta, el grado decrece estrictamente y queda al menos en 2. En cada nueva operación se vuelve a empezar en \(K\).

### Mezcla de tres partidas

**Lema.** Tomemos tres resultados de parejas del mismo tipo, en los papeles \(AB,AC,BC\). En cada vértice se pueden unir las selecciones que aportan sus dos parejas, respetando el orden de las marcas y sus coincidencias. Las longitudes de las series de simples pueden diferir entre los tres testigos.

**Prueba.** Trabajamos primero en un vértice. En la raíz reunimos los hijos de las dos vistas en orden de etiqueta. Una etiqueta presente en ambas listas identifica un solo hijo de cada una. En efecto, en el testigo del que viene una vista también aparece esa etiqueta en la otra, por igualdad de los tipos. Se aplica el lema de las etiquetas en ese testigo. Lo mismo vale para el segundo testigo. Se hace coincidir ese par de hijos. Las etiquetas de una sola vista se copian con sus propios hijos, en su orden y con su multiplicidad.

Se repite la regla dentro de cada hijo compartido. Para justificar la inducción, el camino hasta un nodo compartido es un prefijo de direcciones presente en ambas vistas. Luego identifica un único nodo en cada testigo. El conjunto de etiquetas de los hijos que ve cada partida en ese nodo se obtiene leyendo la siguiente coordenada de las direcciones con ese prefijo. Así se conoce el conjunto, aunque varíe la cantidad de veces que se repite una etiqueta privada. Dentro de una rama exclusiva se conserva íntegramente el árbol de su propietaria.

Al llegar a una hoja, una coincidencia es exactamente una doble. Las direcciones distintas se leen en orden lexicográfico no decreciente. La repetición de una dirección solo puede ocurrir dentro de una serie privada. Por tanto se preservan el orden de los símbolos y cada una de las dos selecciones originales al restringir el resultado. Los lemas de unicidad y unión de listas se comprueban en [Etiquetas.lean](lean/Etiquetas.lean).

La misma unión puede describirse por las posiciones de los nodos a cada profundidad. Usamos como primera coordenada la etiqueta. Como segunda, tomamos cero para una etiqueta compartida y el número de orden del nodo en su testigo para una privada. Las parejas de coordenadas se comparan lexicográficamente. En una vista dos posiciones coinciden exactamente cuando coincidían en su testigo. Entre vistas coinciden exactamente cuando las etiquetas son iguales. Si esto ocurre en una profundidad, también ocurre en las anteriores, porque en los dos testigos se conserva la dirección de cada marca. Esta versión está formalizada en [Direcciones.lean](lean/Direcciones.lean), con la construcción de los intervalos en [Bandas.lean](lean/Bandas.lean).

Aplicamos ahora el intercambio de la guía de turnos. Cada bloque de simples lo suministra una sola partida, que fija la alternancia de ambos actores. En cada doble se reúnen las dos marcas de las vistas indicadas. En cada vértice esta lectura usa las hojas exactamente en el orden de la unión que acabamos de construir. Por tanto da una coordinación de las tres parejas. \(\square\)

## 4. Juegos de una pareja

Para cada tipo y cada uno de los tres papeles fijamos un juego. Todos se juegan sobre los mismos órdenes, con los mismos estados iniciales y ultrafiltros de referencia. El objetivo del Arquitecto es terminar con un par azul con las cantidades de marcas requeridas, del tipo indicado y con los anuncios correctos para su papel, tanto en las operaciones ordinarias como en las de residuo épsilon. El tipo y los anuncios exigidos se calculan al final, a partir del **propio** par de selecciones y de su coordinación testigo con tres copias iguales. Si no se cumple algún requisito, pierde.

En cada árbol, al principio el Arquitecto dice si selecciona la raíz. Una tarea no seleccionada se rellena de una vez, sin marcas, con el ultrafiltro de referencia. Una hoja seleccionada toma un entero mediante el ultrafiltro libre y cede el turno. Las operaciones se construyen en profundidad, en orden de lectura.

**Operación ordinaria seleccionada.** El Arquitecto pide \(l\ge1\) hijos seleccionados. En el mismo pedido da una lista de \(l\) etiquetas. Cada etiqueta se refiere al hijo correspondiente en el árbol común del testigo. Se permiten todos los números de 1 a \(4L\) y se comprueba la exactitud de los anuncios al terminar. Para \(l\) fijo hay solo finitas listas posibles.

El Constructor responde con
\[
                         m_1<\cdots<m_l<M
\]
según el producto de \(l+1\) cuantificadores sucesivos del ultrafiltro libre. Los demás hijos no están seleccionados. La proyección de ese ultrafiltro a cualquier subtupla en orden es el producto correspondiente, por eliminación de las variables que no intervienen.

**Operación épsilon seleccionada.** Se empieza en \(x_*\). En un prefijo completo, el estado \(x\) tiene grado \(d\ge2\) y \(c(x)\ge d\). El Arquitecto tiene las opciones siguientes.

1. Puede terminar la operación si ya seleccionó algún hijo. Se completa la lista con \(V(x)\). Solo se escribe la parte que falta, que contiene al menos un hijo y no tiene selecciones.
2. Puede pedir una entrada especial de grado \(2\le j<d\). Se elige \(y\) con \(L_j(x)\), con \(c(y)\ge j\).
3. Puede pedir una entrada ordinaria del mismo grado \(d\). Para \(A\in x\), denotemos por
\[
 G_x(A)=\{y\in X_d:c(y)\ge d,\ \pi y\in A,\ A\in U(y)\}.
 \tag{7}
\]
La regla de esta opción se precisa a continuación. Se usan entradas posteriores al prefijo actual.

En 2 y 3 la localización de \(y\) da todo el tramo hasta el siguiente hijo seleccionado, incluidos los hijos omitidos y el entero que anuncia al seleccionado. Se construye este último como una tarea seleccionada de la operación anterior. Cuando su valor es \(v\) se pasa al estado \(y[v]\) y se repite la regla en el prefijo completo resultante.

El estado \(y[v]\) debe estar definido y tener la capacidad indicada por el grado del anuncio. Se puede declarar perdida para el Arquitecto cualquier jugada que falle aquí. Al construir los testigos se evitará siempre ese fallo. Podemos exigir asimismo que el primer entero físico nuevo de cada respuesta supere cualquier número físico o índice usado antes en la partida. En cada opción con ultrafiltro se trata de una condición grande. En (7) basta incluir la correspondiente condición de umbral en \(A\).

### Favorabilidad y anuncios

En una pareja solo avanza el árbol que tiene el turno. En cada marca y en la terminación de un árbol se da el turno al otro si no ha terminado. El primer entero de la raíz menor se escribe antes del primero de la raíz mayor. Las tareas sin selección no contienen ninguna cesión de turno en su interior.

Las partidas terminan, pues construyen dos palabras físicas de las familias bien fundadas de la sección 1. Los anuncios no producen bucles, y una operación épsilon no puede terminar sin escribir ningún entero. Se define la favorabilidad hacia atrás. Un terminal es favorable si ganó el Arquitecto. Una elección del Arquitecto con respuesta regulada por un ultrafiltro es favorable si casi todas las respuestas dejan una posición favorable. Para una entrada ordinaria, la elección es favorable si **para cada** \(A\in x\) existe en \(G_x(A)\) una respuesta legal que deja una posición favorable. Una posición es favorable si hay alguna elección favorable. Donde no hay elección del Arquitecto se considera la única opción.

Para una opción ordinaria favorable, la familia de los \(G_x(A)\), junto con el conjunto de respuestas favorables, tiene la propiedad de intersección finita. Se toma un ultrafiltro \(J\) que la extiende. Cumple
\[
              \pi_*J=x,\qquad \lim_{y\to J}U(y)=x.
 \tag{8}
\]
Ambas igualdades se deducen de (7). En cambio, si la posición es desfavorable, existe un \(A\in x\) tal que **toda** respuesta legal de \(G_x(A)\) conserva la desfavorabilidad. No es necesario que todo estado admita de antemano una entrada ordinaria de la misma capacidad.

En los juegos favorables fijamos las elecciones testigo y los ultrafiltros \(J\) necesarios. Restringimos las respuestas a las que conservan la favorabilidad. Desde cualquier posición alcanzada de esta manera se puede llegar a un terminal ganador, por buena fundación. Por lo tanto, los anuncios ordinarios ya hechos deben respetar el registro. En particular, cada etiqueta compartida anunciada ha de recibir exactamente un hijo de cada vista y las etiquetas exclusivas reciben hijos solo de su propietaria.

Conviene precisar el orden lógico. No se da por supuesto que un jugador adivine el futuro. Los anuncios forman parte de sus elecciones y pueden hacer que la posición sea desfavorable. En ese caso la sección 6 protege simultáneamente todas las alternativas finitas de cada pedido. Así, cuando se leen dos ramas ya terminadas, se pueden tomar los anuncios correctos de su testigo común.

Otra justificación de la información finita en una posición favorable es fijarla por ultrafiltro. Para un plan ya elegido se atribuye a cada posición el valor que toman casi todas sus extensiones de un paso, por recursión desde los terminales. Al restringir a las respuestas que conservan ese valor se predice el dato sin modificar el plan. Esta variante se comprueba en [Partidas.lean](lean/Partidas.lean). Los anuncios explícitos bastan en lo que sigue.

### Transmisión de exigencias sobre un resultado completo

Durante la construcción de una tarea se pueden imponer condiciones grandes para su valor completo según el ultrafiltro de referencia. Esto no exige conocer los turnos futuros. En una operación ordinaria, el máximo \(M\) tiene el ultrafiltro libre como marginal y se transmiten después las condiciones a cada hijo por los cuantificadores sucesivos. Para una tarea no seleccionada o una hoja la regla es inmediata.

En una operación épsilon se mantiene una condición \(R\in V(x)\) en el prefijo actual. Para un anuncio especial de grado \(j\), por (6) con \(i=0\), para casi todo \(y\) se cumple
\[
             R\in V(y[v]) \quad\text{para casi todo }v.
\]
Para un anuncio ordinario se obtiene lo mismo por (8). En un juego desfavorable, en lugar de (8) basta intersecar \(A\) en (7) con la preimagen del requisito \(R\) por la proyección a \(X_0\) y la terminación fijada. En las tres situaciones se transmite al hijo una condición grande para \(v\), incluyendo la de capacidad del estado siguiente y las identidades de proyección necesarias. Al acabar el hijo se conserva el requisito para la continuación de la lista. Al terminar la lista se impone directamente el requisito a la respuesta de \(V(x)\).

Este argumento procede por inducción sobre el número de operaciones para cada transmisión al hijo, y en una operación épsilon se itera mientras el residuo físico disminuye. Vale para cualquier intersección finita de exigencias. En particular permite tratar como una sola tarea no seleccionada en una vista lo que en otra vista se va construyendo mediante muchos pasos.

## 5. Tres juegos favorables del mismo tipo

Supongamos que para un tipo hay posiciones iniciales favorables en los tres papeles. Fijamos sus estrategias y los conjuntos grandes permitidos. Construimos árboles físicos comunes \(A,B,C\) para las tres partidas.

Cada vez se avanza en el vértice que tiene el turno frente a todos los que no han terminado. En la parte sin marcas anterior al siguiente cambio de turno se puede tener pendiente una respuesta de una vista mientras la otra está construyendo varias partes de esa respuesta. No se cambia de turno en la primera vista. Antes de iniciar una respuesta se fijan sus exigencias a partir de la historia ya disponible en esa partida.

En una hoja se intersecan las exigencias sobre el entero. En una operación ordinaria común, ambas partidas ya anunciaron las etiquetas de sus hijos. Recorremos esas etiquetas por orden creciente. En una compartida ponemos un índice único que servirá a las dos vistas. En una exclusiva ponemos todos los índices que le asignó su propietaria, en orden. Se añade al final un máximo común. Cada tupla de una partida es una subtupla ordenada de la tupla física. Por tanto se imponen simultáneamente las dos condiciones grandes y, si existiesen, las condiciones sobre el valor total. La elección simultánea de los índices y el máximo se comprueba en [Indices.lean](lean/Indices.lean). Los hijos sin selección común se completan de acuerdo con la sección 4. Cuando solo selecciona una vista y la otra toma la tarea completa de una vez, se transmite la exigencia grande de esta última al construir la primera.

### 5.1. Dos listas de una operación épsilon

Describimos el procedimiento en un nodo compartido. Al empezar hay un solo estado físico \(x=x_*\). En general, entre hijos, \(x\) será el estado de la vista que acaba de seleccionar un hijo. Si ambas seleccionaron el último, sus estados coinciden. La otra vista, cuando va detrás, tiene pendiente una petición **especial** de grado \(i<d\) o una terminación, donde \(d\) es el grado de \(x\).

El invariante para esa petición es el siguiente.

* Si es especial, el conjunto permitido de entradas, incluidas sus restricciones de historia, pertenece a \(L_i(x)\).
* Si es una terminación, el conjunto permitido de listas completas pertenece a \(V(x)\).

Los conjuntos se interpretan sobre localizaciones o palabras completas, con todo el prefijo que ya estaba fijado en la partida que hizo la petición. Por eso pueden seguir exigiéndose en prefijos más largos. Cuando ambas vistas están en el mismo estado, sus peticiones especiales y de terminación satisfacen automáticamente las condiciones correspondientes.

Para el paso siguiente hay las siguientes posibilidades.

**Repetir una etiqueta exclusiva.** La propietaria acaba de seleccionar y pide una entrada ordinaria. La otra partida permanece a la espera. Se elige la entrada \(y\) con \(J\) para la primera, exigiendo que el requisito pendiente de la otra se conserve en \(U(y)\) tras la proyección que corresponda. Es posible por (8). Para una terminación se usa la proyección a \(X_0\) seguida de la terminación fijada. Así el requisito se mantiene en \(y[v]\) para casi todo hijo \(v\). Se construye el hijo seleccionado en la vista activa con esa condición grande, además de las propias de su partida. Después de construirlo se mantiene el invariante.

**Pasar a una etiqueta nueva.** Si las peticiones son especiales con grados distintos, se atiende primero la de grado mayor \(j\). Si los dos grados son iguales, se trata del mismo hijo compartido. Si la otra petición es una terminación se atiende primero la especial. La selección que se va a satisfacer puede ser la que venía esperando. En cualquier caso, su conjunto permitido es grande para \(L_j(x)\), por el invariante o porque lo acaba de pedir la vista actual. Si se atiende a las dos, se intersecan los dos conjuntos.

Se elige \(y\) por \(L_j(x)\). Cualquier petición que siga pendiente es de grado menor que \(j\) o es una terminación. Por (6), su requisito se mantiene en el estado \(y[v]\) para casi todo \(v\), tras una restricción grande de \(y\). Se construye ese hijo, compartido o exclusivo según el caso, con las condiciones grandes sobre su valor. Si era compartido, las dos vistas tienen ahora el mismo estado. Si era exclusivo se ha recuperado el invariante en el nuevo grado \(j\).

**Terminar la lista.** Si ambas piden terminar, las dos condiciones están en \(V(x)\). Basta elegir una lista completa común que las cumpla. La parte ya construida en una partida y todavía pendiente en la otra queda incluida en la respuesta de esta última.

Para ver que las opciones enumeradas se aplican efectivamente, prolongamos las partidas por separado con respuestas permitidas. Al comienzo de la operación cada primera entrada es especial. Tras un hijo compartido, la siguiente entrada de cada vista, si la hay, es especial. La [verificación en Lean del orden de las peticiones](lean/Grados.lean) comprueba la regla para toda la lista de hijos. Al repetirse una etiqueta exclusiva, únicamente la vista que acaba de seleccionar puede pedir un hijo ordinario. La primera petición de la otra vista corresponde a una etiqueta mayor, de grado estrictamente menor, o es la terminación. Estas propiedades se deducen de las reglas de anotación del registro, que necesariamente se cumplen en cada prolongación favorable. Así no hace falta predecir cuántos hijos repetirán una etiqueta.

Cuando se deja una respuesta en espera, podrá completarse con un elemento de su conjunto permitido. En efecto, en ese momento y tras cada paso intermedio su condición sigue siendo grande en la medida indicada por el invariante. Las prolongaciones auxiliares para comprobar los anuncios se pueden tomar con ese requisito. En particular, las peticiones de una partida en espera no dependen de números que todavía no se hayan fijado en su propia historia.

### 5.2. Comprobación de la lectura

El procedimiento en un nodo se usa recursivamente dentro de cada hijo común. Las ramas exclusivas no tienen otra vista que se ramifique en ellas, aunque sí pueden tener una condición grande sobre su valor completo. Las decisiones en las operaciones ordinarias respetan las etiquetas anunciadas al pedir los hijos. Las decisiones de las entradas especiales respetan el registro común por 5.1.

Para la vista que espera una respuesta, el historial solo cambia cuando la recibe. Hasta entonces el turno de esa pareja sigue en el vértice que se está construyendo. La partida con el tercer vértice sí puede ceder y recuperar el turno en ese intervalo. Al completar la respuesta pendiente, las exigencias de la vista que espera siguen siendo las que se impusieron al empezar. Esto vale también para las restricciones sobre el primer entero nuevo.

En cualquier paso, prolongar por separado las partidas con las restricciones vigentes da tres resultados del tipo fijado. Se puede aplicar el lema de mezcla. En cada vértice, las marcas y terminaciones ya realizadas, con indicación de las vistas que las observan, constituyen un prefijo de la lista de ese vértice en la mezcla. Esto se comprueba al avanzar por los hijos. En una operación ordinaria las dos subtuplas ya están fijadas. En una operación épsilon las etiquetas atendidas están en orden y una petición aún en espera solo puede aportar selecciones en la parte que falta. Dentro de una rama exclusiva la otra vista no puede introducir ninguna marca. El argumento se repite en cada nivel hasta las hojas.

**Lema de los prefijos.** Si dos registros respetan los turnos y, en cada vértice, la lista de eventos del primero es un prefijo de la del segundo, entonces el registro completo del primero es un prefijo del segundo.

En efecto, antes de cada evento puede haber a lo sumo un vértice con el turno frente a todos los demás. Si el primer registro no es vacío, el segundo tampoco lo es. Deben empezar por el mismo vértice, y por la condición de prefijo en ese vértice deben emitir exactamente el mismo evento. El conjunto de turnos se actualiza igual. Se cancelan esos dos eventos y se repite el argumento. Esta comprobación se formaliza en [Prefijos.lean](lean/Prefijos.lean).

Por tanto el registro ya ejecutado es inicial en una mezcla legal completa. Si aún queda trabajo hay un vértice que puede avanzar. Tras el paso se pueden tomar otras prolongaciones favorables para hacer la misma comprobación. No hace falta que una única prolongación auxiliar siga siendo válida durante toda la construcción.

La construcción termina por la buena fundación de las palabras físicas. Las tres raíces se abren en el orden \(A,B,C\), y sus primeros enteros son estrictamente crecientes, por los umbrales de las partidas. Se han obtenido tres árboles distintos y cada par es azul por la favorabilidad. Esto prueba la existencia del triángulo.

## 6. Si falta un papel favorable para cada tipo

Supongamos que para cada tipo hay por lo menos un papel con posición inicial desfavorable. Elegimos uno por tipo. Hay solo finitos juegos que proteger. Construiremos un conjunto rojo de tipo de orden completo.

### 6.1. Selecciones auxiliares

Se hace crecer un árbol de prefijos físicos a partir del prefijo vacío. Cada etapa extiende en profundidad un prefijo ya creado hasta la siguiente hoja seleccionada inclusive. Cuando no queda ninguna hoja seleccionada por construir se completa una sola vez la cola sin marcas. Todos los primeros enteros nuevos de las respuestas superan todos los datos numéricos usados en las etapas anteriores y en lo ya construido de la actual. Si una respuesta incluye varios enteros, se cuenta el máximo de todos ellos para los umbrales posteriores.

La raíz se selecciona. Cada operación ordinaria seleccionada se abre con un número \(l\ge1\) de hijos seleccionados que podemos fijar libremente. Los hijos no seleccionados se completan sin elecciones de nuevas marcas.

Una operación épsilon seleccionada empieza con presupuesto ordinal \(\rho=e\) y estado \(x_*\). Todos sus estados auxiliares tienen grado \(K\). En un prefijo completo con presupuesto \(\rho\) exigimos capacidad al menos \(K+\rho\). Esto se cumple al empezar porque \(K+e=e\).

* Si \(\rho>0\), se elige libremente \(\tau<\rho\). Se aplicará (3) con un conjunto grande \(A\) que se precisa abajo, pidiendo una entrada \(y\) de grado \(K\) con capacidad al menos \(K+\tau\), con \(\pi y\in A\) y \(A\in U(y)\). Se selecciona el hijo y se le transmite la exigencia grande de dejar al terminar un estado \(y[v]\) de capacidad al menos \(K+\tau\). Se continuará con presupuesto \(\tau\).
* Si \(\rho=0\), se completa la operación mediante \(V(x)\) sin más selecciones.

Al extender un prefijo se atienden infinitas veces todas las posibilidades estructurales de la primera etapa nueva, en un orden justo. Esas posibilidades son las elecciones de \(l\) y \(\tau\) en el camino a la próxima marca. Son numerables, pues al abrir una tarea seleccionada se va hasta una primera hoja seleccionada pasando por a lo sumo tres operaciones anidadas. Las tareas intermedias sin marcas se completan sin decisiones estructurales. Cada prefijo lleva los presupuestos ya comprometidos para las continuaciones después de los hijos que se estén construyendo. Se pueden enumerar los prefijos a medida que se crean y atender por rondas los primeros índices de prefijo y de posibilidad, repitiendo las solicitudes. No hay ninguna rama infinita en la construcción de una palabra.

### 6.2. Mantener la desfavorabilidad al quitar marcas

Explicamos la regla simultánea de elección. En dos ramas que empezaron en etapas distintas se podrán omitir marcas de la selección auxiliar. En un nodo ordinario se conservarán los índices de hijos que todavía conduzcan a una marca. En una operación épsilon solo se conservarán las entradas que conduzcan a una marca. Para cada una se podrá anunciar un grado menor que el actual, si es especial, o el mismo, si es ordinaria. La entrada que verá la partida será la proyección de la entrada auxiliar al grado que se acaba de anunciar. El estado posterior al hijo será la correspondiente proyección del auxiliar. Se imponen para ello al hijo las identidades de proyección de las aplicaciones para todos los grados utilizados, en número finito.

Al iniciar una respuesta auxiliar podemos considerar todas las historias desfavorables de los juegos elegidos que se hayan podido construir con los datos ya disponibles. Hay solo finitas. En efecto, solo se han realizado finitas etapas y cada una ha escrito una palabra finita de datos físicos. Las sublistas de índices en un nodo ordinario son finitas en número, igual que sus posibles etiquetas. Un paquete de hijos omitidos solo puede estar formado por datos ya escritos. Las entradas de grado positivo que se hayan podido comunicar pertenecen a las proyecciones de las finitas entradas auxiliares anteriores. Los estados posteriores se recuperan con las aplicaciones fijadas en esas entradas. Aunque el espacio abstracto de ultrafiltros pueda ser no numerable, no se incluyen en las historias estados arbitrarios. Cada respuesta usa al menos un dato físico nuevo.

Para cada historia posible se imponen las condiciones que conservan la desfavorabilidad. También se conservan las condiciones pendientes que fueron transmitidas desde tareas mayores.

* En una hoja se intersecan las condiciones grandes. En una operación ordinaria con \(l\) hijos seleccionados se consideran todos los subpedidos de tamaño a lo sumo \(l\), todas las listas de etiquetas de esos tamaños y todas las subtuplas que conservan el máximo. Las condiciones son grandes en la tupla auxiliar por la regla de las subtuplas ordenadas.
* Si en una interpretación posible una tarea entera se lee sin selección, se impone desde su comienzo la condición grande sobre el resultado completo que conserva la desfavorabilidad de esa respuesta. Se transmite según la sección 4. Si la tarea auxiliar tampoco tiene selección se la toma directamente de su ultrafiltro de referencia.
* En una operación épsilon mantenemos, en el estado auxiliar \(x\), una lista finita de exigencias grandes sobre \(X_{K-1}\). Cada una viene de la historia en la que se inició una respuesta que podría no haber terminado todavía en la lectura con menos marcas. Se agregan las exigencias de las posibles respuestas nuevas. Se toma como \(A\) de 6.1 su intersección, junto con la condición de umbral.

Detallamos este último punto. Una respuesta especial de destino \(j\) tiene una condición grande sobre \(X_j\). Se toma su preimagen en \(X_{K-1}\). Para una respuesta ordinaria desde grado \(d\) hay una condición \(D\) sobre \(X_{d-1}\) como en (7) que asegura que toda respuesta permitida conserva la desfavorabilidad. Se toma su preimagen en \(X_{K-1}\). Para una terminación se toma la preimagen de su condición sobre la palabra completa a través de \(b\) y la proyección a \(X_0\). Al iniciar cada una de estas respuestas, la preimagen es grande en el estado auxiliar porque el estado de la partida es su proyección. Esto incluye el comienzo de la operación.

Si se elige un hijo auxiliar \(y\), la condición \(\pi y\in A\) permite que ese hijo se conserve como siguiente selección en cualquiera de esas interpretaciones. Para una respuesta ordinaria también se necesita \(D\in U(\pi^{K-d}y)\), que se sigue de \(A\in U(y)\) y (2). Las capacidades se conservan en la proyección por el lema 2. La condición \(A\in U(y)\) permite, además, que ese hijo se omita. En efecto, podemos imponer al hijo el requisito grande
\[
                             A\in y[v].
\]
En el nuevo estado auxiliar se pueden volver a exigir todos los mismos conjuntos, con las localizaciones y prefijos físicos ya incorporados. No hay que descartar una exigencia antigua aunque solo algunas interpretaciones sigan usándola. Al llegar al presupuesto cero, una terminación compatible con todas las terminaciones pendientes se elige en \(V(x)\). Las peticiones de entradas que ya no se vayan a conservar no necesitan respuesta. Las exigencias sobre terminaciones y sobre palabras completas se han mantenido hasta este punto.

Al volver a un prefijo antiguo para darle otra prolongación se conservan las restricciones que tenía entonces. Se añaden las de las nuevas historias posibles. Si en la lectura final hubiera habido un cambio de rama entre dos de las etapas que una respuesta iba a abarcar, la última hoja antes del cambio se conservaría como marca. Esa respuesta larga ya no pertenecería a la lectura. La interpretación que retiene la marca está entre las que se protegieron al pedir los hijos que la contienen.

El [lema para peticiones simultáneas](lean/Reservas.lean) comprueba en particular la elección de la misma entrada auxiliar para un número finito de solicitudes de grados diferentes, tanto si se conserva el hijo como si se omite. Se justifica así por inducción que todas las elecciones de cada etapa son posibles. La petición de una respuesta que abarque muchos hijos se considera cuando empieza el **primero** de ellos, aunque en la proyección el hijo seleccionado se conozca después. Durante los hijos omitidos esa partida no cede el turno, por lo que no se necesita conocer ninguna decisión futura de la otra palabra para fijar la condición inicial. Al imponer condiciones sobre un hijo se usan sus valores físicos completos. Las operaciones inferiores se tratan mediante el mismo procedimiento, por descenso en la altura reducida.

### 6.3. Lectura de dos ramas

Dos resultados con el mismo primer entero forman un par rojo por normalización. Si sus primeros enteros son distintos, sus etapas son disjuntas. En el orden de creación de las etapas, reunimos las etapas consecutivas de una misma rama en tramos. En cada árbol conservamos como marcas las últimas hojas de sus tramos no finales. Son marcas auxiliares, pues solo la última etapa de una rama acaba sin marca. Los tramos se alternan desde el menor y hay un tramo final sin marcas posteriores en cada rama.

Así se obtiene un par de selecciones reducidas con cantidades correctas. Consideramos su testigo canónico, su tipo y el papel desfavorable elegido para ese tipo. A cada hijo conservado en una operación ordinaria le damos la etiqueta que tiene en el árbol común del testigo para ese papel. En las operaciones épsilon anunciamos los grados y la distinción entre entradas especiales y ordinarias prescritos por el mismo registro. Por 6.2 la lectura es una partida legal. En cada respuesta la historia anterior ya estaba disponible al empezar la respuesta auxiliar correspondiente. Las condiciones sobre tramos largos se conservaron al omitir hijos. Por inducción la partida sigue siendo desfavorable hasta su terminal. Dado que el tipo, el papel, los anuncios y las cantidades son los correctos, su par solo puede ser rojo.

### 6.4. Tipo de orden de la familia construida

Después de una etapa consideremos la lista de tareas seleccionadas aún pendientes, en el orden en que se ejecutarán, suprimiendo el trabajo intermedio sin marcas. Una operación ordinaria ya abierta aporta sus hijos seleccionados pendientes. Una operación épsilon ya abierta aporta, detrás del hijo en curso, su presupuesto comprometido para los hijos futuros. Asignamos factores a las tareas pendientes.

* Una hoja aporta \(\omega\).
* Una operación ordinaria aún sin abrir, cuyos hijos tienen tipo \(b\), aporta \(b^\omega\).
* Una operación épsilon, desde su comienzo o con presupuesto pendiente \(\rho\), aporta \(b^\rho\). Para presupuesto cero este factor es 1.

Sea \(P\) el producto de esos factores en orden inverso, con producto vacío 1. Afirmamos que las terminaciones a partir del prefijo tienen tipo al menos \(P\). La primera decisión estructural en una operación ordinaria sustituye \(b^\omega\) por \(b^l\). En una operación épsilon de presupuesto positivo sustituye \(b^\rho\) por \(b^\tau b=b^{\tau+1}\). En los dos casos el supremo sobre las alternativas es el factor inicial. Puesto que la primera tarea de ejecución es el factor situado más a la derecha, esas igualdades de supremos se conservan al multiplicar por los factores de las demás tareas a la izquierda.

Continuando hasta la primera hoja pendiente, el supremo sobre las posibilidades estructurales de la etapa, justo antes de suprimir esa hoja, sigue siendo \(P\). Para cada una de esas posibilidades el producto tiene forma \(P'\cdot\omega\) y después de emitir la hoja vale \(P'<P\). Por inducción en \(P\), cada realización de esa etapa ofrece terminaciones de tipo al menos \(P'\). Hubo infinitas realizaciones alternativas con las mismas decisiones estructurales. Se ordenan por el primer dato físico nuevo, que aumenta estrictamente con el orden de creación de la etapa. Por ello, juntas ofrecen al menos \(P'\cdot\omega\). El supremo sobre las posibilidades da la afirmación. Para \(P=1\) basta la terminación única del tramo sin marcas.

Al comenzar, \(P=H(\gamma)\), lo que prueba que la familia roja tiene el tipo exigido.

## 7. Conclusión

Si no hay triángulo azul, la sección 5 excluye que algún tipo tenga los tres papeles favorables. Entonces se aplica la sección 6. La cota \(D=15\) da \(L=40\) y \(K=162\). Por la igualdad \(F_K(e)=e\) del lema 1, esta misma elección permite todas las operaciones épsilon indicadas. No se necesita anunciar por anticipado una selección completa de tamaño desconocido. Esto demuestra (1).

Las referencias para el juego a altura finita y el origen de la estrategia de tres partidas se recogen en [la reducción](reduccion.md). Las torres de ultrafiltros, su condición de capacidad y la transferencia presentada aquí forman parte de este borrador.
