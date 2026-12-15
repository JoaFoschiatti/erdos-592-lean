# Coordinación de tres parejas de árboles y el caso de exponente superior 3

La [verificación por lenguajes](verificacion/lecturas.md) da una cota de 15 para el criterio de la sección 2 cuando \(h=3\). Esta nota prueba que entonces \(\Omega_3\to(\Omega_3,3)^2\), donde \(\Omega_3=\omega^{\omega^3}\). La construcción admite estrategias que dependen de la historia numérica. La [transferencia general](epsilon.md) incluye este mismo caso y los de sumandos épsilon.

## 1. Orden, color y representación

Escribo \(\alpha\to(\alpha,3)^2\) si toda coloración roja y azul de los pares de \(\alpha\) admite un subconjunto rojo de tipo de orden \(\alpha\) o un triángulo azul. El subconjunto hereda el orden del ordinal. La distinción es esencial, ya que todos los ordinales infinitos considerados aquí son numerables.

Para \(h\) entero no negativo tomo \(\Omega_h=\omega^{\omega^h}\). Sea \(W_0=\mathbb N\) con su orden habitual y, recursivamente,

\[
 W_{r+1}=\coprod_{M\ge 1} W_r^{M+1}.
\]

Los sumandos están en orden de \(M\) y cada potencia finita en orden lexicográfico, con la primera coordenada como la más significativa. Un elemento es un árbol plano de altura \(r+1\), con hijos \(0,\ldots,M\) en la raíz y números naturales en las hojas. Cada nodo interno tiene su propio parámetro \(M\). Por inducción, el tipo de orden de \(W_r\) es \(\Omega_r\), pues el sumando de índice \(M\) tiene tipo \(\omega^{\omega^r (M+1)}\) y la suma de estos tipos es \(\omega^{\omega^{r+1}}\).

Suponemos que no hay triángulo azul. Podemos trabajar con una coloración en la que los pares con igual parámetro de raíz sean rojos. Para el sumando de índice \(M\) elegimos \(u=\omega^{h-1}(M+1)\), de modo que \(u<\omega^h\). Aplicamos el [lema de normalización](casos_conocidos.md) en intervalos sucesivos de tipo \(\omega^{u+u}\) y transportamos los colores entre las copias rojas.

## 2. El criterio de coordinación

Un árbol de selección de altura \(h\) tiene todas sus hojas a profundidad \(h\), puede tener nodos con un único hijo y lleva orden entre hermanos. Si sus hojas son \(u_1,\ldots,u_n\), su palabra de separaciones consta de \(n-1\) letras. La letra en la posición \(i\) es la altura del ancestro común más bajo de \(u_i,u_{i+1}\), medida desde las hojas. Las letras están entre \(1\) y \(h\). Cualquier palabra de este alfabeto determina un árbol de selección único, salvo isomorfismo. Basta cortar en las letras \(h\), repetir dentro de cada trozo con \(h-1\) y conservar los nodos unarios.

En un par ordenado de árboles llamamos \(X\) al primero e \(Y\) al segundo. En el caso interior hay \(n\) hojas marcadas en \(X\) y \(n-1\) en \(Y\). Para \(n\ge 2\), escribimos

\[
 w=x_1 y_1 x_2 y_2\cdots x_{n-2}y_{n-2}x_{n-1},
\]

donde las \(x\) y las \(y\) son las dos palabras de separaciones. Las posiciones impares pertenecen a \(X\). Usamos una copia de \(w\) para cada uno de los pares \(AB,AC,BC\), cuyos vértices están ordenados \(A<B<C\). En cada par, el papel de \(X\) corresponde al vértice menor.

Una **coordinación** fija en cada vértice un orden común para las dos listas de marcas. Preserva el orden de cada lista. Una marca puede pertenecer a una o a las dos listas. En este último caso se llama doble. Hay dos requisitos.

1. Las dos selecciones de cada vértice se obtienen por restricción de un mismo árbol de selección. Al restringir, se conservan los ancestros de las hojas elegidas, incluidos los nodos unarios.
2. Los tres pares pueden leerse simultáneamente. En cada par las marcas alternan desde el menor. Tras su última marca, cada árbol tiene un tramo final que también ocupa un turno. El turno pasa al otro vértice en cada marca del par y al terminar el árbol. Un vértice solo avanza si tiene el turno en sus dos pares todavía activos.

La lectura tiene una descripción breve. Al principio el orden de los turnos es \((A,B,C)\). En un orden \((a,b,c)\), la siguiente marca de \(a\) puede ser simple para \(b\), con nuevo orden \((b,a,c)\), o doble, con nuevo orden \((b,c,a)\). Una simple para \(c\) produciría un ciclo de tres turnos. En el caso interior termina primero \(C\), luego \(B\) y por último \(A\). Una vez terminado \(C\), el resto del par \(AB\) se completa sin interferencia.

> **Criterio.** Sea \(h\ge1\) finito. Supongamos que existe un número \(D\) tal que toda palabra de longitud impar positiva sobre \(\{1,\ldots,h\}\), repetida en los tres pares, admite una coordinación con a lo sumo \(D\) marcas dobles en total. Entonces
> \[
>  \Omega_h\to(\Omega_h,3)^2.
> \]

El punto del criterio es que la hipótesis habla de tres palabras iguales. En la aplicación las tres partidas pueden dar palabras diferentes, incluso de longitudes diferentes. Las secciones 3 y 5 explican el paso entre ambas situaciones.

## 3. Cómo pasar de palabras iguales a palabras distintas

### 3.1. Compatibilidad de dos selecciones en un vértice

En el orden común de marcas de un vértice consideremos los huecos entre marcas consecutivas. Para cada hueco y cada lista hay una altura exigida si el hueco está entre dos marcas consecutivas de esa lista. Fuera del intervalo que cubre la lista no hay exigencia. Asignamos al hueco la menor de las alturas exigidas, con valor \(h\) si no hay ninguna.

La asignación es compatible exactamente cuando, para cada pareja consecutiva de una lista, el máximo de las alturas asignadas entre sus dos marcas es la altura exigida. En efecto, el máximo es la altura del ancestro común al restringir el árbol. Ninguna asignación compatible podría aumentar la altura de un hueco por encima de la regla del mínimo. Si alguna exigencia queda insatisfecha con esa regla, todas las asignaciones fallan.

Hay otra descripción útil de la misma construcción. A altura \(r\), dos hojas consecutivas pertenecen al mismo subárbol de altura \(r\) si alguna de las listas obliga a que estén juntas, es decir, si el intervalo entre dos de sus marcas con separación \(\le r\) cubre ese hueco. Para \(r<h\), las clases resultan de reunir las envolventes convexas de los grupos de cada lista a altura \(r\) que se superponen. Esta descripción conserva exactamente los grupos de cada lista cuando la asignación es compatible.

### 3.2. Fases

Dividimos la lectura en fases, cada una de las cuales consta de una alternancia de simples entre dos vértices, posiblemente vacía, y una doble. Para cerrar la última fase contamos el fin de \(C\) como una doble artificial. Después solo queda el resto de \(AB\). Con \(D\) dobles reales hay a lo sumo \(D+1\) fases.

En cada fase cada vértice emite como máximo una serie de simples seguidas para el mismo compañero y, a lo sumo, una doble al final. Para cada vértice damos un identificador distinto a cada serie de simples y a cada doble, en su orden cronológico. El resto de \(AB\) recibe también un identificador por vértice. Se omiten las series vacías. La doble artificial señala el final y no es una hoja. Como el número de fases es acotado, hay un número finito de identificadores posibles.

Para cada palabra elegimos una coordinación testigo, por ejemplo la primera en un orden fijo de las posibilidades finitas. Guardamos los siguientes datos.

* El orden inicial, el vértice de cada doble, la paridad del número de simples por fase y si hay cero, una o al menos dos simples de cada vértice. Se registra de igual manera el tramo que sigue al final de \(C\).
* Por cada lista en cada vértice, la sucesión de identificadores que aparecen. Para cada serie del mismo identificador guardamos el máximo de las separaciones internas de esa lista, o cero si solo hay una marca. Guardamos también la separación entre el último elemento de cada serie y el primero de la siguiente en la lista.

Llamemos *tipo* a este registro finito. Para \(h,D\) fijos hay solo un número finito de tipos. Una palabra, como modelo repetido en las tres aristas, proporciona información para los tres papeles. A cada partida le pediremos únicamente los datos de su papel.

**Lema de mezcla.** Si las palabras de tres partidas tienen el mismo tipo, se obtiene una coordinación tomando en cada par sus propias series, con su longitud real y en el papel que corresponde a ese par.

**Prueba.** En una fase la pareja activa aporta todas las simples. Por tanto la alternancia y la paridad son las de una sola partida. La doble reúne la siguiente marca del vértice indicado en los dos pares en que participa. Cada proyección conserva exactamente su sucesión local. El tramo final también lo da una sola partida. Así se preservan los turnos.

Verifiquemos las alturas. En una serie de simples de una lista, la otra lista tiene a lo sumo una exigencia que la atraviesa. Si existe, es una separación entre dos identificadores consecutivos de esa otra lista. Todas las separaciones internas de la serie deben estar por debajo de esa cota o igualarla. Esto solo depende de su máximo. A su vez, el máximo que la serie aporta a la exigencia de la otra lista es el mínimo de aquel máximo y la cota. Los huecos entre series del orden común reciben la menor de las exigencias que los atraviesan, determinadas por las separaciones entre identificadores. Una doble no tiene huecos internos. Por lo tanto todos los ensayos del apartado 3.1 dan el mismo resultado que en la coordinación testigo. Esto prueba el lema. \(\square\)

## 4. Un juego finito en cada rama

### 4.1. Reglas

Dos jugadores, el Arquitecto y el Constructor, producen un par de árboles de \(W_h\) en profundidad, de izquierda a derecha. El primero en comenzar es el menor. En cada raíz el Arquitecto pide un número \(r\ge0\) de hijos seleccionados. En cada otro nodo interno seleccionado pide \(r\ge1\). En un nodo no seleccionado necesariamente \(r=0\).

El Constructor elige una tupla estrictamente creciente
\[
 (m_1,\ldots,m_r,M)
\]
de números naturales mayores que todos los usados antes en esa partida, con \(M\ge1\). El nodo tiene los hijos \(0,\ldots,M\), de los cuales se seleccionan exactamente los de índices \(m_1,\ldots,m_r\). La aridad física es siempre \(M+1\). Los descendientes de un nodo no seleccionado quedan sin seleccionar. En una hoja, el Constructor elige un único número nuevo y mayor, sea o no una marca. Las hojas seleccionadas son precisamente las marcas.

Se cambia de árbol en cada marca y al terminar un árbol. Tras la primera terminación se completa el otro. Exigimos para ganar que el número de marcas del segundo árbol sea igual al del primero (caso exterior) o uno menos (caso interior), y que el par construido sea azul. Gana el Arquitecto si se cumplen ambos requisitos. El Constructor gana en los demás casos.

El último hijo de cada nodo es no seleccionado. De ahí que haya hojas en el tramo final de cada árbol. Con la condición sobre los números de marcas, cada marca es el último punto de un tramo no final en la alternancia de las dos listas de hojas. La comparación de las raíces coincide con el orden de comienzo, pues todos los números del primer turno preceden a los del segundo.

Toda partida acaba. En el bosque de tareas pendientes contamos un término \(\omega^r\) por cada raíz de subárbol aún no construido, de altura \(r\), y sumamos en orden decreciente de los exponentes. Al construir un nodo se reemplaza un término por una suma finita de términos de grado menor, o se lo elimina. El ordinal resultante disminuye estrictamente. Cada pedido del Arquitecto va acompañado de una única respuesta.

### 4.2. Elecciones grandes y predicciones finitas

Fijemos un ultrafiltro libre \(\mathcal U\) sobre los naturales. Decimos que una propiedad de una tupla de longitud \(s\) vale *casi siempre* si vale con cuantificadores anidados
\[
 (\mathcal U n_1)\cdots(\mathcal U n_s)\ P(n_1,\ldots,n_s),
\]
en ese orden. El cuantificador \((\mathcal U n)\) significa que el conjunto de \(n\) que satisfacen la condición pertenece al ultrafiltro. Las siguientes tres observaciones se deducen por inducción sobre \(s\).

1. Para cada longitud, los conjuntos grandes forman un ultrafiltro. Se pueden satisfacer a la vez finitas condiciones grandes. Las tuplas estrictamente crecientes por encima de cualquier cota fija son grandes.
2. Si se fija una sublista de posiciones en orden creciente, la preimagen de una condición grande sobre esa sublista es grande. Cada cuantificador de una posición omitida actúa sobre una condición constante en esa variable.
3. Toda función con imagen finita tiene un valor que toma casi siempre.

Clasificamos las posiciones por recursión bien fundada. Una posición terminal es favorable al Arquitecto si ganó. En una posición no terminal es favorable si existe un pedido legal que deja una posición favorable para casi todas las respuestas del Constructor. En las hojas y nodos sin elección se considera el único pedido permitido. Si una posición no es favorable, para **cada** pedido legal casi todas las respuestas conservan esa situación.

En las posiciones favorables fijamos un pedido testigo. Restringimos las respuestas a las que conservan la condición favorable, que forman un conjunto grande. Toda partida que respete esas restricciones termina con victoria del Arquitecto.

**Predicción.** Desde cualquier posición favorable, una función finita de la partida terminada puede fijarse reduciendo, en cada posición futura, el conjunto de respuestas permitidas a otro conjunto grande. Para probarlo asignamos primero a cada terminal su valor y, hacia atrás, a cada posición el valor de casi todas sus extensiones de un paso. Basta conservar las respuestas que mantienen el valor asignado. En cada posición se puede volver a aplicar la operación sin perder las predicciones anteriores. Los pedidos ya fijados no cambian.

Esta operación también permite anunciar, antes de elegir la tupla de un nodo, información finita de cada uno de sus \(r\) hijos seleccionados. El número \(r\) se conoce al hacer la predicción. Su posible falta de una cota uniforme a lo largo de todas las partidas no afecta a la finitud en esa posición.

## 5. De una posición inicial favorable a un triángulo

Fijamos por predicción la alternativa exterior, interior con una sola marca inicial, o interior con al menos dos. En el caso exterior distinguimos además si el primer árbol tiene cero marcas. En el interior con al menos dos aplicamos la hipótesis del criterio y predecimos el tipo finito del apartado 3.2. Iniciamos tres partidas con estas mismas restricciones y asignamos los papeles \(AB,AC,BC\).

En cada árbol físico se leen dos decoraciones, una por partida. Cuando un nodo ha de construirse, las dos partidas que lo leen ya conocen sus pedidos respectivos. Dados los dos pedidos y un orden común que entrelace sus listas de hijos, con las coincidencias especificadas, sean \(s\) los índices de hijos distintos en esa unión. Se eligen en orden \(s+1\) números, el último de los cuales será el mismo máximo en ambas decoraciones. Cada tupla solicitada es una proyección ordenada de la tupla común. Por 4.2 se satisfacen simultáneamente las dos condiciones grandes, por encima de todos los números usados en las tres partidas. En una hoja se hace lo mismo con un número. Los hijos físicos ajenos a ambas listas se rellenan en su orden, con todos sus descendientes.

### 5.1. Caso interior con al menos dos marcas iniciales

En cada nodo marcado por al menos una partida predecimos, para cada hijo seleccionado y por separado en ambas partidas, los identificadores de 3.2 que aparecerán bajo ese hijo. También registramos el caso en que una lista está vacía. Los identificadores de simples de una misma serie los usa una única lista de ese vértice. Un identificador compartido por las dos listas designa una sola doble.

Esto basta para entrelazar los hijos antes de conocer sus aridades futuras. Dentro de una lista las hojas de cada hijo forman un intervalo. Las posiciones relativas de los extremos de esos intervalos frente a la otra lista se conocen comparando los identificadores. En caso de igualdad entre listas se trata de la misma doble. Dentro de una misma lista se conoce el orden de los hijos incluso si sus extremos están en una misma serie de simples. Tomamos las componentes formadas al reunir intervalos que se superponen en su envolvente convexa dentro del orden común. Según 3.1 son exactamente los hijos del árbol común con la asignación del mínimo. Cada componente contiene a lo sumo un hijo por lista.

Para justificar el último punto y la coherencia de todo el proceso, en cualquier instante prolongamos mentalmente cada una de las tres partidas por separado con respuestas permitidas. Tales prolongaciones existen por 4.2 y la terminación. Sus tres palabras tienen el mismo tipo. El lema de mezcla proporciona un orden de marcas compatible. En cada nodo ya construido la regla de componentes depende solo de los identificadores que se predijeron allí. Por tanto, por inducción desde la raíz, sus coincidencias y orden de hijos ya decididos son los de esa mezcla, cualesquiera sean las prolongaciones. Al construir el nodo actual, las componentes deben cumplir la condición de una sola aparición de cada lista y extender las decisiones previas. Las prolongaciones auxiliares se usan exclusivamente para esta comprobación. Los valores numéricos reales se eligen por la intersección de las dos condiciones grandes.

Por el mismo argumento, la marca que se encuentra al avanzar en profundidad es siempre una de las que prescribe la lectura de fases. Un árbol terminado tampoco puede tener pendientes marcas en la otra lectura de ese vértice. Mientras se construyen nodos sin marca, ambas partidas de ese árbol conservan el turno. De modo que los turnos no entran en un ciclo. El argumento de terminación de 4.1 se aplica al bosque físico de tres árboles. La lectura produce tres pares azules sobre tres árboles distintos y con parámetros de raíz crecientes. Es un triángulo azul.

### 5.2. Casos cortos y exterior

En el interior con una marca del primero y ninguna del segundo, se hace coincidir la única marca de \(A\) para ambas partidas. A continuación \(B\) emite una marca para \(C\). Se termina en el orden \(C,B,A\). La ruta única a una hoja marcada puede compartirse eligiendo el mismo índice en cada nodo de esa ruta.

Si no hay marcas en el caso exterior se terminan los árboles sucesivamente en el orden \(A,B,C\). Si las hay, en cada vértice se ordenan sus dos compañeros de menor a mayor. Se hace coincidir la última marca para el compañero menor con la primera para el mayor. Esto puede decidirse al construir cada nodo de la ruta compartida. Se ponen los hijos exclusivos de la primera lista, el último hijo de esa lista que es también el primero de la segunda, y los hijos exclusivos de la segunda. En la ruta compartida se repite la operación hasta una hoja.

Si los tres pares tienen respectivamente \(m,n,p\ge1\) marcas por árbol, las listas resultantes son
\[
 A: B^{m-1}D C^{n-1},\qquad
 B: A^{m-1}D C^{p-1},\qquad
 C: A^{n-1}D B^{p-1}.
\]
Aquí \(D\) es una doble y las potencias indican repeticiones. Primero hay \(m-1\) vueltas de \(A,B\), después las dobles de \(A\) y \(B\), luego \(n-1\) vueltas de \(C,A\) y la doble de \(C\). Termina \(A\), siguen las \(p-1\) vueltas de \(B,C\) y terminan \(B,C\). Es una comprobación a posteriori de los turnos. La elección de los hijos nunca requiere conocer de antemano \(m,n,p\).

## 6. De una posición inicial desfavorable a una copia roja

Describimos la construcción para dejar explícito por qué la selección simultánea alcanza el tipo de orden completo.

Mantenemos un árbol de prefijos físicos con una selección auxiliar. En una etapa elegimos un prefijo existente y lo prolongamos en profundidad hasta la siguiente hoja seleccionada inclusive. Si no quedan hojas seleccionadas por construir, se completa la cola sin marcas en una única etapa final. Partimos también del prefijo vacío. Cada nodo interno seleccionado recién abierto recibe un número positivo de hijos seleccionados mayor que todos los grados seleccionados ya usados. En los nodos no seleccionados la lista es vacía. Las etiquetas numéricas nuevas superan todas las usadas en cualquier etapa previa. Los prefijos se conservan al ramificar.

En cada prefijo que aún espera una marca, incluido el vacío, hacemos infinitas prolongaciones alternativas mediante una enumeración justa de las solicitudes. Por ejemplo, se numera cada prefijo al crearlo y en la ronda \(j\) se atiende una vez cada prefijo no final con número menor o igual que \(j\). Una cola final solo se completa una vez por prefijo. No existe rama infinita de construcción de un árbol físico, por el descenso ordinal de 4.1.

**Elección simultánea.** Al dar una tupla auxiliar de longitud \(r+1\) a un nodo, fijemos una cota \(N\) para todo número usado hasta entonces. Hay un número finito de historias de las partidas con elementos a lo sumo \(N\). Cada movimiento usa al menos un número nuevo y los pedidos anteriores se recuperan de las longitudes. Para cada historia desfavorable, cada pedido legal de tamaño a lo sumo \(r\) y cada subtupla que preserve el máximo y tenga ese tamaño de selección, exigimos que la respuesta mantenga la posición desfavorable. Se consideran solo historias del tipo de nodo que corresponde. Por 4.2 son finitas condiciones grandes sobre la tupla auxiliar. En las hojas se procede igualmente con un número. Así se conserva una respuesta válida aunque después se eliminen índices de hijos.

Sean \(T,S\) dos resultados terminales con parámetros de raíz distintos. Sus etapas iniciales son distintas y no comparten etapas. Dentro de cada etapa se asigna un intervalo de números nuevos, separado de los de las demás etapas. Al leer juntas las etapas de ambas ramas por orden de creación, los tramos de un mismo árbol consisten en una o más etapas seguidas. Marcamos la última hoja de cada tramo no final de cada árbol. Las nuevas marcas son un subconjunto de las auxiliares, pues la única etapa que acaba sin marca es la final. En cada nodo se conservan precisamente los índices que llevan a una de estas marcas y se mantiene el máximo físico. La lectura conjunta es una partida legal, con la alternancia correcta y todos los números anteriores disponibles cuando se eligió la tupla auxiliar. Por inducción la partida sigue siendo desfavorable hasta el final. Su par es rojo. Los pares con igual parámetro de raíz son rojos por normalización.

**Tipo de orden.** Suprimimos ahora las ramas no seleccionadas de cada resultado y comprimimos los índices de los hijos restantes conservando su orden. En este párrafo se permite aridad uno en los árboles comprimidos. La ordenación por aridad y después lexicográfica sigue teniendo tipo \(\Omega_h\). Los árboles completos y sus comprimidos se comparan en el mismo sentido. En la primera etapa donde difieren dos elecciones, el primer dato físico nuevo, sea máximo de nodo o etiqueta de hoja, crece con la etapa. También crece el primer grado seleccionado nuevo, o la primera etiqueta de hoja seleccionada si no hay un nodo seleccionado nuevo antes. El camino físico hasta la primera posición seleccionada aún pendiente está determinado por el prefijo anterior. La unicidad de la cola final evita duplicados.

Para un subárbol seleccionado aún sin abrir, de altura \(r\), las posibles realizaciones comprimidas tienen tipo al menos \(\Omega_r\), después de fijar el prefijo anterior. Para altura cero hay infinitas etiquetas. Para altura \(r+1\) se puede empezar en una etapa con un grado \(q\ge m+1\) arbitrariamente grande y completar de alguna manera el primer hijo. Los otros \(q-1\) hijos están sin abrir. Por inducción, cada uno tiene un conjunto de realizaciones de tipo al menos \(\Omega_r\), incluso después de fijar los anteriores. Se obtiene un producto lexicográfico de tipo al menos \(\Omega_r^m\). Al tomar el supremo sobre \(m\) se obtiene \(\Omega_{r+1}\). El mismo razonamiento vale si a cada realización se le agrega una continuación posterior elegida cualquiera. Aplicado en la raíz, da la copia roja completa.

Las secciones 5 y 6 prueban el criterio de la sección 2. Los certificados de [lecturas](verificacion/lecturas.md) y [tramos](verificacion/factores.md) comprueban su hipótesis para \(h=3\) y \(D=15\). Se obtiene así la relación positiva para \(\Omega_3\).

## 7. Referencias y procedencia

El problema es el de [Erdős, 1987, problema 1, p. 223](https://www.renyi.hu/~p_erdos/1987-28.pdf#page=1). El enfoque con árboles y partidas procede de [R. Schipperus, *Countable partition ordinals*, 2010](https://doi.org/10.1016/j.apal.2009.12.007). Una cota de Erdős y Milner que también bastaría en la sección 1 está en la [formalización de Larson y Specker](https://isa-afp.org/entries/Ordinal_Partitions.html).

La convención coherente de aridades, la construcción por etapas y la lectura de turnos se basan en las notas de Plasma AI sobre [árboles sucesores](https://erdosproblems.ai/wiki/research/erdos_592/successor_tree_interface), [el caso del Constructor](https://erdosproblems.ai/wiki/research/erdos_592/successor_builder_theorem) y [las tres partidas](https://erdosproblems.ai/wiki/research/erdos_592/height_three_attack). Las notas son trabajo en curso. La idea de predecir posiciones discretas también aparece para altura dos en la [formalización de Ali Uyar](https://aliuyar.dev/math/ordinal-ramsey-erdos-118-591-lean4/). Aquí se propone combinar el número acotado de dobles con el lema de mezcla, la predicción por ultrafiltros y la regla de envolventes convexas. No se afirma prioridad ni revisión externa.
