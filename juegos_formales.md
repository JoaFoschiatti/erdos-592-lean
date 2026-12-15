# Las partidas y el rango de los procesos

Esta nota sigue la versión de la demostración que se ha formalizado en Lean. Utiliza los mismos órdenes y las mismas torres de ultrafiltros de la [transferencia por partidas](epsilon.md). Cambia la manera de tratar las marcas que se conservan. En lugar de mantener todas las interpretaciones posibles de una familia de palabras durante la construcción, se juega primero una partida auxiliar que puede decidir si emite o no cada marca. Si resulta favorable al azul, se proyecta cada palabra de esa partida. Si resulta desfavorable, da directamente la familia roja.

La segunda mitad de la nota obtiene también las relaciones positivas para uno y dos sumandos de Cantor, publicadas por Schipperus. En el caso de tres sumandos la operación con varias entradas compartidas aprovecha la igualdad \(\omega^e=e\). Para uno y dos basta una operación en la que se comparte un único hijo por vértice.

## 1. Una partida sobre dos procesos

Un proceso es un árbol bien fundado de instrucciones. Al terminar devuelve un valor. Una elección permite al Arquitecto elegir la continuación entre las disponibles. Una consulta con filtro \(F\) solicita una respuesta y prescribe la continuación para cada respuesta posible. Una marca emite una señal y continúa. Se pueden componer procesos sustituyendo cada devolución por la continuación que corresponda a ese valor.

Un conjunto de respuestas es frecuente para \(F\) si corta todo miembro de \(F\). En una consulta el Arquitecto ofrece un conjunto frecuente y el Constructor elige un elemento de ese conjunto. Una posición es favorable si el Arquitecto puede forzar la condición terminal. En una elección basta con que sea favorable una opción. En una consulta se pide que sea frecuente el conjunto de respuestas favorables. Para un ultrafiltro esto equivale a que el conjunto sea grande. Si el filtro es impropio no hay oferta frecuente y la consulta pierde.

En un duelo de dos procesos comienza el primero. Cada marca cede el turno. Al terminar se cede el turno por última vez. Si la otra palabra ya terminó, hay que terminar sin emitir otra marca. Así, al final de un duelo ganado por el Arquitecto, el número de marcas de la primera palabra es igual al de la segunda o lo supera en uno. Se permite una condición terminal cualquiera sobre los dos valores y las dos listas de señales. Los procesos del duelo son las dos palabras. El Arquitecto decide en las dos.

Un proceso que devuelve valores de \(B\) **transmite** un ultrafiltro \(\mathcal E\) de referencia sobre \(B\) si se cumple lo siguiente. Para cada prueba grande sobre el valor final se propaga esa condición hacia atrás, pidiendo todas las opciones en una elección, casi todas las respuestas de \(F\) en una consulta y conservando la condición al emitir una marca. Exigimos que la condición propagada se cumpla al inicio del proceso. Entonces el Constructor puede imponer la prueba sin destruir la favorabilidad. Basta restringir cada oferta por un conjunto grande. La definición funciona también si se imponen varias pruebas, en número finito.

### Proyectar un duelo

El proceso auxiliar devuelve un valor físico \(v\) y una forma finita \(m\) que registra las marcas efectivas. Una vista devuelve el valor físico y emite marcas etiquetadas. El criterio \(R(m,l)\) prescribe las listas de señales \(l\) que encajan en la forma \(m\). Para cada \(m\) hay solo finitas listas admisibles.

Al evaluar una palabra, representamos un turno de la otra por una operación \(E\) sobre predicados de su estado. El valor \(E(H)(z)\) dice si desde \(z\) el Arquitecto puede conseguir que al final de ese turno se cumpla \(H\). Se conserva el historial y se recuerda si la otra palabra ha terminado. En este último caso un nuevo turno da falso. La operación es monótona y se distribuye sobre disyunciones finitas, incluida la vacía. Hasta la próxima marca o la terminación, solo hay cuantificadores existenciales y de frecuencia. Si ninguno de varios conjuntos es frecuente, la intersección finita de sus complementos grandes evita la unión.

Sea \([P]_E K(z)\) la evaluación del proceso \(P\), de historial local inicialmente vacío, con condición terminal \(K(v,l,z')\). Al devolver \(v\) se obtiene \(K(v,[],z)\). En una marca \(s\) seguida de \(Q\) se obtiene
\[
 E\big([Q]_E((v,l,z')\mapsto K(v,s^\frown l,z'))\big)(z).
\]
Las elecciones y consultas tienen las reglas ya dadas. La evaluación se distribuye sobre disyunciones finitas de la condición terminal. En una composición secuencial los historiales se concatenan.

Decimos que el auxiliar \(P\) se proyecta a \(Q\) para \(R\) cuando, para todo \(E,K,z\),
\[
 [P]_E\big(((v,m),h,z')\mapsto\exists l\,(R(m,l)\land K(v,l,z'))\big)(z)
        \ \Longrightarrow\ [Q]_E K(z).
\]
El historial auxiliar \(h\) determina en qué momentos se llamó a \(E\). Las etiquetas en el antecedente se pueden asignar después de la partida.

**Lema de proyección.** Si los dos auxiliares se proyectan a sus vistas y el Arquitecto puede forzar la condición final con alguna anotación admisible de ambas formas, también puede forzarla en el duelo de las dos vistas.

Se evalúa el duelo desde la primera palabra. Cuando esta devuelve su valor, si la otra no terminó se evalúa un turno de la otra exigiéndole que termine sin otra marca. La disyunción sobre las anotaciones de la primera forma se puede sacar de ese último turno porque la forma ya se conoce y tiene finitas anotaciones. Se aplica la implicación de proyección. Para la segunda palabra se expone primero un turno de la primera, que puede terminar o ceder la vez. Se hace el mismo argumento con los papeles cambiados y se vuelve al comienzo por monotonía. El [lema formal](lean/Proyectar.lean) verifica las dos proyecciones. La distribución sobre disyunciones finitas también permite fijar al comienzo una de varias condiciones terminales.

En una composición, una vez conocido el resultado de un hijo hay solo finitas maneras de anotarlo. Podemos sacar esta disyunción de la evaluación de la cola. Se proyecta la cola, conservando la anotación anterior, y después el propio hijo con esa continuación. Si la proyección de la cola solo es posible para casi todos los valores del hijo, se impone esa restricción por transmisión.

## 2. Descripciones finitas y acoplamiento

En la guía de turnos cada bloque tiene una hora. Una señal especifica la hora y el evento. Las señales de un mismo vértice son no decrecientes en el tiempo. Dos señales de ese vértice con igual hora en posiciones distintas solo pueden ser la misma marca simple repetida para una única vista.

En cada operación tomamos una fila de \(K-1\) casillas. Cada casilla queda vacía, indica exactamente un hijo de cierta descripción o indica un número positivo de hijos de esa descripción. En una hoja la descripción es su señal. Al expandir las casillas en una vista se obtiene la forma de la selección y las señales en las hojas. Las dos descripciones de un vértice son compatibles si cada casilla está vacía en ambas vistas, contiene un hijo en cada una con descripciones compatibles o es una repetición privada para una de ellas y está vacía para la otra. Además, todas las señales de una casilla deben preceder estrictamente a las de casillas posteriores en la vista opuesta. En una hoja compartida la señal tiene que ser la misma doble.

Estas filas pueden obtenerse de los árboles físicos comunes. Si la primera hora bajo un hijo es \(i\), le damos el índice \(2i\) si todas sus horas son iguales y \(2i+1\) en caso contrario. Los índices son no decrecientes entre hermanos. Un índice repetido solo puede ser par. Todos los hijos que lo repiten tienen la misma señal privada en todas sus hojas. Para describirlos a todos basta una única casilla de repetición en cada operación inferior hasta llegar a la señal. Si el índice aparece una sola vez se usa la descripción recursiva del hijo, como compartido o privado según corresponda. Esto requiere a lo sumo \(2L\) casillas. Se agregan casillas vacías al final. Las [pruebas de los cortes](lean/Dividir.lean) usan que, al omitir hojas, las separaciones se componen por el máximo. La [reconstrucción de las dos vistas](lean/Armar.lean) comprueba el enunciado para los tres niveles.

El tipo consta de las descripciones, las señales finales de cada vértice y la guía de turnos, todos datos finitos. En cada papel se pide que la lista de ambas vistas sea la proyección del papel en alguna historia legal de la guía y que los valores formen una pareja azul. Las tres historias testigo pueden ser distintas. Se toman los bloques de simples de la partida propietaria y se emite una vez cada doble y terminación. En cada vértice esto equivale a reunir las dos listas por hora, identificando las señales comunes. Se preservan los turnos porque la guía fija los estados a la salida de los bloques.

En el acoplamiento de las dos vistas de un vértice se admiten todas las decisiones del Arquitecto, incluidas sus ofertas de conjuntos frecuentes. El Constructor tiene que responder con valores comunes cuando corresponde, dejando en espera una oferta si es necesario. Una marca privada debe preceder a toda señal todavía posible en la vista opuesta. Una doble debe coincidir exactamente. La terminación exige el mismo valor. Para componer las tareas, basta suponer que las continuaciones admiten acoplamiento para casi todo valor común y que las señales privadas de la tarea preceden a las continuaciones opuestas. En particular una tarea completamente privada se acopla con una sola consulta de referencia de la otra vista, imponiendo su oferta por transmisión.

En tres duelos favorables se avanza en el vértice que tiene la vez frente a todos los demás activos. En cada paso se completan provisionalmente los duelos por separado. Toda terminación provisional respeta sus decisiones y su guía. Las señales realizadas en cada vértice son iniciales en la reunión por horas porque ninguna marca privada se adelantó indebidamente. El lema de los prefijos de la parte IV garantiza que el historial global también es inicial. Siempre hay un vértice que puede avanzar. La buena fundación da una terminación y las tres parejas azules forman un triángulo. Esta es la conclusión de [TresPartidas](lean/TresPartidas.lean).

## 3. Proyección de las operaciones

En una hoja, el proceso auxiliar consulta el entero por el ultrafiltro libre y el Arquitecto decide después si marca o sigue sin ceder el turno. Una hoja marcada se retiene en la forma. En las operaciones superiores se conserva la lista ordenada de las formas no vacías de los hijos. Si la forma que se pide es vacía, ninguna marca puede haberse emitido. El estado externo queda fijo. Si la prueba terminal no fuese grande para el ultrafiltro de referencia, su complemento se podría imponer por transmisión, contradiciendo la favorabilidad. Así se obtiene la proyección al pedido sin marcas.

En una operación ordinaria el auxiliar elige cualquier número positivo \(l\) de hijos seleccionados. Se consultan los \(l\) índices y el máximo común \(M\) por el producto ordenado de ultrafiltros libres. La vista elige una expansión de sus casillas y consulta los índices correspondientes. Una vez fijado \(l\) hay solo finitas máscaras de índices que podrían sobrevivir, y finitas anotaciones de sus hijos. La distribución sobre disyunciones finitas permite fijar la máscara y la lista de anotaciones antes de la respuesta numérica. Los hijos eliminados se leen sin marcas. La proyección de la tupla al máximo y a cualesquiera componentes en orden tiene la ley requerida. Esto prueba la proyección ordinaria y permite imponer dos ofertas de dos vistas sobre la tupla física común.

Para la operación épsilon usamos las notaciones de la parte IV. En el estado auxiliar \(x\) de grado \(K\) y presupuesto \(\rho\) exigimos \(c(x)\ge K+\rho\). Si \(\rho>0\), el Arquitecto puede escoger cualquier \(\tau<\rho\). Fijamos un ultrafiltro \(J_{x,\tau}\) sobre \(X_K\) que contiene, para cada \(A\in x\), el conjunto
\[
       \{y:c(y)\ge K+\tau,\ \pi y\in A,\ A\in U(y)\}.
\]
Su existencia se sigue de la condición de capacidad, por intersecciones finitas. La consulta por ese ultrafiltro da la entrada seleccionada. Se construye el hijo de valor \(v\) y se continúa en \(y[v]\) con presupuesto \(\tau\). Al llegar a presupuesto cero se completa la lista por \(V(x)\).

En la vista, las casillas se numeran por grados \(K-1,\ldots,1\) de izquierda a derecha. La primera entrada de cada casilla tiene su grado prescrito y se pide por la regla especial. Las que repiten casilla privada conservan el grado y usan la regla ordinaria de la parte IV. La vista puede decidir después de cada hijo si repite. Las reglas de transmisión y de las ofertas pendientes son las de la parte IV.

**Primera entrada retenida.** Si el proceso auxiliar puede forzar una selección no vacía, para cada \(A\in x\) existe una entrada \(y\) de grado \(K\) que cumple simultáneamente las tres condiciones anteriores para algún \(\tau<\rho\), y desde la que se puede forzar el resultado conservando precisamente ese hijo como primero de la selección.

Se procede por inducción en \(\rho\). A presupuesto cero es imposible conservar un hijo. En el paso positivo, elegimos una respuesta favorable con esas tres condiciones. La disyunción entre conservar el hijo y omitirlo se puede decidir por distribución finita. Si se conserva, se fija su anotación en el sentido del lema de proyección. Si se omite, su lectura sin marcas permite elegir el valor \(v\) con \(A\in y[v]\), con la capacidad requerida y con una continuación favorable. El estado externo no ha cambiado. Se aplica la inducción con el mismo \(A\). Esta prueba aparece en [Primeros](lean/Primeros.lean).

Para una entrada especial de grado \(j\) se aplica el lema con la preimagen de cualquier conjunto de \(L_j(x)\). La entrada proyectada satisface el pedido y deja un estado proyectado compatible para casi todo hijo. Para una repetición ordinaria se toma la preimagen al grado auxiliar del conjunto de prueba en el grado correspondiente, con la restricción de descenso físico. Tanto la pertenencia de \(\pi y\) como la de \(A\) en \(U(y)\) se conservan al proyectar. Por tanto las respuestas satisfactorias son frecuentes para el filtro ordinario. La continuación se proyecta por inducción en el presupuesto menor. La alternativa de repetir o salir de una casilla es finita. Esto demuestra la proyección de las listas épsilon.

En un duelo auxiliar favorable para el azul, al final se puede elegir un tipo que cubra las dos formas. Se fija ese tipo al comienzo por distribución finita. Proyectando al papel \(AB\), al \(AC\) y al \(BC\) se obtienen los tres duelos favorables. El acoplamiento da un triángulo. Queda así excluida la favorabilidad del azul en el duelo auxiliar cuando el grafo no tiene triángulos.

## 4. Construcción de la familia roja por su rango

Olvidamos las formas devueltas. Denotamos por \(J(P)\) la opción de pasar una marca y continuar con \(P\), o de continuar con \(P\) sin marca. Un predicado \(R\) sobre procesos es estable si pasa de una elección a todas sus opciones y de una consulta a casi todas sus continuaciones bajo su filtro. Las intersecciones finitas conservan esta propiedad. En particular, carecer de un plan favorable para el azul contra un estado fijo de la palabra contraria es estable.

Definimos la relación \(\mathcal R(S,a,P)\) por recurrencia en el ordinal \(a\).

* Para \(a=0\), si \(R\) es estable y vale para \(P\), existe un \(v\in S\) tal que \(R\) vale para la devolución inmediata de \(v\).
* Para \(a>0\), existen subconjuntos sucesivos \(S_j\subseteq S\), con \(j\) natural. Para cada \(b<a\), umbral \(N\) y predicado estable \(R\) que vale para \(P\), existen
\[
 j>N,\quad b\le c<a,\quad Q,\quad R(J(Q)),\quad \mathcal R(S_j,c,Q).
\]

En la raíz los índices ordenan los bloques iniciales. Se permite agrandar el dominio de un proceso sin perder la propiedad. Para cumplir el segundo punto basta también hallar un proceso \(P'\) que satisfaga \(R\) y de rango \(c'\) en \(S_j\), con \(b<c'\le a\). Se aplica la definición a \(P'\) con ese mismo \(b\) y se amplía a \(S_j\) el subdominio obtenido. Esta regla permite hacer trabajo sin marcas antes de llegar al punto de la siguiente marca opcional.

**Lema de la copia roja.** Si la coloración está normalizada y el duelo auxiliar de \(P\) con otra copia de \(P\) es desfavorable al azul, \(\mathcal R(S,a,P)\) con \(a>0\) numerable da un conjunto rojo en \(S\) de tipo al menos \(\omega^a\).

Se construye un árbol de prefijos, uno por etapa. Se guarda la fecha de cada uno y la clase de su primer entero, con una clase especial para la raíz. En cada nodo nuevo de rango positivo y proceso \(Q\) se distingue la llegada con \(J(Q)\) y la espera en \(Q\) tras haber pasado el turno. A rango cero se elige un valor final \(v\) y se reduce el dominio a \(\{v\}\). En este caso se llega a la devolución de \(v\) y se espera con esa palabra terminada.

Para dos nodos de clases distintas mantenemos que el estado de llegada del más reciente no tiene plan azul favorable contra el estado de espera del anterior. Para extender un nodo imponemos en su proceso las pruebas estables contra los estados de espera de clases distintas ya creados. Al extender la raíz imponemos todas las pruebas, incluida la de la raíz consigo misma. Hay solo finitas pruebas en esa etapa.

Contra un nodo anterior, se conserva la falta de plan azul usando la opción de continuar sin marca. Contra un nodo posterior se usa la opción de marcar en ese nodo posterior o su devolución definitiva. Se recibe el turno y se usa la simetría de la arista azul. En la raíz frente a sí misma la propiedad es la hipótesis. La intersección de las pruebas está disponible y la definición del rango produce el nodo nuevo. Si el rango se agota, se termina en la misma etapa, usando la cláusula de rango cero. Dos valores finales de clases distintas son rojos por la propiedad conservada y dos de una misma clase por la normalización.

Se atiende en cada nodo cada petición \(b<a\) infinitas veces con umbrales sin cota, por enumeración justa. A rango \(a'\) las terminaciones tienen tipo al menos \(\omega^{a'}\). Para cero basta el valor elegido. Para cada \(b<a'\) hay infinitas alternativas sucesivas de tipo al menos \(\omega^b\) por inducción. Dan tipo al menos \(\omega^{b+1}\). Al tomar el supremo se obtiene la afirmación.

### Calcular el rango con continuaciones

Una tarea de exponente \(a\) tiene la siguiente propiedad más fuerte. Se sustituye cada devolución del valor \(v\) por una continuación \(Q_v\). Si para casi todo \(v\) hay dominios sucesivos \(S_v\) de rango \(b\) para esas continuaciones, el proceso compuesto tiene rango \(b+a\) en el dominio que los contiene. Al aplicar la propiedad en la raíz, las alternativas se separan por el primer entero. Para recuperar el rango de la tarea se toma la devolución inmediata de cada \(v\) con dominio \(\{v\}\).

La hoja aporta 1 y una consulta sin marcas aporta cero. En esta última se elige la primera coordenada tan grande como se requiera y se conserva el rango de la continuación. Las tareas de una lista fija se combinan de izquierda a derecha aplicando la propiedad a las secciones sucesivas de cualquier condición grande sobre los valores de la lista. Los incrementos ordinales se suman de derecha a izquierda.

En una operación ordinaria con hijos de exponente \(a>0\), para cada \(c<b+a\omega\) se escoge \(l\) con \(c<b+al\). Al consultar los índices se consigue un máximo arbitrariamente grande conservando la prueba estable y una sección grande de los hijos. La lista fija deja rango \(b+al\) en el bloque de ese máximo. Se aplica la regla del trabajo sin marcas.

En una operación épsilon, desde un estado de presupuesto \(\rho\) se aporta \(a\rho\). Al llegar a cero basta la terminación sin marcas. Si \(c<b+a\rho\) y \(\rho>0\), se escoge \(\tau<\rho\) con \(c<b+a(\tau+1)\). El primer número nuevo se toma tan grande como se solicite. Para casi todo valor del hijo el presupuesto \(\tau\) deja rango \(b+a\tau\) por inducción. Esos dominios son sucesivos al variar el valor del hijo porque la entrada está fijada y el orden es lexicográfico. Al anteponerlo queda rango \(b+a\tau+a\) y se usa la misma regla.

El rango inicial después de las tres operaciones es \(\omega^{\lambda+\mu+\nu}\). La copia roja obtenida tiene por tanto el tipo requerido. Esta vía está formalizada en [Riqueza](lean/Riqueza.lean), [Crecimiento](lean/Crecimiento.lean) y [Superficie](lean/Superficie.lean).

## 5. Una demostración independiente para uno y dos sumandos

Sea \(\lambda=\omega^\xi\) un sumando numerable. La operación que se necesita en esta prueba transforma un orden que cabe en \(H(\theta)\) en otro que cabe en \(H(\theta+\lambda)\), y multiplica el exponente de las tareas por \(\omega^\lambda\). Basta acoplar dos listas con un único hijo en común. Las bandas privadas que lo rodean tendrán una disposición particular.

### Ventanas de marcas

Un proceso puede registrar una lista de datos, cada uno con un peso positivo que cuenta sus marcas. La suma de los pesos cuenta todas las marcas. Una banda privada \(S\) permite cualquier lista de señales de \(S\) de la longitud prescrita. Para obtener la proyección se permite al Arquitecto elegir la señal al emitir cada marca. En el duelo auxiliar, donde las señales se asignan a posteriori, se pasa la disyunción finita sobre la primera señal a través de la evaluación del resto del proceso y del próximo turno de la otra palabra. La inducción da la proyección. Una banda vacía solo acepta longitud cero.

Una ventana consta de dos bandas privadas \(S,T\). Se distingue un registro central, con su propia descripción. Las marcas de los registros anteriores usan \(S\) y las de los posteriores usan \(T\). Al concatenar varias listas y aplanarlas, hay exactamente una lista que contiene el registro distinguido. En ella se conserva la misma ventana. Las otras se leen en la banda privada que les corresponde.

En dos vistas diremos que una es exterior si sus dos bandas quedan estrictamente antes y después, respectivamente, de todo el conjunto de señales de la otra. Las bandas de la interior deben quedar antes y después del conjunto de señales del registro central de la exterior. Suponemos que los dos registros centrales se pueden acoplar. La vista exterior puede cambiar al entrar en un registro central.

### Torres numerables

Para cada altura numerable \(\delta\) se construye una operación de dos modalidades. Las dos tienen el mismo orden de salida y el mismo ultrafiltro de referencia. En la modalidad de repetición una tarea de exponente \(a>0\) pasa a exponente \(a\omega^\delta\). La modalidad de paso conserva \(a\) y lleva una selección por una sola rama. En ambas se conservan la transmisión, la cuenta de las marcas y la proyección de la descripción centrada. Se pueden acoplar dos pasos, o una repetición con un paso, siempre que las bandas privadas de la repetición rodeen todas las señales del paso.

Para cero se usa la identidad. Para altura uno se usa una operación ordinaria en la que la modalidad de paso pide exactamente un hijo y la otra puede pedir cualquier número positivo \(l\). Elegido \(l\), la posición del hijo distinguido se puede fijar antes de los índices por distribución finita. En el acoplamiento se coloca el hijo único de la modalidad de paso en esa posición de la repetición. Las demás tareas se leen como privadas en una vista y se transmiten sin marcas a la otra. A esta altura se permiten también dos repeticiones con el orden de ventanas indicado. Se colocan sucesivamente el prefijo exterior, el interior, el hijo común, el sufijo interior y el exterior.

Para una altura sucesora se compone con la operación de altura uno, en la misma modalidad. El hecho de que una ventana se conserve al aplanar listas prueba la proyección para la composición. Repetir la misma banda privada no aumenta el conjunto de señales posibles.

En una altura límite se elige una sucesión no decreciente cofinal \(\delta_n<\delta\). Se consulta el índice \(n\) por el ultrafiltro libre y se usa la torre de altura \(\delta_n\). Las dos vistas toman el mismo \(n\). El orden de salida, por bloques de índice \(n\), cabe en \(H(\theta+\delta)\), porque los exponentes que acotan las fibras son menores que \(\omega^{\theta+\delta}\). Para la modalidad de repetición, dados \(b\) y \(c<b+a\omega^\delta\), casi todo \(n\) cumple
\[
                    c<b+a\omega^{\delta_n}\le b+a\omega^\delta .
\]
La regla de la sección 4 da el rango y la primera coordenada de separación \(n\). En la modalidad de paso el incremento es constante. Así se concluye la inducción.

### Separar las posiciones activas

Para \(\lambda=1\) ya se pueden acoplar las dos repeticiones. Si \(\lambda>1\), tomamos \(\delta_j<\lambda\) no decrecientes y cofinales. En el bloque \(N\) disponemos las torres de alturas \(\delta_0,\ldots,\delta_N\), aplicando primero la de índice menor. Por indecomponibilidad aditiva cada suma parcial es menor que \(\lambda\). Por tanto los bloques caben en orden en \(H(\theta+\lambda)\) y tienen las cotas estrictas necesarias para la normalización.

Se consulta un par \(j,N\) por dos cuantificadores sucesivos del ultrafiltro libre. Para casi todos los pares se tiene \(j<N\). Solo en la posición \(j\) se usa la modalidad de repetición. En todas las demás se usa la de paso. El exponente aportado en el bloque es \(a\omega^{\delta_j}\), que supera cualquier cota estrictamente menor que \(a\omega^\lambda\) para todos los \(j\) suficientemente grandes.

Para acoplar dos repeticiones con las ventanas indicadas, elegimos
\[
                     j_{\mathrm{interior}}<j_{\mathrm{exterior}}<N
\]
por tres cuantificadores del ultrafiltro libre. Cada vista recibe su subtupla ordenada. En la primera posición activa la vista interior solo tiene que rodear el registro central de la exterior. En la segunda posición activa la exterior debe rodear a la interior ya desplegada. En las demás posiciones se acoplan dos pasos. La [construcción formal](lean/Sumando.lean) obtiene así el efecto del sumando para cualquier \(\omega^\xi\) numerable.

## 6. Cinco disposiciones de los turnos para dos niveles

Aplicamos dos operaciones a la hoja inicial. Después de la primera hacemos de cada lista no vacía de hojas retenidas un único registro de peso igual a su longitud. Al final la forma es una lista de bloques no vacíos. Para un solo sumando usamos la identidad como segunda operación, de modo que queda a lo sumo un bloque. En cada vista no vacía, salvo una excepción breve, distinguimos una hoja en un bloque. Hay una ventana alrededor del bloque en la lista y otra alrededor de la hoja en el bloque.

Los casos sin marcas y con una sola en la palabra menor se resuelven con los turnos de la parte III. La vista de la única marca privada se lee por la regla de la banda privada. En el caso exterior con marcas se identifica la última hoja para el primer compañero con la primera para el segundo, como en la misma parte III. A ambos niveles se puede elegir como vista exterior la del primer compañero.

Queda el caso interior, con \(n+1\) hojas en \(X\) y \(n\) en \(Y\), donde \(n\ge1\). Si \(X\) tiene varios bloques, sea \(f\) el número de hojas anteriores al último. Si tiene uno solo, sea \(f=n\). Numerando desde 1, sea \(g\) el último índice del bloque de \(Y\) que contiene la hoja \(f\). Así \(1\le f\le g\le n\).

En las siguientes listas, la letra en una marca privada indica su compañero. Cada vértice tiene exactamente una doble.
\[
\begin{aligned}
 A&:\ B^f C^n B^{g-f}D_A B^{n-g},\\
 B&:\ A^{f-1}D_B A^{g-f}C^n A^{n-g},\\
 C&:\ A^{n-1}D_C B^{n-1}.
\end{aligned}
\]

En cambio, en la tabla las letras indican quién actúa. \(F_i\) indica la terminación de \(i\).

| Hora | Acciones | Pareja de las simples |
|---|---|---|
| 0 | \((AB)^{f-1}A\) | \(AB\) |
| 1 | \(D_B\) | |
| 2 | \((AC)^{n-1}A\) | \(AC\) |
| 3 | \(D_C\) | |
| 4 | \((AB)^{g-f}\) | \(AB\) |
| 5 | \(D_A\) | |
| 6 | \((BC)^{n-1}B\) | \(BC\) |
| 7 | \(F_C\) | |
| 8 | \((BA)^{n-g}\) | \(AB\) |
| 9 | \(F_B\) | |
| 10 | \(F_A\) | |

Cada vuelta del mismo par restaura los turnos. Por tanto podemos utilizar \(f-1,g-f,n-g\) de la partida \(AB\) en las horas 0, 4 y 8, utilizar \(n-1\) de \(AC\) en la hora 2 y tomar \(n-1\) de \(BC\) en la hora 6. Aunque estos datos procedan de tres historias distintas, el intercambio es legal. Las horas de las fases que puedan quedar vacías se mantienen reservadas.

Comprobemos las ventanas.

* En \(A\) se usa el último bloque de \(X\) en ambas vistas. Para \(AB\) se distingue la hoja \(g+1\) y para \(AC\) la última. Cuando \(X\) tiene varios bloques, \(AB\) es exterior al nivel superior. Sus bloques anteriores se leen a la hora 0 y los anteriores de \(AC\), a la 2. Esta es anterior a las horas 4, 5 y 8 del bloque central de \(AB\). Dentro del bloque, la vista exterior es \(AC\), cuyas marcas privadas iniciales son de la hora 2. Si \(X\) tiene un solo bloque, \(f=g=n\). Las marcas iniciales de las dos vistas tienen horas 0 y 2. Se usa \(AB\) como exterior dentro del bloque.
* En \(B\) se distinguen la hoja \(f\) de \(Y\) para \(AB\) y la primera de \(X\) para \(BC\). Los bloques de \(AB\) anteriores y posteriores al elegido tienen horas 0 y 8. Los posteriores de \(BC\), a la hora 6, siguen al central de \(AB\), con horas 0, 1 y 4. Por tanto \(AB\) es exterior al nivel de los bloques. Dentro del central se usa como exterior \(BC\), con marcas privadas a la hora 6.
* En \(C\) se reúnen la última hoja de \(Y\) para \(AC\) y la primera para \(BC\). La doble ocurre a la hora 3 entre las marcas privadas de las horas 2 y 6. Se usa \(AC\) como exterior en ambos niveles.

Hay cinco posibilidades al distinguir los dos casos de \(X\) en el último argumento. El [teorema de las cinco disposiciones](lean/CortesDos.lean) demuestra que cubren todas las parejas admisibles de formas. Si el duelo auxiliar es favorable, se fija una disposición por distribución finita y se obtiene un triángulo por las tres proyecciones. Si no, el argumento del rango da la copia roja. Al empezar con exponente 1 y aplicar los dos sumandos \(\lambda,\mu\), el exponente final es \(\omega^{\lambda+\mu}\). Con un solo sumando vale \(\omega^\lambda\). Esto da las dos relaciones positivas, sin recurrir a ningún certificado de cálculo.
