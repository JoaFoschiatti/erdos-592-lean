# Certificación del cálculo por el núcleo de Lean

## 1. Qué se demuestra

El teorema `Erdos592.erdos_592` de `Nucleo592.lean` conserva la firma del problema de Formal Conjectures, incluido su parámetro de universo. La única hipótesis sobre el exponente es \(\operatorname{card}(\beta)\le\aleph_0\). La respuesta se expresa mediante potencias, sumas y comparaciones de ordinales. La versión para cualquier ordinal de partida numerable añade el orden vacío.

La definición original `OrdinalCardinalRamsey` usa dos grafos simples complementarios. En `Colores592.lean` se da una formulación equivalente con una función que toma los valores rojo y azul. Solo se consulta el color \(c(i,j)\) para \(i<j\). Una copia roja es la imagen de una función estrictamente creciente del ordinal en sí mismo cuyas parejas son rojas. Un triángulo azul consiste en tres puntos \(i<j<k\) con las tres parejas azules. El archivo `Terminos592.lean` pasa de las condiciones sobre los exponentes secundarios a las condiciones sobre los sumandos de Cantor y comprueba los ejemplos de la introducción.

La demostración formal incluye las coloraciones negativas, la normalización, los juegos, la proyección de lecturas, los ultrafiltros y el cálculo del tipo de orden de la familia roja. Contiene también una prueba de los resultados anteriores de uno y dos sumandos. La parte positiva de tres sumandos necesita una cobertura uniforme de las palabras ternarias impares. La conclusión de esa prueba finita está en `UCompleto.lean`.

Las únicas dependencias axiomáticas que Lean informa para el teorema general son `propext`, `Classical.choice` y `Quot.sound`. Se trata de extensionalidad proposicional, elección clásica y la regla para cocientes. La comprobación alcanza también las deducciones finitas. Un programa auxiliar puede proponer tablas e instrucciones, pero el núcleo exige una prueba de las inclusiones y de las reglas que justifican el resultado.

## 2. Cómo se prueba la cobertura

### Disyunciones de tres lenguajes

Cada rótulo \(q\) representa un estado de un autómata. Escribimos \(X_q\) para el lenguaje aceptado desde ese estado y \(d_a q\) para el destino al leer la letra \(a\). El bit de menor peso del rótulo indica si se acepta la palabra vacía. Al invertir ese bit se pasa al complemento, pues la transición también invierte el bit de menor peso del destino. Una inducción en la palabra demuestra esta propiedad.

Sea \(T\) una tabla de ternas de rótulos. Por cada fila \((q,r,s)\) se comprueba que alguno de los tres estados acepta la palabra vacía y que, para cada \(a\) entre 1 y 3, la terna \((d_aq,d_ar,d_as)\) vuelve a aparecer en la tabla. Por inducción en la longitud, toda palabra ternaria pertenece a \(X_q\cup X_r\cup X_s\).

En particular, si \(\bar q\) denota el rótulo complementario, la presencia de \((\bar q,r,s)\) prueba
\[
                         X_q\subseteq X_r\cup X_s.
\]
Esto permite usar \(X_s\) como cota para el resto de quitar \(X_r\) de \(X_q\). Si se llega al lenguaje vacío, se ha probado la cobertura. La misma regla permite dividir cláusulas largas en disyunciones cortas mediante rótulos auxiliares para las uniones parciales.

### Del programa a una lectura efectiva

Se trabaja con la cinta completa \(44w44\). Se añaden la fase que acaba en \(B\), con cotas libres, y la terminación de \(A\). De \(k\) instrucciones se obtienen \(k+2\) fases y, al descontar las tres terminaciones, \(k-1\) dobles reales. La cota inferior del símbolo en espera se comprueba al comenzar el siguiente tramo activo. De esta manera cada programa de una pareja se compone de pruebas de un símbolo, alternancias con obligaciones de máximo y una prueba de fin.

A cada programa residual \(P\) se asignan dos indicadores y tres rótulos. Los indicadores permiten certificar las cintas cortas de longitud cero y de un único 4. Los rótulos \(q_0,q_1,q_2\) se usan para probar
\[
 w\in X_{q_i(P)}\ \Longrightarrow\ P\text{ admite la cinta }4^i w44
 \qquad (0\le i\le2).
\]
Aquí \(4^i\) representa \(i\) repeticiones del símbolo libre.

Al leer un 4 hay a lo sumo dos continuaciones \(Q,R\), que pueden coincidir. En la alternancia corresponden a seguir con el máximo actualizado y, si está permitido, cerrar en la doble. Además de revisar los indicadores y el caso de la palabra vacía, se comprueban las inclusiones
\[
 X_{q_1(P)}\subseteq X_{q_0(Q)}\cup X_{q_0(R)},\qquad
 X_{q_2(P)}\subseteq X_{q_1(Q)}\cup X_{q_1(R)} .
\]
Para una letra interior prohibida la transición debe llevar al lenguaje vacío. Si la letra está permitida y se satisface la exigencia vigente, quedan las mismas opciones que para un 4. Si todavía falta alcanzar el máximo, solo cabe continuar con esa obligación. La inducción en la longitud de la cinta justifica la lectura incluso si los estados forman ciclos. Se comprueba que los programas iniciales de las tres parejas proceden de las mismas instrucciones.

### Productos y palabras invertidas

En una fila \((p,r,j)\) del certificado de un producto, \(p\) es un estado de la columna actual, \(r\) es un estado de la lectura completa y \(j\) identifica la lista de las columnas restantes. Se afirma que la lectura acepta una palabra de \(X_p\) seguida de los demás tramos con sus separadores. Las transiciones ordinarias avanzan simultáneamente en \(p,r\) mientras haya una continuación posible en el primer lenguaje. Si \(p\) acepta la palabra vacía, se comprueba la transición a la siguiente columna, avanzando en \(r\) por un 3. Si no hay más columnas se exige en ese caso que \(r\) acepte la palabra vacía. Se concluye por inducción en la cantidad de columnas y en la longitud restante de la actual.

Para reflejar una palabra se comprueba una matriz con dos familias de movimientos \(L_i,R_i\) y un bit \(b\) en cada posición. Los movimientos de los dos ejes simulan los dos autómatas a partir de un origen, y \(b\) coincide con la aceptación a lo largo de cada uno de los ejes. Para todas las posiciones y letras se comprueba
\[
            R_j L_i=L_i R_j,\qquad b(L_i x)=b(R_i x).
\]
Se puede cambiar el último paso horizontal por el vertical correspondiente sin alterar el valor observado, y conmutarlo con los pasos horizontales anteriores. Al repetir la operación se obtiene el mismo resultado leyendo la palabra en orden inverso en el otro eje.

### Resolución y agotamiento

Las 79.913 cadenas de propagación unitaria se convierten en 5.356.401 aplicaciones de la regla de resolución proposicional. Dos posiciones consecutivas en la codificación binaria de una cláusula representan los dos signos de una variable. Cada inferencia da un término de prueba. Cada uso de una cláusula de entrada se coteja con las cláusulas que se han demostrado. Al llegar a la cláusula vacía queda excluida toda excepción a la cobertura de esa cabecera.

Otro certificado garantiza que cada palabra del lenguaje de una cabecera se puede cortar en los tramos admitidos. Ante un posible separador 3 se comprueba que basta continuar en el primer tramo o pasar al siguiente. Para esa alternativa se usan de nuevo las ternas de lenguajes.

Se retiran de las palabras impares los 50 dominios de las listas directas y los 20 productos de tramos. Se verifica que el residuo es disjunto de su reflejado. Cualquier excepción y su reflejada deberían pertenecer ambas al residuo. Esto termina la prueba para todas las longitudes.

### Comprobaciones simultáneas

Una columna de \(N\) enteros se guarda en un solo número natural. Su bit de posición \(Nj+i\) es la cifra \(j\) de la fila \(i\), numerando desde cero. Las operaciones lógicas se aplican simultáneamente a todas las filas. Para comprobar la inclusión de una tabla en otra se suministra una sucesión de pasos de copia. En cada paso cada fila puede mantenerse o tomar los datos de una fila a cierta distancia a la derecha o a la izquierda.

Todas las cifras de una fila usan la misma elección. Se excluyen los desplazamientos que cruzarían los extremos de una columna. Por inducción en los pasos, cada fila resultante es una fila de la tabla original. Esto basta aunque haya repeticiones. Las igualdades de los enteros se comprueban con `decide +kernel`. También se verifica la transposición entre esta disposición y la disposición por filas consecutivas.

### La mejor cota

En la palabra de 141 letras, la prueba del mínimo cuenta tramos ya cerrados. Cada pareja tiene un índice \(2k+p\), donde \(k\) cuenta sus cierres y el bit \(p\) indica si ya se alcanzó la altura exigida en el tramo pendiente. El cubo tiene \(291^3=24\,642\,171\) posiciones. Cada acción cierra uno o dos tramos. Si no cerrase ninguno, las dos parejas incidentes exigirían que el mismo actor volviese a actuar inmediatamente, lo que impide la regla de alternancia física.

Se propone un potencial \(V\) de valor inicial 18 y valor final 0. El núcleo comprueba en todas las transiciones \(s\to t\) que
\[
                          V(s)\le V(t)+f-1,
\]
donde \(f\) es el número de tramos cerrados en el paso. Al sumar, el coste bruto es al menos 18. Quedan 15 dobles al descontar los tres finales. Una lista explícita de 417 acciones realiza ese coste. El archivo `Optimo592.lean` combina ambas desigualdades. El teorema sobre ordinales requiere únicamente una cota superior uniforme.
