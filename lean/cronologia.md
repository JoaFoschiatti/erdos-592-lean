# Un segundo argumento para excluir los triángulos

Esta comprobación es independiente de la búsqueda por turnos de [la nota sobre coloraciones negativas](../negativo.md). Usa los extremos de los tramos vistos en cada par. El archivo [Cronologia.lean](Cronologia.lean) define las tres instancias principales y lo que significa un modelo de sus desigualdades.

## De un triángulo a un sistema de desigualdades

Numérense los vértices \(A,B,C\) como \(0,1,2\), y los pares \(AB,AC,BC\) también como \(0,1,2\), en ese orden. En cada par \(e\) los tramos se numeran desde cero. Escribimos \(t(e,i)\) para el último entero del tramo \(i\). Estos tiempos son naturales y estrictamente crecientes en \(i\). El actor del tramo es el menor del par para \(i\) par y el mayor para \(i\) impar. Sea \(f\) el otro par del actor.

Para cada par se forma la lista de bandas de los tramos. La primera y la última aparición de cada actor reciben la banda libre 4. Entre ellas se intercalan las dos listas de separaciones \(X,Y\) a partir de \(X\). En particular, el tramo de índice \(2j\) tiene la separación \(x_j\) y el de índice \(2j+1\) la separación \(y_j\), para los índices internos correspondientes. Las longitudes de las tres instancias principales son 21, 19 y 33. La [instancia adicional](Exclusion4.lean) tiene longitud 13, usa cuatro bandas, reserva el 5 para los tramos libres y no exige comparaciones de prioridad. El valor 0 de su campo fina no aparece en las bandas.

En la banda con desigualdades interiores usamos \(h(e,i)\), el rango de la altura de ese tramo entre todas las alturas de esa banda para el mismo actor en sus dos pares. Es una comparación de un conjunto finito, por lo que puede expresarse con naturales conservando el orden y los empates. En los demás lugares \(h\) no interviene. En la formalización se usan las prioridades de preorden de la sección 2 de la nota para los tres patrones.

Para cada \(e,i\) se exigen dos hechos. En las fórmulas se omite la desigualdad que mencione un predecesor inexistente de un índice cero.

**Pertenencia.** Hay un \(j\) del par \(f\), del mismo actor, con
\[
                  t(f,j-1)<t(e,i)\le t(f,j).
\]
Basta tomar el tramo de \(f\) que contiene el entero \(t(e,i)\).

**Apoyo de la altura.** Hay un \(j\) del par \(f\), del mismo actor, con
\[
                 t(f,j-1)<t(e,i),\qquad t(e,i-1)<t(f,j),
\]
cuya banda es mayor o igual. Si ambas bandas son la que se refina, se exige además \(h(e,i)\le h(f,j)\).

Para justificar esta segunda condición basta tomar una coordenada del tramo en la que se alcance el valor máximo. El tramo de la otra vista que la contiene tiene un máximo al menos igual. La intersección da las dos desigualdades estrictas entre tiempos. Las coordenadas inicial y final, con la banda libre, funcionan también para los tramos extremos.

Estas condiciones son necesarias. Para la exclusión basta demostrar que ni siquiera ellas admiten solución. La estructura Modelo de Lean usa funciones totales sobre naturales. Fuera de las posiciones relevantes se pueden prolongar los tiempos en orden creciente y copiar los rangos de un par existente para los índices de par mayores que dos. La lista menores de cada instancia contiene las parejas de índices de tramo en el orden de menor a mayor rango impuesto.

## Cómo se comprueba la contradicción

Las pruebas usan solo comparaciones entre tiempos, comparaciones entre rangos y las alternativas de los dos requisitos anteriores. Para encontrarlas se usó una búsqueda proposicional con variables que expresan desigualdades estrictas. Las implicaciones por transitividad y las alternativas de cada contacto se convirtieron después en términos explícitos de Lean. Un resultado del buscador no es una hipótesis de los teoremas. Se puede comprobar el código sin disponer del buscador.

Los archivos de exclusión son largos porque incluyen las deducciones elementales. La parte que define el significado de las variables y los datos de los tres patrones es común y breve. Las órdenes de verificación se indican en [la guía de Lean](README.md).

## De pares a registros

El archivo [Pares.lean](Pares.lean) define un vértice por sus posiciones presentes y sus funciones de banda y prioridad. En un testigo LecturaPar, los extremos pertenecen al actor indicado, los intervalos cubren las dos palabras, las letras corresponden al actor y en cada tramo se alcanza la cota requerida. Las dos palabras son disjuntas. El predicado Azul pide la existencia de tal testigo.

La construcción juntar toma tres testigos correspondientes a los tres pares. La disjunción de los conjuntos de posiciones hace unívoca la función de banda y prioridad en la unión. El teorema sin_triangulo y las cuatro aplicaciones en [Triangulos.lean](Triangulos.lean) verifican la imposibilidad del triángulo. La asignación de valores y la construcción del testigo a partir de los cortes se verifican en [Trayecto.lean](Trayecto.lean), [Ventanas.lean](Ventanas.lean), [Reloj.lean](Reloj.lean) y [ParCompleto.lean](ParCompleto.lean).
