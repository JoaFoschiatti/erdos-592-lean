# Una palabra que alcanza el mínimo 15

[`KMinExacto.lean`](KMinExacto.lean) demuestra que hay una palabra ternaria de 141 letras para la cual `realizable w D` equivale a \(15\le D\). Se usa la [misma definición de registro](../Reflejo.lean) que en la prueba de la cota superior universal. El resultado sobre esta palabra se comprueba en el núcleo, sin `native_decide`. El [registro](registro.txt) incluye los axiomas y el resultado de volver a comprobar las declaraciones con `leanchecker --fresh`.

Se necesitan Lean 4.34.1 y un compilador de C++17. Desde la carpeta `lean` se ejecuta

~~~sh
bash comprobar_minimo.sh replay
~~~

Se puede omitir `replay` para hacer solo la primera comprobación. No se necesita Mathlib. En la máquina de prueba la primera comprobación tardó aproximadamente un minuto y la segunda unos tres minutos más. Conviene disponer de varios GB de memoria libre.

La carpeta [cortas](../cortas/README.md) contiene una aplicación del mismo método a tres ejemplos pequeños, con todos los datos incluidos como literales de Lean.

## Las dos desigualdades

* Para el coste 15, [`KMinPosible.lean`](KMinPosible.lean) proporciona una lista de 417 acciones físicas. Comprueba sus tres lecturas, las alturas y los cambios de actor.
* Para excluir costes menores, [`KMinInicio.lean`](KMinInicio.lean) y [`KMinPaso.lean`](KMinPaso.lean) traducen **todo** registro legal a un camino en una tabla finita. Se añade 44 a cada extremo de la palabra, obteniendo \(m=145\) tramos por pareja. El índice de cada pareja es \(2k+p\), donde \(k\) es la cantidad de tramos ya cerrados y \(p\) indica si la altura exigida en el tramo pendiente ya se alcanzó. Una acción cierra uno o dos tramos. Si no cerrara ninguno, ambas proyecciones en las que aparece exigirían que la acción siguiente fuera del mismo actor, y tampoco podrían haber terminado.

Una acción que cierra \(f\) tramos tiene coste bruto \(f-1\). Un registro de \(s\) acciones acumula \(3m-s\) de coste bruto. Al descontar tres finales se obtiene el número de dobles del problema. [`KMinPotencial.lean`](KMinPotencial.lean) demuestra que, si el potencial \(F\) vale 18 en el origen, vale 0 en el destino y en cada paso \(x\to y\) cumple
\[
                     F(x)\le F(y)+f-1,
\]
entonces el coste bruto de cualquier camino completo es al menos 18. Por tanto hay al menos 15 dobles.

## Comprobar todas las desigualdades

El [generador](calcular.cpp) construye un candidato \(F(x)=\max(0,18-d(x))\) con \(d(x)\) el menor coste bruto hasta \(x\). El generador trabaja por tramos cerrados, a diferencia del [programa que cuenta aperturas](../../verificacion/minimo.cpp). Solo genera datos. Un fallo del generador no permite a Lean deducir una desigualdad falsa.

El cubo tiene \(291^3=24\,642\,171\) posiciones. Se escribe el valor de cada posición en binario, con cinco cifras. La cifra \(i\) de todos los valores ocupa un único natural, con un bit por posición del cubo. [`KMinTestigo.lean`](KMinTestigo.lean) lee los cinco numerales y comprueba los valores de los extremos. La palabra está fijada explícitamente en el mismo archivo.

Para cada combinación de actor, altura y modos de sus dos parejas, el desplazamiento entre el origen y el destino es fijo. Los estados a examinar se seleccionan con dos máscaras. [`KMinMascaras.lean`](KMinMascaras.lean) prueba que ningún estado al que se aplica la regla escapa de esas máscaras. [`KMinBits.lean`](KMinBits.lean) demuestra que el cálculo por planos comprueba las desigualdades punto por punto. [`KMinCubos.lean`](KMinCubos.lean) lo aplica a los tres actores y [`KMinCierre.lean`](KMinCierre.lean) efectúa las comprobaciones mediante `decide +kernel`.

La clasificación ordinal utiliza únicamente la cota superior uniforme. La optimalidad es un resultado adicional sobre el problema combinatorio.
