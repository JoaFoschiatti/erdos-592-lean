# Formulación literal con la forma normal de Cantor de Mathlib

Este complemento vincula la declaración de la clasificación con la función [Ordinal.CNF](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/SetTheory/Ordinal/CantorNormalForm.lean) de la biblioteca. La demostración principal se puede comprobar sin este complemento.

## Cómo leer el criterio

Los exponentes \(0\) y \(2\) se admiten de inmediato. En otro caso se toma \(\gamma=\log_\omega\beta\), el logaritmo ordinal, y se exige \(\beta=\omega^\gamma\). Se obtiene la lista de pares \((\xi,m)\) de la forma normal de Cantor de \(\gamma\) y se reemplaza cada par por \(m\) copias de \(\omega^\xi\). Esta lista debe cumplir una de las dos condiciones.

* Tiene a lo sumo dos términos. Se incluye la lista vacía para \(\gamma=0\), que corresponde a \(\beta=1\).
* Tiene tres términos y cada uno vale \(1\) o satisface \(\omega^s=s\).

[LecturaCNF.lean](LecturaCNF.lean) demuestra que esta operación equivale a la fórmula aritmética de la respuesta. La declaración `coef_correcto` usa que cada coeficiente es menor que \(\omega\). La declaración `prefijar` comprueba el efecto de anteponer una potencia incluso si su exponente coincide con el siguiente. La declaración `respuesta` da la equivalencia completa. Todo este archivo es independiente de la búsqueda finita y de la teoría de grafos.

[Cantor592.lean](Cantor592.lean) une esa equivalencia con la clasificación y con la formulación binaria por colores. El [registro](teoremas.txt) muestra las declaraciones y los axiomas. El corolario `Erdos592.tres_iguales` dice que, para una potencia numerable \(s=\omega^x\), la relación en \(\omega^{\omega^{s\cdot 3}}\) vale si y solo si \(s=1\) o \(\omega^s=s\). En particular, la escritura \(s\cdot 3\) aporta tres términos incluso cuando en la lista de Mathlib solo hay un par.

## Reproducción

Desde `lean`, con el mismo entorno de la [guía general](../README.md), hay que disponer además de la parte de Mathlib que define la forma normal de Cantor. La siguiente orden se ejecuta en la raíz del entorno preparado de Mathlib.

~~~sh
lake exe cache get Mathlib.SetTheory.Ordinal.CantorNormalForm
~~~

La primera de las dos órdenes siguientes comprueba solo la aritmética desde cero. Si se guardó el cálculo principal con `--conservar`, la segunda orden comprueba además los corolarios a partir de sus importaciones. En ambas se pasa como primer argumento la raíz del entorno preparado de Mathlib.

~~~sh
bash comprobar_cantor.sh /ruta/a/mathlib
bash comprobar_cantor.sh /ruta/a/mathlib /ruta/al/calculo/conservado
~~~

La operación usa aritmética ordinal de Lean. No presupone que se pueda computar con una presentación arbitraria de un buen orden numerable.
