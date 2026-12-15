# Segunda comprobación de las tres lecturas

[Comprobar592.java](Comprobar592.java) lee los dos certificados de datos desde cero. Es una implementación separada de los verificadores de C++ y no llama a los programas que buscaron las pruebas.

Se requiere un JDK 17 o posterior. Desde esta carpeta se puede ejecutar sin instalar bibliotecas adicionales.

~~~sh
java -Xmx1300m -XX:ActiveProcessorCount=1 Comprobar592.java perfiles.txt factores.txt
~~~

El programa distingue una deducción no válida, que causa una excepción, de una cobertura válida pero parcial, que devuelve el código 2. Solo devuelve el código 0 si el lenguaje restante está vacío.

## Qué cambia en esta implementación

* Cada pareja lleva la paridad de su propio símbolo a lo largo de toda la lectura, empezando por el vértice menor. El programa exige que ese actor coincida con el previsto al entrar en cada fase activa, al leer una doble pasiva y al entrar en la cola final. Mantiene un conjunto de obligaciones de altura pendientes por vértice.
* Los lenguajes se reducen separando clases por preimágenes de transiciones. El programa comprueba además el mapa al cociente, comparando los indicadores de aceptación y los destinos de todas las transiciones dentro de cada clase. La equivalencia de lenguajes se sigue de esta comparación incluso si el cociente resultase mayor que el mínimo.
* Para las reglas por tramos se comprueba por separado que cada una de las tres lecturas acepta el producto de los lenguajes de sus tramos. Si el perfil lleva una virgulilla inicial, se invierten tanto el orden como el lenguaje de los tramos. Para las cláusulas locales se busca el lenguaje de elecciones que haría falsos todos sus literales. Las deducciones se revisan mediante propagación unitaria bajo la negación de la conclusión.
* Se inicia el cálculo con **todas** las palabras impares sobre tres letras. Se restan los dominios de las listas del primer certificado y los de las cabeceras del segundo. Se intersecta el resto con su lenguaje reflejado. Así se comprueba la cobertura en el alfabeto completo sin depender de una lista fija de clases necesarias ni de un razonamiento separado para las procedencias de los treses.

La regla matemática que traduce las alturas y los máximos de los tramos a una coordinación se explica en [lecturas.md](lecturas.md). Las dos implementaciones usan ese mismo argumento. Ninguna es una formalización del teorema ordinal.
