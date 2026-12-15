# Comprobación con Nanoda

[Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) es un comprobador de tipos para Lean escrito en Rust. [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) exporta los objetivos indicados y sus dependencias transitivas a un archivo de texto NDJSON. Nanoda vuelve a comprobar las declaraciones exportadas. Se rechazan los axiomas ajenos a `propext`, `Classical.choice` y `Quot.sound`.

Estas revisiones suplementarias permiten examinar la demostración a través de otra implementación. Su validez como contraste de la prueba en Lean presupone que se ha exportado la declaración correcta. El [programa](comprobar.py) solicita imprimir los tipos comprobados para facilitar la comparación. El guion bajo que imprime Nanoda como cuerpo de un teorema indica la omisión de los detalles en la presentación. Se comprueban los términos de prueba.

## Alcance de cada comprobación

* **`prueba592` comprueba la clasificación completa y la optimalidad del coste.** La [salida íntegra de Nanoda](prueba592.txt) contiene las cuatro definiciones que se pidió imprimir, los doce teoremas auditados y los tres axiomas admitidos. Nanoda verificó las **281.674 declaraciones** de esta exportación sin errores. Entre ellas está la prueba de cobertura de todas las palabras ternarias de longitud impar.
* `ordinal` comprueba la reducción a la cobertura de perfiles, la variante para el ordinal de partida general, el paso desde el verificador de textos y la sincronización de las tres lecturas. **La cobertura es una hipótesis de esta reducción.** La [salida de Nanoda](ordinal.txt) registra 18.929 declaraciones en esta parte.
* `minopt` comprueba el ejemplo de coste mínimo 15 sobre 141 letras. Incluye las dos desigualdades de ese ejemplo y sus dependencias. La [salida de Nanoda](minopt.txt) registra 2.684 declaraciones en esta parte.

Las dependencias comunes se vuelven a comprobar en cada exportación. Las cantidades de declaraciones de estas ejecuciones no deben sumarse.

La [revisión con Lean4Lean](../fresco.txt) parte del módulo conjunto con sus importaciones. Para Nanoda se exporta el cierre de dependencias de los doce teoremas seleccionados. Los dos recuentos tienen por eso alcances diferentes.

### Datos de la comprobación completa

El archivo intermedio `prueba592.ndjson` ocupó 16.860.335.698 bytes adicionales a la compilación de Lean. Se regenera a partir de las fuentes y no se incluye en la entrega. La exportación y la comprobación en Rust tardaron en conjunto 4 horas y 11 minutos en el ensayo local, con un solo trabajador de Nanoda. La huella de referencia de esa exportación fue

~~~
336db1b500c8b253916fd52c2606f9233ba6e78ee0da6d1a9e0e940c6424e765  prueba592.ndjson
~~~

La prueba matemática no usa la huella como hipótesis. Para una comprobación independiente hay que exportar desde los objetos que se hayan compilado localmente y comparar las definiciones y los enunciados impresos.

## Comparación de compilaciones

Se repitió el contraste `ordinal` sobre una compilación limpia. Las dos revisiones de Nanoda aceptaron 18.929 declaraciones y dieron los mismos tipos y axiomas. La comparación de los términos exportados, ignorando los nombres de las variables ligadas, encontró una variación en la prueba de `Particion592.Rangos.falla_general`. La versión de desarrollo contenía una definición local `let α := H γ` sin usar. Al eliminar esa definición y ajustar los índices de las variables ligadas, los términos coinciden. La igualdad binaria de objetos compilados no es un requisito de comprobación.

## Preparar los ejecutables

Se usaron Lean 4.34.1 y Rust 1.100.1 en Linux. El compilador y las bibliotecas de Rust se usaron en un entorno de trabajo separado. El archivo de paquetes de Nanoda fija las versiones de sus dependencias. Las siguientes órdenes se ejecutan en una carpeta destinada a herramientas externas. Para las órdenes de Lake se muestra cómo seleccionar la versión mediante Elan.

~~~sh
git clone https://github.com/ammkrn/nanoda_lib.git
cd nanoda_lib
git checkout --detach 7aa17cf6d5aca6a298db935f5a317076db2d1e25
cargo build --locked --release --bin nanoda_bin
cd ..
git clone https://github.com/leanprover/lean4export.git
cd lean4export
git checkout --detach 076e8e57707e813375e8f9da8bf989799ace9680
ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1 lake build lean4export
~~~

El ejecutable de Nanoda está en `nanoda_lib/target/release/nanoda_bin`. El de exportación queda en `lean4export/.lake/build/bin/lean4export`. La comprobación `ordinal` se hizo con el exportador original. Para los datos con números de millones de dígitos se aplicó el [cambio de conversión decimal](decimal.patch) a una copia de lean4export. Se conserva la [licencia de lean4export](LICENSE-lean4export).

~~~sh
git apply /ruta/al/proyecto/lean/nucleo/externo/nanoda/decimal.patch
ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1 lake build lean4export
~~~

El cambio afecta solo a la escritura de los literales naturales como cadenas decimales. Con \(n<10^d\), se separan \(k=\lfloor d/2\rfloor\) dígitos finales dividiendo por \(10^k\). Se escribe el cociente seguido del resto completado con ceros a la izquierda hasta \(k\) posiciones. Para bloques de hasta 18 dígitos se usa la conversión habitual. Por \(2^3<10\), el valor \(\lfloor\log_2(n)/3\rfloor+1\) es una cota suficiente para el ancho cuando \(n>0\). Se comparó la exportación `ordinal` con ambas versiones del programa y se obtuvo el mismo archivo byte por byte. Nanoda se compiló sin modificarlo.

### Índices para tablas de gran tamaño

En las tablas de resolución hay muchos literales distintos que son múltiplos de \(2^{64}\). Un segundo [ajuste del exportador](indices.patch) distribuye mejor sus expresiones en las tablas de búsqueda. Cambia la función que determina la casilla de búsqueda, conservando la comparación original de las expresiones de Lean. Se aplica sobre la versión que ya tiene el cambio decimal.

~~~sh
git apply /ruta/al/proyecto/lean/nucleo/externo/nanoda/indices.patch
ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1 lake build lean4export
~~~

La ejecución completa empleó los dos ajustes del exportador y el código original de Nanoda. Se contrastaron los archivos exportados para `ordinal` y `minopt` con y sin el segundo cambio. En ambos casos coincidieron byte por byte. Ninguno de los cambios afecta al comprobador de Rust, al núcleo de Lean ni a las fuentes de la prueba.

## Ejecución

Se necesita una compilación local de la prueba principal guardada con `--conservar`, según la [guía del núcleo](../../README.md). Desde la carpeta `lean` del problema, se elige el alcance, el directorio de compilación, la ruta a cada ejecutable y la raíz del entorno de Mathlib.

~~~sh
python3 -B nucleo/externo/nanoda/comprobar.py prueba592 /ruta/al/calculo /ruta/a/lean4export /ruta/a/nanoda_bin /ruta/a/mathlib
python3 -B nucleo/externo/nanoda/comprobar.py ordinal /ruta/al/calculo /ruta/a/lean4export /ruta/a/nanoda_bin /ruta/a/mathlib
python3 -B nucleo/externo/nanoda/comprobar.py minopt /ruta/al/calculo /ruta/a/lean4export /ruta/a/nanoda_bin /ruta/a/mathlib
~~~

Para guardar el archivo exportado, la configuración y el resultado se puede añadir `--conservar /ruta/nueva`. Para repetir el chequeo sobre un archivo exportado previamente se puede añadir `--leer /ruta/al/archivo.ndjson`. Esta última opción usa directamente ese archivo y omite la exportación desde la compilación local.
