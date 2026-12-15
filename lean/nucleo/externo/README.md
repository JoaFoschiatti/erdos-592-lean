# Segunda implementación del comprobador de tipos

Además de la compilación habitual y del programa `leanchecker` de Lean, se puede comprobar la prueba con [Lean4Lean](https://github.com/digama0/lean4lean/tree/0048ed71e784ecb5344de3c056cc415e8564f016). Es una reimplementación en Lean derivada del núcleo de C++. Como advierte la [documentación del proyecto](https://raw.githubusercontent.com/digama0/lean4lean/0048ed71e784ecb5344de3c056cc415e8564f016/README.md), ambas implementaciones podrían compartir errores. Este contraste es técnico. La revisión por especialistas de la pregunta y el manuscrito sigue pendiente.

También se ofrece un [contraste en Rust con Nanoda](nanoda/README.md). En esa vía se exportan los términos de prueba de los teoremas seleccionados y se vuelven a comprobar sus dependencias transitivas.

El [resumen por módulo](../contraste.txt) recoge las 537 comprobaciones completas, con 273.591 declaraciones en total según Lean4Lean. En un paso separado se volvieron a comprobar desde cero las [dependencias de biblioteca](base.txt). La revisión de los módulos se reanudó después de una interrupción, manteniendo la misma huella de los objetos y del comprobador. También se repitió el control de los cuatro módulos cuyos archivos compilados tenían diferencias binarias en la recompilación limpia. Los cuatro pasaron de nuevo. La [comparación de los términos](nanoda/README.md) describe la variación observada.

## Entorno

La revisión empleada de Lean4Lean es `0048ed71e784ecb5344de3c056cc415e8564f016` con Batteries `f2effa3d803fda822b1f97b806c47cf2adfbcbc2`. El archivo de versión de ese repositorio indica Lean 4.34.0. Para leer los módulos del proyecto se compiló el código de esa revisión sin modificarlo, utilizando **Lean 4.34.1**. Con una instalación administrada por Elan, se puede solicitar esa versión en el momento de compilar el ejecutable.

~~~sh
git clone https://github.com/digama0/lean4lean.git
cd lean4lean
git checkout --detach 0048ed71e784ecb5344de3c056cc415e8564f016
ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1 lake build lean4lean
~~~

El ejecutable queda en `.lake/build/bin/lean4lean` dentro de la copia de Lean4Lean. Usar el mismo entorno de Mathlib de la [prueba principal](../README.md).

## Comprobación conjunta desde cero

En una sola ejecución de `lean4lean --fresh --verbose Auditoria592` el comprobador aceptó **557.103 declaraciones**. El [extracto del registro](fresco.txt) conserva el comienzo, las cuatro definiciones de interés, los doce teoremas auditados y el recuento al terminar. La ejecución duró unas 2 horas y 44 minutos en el equipo de prueba. El control de axiomas se realiza por separado al compilar el archivo de auditoría.

Para reproducir esta revisión desde la raíz del entorno de Mathlib, se usa la ruta absoluta de la compilación conservada en la primera entrada de `LEAN_PATH`. La opción `--verbose` imprime el nombre de cada declaración. Es posible omitirla.

~~~sh
(
    cd /ruta/a/mathlib
    export LEAN_PATH="/ruta/al/calculo:$(lake env printenv LEAN_PATH)"
    ulimit -s 524288
    /ruta/a/lean4lean/.lake/build/bin/lean4lean --fresh --verbose Auditoria592
    lean --run /ruta/al/proyecto/lean/nucleo/externo/Cuenta.lean /ruta/al/proyecto/lean/nucleo/contraste.txt
)
~~~

Lean4Lean cuenta los bloques inductivos como una declaración cada uno y sigue sus [reglas de reproducción](https://github.com/digama0/lean4lean/blob/0048ed71e784ecb5344de3c056cc415e8564f016/Lean4Lean/Replay.lean). Los recuentos separados suman 273.591 declaraciones del proyecto y 283.521 de la biblioteca. Al reunir las importaciones se cuentan solo una vez ocho nombres repetidos en el proyecto y uno compartido con la biblioteca. El [desglose](coincidencias.txt) identifica las nueve coincidencias. La [utilidad de recuento](Cuenta.lean) compara los módulos importados con el informe.

## Comprobación por separado

Desde la carpeta `lean` del proyecto, la primera orden vuelve a calcular qué módulos son necesarios, confirma que las quince importaciones externas coinciden con las de [BaseDependencias592.lean](BaseDependencias592.lean), compila esa lista y pide a Lean4Lean comprobar todas sus dependencias desde un entorno vacío. La [salida abreviada](base.txt) indica 283.521 declaraciones. La segunda orden recorre los módulos de la prueba de manera separada, usando sus importaciones compiladas en cada comprobación.

~~~sh
python3 -B nucleo/externo/comprobar_base.py /ruta/a/lean4lean/.lake/build/bin/lean4lean /ruta/a/mathlib
python3 -B nucleo/contraste.py /ruta/al/calculo /ruta/a/lean4lean/.lake/build/bin/lean4lean /ruta/a/mathlib
~~~

La ruta al cálculo se obtiene con `bash comprobar_nucleo.sh /ruta/a/mathlib --conservar /ruta/al/calculo`. Si ya se conservó una compilación, se puede usar directamente. [El programa por módulos](../contraste.py) admite `--trabajos 2` para dos procesos simultáneos, `--registros /ruta/a/registros` para separar las salidas y `--continuar` para reutilizar comprobaciones terminadas en esa carpeta. Esta última opción comprueba la huella del ejecutable y de los objetos del proyecto. Si se cambia de biblioteca o de versión de Lean, se debe iniciar una comprobación nueva.

La comprobación por módulos toma las importaciones de cada módulo como dadas. La de la base parte de cero. La [auditoría de axiomas](../Auditoria592.lean) es una orden ejecutada durante la compilación, sin declaraciones nuevas que añadir al entorno.
