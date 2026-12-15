# Una comprobación breve sin Mathlib ni certificados externos

Esta parte es complementaria. Se puede leer por separado o usarla para familiarizarse con las comprobaciones de la [prueba principal](../nucleo/README.md). Para repetirla se necesitan Bash y Lean 4.34.1 con su biblioteca estándar. Desde `lean` se ejecuta

~~~sh
bash comprobar_cortas.sh
~~~

La variante `bash comprobar_cortas.sh replay` vuelve a comprobar las dependencias en un núcleo vacío. El [registro](registro.txt) contiene los enunciados y los axiomas. El procedimiento no necesita instalar paquetes de Python, compilar C++ o generar archivos de datos.

## Resultados exactos

| Alcance | Mínimo de dobles | Declaración en Lean |
|---|---:|---|
| La palabra \(1\) | 2 | `ejemplo2` |
| La palabra \(11211\) | 3 | `ejemplo3` |
| La palabra \(12321\) | 4 | `ejemplo4` |
| Cota uniforme para palabras impares sobre \(\{1\}\) | 2 | `un_nivel` |
| Cota uniforme para palabras impares sobre \(\{1,2\}\) | 3 | `dos_niveles` |

Para cada ejemplo, [DatosCortos.lean](DatosCortos.lean) contiene una lista de acciones y una función potencial dada mediante tres planos de bits. [Cortas592.lean](Cortas592.lean) comprueba las tres proyecciones y todas las desigualdades del potencial. Reutiliza la [prueba general del método](../minimo/KMinCubos.lean) con cubos de lado 11 o 19. La cota inferior vale incluso si se autorizan alturas físicas entre 1 y 3 en los tres ejemplos.

Para las cotas uniformes, [DosNiveles.lean](DosNiveles.lean) verifica que basta el perfil `a44b44c14` para un nivel. Con dos niveles se agregan `b44a24c44` y `a44C24b11c24`. Los estados guardan la paridad y las tres lecturas de cada perfil. Se comprueba que la lista contiene el estado inicial, es cerrada bajo todas las transiciones permitidas y admite un perfil en cada estado de longitud impar. Una inducción en la palabra da la conclusión para todas las longitudes. [AjustarAltura.lean](AjustarAltura.lean) demuestra que basta truncar las alturas al número de niveles. El truncamiento conserva los máximos exigidos y el coste.

La [nota sobre la estructura de las coordinaciones cortas](../../english/short.md) prueba a mano el criterio que distingue los costes dos y tres para una palabra individual. Las declaraciones formales de esta carpeta prueban los resultados de la tabla por el procedimiento descrito aquí. La clasificación de los ordinales solo necesita la cota superior de la [prueba de tres niveles](../nucleo/UCompleto.lean).
