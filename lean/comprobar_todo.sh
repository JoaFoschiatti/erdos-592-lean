#!/usr/bin/env bash
# Ejecutar con el Lean fijado en lean-toolchain. Se acepta como argumento
# la ruta a una copia local de Mathlib de la revisión de lakefile.toml.
set -euo pipefail
origen=$(cd "$(dirname "$0")" && pwd)
base=$(cd "${1:-$origen}" && pwd)
definicion=""
if [[ -n "${2:-}" ]]; then
    definicion=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
fi
temporal=$(mktemp -d)
trap 'rm -rf -- "$temporal"' EXIT
modulos=(
  Cronologia Interpretacion Pares Exclusion1 Exclusion2 Exclusion3 Exclusion4 Triangulos
  Ordinales Rango Propagacion Iteracion Elecciones Codigos Sistemas Tres
  Copias Cofinales Umbral Guion Separaciones Trayecto Metas Grupos Realizacion
  Encaje Muestras Patrones Tramos Ventanas Reloj ParCompleto Negativo Cuatro Grafos Anclaje Necesidad
  Alturas Capacidad Proyecciones Conservacion Reservas Partidas Tuplas Etiquetas Grados Indices Direcciones Bandas
  Familias Tareas Programa Normalizacion Modelos Listas Numeracion
  Espacios ReduccionPositiva TresTerminos RamseyCuatro Pequenos Clasificacion OrdenTotal
  Reflejo LecturaFisica Fase Turnos Calendario TresLecturas Clausulas Mezcla Prefijos Rondas Coste BloquesEvento Guia TiposFinitos
  Dialogos Acoplar Avance Mesa Progreso TresPartidas Senales Intercambio
  Consultas Procesos Concierto Hileras Huecos Ordinarias ListasActivas Repetir
  Frentes Entornos Respuesta Equivalencia Proyectar Riqueza Reservar Crecimiento
  Aportes Filas Apertura Recursos UmbralesLista AporteLista Superficie Formas
  Valores Enlazar Decoraciones ProyectarFila Subpedidos Primeros Releer Selecciones
  Silencio Pautas Sintaxis PautaLista Compilacion Trayectorias Recuento Ensamblar
  Transferir Marcadores Dividir Segmentos Componer Uniformes Piezas Agrupar
  Armar Sellos Diaristas Pistas RegistroFinito ReducirAlturas Interiores Sectores
  Exterior Cobertura ReduccionFinal Motores Tabular Instrucciones PasoLectura LectorNumerico
  Recetas Inversos Columnas Alcance Restar Textos Restringir Unitarias
  Comprobar Comprobado Tinta Centro Aplanar Foco UnaRama Operadores
  Escalon ReunirOrdenes ElegirBloque DosVotos Torres EscalaDisjunta Sumando DosAlturas
  Papeles Montaje Senalizar Vueltas TiemposDos CalendariosDos ElegirHoja CortesDos
  DosSumandos Universos CambiarUniverso
)
dependencias=$(cd "$base" && lake env printenv LEAN_PATH)
IFS=':' read -r -a rutas <<< "$dependencias"
export LEAN_PATH="$temporal"
for ruta in "${rutas[@]}"; do
    [[ -n "$ruta" ]] || continue
    if [[ "$ruta" != /* ]]; then ruta="$base/$ruta"; fi
    LEAN_PATH+=":$ruta"
done
cp -- "$origen/lean-toolchain" "$temporal/"
cd "$temporal"
lean --version
for modulo in "${modulos[@]}"; do
    printf 'Comprobando %s\n' "$modulo"
    cp -- "$origen/$modulo.lean" .
    lean -j1 -s65536 -DwarningAsError=true -o "$modulo.olean" "$modulo.lean"
done

# Comprobación opcional con la definición original de Formal Conjectures.
if [[ -n "$definicion" ]]; then
    modulo=FormalConjecturesForMathlib/SetTheory/Cardinal/SimpleGraph
    mkdir -p "$(dirname "$modulo")"
    cp -- "$definicion" "$modulo.lean"
    cp -- "$origen/puente/PruebaConex.lean" "$origen/puente/TresConex.lean" "$origen/puente/PerfilesConex.lean" "$origen/puente/DatosConex.lean" .
    lean -j1 -DwarningAsError=true -o "$modulo.olean" "$modulo.lean"
    lean -j1 -DwarningAsError=true PruebaConex.lean
    lean -j1 -DwarningAsError=true TresConex.lean
    lean -j1 -DwarningAsError=true PerfilesConex.lean
    lean -j1 -DwarningAsError=true -o DatosConex.olean DatosConex.lean
fi

# Esta opción aplica la evaluación nativa después de verificar todos los
# lemas de corrección. La opción predeterminada mantiene la igualdad
# de la salida a true como premisa explícita.
if [[ "${3:-}" = nativo ]]; then
    source "$origen/nativo/motor.sh"
    verificar_textos_592 "$origen" nativo
    if [[ -n "$definicion" ]]; then
        cp -- "$origen/nativo/NativoConex.lean" "$origen/nativo/Solucion592.lean" .
        lean -j1 -s65536 -DwarningAsError=true -o NativoConex.olean NativoConex.lean
        lean -j1 -s65536 -DwarningAsError=true -o Solucion592.olean Solucion592.lean
        if [[ "${4:-}" = replay ]]; then
            # El núcleo de Lean comprueba de nuevo las declaraciones.
            # Los axiomas de confianza siguen siendo los impresos.
            (ulimit -s 65536; leanchecker --fresh --verbose Solucion592)
            printf 'Hecha la revisión desde un entorno vacío.\n'
        fi
    fi
fi
