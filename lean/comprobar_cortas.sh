#!/usr/bin/env bash
# Ejemplos y cotas exactas de uno y dos niveles. Solo se necesita Lean con Std.
set -euo pipefail
origen=$(cd "$(dirname "$0")" && pwd)
temporal=$(mktemp -d)
trap 'rm -rf -- "$temporal"' EXIT
base=(Reflejo LecturaFisica Fase Turnos Calendario TresLecturas Instrucciones PasoLectura Motores Tabular LectorNumerico Recetas)
minimo=(KMinInicio KMinPaso KMinPotencial KMinBits KMinMascaras KMinCubos)
cortas=(DatosCortos Cortas592 DosNiveles AjustarAltura)
cp -- "$origen/lean-toolchain" "$temporal/"
for m in "${base[@]}"; do cp -- "$origen/$m.lean" "$temporal/"; done
for m in "${minimo[@]}"; do cp -- "$origen/minimo/$m.lean" "$temporal/"; done
for m in "${cortas[@]}"; do cp -- "$origen/cortas/$m.lean" "$temporal/"; done
cd "$temporal"
export LEAN_PATH="$temporal"
lean --version
for m in "${base[@]}" "${minimo[@]}" "${cortas[@]}"; do
    printf 'Comprobando %s\n' "$m"
    lean -j1 -s65536 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean"
done
if [[ ${1:-} == replay ]]; then
    (ulimit -s 131072; leanchecker --fresh --verbose AjustarAltura)
    printf 'Comprobadas las declaraciones desde un entorno vacío.\n'
fi
