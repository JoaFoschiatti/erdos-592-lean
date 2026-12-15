#!/usr/bin/env bash
# Ejecutar con el Lean fijado en lean-toolchain. Se acepta como argumento
# la ruta a una copia local de Mathlib de la revisión de lakefile.toml.
set -euo pipefail
origen=$(cd "$(dirname "$0")" && pwd)
base=$(cd "${1:-$origen}" && pwd)
temporal=$(mktemp -d)
trap 'rm -rf -- "$temporal"' EXIT
modulos=(
  Alturas Capacidad Proyecciones Conservacion Reservas Partidas Tuplas Etiquetas Grados Indices Direcciones Bandas
  Rango Familias Tareas Programa Normalizacion Ordinales
  Modelos Listas Numeracion Espacios ReduccionPositiva RamseyCuatro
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
