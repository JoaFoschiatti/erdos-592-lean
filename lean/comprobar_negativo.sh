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
    cp -- "$origen/puente/PruebaConex.lean" .
    lean -j1 -DwarningAsError=true -o "$modulo.olean" "$modulo.lean"
    lean -j1 -DwarningAsError=true PruebaConex.lean
fi
