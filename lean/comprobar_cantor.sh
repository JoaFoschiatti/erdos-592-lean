#!/usr/bin/env bash
# Uso desde lean. El segundo argumento activa el enlace al teorema completo.
# bash comprobar_cantor.sh /ruta/a/mathlib [/ruta/al/calculo/conservado]
set -euo pipefail
origen=$(cd "$(dirname "$0")" && pwd)
if [[ $# -gt 2 || ${1:-} == --help ]]; then
    printf 'Uso: bash comprobar_cantor.sh [MATHLIB [COMPILACION_CONSERVADA]]\n'
    exit 0
fi
base=$(cd "${1:-$origen}" && pwd)
calculo=
if [[ $# -eq 2 ]]; then
    calculo=$(cd "$2" && pwd)
    if [[ ! -f "$calculo/Colores592.olean" ]]; then
        printf 'Falta Colores592.olean. Se necesita una compilación conservada de la prueba.\n' >&2
        exit 1
    fi
fi
temporal=$(mktemp -d)
trap 'rm -rf -- "$temporal"' EXIT
cp -- "$origen/lean-toolchain" "$origen"/cantor/{LecturaCNF,Cantor592}.lean "$temporal/"
rutas=$(cd "$base" && lake env printenv LEAN_PATH)
export LEAN_PATH
LEAN_PATH=$(python3 -B - "$temporal" "$calculo" "$base" "$rutas" <<'PY'
import os
import sys
from pathlib import Path

destino, calculo, base, rutas = sys.argv[1:]
lista = [destino]
if calculo:
    lista.append(calculo)
lista.extend(str((Path(base) / x).resolve()) for x in rutas.split(os.pathsep) if x)
print(os.pathsep.join(lista))
PY
)
cd "$temporal"
lean --version
lean -j1 -s131072 -DwarningAsError=true --root=. -o LecturaCNF.olean LecturaCNF.lean
(ulimit -s 131072; leanchecker --fresh --verbose LecturaCNF)
printf 'Comprobada la equivalencia aritmética desde un entorno vacío.\n'
if [[ -n "$calculo" ]]; then
    lean -j1 -s131072 -DwarningAsError=true --root=. -o Cantor592.olean Cantor592.lean
    (ulimit -s 131072; leanchecker --verbose Cantor592)
    printf 'Comprobadas las dos formulaciones con Ordinal.CNF a partir de las importaciones.\n'
fi
