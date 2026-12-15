#!/usr/bin/env bash
# El generador calcula un candidato. Solo el núcleo de Lean verifica la prueba.
set -euo pipefail
origen=$(cd "$(dirname "$0")" && pwd)
temporal=$(mktemp -d)
trap 'rm -rf -- "$temporal"' EXIT
export LEAN_PATH="$temporal"
cp -- "$origen/lean-toolchain" "$origen"/{Reflejo,LecturaFisica}.lean "$temporal/"
cp -- "$origen"/minimo/KMin*.lean "$temporal/"
cd "$temporal"
lean --version
if [[ -n "${CXX:-}" ]]; then
    compilador=$CXX
elif command -v c++ >/dev/null; then
    compilador=c++
elif command -v g++ >/dev/null; then
    compilador=g++
else
    compilador=clang++
fi

"$compilador" -O3 -std=c++17 "$origen/minimo/calcular.cpp" -o calcular
./calcular potencial.bin < "$origen/../verificacion/ejemplo15.txt"
for nombre in Reflejo LecturaFisica KMinInicio KMinPaso KMinPotencial KMinBits \
    KMinMascaras KMinCubos KMinTestigo KMinCierre KMinPosible KMinExacto; do
    printf 'Comprobando %s\n' "$nombre"
    lean -j1 -s65536 -DwarningAsError=true --root="$PWD" -o "$nombre.olean" "$nombre.lean"
done
if [[ "${1:-}" = replay ]]; then
    (ulimit -s 65536; leanchecker --fresh --verbose KMinExacto)
    printf 'Hecha la revisión desde un entorno vacío.\n'
fi
