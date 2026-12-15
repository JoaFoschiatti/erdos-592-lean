#!/usr/bin/env bash
# Verifica los certificados con dos implementaciones independientes.
# Estado 0 para cobertura completa, 2 para cobertura parcial.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

if [[ -n "${CXX:-}" ]]; then
    compilador=$CXX
elif command -v c++ >/dev/null; then
    compilador=c++
elif command -v g++ >/dev/null; then
    compilador=g++
else
    compilador=clang++
fi

compilar() {
    local fuente=$1 destino=$2
    if "$compilador" -O3 -std=c++17 "$fuente" -o "$destino" 2>"$tmp/compilacion"; then
        return
    fi
    # En algunas instalaciones de Linux solo se dispone de la biblioteca
    # de ejecución libstdc++.so.6, sin el enlace de desarrollo.
    if [[ "$(uname -s)" == Linux && "$compilador" == *clang++ ]] &&
       "$compilador" -O3 -std=c++17 -nostdlib++ "$fuente" -l:libstdc++.so.6 -o "$destino"; then
        return
    fi
    cat "$tmp/compilacion" >&2
    return 1
}

compilar cobertura.cpp "$tmp/cobertura"
compilar factores.cpp "$tmp/factores"
compilar minimo.cpp "$tmp/minimo"
printf '\nPrimera verificación con C++17\n'
"$tmp/cobertura" perfiles.txt
"$tmp/factores" factores.txt | tee "$tmp/resumen"
cpp=2
if grep -q '^Cobertura completa ' "$tmp/resumen"; then cpp=0; fi

printf '\nSegunda verificación con Java\n'
javac -J-XX:ActiveProcessorCount=1 --release 17 -encoding UTF-8 -d "$tmp" Comprobar592.java
resultado=0
java -Xmx1500m -XX:ActiveProcessorCount=1 -cp "$tmp" Comprobar592 perfiles.txt factores.txt || resultado=$?
if [[ "$resultado" -ne 0 && "$resultado" -ne 2 ]]; then exit "$resultado"; fi
if [[ "$resultado" -ne "$cpp" ]]; then
    printf 'Los verificadores discrepan sobre la cobertura.\n' >&2
    exit 1
fi
if [[ "$resultado" -eq 2 ]]; then
    printf '\nLos dos cálculos validan las clases incluidas. Quedan palabras sin cubrir.\n'
    exit 2
fi
printf '\nCota inferior para la palabra de 141 letras\n'
"$tmp/minimo"
printf '\nAmbos verificadores confirman la cobertura de todas las palabras impares.\n'
