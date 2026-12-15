#!/usr/bin/env bash
# Lean 4.34.1 con su compilador leanc. Esta comprobación no usa Mathlib.
set -euo pipefail
origen=$(cd "$(dirname "$0")" && pwd)
modo=${1:-ejecutable}
if [[ "$modo" != nativo && "$modo" != ejecutable && "$modo" != interprete ]]; then
    printf 'Uso: bash comprobar_datos.sh [ejecutable|nativo|interprete]\n' >&2
    exit 1
fi
temporal=$(mktemp -d)
trap 'rm -rf -- "$temporal"' EXIT
export LEAN_PATH="$temporal"
cp -- "$origen/lean-toolchain" "$temporal/"
cd "$temporal"
lean --version
source "$origen/nativo/motor.sh"
verificar_textos_592 "$origen" "$modo"
