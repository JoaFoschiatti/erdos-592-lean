#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
temporal=$(mktemp -d)
trap 'rm -rf -- "$temporal"' EXIT
export LEAN_PATH="$temporal"
for modulo in Cronologia Interpretacion Pares Exclusion1 Exclusion2 Exclusion3 Exclusion4 Triangulos; do
    printf 'Comprobando %s\n' "$modulo"
    lean -j1 -s65536 -DwarningAsError=true -o "$temporal/$modulo.olean" "$modulo.lean"
done
