#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
temporal=$(mktemp -d)
trap 'rm -rf -- "$temporal"' EXIT
export LEAN_PATH="$temporal"
for modulo in Reflejo LecturaFisica Fase Turnos Calendario TresLecturas Clausulas Mezcla Prefijos Rondas Coste BloquesEvento Guia Dialogos Acoplar Avance Mesa Progreso TresPartidas Senales Intercambio; do
    printf 'Comprobando %s\n' "$modulo"
    lean -j1 -s65536 -DwarningAsError=true -o "$temporal/$modulo.olean" "$modulo.lean"
done
