#!/usr/bin/env bash
# Prueba sin evaluación nativa. Ver las opciones con --help.
set -euo pipefail
origen=$(cd "$(dirname "$0")" && pwd)
exec python3 -B "$origen/nucleo/verificar.py" "$@"
