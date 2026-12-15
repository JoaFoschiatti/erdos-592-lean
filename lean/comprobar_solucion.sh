#!/usr/bin/env bash
# Verificación integral, incluida la evaluación nativa de los certificados.
# Con un primer argumento usa la copia preparada de Mathlib que se indique.
set -euo pipefail
origen=$(cd "$(dirname "$0")" && pwd)
exec bash "$origen/comprobar_todo.sh" "${1:-$origen}" "$origen/original/SimpleGraph.lean" nativo "${2:-}"
