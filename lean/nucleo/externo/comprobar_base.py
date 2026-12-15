#!/usr/bin/env python3
"""Revisar las importaciones externas de Auditoria592 con Lean4Lean."""

import argparse
import resource
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

AQUI = Path(__file__).resolve().parent
sys.path.insert(0, str(AQUI.parent))
from verificar import IMPORTA, LEAN, decir, entorno, ordenes


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("lean4lean", type=Path, help="ejecutable de Lean4Lean")
    p.add_argument("mathlib", type=Path, nargs="?", default=LEAN)
    args = p.parse_args()
    exe = args.lean4lean.resolve()
    with tempfile.TemporaryDirectory() as temporal:
        d = Path(temporal)
        copia = d / "fuentes"
        grafo, _ = ordenes(copia, False)
        imports = set()
        for nombre in grafo:
            archivo = copia / (nombre.replace(".", "/") + ".lean")
            imports.update(IMPORTA.findall(archivo.read_text(encoding="utf-8")))
        externas = sorted(imports.difference(grafo))
        base = AQUI / "BaseDependencias592.lean"
        requeridas = "".join("import " + x + "\n" for x in externas)
        if requeridas != base.read_text(encoding="utf-8"):
            sys.exit("Las importaciones externas no coinciden con las de la base.")
        decir(f"{len(grafo)} módulos del proyecto. {len(externas)} importaciones externas.")
        shutil.copyfile(base, d / base.name)
        shutil.copyfile(LEAN / "lean-toolchain", d / "lean-toolchain")
        env = entorno(d, args.mathlib.resolve(), False)
        _, limite = resource.getrlimit(resource.RLIMIT_STACK)
        pila = 512 * 1024 * 1024
        if limite != resource.RLIM_INFINITY:
            pila = min(pila, limite)
        resource.setrlimit(resource.RLIMIT_STACK, (pila, limite))
        subprocess.run(
            ["lean", "-j1", "-DwarningAsError=true", "--root=.", "-o",
             base.stem + ".olean", base.name],
            cwd=d, env=env, check=True,
        )
        subprocess.run([exe, "--fresh", base.stem], cwd=d, env=env, check=True)


if __name__ == "__main__":
    principal()
