#!/usr/bin/env python3
"""Comprobar por separado los módulos compilados con Lean4Lean.

La comprobación se ejecuta una vez por módulo y usa los archivos de sus
importaciones. Debe partirse de una compilación local de las fuentes. El
programa no descarga dependencias ni contacta con servicios externos.
"""

from __future__ import annotations

import argparse
import hashlib
import re
import resource
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

from verificar import LEAN, decir, entorno, ordenes


def huella(archivo):
    h = hashlib.sha256()
    with archivo.open("rb") as datos:
        for b in iter(lambda: datos.read(2**20), b""):
            h.update(b)
    return h.digest()


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("compilacion", type=Path, help="carpeta de trabajo conservada")
    p.add_argument("lean4lean", type=Path, help="ejecutable de Lean4Lean")
    p.add_argument("mathlib", nargs="?", type=Path, default=LEAN)
    p.add_argument("--solo-palabras", action="store_true")
    p.add_argument("--trabajos", type=int, default=1)
    p.add_argument(
        "--registros", type=Path, help="carpeta para los registros separados"
    )
    p.add_argument(
        "--continuar",
        action="store_true",
        help="reutilizar comprobaciones completas del mismo conjunto de archivos",
    )
    args = p.parse_args()
    if args.trabajos < 1:
        p.error("--trabajos debe ser positivo")
    d = args.compilacion.resolve()
    exe = args.lean4lean.resolve()
    logs = args.registros.resolve() if args.registros else d / "contraste"
    logs.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as t:
        grafo, _ = ordenes(Path(t), args.solo_palabras)
    env = entorno(d, args.mathlib.resolve(), args.solo_palabras)
    inicio = time.monotonic()
    _, limite = resource.getrlimit(resource.RLIMIT_STACK)
    pila = 512 * 1024 * 1024
    if limite != resource.RLIM_INFINITY:
        pila = min(pila, limite)
    resource.setrlimit(resource.RLIMIT_STACK, (pila, limite))

    # Las huellas solo protegen contra la reanudación involuntaria en
    # otro conjunto de archivos. El control lógico lo realiza Lean4Lean.
    firma = hashlib.sha256(huella(exe))
    volumen = {}
    for nombre in sorted(grafo):
        base = d / nombre.replace(".", "/")
        for ext in [".olean", ".olean.server", ".olean.private"]:
            f = Path(str(base) + ext)
            if ext == ".olean" or f.exists():
                firma.update(str(f.relative_to(d)).encode())
                firma.update(huella(f))
                if ext == ".olean":
                    volumen[nombre] = f.stat().st_size
    sello = firma.hexdigest()
    decir(f"Huella de los módulos y del verificador {sello}")

    def uno(nombre):
        informe = logs / (nombre + ".log")
        constancia = logs / (nombre + ".ok")
        if args.continuar and constancia.exists():
            previo = constancia.read_text().split()
            if len(previo) == 2 and previo[0] == sello:
                return nombre, int(previo[1]), 0
        ahora = time.monotonic()
        with informe.open("wb") as salida:
            r = subprocess.run(
                [exe, nombre],
                cwd=d,
                env=env,
                stdout=salida,
                stderr=subprocess.STDOUT,
                check=False,
            )
        texto = informe.read_text(errors="replace")
        m = re.search(r"^checked ([0-9]+) declarations\s*$", texto, re.MULTILINE)
        if r.returncode or not m:
            raise RuntimeError(
                f"Error en {nombre} con código {r.returncode}\n{texto[-1200:]}"
            )
        cantidad = int(m[1])
        constancia.write_text(f"{sello} {cantidad}\n")
        return nombre, cantidad, time.monotonic() - ahora

    # Equilibrar los trabajos, empezando por los objetos más voluminosos.
    plan = sorted(grafo, key=lambda x: (-volumen[x], x))
    cuenta = {}
    errores = []
    with ThreadPoolExecutor(max_workers=args.trabajos) as grupo:
        futuros = [grupo.submit(uno, nombre) for nombre in plan]
        for f in as_completed(futuros):
            try:
                nombre, n, tiempo = f.result()
            except RuntimeError as e:
                errores.append(str(e))
                decir(str(e))
                continue
            cuenta[nombre] = n
            decir(f"{len(cuenta)}/{len(plan)}   {nombre}   {n}   {tiempo:.2f} s")
    if errores:
        raise SystemExit(f"Fallaron {len(errores)} módulos.")
    resumen = [f"{k} {cuenta[k]}" for k in sorted(cuenta)]
    resumen.append(
        f"Total {len(cuenta)} módulos, {sum(cuenta.values())} declaraciones."
    )
    (logs / "resumen.txt").write_text("\n".join(resumen) + "\n")
    decir(resumen[-1], f"Tiempo de esta ejecución {time.monotonic() - inicio:.1f} s.")


if __name__ == "__main__":
    principal()
