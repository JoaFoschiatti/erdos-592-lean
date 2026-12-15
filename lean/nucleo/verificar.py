#!/usr/bin/env python3
"""Reproducir la prueba con el núcleo de Lean.

El programa crea un entorno de trabajo, genera datos y comprueba los
módulos publicados. También puede reanudar un cálculo local conservado. Los candidatos se escriben en archivos binarios separados
de los módulos de Lean. No se compila ninguna biblioteca dinámica del proyecto
ni se incorpora un resultado de evaluación nativa como axioma.
"""

from __future__ import annotations

import argparse
import os
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import contextmanager
from pathlib import Path

import continuidad

NUCLEO = Path(__file__).resolve().parent
LEAN = NUCLEO.parent
DATOS = LEAN.parent / "verificacion"
GENERADOR = NUCLEO / "generador"
RAMSEY = "FormalConjecturesForMathlib.SetTheory.Cardinal.SimpleGraph"
IMPORTA = re.compile(
    r"^(?:public |private |meta )?import ([A-Za-z0-9_.]+)\s*$", re.MULTILINE
)
PRIORIDAD = {
    "LocCaso17": 0,
    "ResCaso5": 1,
    "LocCaso5": 2,
    "LocCaso8": 3,
    "ResCaso7": 4,
    "ResCaso8": 5,
    "LocCaso10": 6,
    "LocCaso3": 7,
}


def decir(*args):
    print(*args, flush=True)


def opciones():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "mathlib",
        nargs="?",
        type=Path,
        default=LEAN,
        help="entorno de Lake preparado con Mathlib",
    )
    p.add_argument(
        "--solo-palabras",
        action="store_true",
        help="comprobar la cobertura de palabras y su óptimo sin Mathlib",
    )
    p.add_argument(
        "--replay",
        action="store_true",
        help="volver a comprobar el teorema principal con leanchecker --fresh",
    )
    p.add_argument(
        "--trabajos",
        type=int,
        default=2,
        help="máximo de procesos Lean simultáneos (por defecto 2)",
    )
    calculo = p.add_mutually_exclusive_group()
    calculo.add_argument(
        "--conservar",
        type=Path,
        metavar="CARPETA",
        help="crear una carpeta nueva y conservar allí el cálculo",
    )
    calculo.add_argument(
        "--continuar",
        type=Path,
        metavar="CARPETA",
        help="reanudar en la carpeta de un cálculo local guardado con --conservar",
    )
    args = p.parse_args()
    if args.trabajos < 1:
        p.error("--trabajos debe ser positivo")
    return args


@contextmanager
def carpeta(destino, anterior):
    if anterior is not None:
        yield anterior.resolve()
        return
    if destino is not None:
        destino = destino.resolve()
        destino.mkdir(parents=True, exist_ok=False)
        yield destino
        return
    # Una partición temporal en RAM puede ser demasiado pequeña.
    raiz = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache"))
    raiz.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(prefix="prueba-592-", dir=raiz) as d:
        yield Path(d)


def entorno(destino: Path, base: Path, solo: bool):
    rutas = [str(destino)]
    if not solo:
        consulta = subprocess.check_output(
            ["lake", "env", "printenv", "LEAN_PATH"], cwd=base, text=True
        ).strip()
        rutas.extend(str((base / r).resolve()) for r in consulta.split(os.pathsep) if r)
    return dict(os.environ, LEAN_PATH=os.pathsep.join(rutas))


def ordenes(destino: Path, solo: bool):
    """Seleccionar únicamente los archivos que importa la conclusión."""
    origenes = {RAMSEY: LEAN / "original" / "SimpleGraph.lean"}
    for raiz in (LEAN, LEAN / "minimo", NUCLEO, NUCLEO / "pruebas"):
        for p in sorted(raiz.glob("**/*.lean" if raiz.name == "pruebas" else "*.lean")):
            if p.stem in origenes:
                raise RuntimeError(f"Módulo duplicado {p.stem}")
            origenes[p.stem] = p
    principal = "Optimo592" if solo else "Auditoria592"
    pendientes = [principal]
    grafo = {}
    while pendientes:
        nombre = pendientes.pop()
        if nombre in grafo:
            continue
        archivo = origenes[nombre]
        local = destino / (nombre.replace(".", "/") + ".lean")
        local.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(archivo, local)
        deps = set(IMPORTA.findall(archivo.read_text(encoding="utf-8")))
        grafo[nombre] = deps.intersection(origenes)
        pendientes.extend(grafo[nombre])
    return grafo, principal


def ejecutar(args, carpeta, archivo_log, **kwargs):
    with archivo_log.open("wb") as log:
        p = subprocess.run(
            args,
            check=False,
            cwd=carpeta,
            stdout=log,
            stderr=subprocess.STDOUT,
            **kwargs,
        )
    if p.returncode:
        texto = archivo_log.read_text(errors="replace")
        raise RuntimeError(
            f"Fallo al ejecutar {args[0]} en {archivo_log.name}\n{texto[-5000:]}"
        )


def compilador():
    for c in [os.environ.get("CXX"), "c++", "g++", "clang++"]:
        if c and shutil.which(c):
            return shutil.which(c)
    raise RuntimeError("Se requiere un compilador de C++17")


def generar(d: Path):
    """Crear los candidatos. Su verificación empieza después de este paso."""
    cxx = compilador()
    perf, fact = DATOS / "perfiles.txt", DATOS / "factores.txt"
    (d / "datos").mkdir()
    (d / "programas").mkdir()
    tareas = [
        ("deducir", [fact, "datos"]),
        ("prelocales", [fact, "datos"]),
        ("prepro", [fact, "datos"]),
        ("preespejo", [fact, "datos"]),
        ("universal", [perf, fact, "datos"]),
        ("cabeceras", [perf, fact, "datos"]),
        ("calcular", ["potencial.bin"]),
    ]
    for nombre, argumentos in tareas:
        decir(f"Generando los datos de {nombre}")
        src = (LEAN / "minimo" if nombre == "calcular" else GENERADOR) / (
            nombre + ".cpp"
        )
        exe = d / "programas" / nombre
        cmd = [cxx, "-O3", "-std=c++17", "-I", DATOS, src, "-o", exe]
        log = d / "registros" / (nombre + ".compilacion")
        try:
            ejecutar(cmd, d, log)
        except RuntimeError:
            if sys.platform != "linux" or "clang++" not in cxx:
                raise
            # Algunas distribuciones solo instalan el enlace de la biblioteca de ejecución.
            ejecutar(cmd + ["-nostdlib++", "-l:libstdc++.so.6"], d, log)
        with (DATOS / "ejemplo15.txt").open("rb") as f:
            ejecutar(
                [exe, *argumentos],
                d,
                d / "registros" / (nombre + ".datos"),
                stdin=f if nombre == "calcular" else subprocess.DEVNULL,
            )
    ejecutar(
        [sys.executable, "-B", GENERADOR / "rutas.py"], d, d / "registros" / "rutas.log"
    )
    archivos = list((d / "datos").glob("*"))
    decir(f"Preparados {len(archivos)} archivos de datos y el potencial del ejemplo.")


def comprobar(d: Path, env, grafo, trabajos, sello=None, listos_antes=()):
    def uno(nombre):
        raiz = nombre.replace(".", "/")
        log = d / "registros" / (nombre + ".log")
        if sello:
            continuidad.constancia(d, nombre).unlink(missing_ok=True)
        ejecutar(
            [
                "lean",
                "-j1",
                "-s196608",
                "-DwarningAsError=true",
                "--root=.",
                "-o",
                raiz + ".olean",
                raiz + ".lean",
            ],
            d,
            log,
            env=env,
        )
        if sello:
            continuidad.anotar(d, nombre, sello)
        return nombre

    def clave(x):
        # En cuanto están disponibles se elaboran las tablas más largas.
        return PRIORIDAD.get(x, 10 if re.match(r"(Res|Loc)Caso\d", x) else 12), x

    completos = set(listos_antes)
    restantes = set(grafo) - completos
    activos = {}
    total = len(grafo)
    with ThreadPoolExecutor(max_workers=trabajos) as grupo:
        while restantes or activos:
            listos = sorted((x for x in restantes if grafo[x] <= completos), key=clave)
            for x in listos[: trabajos - len(activos)]:
                restantes.remove(x)
                activos[grupo.submit(uno, x)] = x
            if not activos:
                raise RuntimeError(f"Ciclo de dependencias en {sorted(restantes)}")
            terminados, _ = wait(activos, return_when=FIRST_COMPLETED)
            for f in terminados:
                del activos[f]
                x = f.result()
                completos.add(x)
                if (
                    x.startswith("ConCaso")
                    or len(completos) % 10 == 0
                    or len(completos) == total
                ):
                    decir(f"Comprobados {len(completos)}/{total}. Último módulo {x}")


def main(args):
    inicio = time.monotonic()
    base = args.mathlib.resolve()
    reanudar = args.continuar is not None
    guardar = reanudar or args.conservar is not None
    finales = ("UCompleto", "Optimo592", "Nucleo592", "Colores592", "Terminos592", "Auditoria592")
    with carpeta(args.conservar, args.continuar) as d:
        if guardar:
            decir(f"Directorio de cálculo {d}")
        if reanudar:
            with tempfile.TemporaryDirectory() as t:
                grafo, principal = ordenes(Path(t), args.solo_palabras)
                continuidad.revisar_fuentes(d, Path(t), grafo, LEAN / "lean-toolchain")
        else:
            (d / "registros").mkdir()
            shutil.copyfile(LEAN / "lean-toolchain", d / "lean-toolchain")
            grafo, principal = ordenes(d, args.solo_palabras)
        env = entorno(d, base, args.solo_palabras)
        version = subprocess.check_output(["lean", "--version"], cwd=d, env=env, text=True).strip()
        decir(version)
        if not reanudar:
            generar(d)
        sello, hechos = None, set()
        if guardar:
            decir("Comprobando la configuración y las huellas de los datos locales.")
            sello = continuidad.base(d, grafo, principal, env, version, reanudar)
        if reanudar:
            hechos = continuidad.disponibles(d, grafo, sello, finales)
            decir(f"Comprobaciones locales reutilizables {len(hechos)}/{len(grafo)}.")
        procesos = "un proceso" if args.trabajos == 1 else f"hasta {args.trabajos} procesos"
        decir(f"Comprobando {len(grafo)} módulos de Lean con {procesos}.")
        comprobar(d, env, grafo, args.trabajos, sello, hechos)
        for nombre in finales:
            if nombre in grafo:
                registro = d / "registros" / (nombre + ".log")
                decir(registro.read_text(encoding="utf-8").strip())
        if args.replay:
            decir(f"Comprobación adicional desde un entorno vacío para {principal}.")
            _, maximo = resource.getrlimit(resource.RLIMIT_STACK)
            altura = 512 * 1024 * 1024
            if maximo != resource.RLIM_INFINITY:
                altura = min(altura, maximo)
            resource.setrlimit(resource.RLIMIT_STACK, (altura, maximo))
            subprocess.run(
                ["leanchecker", "--fresh", "--verbose", principal],
                cwd=d,
                env=env,
                check=True,
            )
            decir("Terminó la comprobación adicional del núcleo.")
        decir(f"Verificación completa en {time.monotonic() - inicio:.1f} segundos.")


if __name__ == "__main__":
    try:
        main(opciones())
    except (OSError, RuntimeError, subprocess.CalledProcessError) as e:
        sys.exit(str(e))
