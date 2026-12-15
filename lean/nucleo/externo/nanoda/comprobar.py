#!/usr/bin/env python3
"""Volver a comprobar declaraciones elegidas con el verificador Nanoda.

Se parte de una compilación conservada. Los dos ejecutables externos se
preparan por separado. Este programa no descarga ni instala bibliotecas.
"""

import argparse
import json
import os
import re
import resource
import subprocess
import sys
import tempfile
from contextlib import nullcontext
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from verificar import LEAN, decir, entorno


OBJETIVOS = {
    "ordinal": ("CambiarUniverso", [
        "Particion592.Universos.de_potencia",
        "Particion592.Universos.de_ordinal",
        "Particion592.Universos.desde_datos",
        "Particion592.Universos.ordinal_desde_datos",
        "Particion592.Reflejo.por_perfil",
    ]),
    "minopt": ("KMinExacto", ["Particion592.Reflejo.Minimo.cota_optima"]),
    "prueba592": ("Auditoria592", [
        "Erdos592.erdos_592", "Erdos592.clasificacion",
        "Erdos592.todos_los_ordinales", "Erdos592.enunciado_con_colores",
        "erdos592_cobertura", "erdos592_cubo", "erdos592_tres_terminos",
        "Erdos592.tres_unidades", "Erdos592.omega_mas_dos", "Erdos592.epsilon_mas_dos",
        "Particion592.Nucleo.Superior.cubre_todas", "Particion592.Nucleo.optimo",
    ]),
}
DEFINICIONES = [
    "OrdinalCardinalRamsey", "Erdos592.erdos_592.answer",
    "Erdos592.por_colores", "Erdos592.por_terminos",
]
AXIOMAS = ["propext", "Classical.choice", "Quot.sound"]


def configuracion(clave, datos):
    _, nombres = OBJETIVOS[clave]
    if clave == "prueba592":
        nombres = DEFINICIONES + nombres
    return {
        "export_file_path": str(datos),
        "num_threads": 1,
        "stack_size_bytes": 268435456,
        "permitted_axioms": AXIOMAS,
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "pp_declars": nombres,
        "unknown_pp_declar_hard_error": True,
        "pp_to_stdout": True,
        "print_success_message": True,
        "print_axioms": True,
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("alcance", choices=OBJETIVOS)
    p.add_argument("compilacion", type=Path, help="directorio del cálculo conservado")
    p.add_argument("lean4export", type=Path, help="ejecutable de lean4export")
    p.add_argument("nanoda", type=Path, help="ejecutable nanoda_bin")
    p.add_argument("mathlib", nargs="?", type=Path, default=LEAN)
    p.add_argument("--conservar", type=Path, help="crear una carpeta con la exportación")
    p.add_argument("--leer", type=Path, help="usar una exportación existente en formato NDJSON")
    args = p.parse_args()
    modulo, nombres = OBJETIVOS[args.alcance]
    _, limite = resource.getrlimit(resource.RLIMIT_STACK)
    pila = 512 * 1024 * 1024
    if limite != resource.RLIM_INFINITY:
        pila = min(pila, limite)
    resource.setrlimit(resource.RLIMIT_STACK, (pila, limite))
    if args.conservar:
        args.conservar.mkdir(parents=True, exist_ok=False)
        destino = nullcontext(args.conservar)
    else:
        cache = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache"))
        cache.mkdir(exist_ok=True, parents=True)
        destino = tempfile.TemporaryDirectory(prefix="nanoda592-", dir=cache)
    with destino as temporal:
        d = Path(temporal).resolve()
        datos = d / (args.alcance + ".ndjson")
        if args.leer:
            datos = args.leer.resolve()
        else:
            c = args.compilacion.resolve()
            env = entorno(c, args.mathlib.resolve(), args.alcance == "minopt")
            decir(f"Exportando {len(nombres)} objetivos y sus dependencias desde {modulo}.")
            with datos.open("wb") as f:
                subprocess.run([args.lean4export.resolve(), modulo, "--", *nombres],
                               cwd=c, env=env, stdout=f, check=True)
        cfg = d / "nanoda.json"
        cfg.write_text(json.dumps(configuracion(args.alcance, datos), indent=2) + "\n")
        decir(f"Revisando {datos.stat().st_size} bytes en Nanoda.")
        r = subprocess.run([args.nanoda.resolve(), cfg], cwd=d,
                           stdout=subprocess.PIPE, text=True, check=True)
        (d / "resultado.txt").write_text(r.stdout)
        decir(r.stdout.strip())
        if not re.search(r"^Checked \d+ declarations with no errors$", r.stdout, re.MULTILINE):
            raise SystemExit("No consta la aceptación de Nanoda.")


if __name__ == "__main__":
    main()
