"""Constancias para reanudar una comprobación local interrumpida."""

from hashlib import sha256
from pathlib import Path


def huella(archivos):
    firma = sha256()
    for f in archivos:
        h = sha256()
        with f.open("rb") as entrada:
            for bloque in iter(lambda: entrada.read(2**20), b""):
                h.update(bloque)
        firma.update(f.name.encode("utf-8") + b"\0" + h.digest())
    return firma.hexdigest()


def ruta(d, nombre):
    return d / (nombre.replace(".", "/") + ".lean")


def revisar_fuentes(d, originales, grafo, toolchain):
    for n in grafo:
        if ruta(d, n).read_bytes() != ruta(originales, n).read_bytes():
            raise RuntimeError(f"El código de {n} cambió desde la compilación inicial.")
    if (d / "lean-toolchain").read_bytes() != toolchain.read_bytes():
        raise RuntimeError("La versión del proyecto cambió desde la compilación inicial.")


def base(d, grafo, principal, entorno, version, continuar):
    """Vincular los registros de éxito a las fuentes y a los datos locales."""
    marca = d / "registros" / "entrada.sha256"
    if continuar and not marca.is_file():
        raise RuntimeError(
            "La generación de datos no dejó una constancia completa. "
            "Iniciar un cálculo con --conservar en un directorio nuevo."
        )
    archivos = [d / "lean-toolchain", d / "potencial.bin"]
    archivos.extend(ruta(d, n) for n in sorted(grafo))
    archivos.extend(sorted((d / "datos").iterdir()))
    estado = [principal, version, entorno["LEAN_PATH"], "\n".join(sorted(grafo)), huella(archivos)]
    sello = sha256("\0".join(estado).encode("utf-8")).hexdigest()
    if continuar:
        if marca.read_text().strip() != sello:
            raise RuntimeError(
                "Cambiaron las fuentes, los datos o las rutas del entorno. "
                "Usar la misma compilación local o iniciar un cálculo nuevo."
            )
    else:
        marca.write_text(sello + "\n")
    return sello


def objetos(d, n):
    archivo = ruta(d, n).with_suffix(".olean")
    partes = [archivo]
    for sufijo in (".server", ".private"):
        parte = Path(str(archivo) + sufijo)
        if parte.is_file():
            partes.append(parte)
    return partes


def constancia(d, n):
    return d / "registros" / (n + ".ok")


def anotar(d, n, sello):
    constancia(d, n).write_text(sello + " " + huella(objetos(d, n)) + "\n")


def disponibles(d, grafo, sello, repetir):
    """Reutilizar un módulo solo junto con todas sus dependencias locales."""
    listos = set()
    for n in sorted(grafo):
        cert = constancia(d, n)
        if n in repetir or not cert.is_file():
            continue
        partes = objetos(d, n)
        if partes[0].is_file() and cert.read_text().split() == [sello, huella(partes)]:
            listos.add(n)
    while True:
        conservar = {n for n in listos if grafo[n] <= listos}
        if conservar == listos:
            return listos
        listos = conservar
