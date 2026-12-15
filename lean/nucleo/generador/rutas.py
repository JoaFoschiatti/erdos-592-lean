"""Direcciones de las cláusulas en las colecciones binarias de la prueba.

Los árboles se dividen en dos mitades. El bit de menor peso de una dirección
decide la primera rama. El núcleo de Lean comprueba cada cláusula elegida.
"""

from pathlib import Path
from struct import pack, unpack


def camino(i, n):
    """Devuelve el camino a la hoja i y su longitud."""
    if not 0 <= i < n:
        raise ValueError("Índice de hoja fuera de rango")
    if n == 1:
        return 0, 0
    k = n // 2
    j, d = camino(i - k, n - k) if i >= k else camino(i, k)
    return 2 * j + (i >= k), d + 1


def situar(grupos):
    for j, n in enumerate(grupos):
        a, b = camino(j, len(grupos))
        for i in range(n):
            q, _ = camino(i, n)
            yield (q << b) | a


def contar(archivo, desplazamiento=0):
    with archivo.open("rb") as f:
        f.seek(desplazamiento)
        return unpack("<I", f.read(4))[0]


def guardar(archivo, indices, en_bytes=False):
    cantidad = len(indices) * (4 if en_bytes else 1)
    archivo.write_bytes(pack(f"<{1 + len(indices)}I", cantidad, *indices))


def referencias(direccion):
    for i in range(20):
        base = direccion / f"L{i}"
        filas = base.with_suffix(".tabla").read_text().splitlines()
        partes = []
        for fila in filas:
            grupo, cantidad = map(int, fila.split())
            for parte in range(cantidad):
                partes.append(contar(direccion / f"L{i}-{grupo}-{parte}.lc", 4))
        if sum(partes) != contar(direccion / f"R{i}.locales"):
            raise ValueError("Número de cláusulas locales incompatible")
        guardar(base.with_suffix(".cam"), list(situar(partes)))

        filas = (direccion / f"P{i}.tabla").read_text().splitlines()
        inversas = direccion / f"E{i}.tabla"
        if inversas.exists():
            filas.extend(inversas.read_text().splitlines())
        indices = [None] * contar(direccion / f"R{i}.perfiles")
        for j, fila in enumerate(filas):
            _, corte, _, *origen = map(int, fila.split())
            x, d = camino(j, len(filas))
            trozos = [len(origen[k : k + corte]) for k in range(0, len(origen), corte)]
            for k, p in zip(origen, situar(trozos)):
                if indices[k] is not None:
                    raise ValueError("Referencia duplicada")
                indices[k] = x | (p << d)
        if None in indices:
            raise ValueError("Faltan referencias a perfiles")
        guardar(direccion / f"P{i}.cam", indices)

    # En las listas directas se conserva el orden de los perfiles.
    grupos = []
    for fila in (direccion / "U.tabla").read_text().splitlines():
        if fila.startswith("p "):
            _, _, tam, corte = fila.split()
            n, k = int(tam), int(corte)
            grupos.append([min(k, n - j) for j in range(0, n, k)])
    directas = []
    for j, grupo in enumerate(grupos):
        x, d = camino(j, len(grupos))
        directas.extend(x | (p << d) for p in situar(grupo))
    guardar(direccion / "caminosD.bin", directas, en_bytes=True)


if __name__ == "__main__":
    referencias(Path("datos"))
