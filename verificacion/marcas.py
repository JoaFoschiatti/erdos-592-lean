#!/usr/bin/env python3
"""Calcula exactamente el mínimo de dobles para una pareja fija de formas.

El argumento posicional X indica alturas del árbol menor. Y tiene una
letra menos que X. Las dos formas se usan en los tres pares AB, AC, BC.
La búsqueda no fija una cota para el número de dobles.
"""

from functools import lru_cache
from itertools import groupby
from math import inf
import sys

PARES = ((0, 1), (0, 2), (1, 2))
NOMBRES = "ABC"


def validar(x, y):
    if len(x) != len(y) + 1 or not all(c in "123456789" for c in x + y):
        raise ValueError("Se requieren palabras de alturas positivas con |X| = |Y| + 1.")


def intercalar(x, y):
    return "".join(a + b for a, b in zip(x, y)) + x[-1]


def resolver(x, y):
    validar(x, y)
    palabra = intercalar(x, y)
    # Un símbolo para cada marca. Los 2 primeros no tienen hueco anterior.
    # Si i == len(tira), solo queda el tramo final, sin marca.
    tira = (inf, inf) + tuple(map(int, palabra))
    n = len(tira)
    inicial = ((0, 1, 2), (0, 0, 0), 0)

    def altura(i):
        return tira[i] if i < n else inf

    def opciones(estado):
        (a, b, c), indice, pagado = estado
        # Los índices de las parejas AB, AC y BC son las sumas menos uno.
        activo, otro = a + b - 1, a + c - 1
        i, j = indice[activo], indice[otro]
        if i == n:
            return
        p, q = altura(i), altura(j)
        # Tanto en ab como en ac, el próximo símbolo corresponde a a.
        # Poner min(p,q) en el hueco común es la mejor opción simultánea.
        alcanza_i = p == inf or p <= q or (pagado & (1 << activo))
        alcanza_j = q == inf or q <= p or (pagado & (1 << otro))
        if not alcanza_i:
            return
        sig = list(indice)
        sig[activo] += 1
        nuevo = pagado & ~(1 << activo)
        if alcanza_j and q != inf:
            nuevo |= 1 << otro
        yield 0, NOMBRES[a].lower(), ((b, a, c), tuple(sig), nuevo)
        if j < n and alcanza_j:
            sig[otro] += 1
            nuevo &= ~(1 << otro)
            yield 1, NOMBRES[a], ((b, c, a), tuple(sig), nuevo)

    def termina(estado):
        orden, (_, ac, bc), _ = estado
        return orden[0] == 2 and ac == bc == n

    @lru_cache(maxsize=None)
    def minimo(estado):
        if termina(estado):
            return 0
        return min((coste + minimo(s) for coste, _, s in opciones(estado)), default=inf)

    coste = minimo(inicial)
    if coste == inf:
        return coste, "", minimo.cache_info().currsize
    estado = inicial
    pasos = []
    while not termina(estado):
        for extra, letra, sucesor in opciones(estado):
            if minimo(estado) == extra + minimo(sucesor):
                pasos.append(letra)
                estado = sucesor
                break
        else:
            raise RuntimeError("No hay predecesor para el óptimo.")
    orden, (ab, _, _), _ = estado
    pasos.append("!")  # termina C
    a, b = orden[1:]
    for _ in range(n - ab):
        pasos.append(NOMBRES[a].lower())
        a, b = b, a
    pasos.extend(("!", "!"))  # terminan B y A
    return coste, "".join(pasos), minimo.cache_info().currsize


def comprobar(x, y, pasos):
    """Segunda comprobación del testigo, por proyección directa de tramos."""
    validar(x, y)
    w = tuple(map(int, intercalar(x, y)))
    h = max(w)
    objetivo = (h, h) + w + (h, h)
    orden = [0, 1, 2]
    eventos = []
    dobles = 0
    for paso in pasos:
        if not orden:
            raise ValueError("El registro continúa después de la última terminación.")
        a = orden.pop(0)
        eventos.append(a)
        if paso == "!":
            if a != len(orden):
                raise ValueError("Orden de terminación incorrecto.")
        elif paso == NOMBRES[a].lower() and orden:
            orden.insert(1, a)
        elif paso == NOMBRES[a] and len(orden) == 2:
            dobles += 1
            orden.append(a)
        else:
            raise ValueError("Paso ilegal.")
    if orden:
        raise ValueError("Quedan árboles por terminar.")

    # Cada evento pertenece a un tramo en cada uno de sus pares. Su altura
    # no puede exceder el menor de los dos máximos exigidos.
    maximos = [h] * len(eventos)
    proyecciones = []
    for a, b in PARES:
        visibles = (i for i, v in enumerate(eventos) if v in (a, b))
        grupos = [(v, list(g)) for v, g in groupby(visibles, key=eventos.__getitem__)]
        if len(grupos) != len(objetivo) or grupos[0][0] != a:
            raise ValueError("Alternancia de tramos incorrecta.")
        proyecciones.append(grupos)
        for (_, grupo), cota in zip(grupos, objetivo):
            for i in grupo:
                maximos[i] = min(maximos[i], cota)
    for grupos in proyecciones:
        observados = tuple(max(maximos[i] for i in grupo) for _, grupo in grupos)
        if observados != objetivo:
            raise ValueError("No se recuperan todas las alturas.")
    return dobles, " ".join(NOMBRES[v] + str(k) for v, k in zip(eventos, maximos))


def caso(x, y, esperado=None):
    coste, pasos, estados = resolver(x, y)
    if esperado is not None and coste != esperado:
        raise RuntimeError(f"Para {x}, {y} se esperaba {esperado} y se obtuvo {coste}.")
    print(f"X = {x}, Y = {y}. Estados examinados = {estados}.")
    if coste == inf:
        print("No hay coordinación para estas dos formas.\n")
    else:
        cuenta, testigo = comprobar(x, y, pasos)
        if cuenta != coste:
            raise RuntimeError("El coste del testigo no coincide con el óptimo.")
        print(f"Mínimo de dobles = {coste}.\n{pasos}\n{testigo}\n")


if __name__ == "__main__":
    if len(sys.argv) == 3:
        caso(*sys.argv[1:])
    elif len(sys.argv) == 1:
        caso("121", "33")
        caso("11421", "1323", inf)
        caso("113141311", "11222211", inf)
        caso("112131211", "11222211", 5)
        caso("11212311112123122", "3231112321311211", 11)
    else:
        raise SystemExit("Uso: python3 marcas.py [X Y]")
