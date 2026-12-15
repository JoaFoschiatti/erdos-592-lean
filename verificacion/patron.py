#!/usr/bin/env python3
"""Prueba finita de exclusión de triángulos para dos patrones de tres bandas.

Las dos primeras posiciones de cada par y el final no imponen altura.
Una posición interior se asocia al par y a su índice en la palabra w.
"""

from collections import Counter

DATOS = (
    ("Primera banda", (1, 1, 1, 2, 3, 2, 1, 1, 1), (2, 1, 1, 1, 1, 1, 1, 2),
     (("x3", "x1", "x2"), ("x7", "x9", "x8"),
      ("y4", "y3", "y2"), ("y5", "y6", "y7")), 288),
    ("Segunda banda", (1, 1, 2, 3, 3, 2, 1, 1), (2, 2, 1, 2, 1, 2, 2),
     (("y4", "y2", "y1"), ("y4", "y6", "y7")), 280),
)
PARES = ((0, 1), (0, 2), (1, 2))


def exigir(valor, mensaje):
    if not valor:
        raise RuntimeError(mensaje)


def nivel(pos):
    return W[pos] if 0 <= pos < len(W) else 4


def nombre(pos):
    return "xy"[pos % 2] + str(pos // 2 + 1)


def mayor_o_igual(a, b):
    """Comparación deducible para dos huecos de la misma vista y banda."""
    if a == b:
        return True
    return any(nombre(a) in cadena and nombre(b) in cadena
               and cadena.index(nombre(a)) < cadena.index(nombre(b))
               for cadena in CADENAS)


def estricto(a, b):
    return mayor_o_igual(a, b) and not mayor_o_igual(b, a)


def certificar(exigencias):
    # Se buscan dos requisitos incompatibles en vistas opuestas de un vértice.
    # (i,N) en P significa altura(P,i) <= max_{t en N} altura(Q,t).
    for izquierda, derecha in exigencias:
        for i, n in izquierda:
            for j, m in derecha:
                if not (all(mayor_o_igual(i, t) for t in m)
                        and all(mayor_o_igual(j, t) for t in n)):
                    continue
                if all(estricto(i, t) for t in m) or all(estricto(j, t) for t in n):
                    return (nombre(i), tuple(map(nombre, m)),
                            nombre(j), tuple(map(nombre, n)))
    raise RuntimeError("Quedó una lectura sin contradicción")


def examinar():
    indice = [0] * 3
    pendientes = [[[], []] for _ in range(3)]
    exigencias = [[[], []] for _ in range(3)]
    cuenta = Counter()

    def avanzar(orden):
        if len(orden) == 1:
            exigir(indice == [LIMITE] * 3 and orden == (0,), "Final prematuro")
            cuenta[certificar(exigencias)] += 1
            return
        a, b = orden[:2]
        i = a + b - 1
        if indice[i] == LIMITE:
            if a == len(orden) - 1 and all(indice[a + v - 1] == LIMITE for v in orden[1:]):
                avanzar(orden[1:])
            return
        companeros = sorted({0, 1, 2} - {a})
        pares = [a + v - 1 for v in companeros]
        huecos = [indice[e] - 2 for e in pares]
        # Este contacto precede a la nueva marca. Los finales sirven de cota libre.
        for j in range(2):
            pendientes[a][j].append(huecos[1 - j])
        for cuantos in range(1, len(orden)):
            actua = [companeros.index(v) for v in orden[1:1 + cuantos]]
            if any(indice[pares[j]] >= LIMITE for j in actua):
                continue
            valido = True
            nuevos = []
            for j in actua:
                e = pares[j]
                exigir(PARES[e][indice[e] % 2] == a, "Turno incoherente")
                pos = huecos[j]
                if nivel(pos) == 4:
                    continue
                contactos = pendientes[a][j]
                mejor = max(map(nivel, contactos))
                if mejor < nivel(pos):
                    valido = False
                    break
                if mejor == nivel(pos):
                    n = tuple(dict.fromkeys(x for x in contactos if nivel(x) == mejor))
                    exigir(all(x % 2 == (a > companeros[1-j]) for x in n),
                            "Contacto en una vista incorrecta")
                    nuevos.append((j, (pos, n)))
            if not valido:
                continue
            guardados = pendientes[a].copy()
            for j in actua:
                indice[pares[j]] += 1
                pendientes[a][j] = []
            for j, req in nuevos:
                exigencias[a][j].append(req)
            avanzar(orden[1:1 + cuantos] + (a,) + orden[1 + cuantos:])
            for j, _ in nuevos:
                exigencias[a][j].pop()
            pendientes[a] = guardados
            for j in actua:
                indice[pares[j]] -= 1
        for j in range(2):
            pendientes[a][j].pop()

    avanzar((0, 1, 2))
    exigir(sum(cuenta.values()) == ESPERADO, "Número de lecturas inesperado")
    for caso in sorted(cuenta):
        i, m, j, n = caso
        print(f"{i:>2}  {','.join(m):>5}    {j:>2}  {','.join(n):>5}    {cuenta[caso]:4}")
    print("Lecturas compatibles en las tres bandas =", sum(cuenta.values()))
    print("Lecturas compatibles con las desigualdades interiores = 0")


if __name__ == "__main__":
    for caso, X, Y, CADENAS, ESPERADO in DATOS:
        print(caso, flush=True)
        W = tuple(x for par in zip(X, Y) for x in par) + X[-1:]
        LIMITE = len(W) + 2
        examinar()
