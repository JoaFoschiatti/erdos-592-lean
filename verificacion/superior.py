#!/usr/bin/env python3
"""Verificación por órdenes relativos de alturas en la banda superior."""

from functools import lru_cache
from itertools import chain

# En la banda 3, cada letra se reemplaza por su rango en la vista.
# Todos los rangos son mayores que 2. Los extremos F son libres.
X = '113133211233311'
Y = '12222233212121'
X_CRECIENTE = (11, 12, 13, 6, 3, 5)
Y_CRECIENTE = (7, 8)
F = 50
PARES = ((0, 1), (0, 2), (1, 2))


def exigir(p, error):
    if not p:
        raise RuntimeError(error)


def unir(m, n):
    """Todas las intercalaciones de dos cadenas, permitiendo empates."""
    def rec(a, b, k):
        if len(a) == m and len(b) == n:
            yield a, b
        if len(a) < m:
            yield from rec(a + (k,), b, k + 1)
        if len(b) < n:
            yield from rec(a, b + (k,), k + 1)
        if len(a) < m and len(b) < n:
            yield from rec(a + (k,), b + (k,), k + 1)

    yield from rec((), (), 3)


def preparar(w, orden):
    exigir(sorted(orden) == [i for i, x in enumerate(w, 1) if x == '3'], 'Orden incompleto')
    return (F,) + tuple(3 + orden.index(i) if x == '3' else int(x)
                        for i, x in enumerate(w, 1)) + (F,)


def contactos(p, q):
    # Caras de un vértice, en orden de los dos compañeros.
    m, n = max(p[1:-1]) - 2, max(q[1:-1]) - 2
    mezclas = list(unir(m, n))
    todo = (1 << len(mezclas)) - 1

    def valor(i, valores):
        return i if i <= 2 or i == F else valores[i - 3]

    tabla = {}
    for i in set(p):
        for j in set(q):
            if i < 3 or j < 3 or i == F or j == F:
                a = todo if i == F or i <= j else 0
                b = todo if j == F or j <= i else 0
            else:
                a = b = 0
                for k, (u, v) in enumerate(mezclas):
                    s, t = valor(i, u), valor(j, v)
                    if s <= t:
                        a |= 1 << k
                    if t <= s:
                        b |= 1 << k
            tabla[i, j] = a, b
    return todo, tabla


def probar():
    x = preparar(X, X_CRECIENTE)
    y = preparar(Y, Y_CRECIENTE)
    exigir(len(x) == len(y) + 1, 'Longitudes incompatibles')
    # Los índices de la cinta cuentan cortes de ambos vértices juntos.
    cinta = tuple(chain.from_iterable(zip(x[:-1], y[:-1]))) + (x[-2], F)
    fin = len(cinta) - 1
    exigir(fin == len(X) + len(Y) + 2, 'Cinta mal formada')
    inicial, tablas = zip(contactos(x, x), contactos(y, x), contactos(y, y))

    @lru_cache(None)
    def posible(a, b, c, pos, vivos, pagados):
        if a == 2 and pos[1] == pos[2] == fin:
            return True
        i, j = a + b - 1, a + c - 1
        if pos[i] >= fin:
            return False
        exigir(PARES[i][pos[i] % 2] == a, 'Par activo invertido')
        if pos[j] < fin:
            exigir(PARES[j][pos[j] % 2] == a, 'Par en espera invertido')
        p, q = cinta[pos[i]], cinta[pos[j]]
        if b < c:
            u, v = tablas[a][p, q]
        else:
            v, u = tablas[a][q, p]

        # Una elección sobrevive si el máximo requerido ha sido alcanzado en
        # algún contacto desde la marca previa de esa proyección.
        admite_i = vivos[a] & (pagados[i] | u)
        if not admite_i:
            return False
        admite_j = admite_i & (pagados[j] | v)
        sig, quedan, credito = list(pos), list(vivos), list(pagados)
        sig[i] += 1
        quedan[a] = admite_i
        credito[i] = 0
        credito[j] = admite_j
        if posible(b, a, c, tuple(sig), tuple(quedan), tuple(credito)):
            return True
        if pos[j] < fin and admite_j:
            sig[j] += 1
            quedan[a] = admite_j
            credito[j] = 0
            if posible(b, c, a, tuple(sig), tuple(quedan), tuple(credito)):
                return True
        return False

    ceros = (0, 0, 0)
    resultado = posible(0, 1, 2, ceros, inicial, ceros)
    print('Intercalaciones por vértice =', tuple(z.bit_count() for z in inicial))
    print('Estados examinados =', posible.cache_info().currsize)
    exigir(not resultado, 'Se encontró una lectura que no fue descartada')
    print('No hay una lectura compatible con el orden de las alturas superiores.')


if __name__ == '__main__':
    probar()
