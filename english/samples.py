#!/usr/bin/env python3
"""Exercise the construction on one instance per nonvacuous profile entry."""

from collections import Counter
from functools import lru_cache

from check_words import DATA, domains, read_dfa, readings, require
from witness import check_physical, realize


@lru_cache(maxsize=4096)
def shortest(tables):
    start = (0,)*len(tables)
    todo = [start]
    path = {start: ()}
    for x in todo:
        if all(A[i][0] for A, i in zip(tables, x)):
            return path[x]
        for h in (1, 2, 3):
            y = tuple(A[i][h] for A, i in zip(tables, x))
            if y not in path:
                path[y] = path[x] + (h,)
                todo.append(y)
    return None


def instances():
    profiles = iter((DATA / "perfiles.txt").read_text().splitlines())
    with (DATA / "factores.txt").open() as proof:
        for n, (tag, parts) in enumerate(domains()):
            if tag == "d":
                for _ in range(int(next(profiles).split()[-1])):
                    t = next(profiles)
                    yield n, t, shortest(tuple(parts+readings(t)))
                continue
            require(next(proof).startswith("caso "))
            variables = {}
            for line in proof:
                t, *args = line.split()
                if t == "fin":
                    break
                if t == "@":
                    j, k, size, *values = map(int, args)
                    variables[k] = j, read_dfa(size, iter(values))
                elif t not in {"+", "r"}:
                    selected = [[P] for P in parts]
                    for lit in args:
                        j, P = variables[-int(lit)]
                        selected[j].append(P)
                    chunks = [shortest(tuple(S)) for S in selected]
                    if None in chunks:
                        yield n, t, None
                    else:
                        w = tuple(h for U in chunks for h in U+(3,))[:-1]
                        yield n, t, w


def check():
    hist = Counter()
    maximum = 0
    domains_checked = set()
    for n, t, w in instances():
        domains_checked.add(n)
        if w is None:
            hist[-1] += 1
            continue
        word = list(w)
        if t.startswith("~"):
            actions = realize(word[::-1], t[1:])[::-1]
        else:
            actions = realize(word, t)
        cost = check_physical(word, actions)
        require(cost == len(t.lstrip("~"))//3-1)
        hist[cost] += 1
        maximum = max(maximum, len(word))
        if sum(hist.values()) % 5000 == 0:
            print("Tested", sum(hist.values()), "entries up to domain", n, flush=True)
    require(hist[-1] == 0)
    print("Number of domains tested", len(domains_checked))
    print("Confirmed", sum(hist.values()), "physical schedules.")
    print("Longest example in these tests has length", maximum)
    print("Doubles and number of examples")
    for d, count in sorted(hist.items()):
        print(d, count)


if __name__ == "__main__":
    check()
