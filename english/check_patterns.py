#!/usr/bin/env python3
"""Check the three colourings of Section 2 and the four-band example.

The only priority obstruction used is a pair of incompatible inequalities
at the same vertex. No interleaving of the priority orders is enumerated.
"""

from functools import lru_cache
from itertools import combinations

# Band to refine, X, Y, chains in strictly decreasing priority.
PATTERNS = [
    (1, "111232111", "21111112", ["x3 x1 x2", "x7 x9 x8", "y4 y3 y2", "y5 y6 y7"]),
    (2, "11233211", "2212122", ["y4 y2 y1", "y4 y6 y7"]),
    (3, "113133211233311", "12222233212121", ["x5 x3 x6 x13 x12 x11", "y8 y7"]),
    (0, "11421", "1323", []),
]


def check(band, X, Y, chains):
    # Two free initial cuts and the free end have comparison value 5.
    if len(X) != len(Y)+1:
        raise ValueError("bad pattern length")
    tape = "55" + "".join(a+b for a, b in zip(X, Y)) + X[-1] + "5"
    end = len(tape)-1

    def number(z):
        return 2*int(z[1:]) + (z[0] == "y")

    above = set()
    for row in chains:
        ids = list(map(number, row.split()))
        if any(tape[i] != str(band) for i in ids):
            raise ValueError("comparison in the wrong band")
        above.update(combinations(ids, 2))

    def contact(previous, i, j, refine):
        # None means no further test is needed. An empty tuple means no
        # supporting contact so far. Other tuples list equal-band contacts.
        if previous is None or tape[i] == "5" or tape[i] < tape[j]:
            return None
        if tape[i] > tape[j]:
            return previous
        if refine and tape[i] == str(band):
            return previous + (j,)
        return None

    @lru_cache(None)
    def walk(refine, order, positions, pending, history):
        a, b, c = order
        if a == 2 and positions[1] == positions[2] == end:
            return 1  # C can finish. Ignore all further requirements.
        if refine:
            paid = tuple(() if p == () else None for p in pending)
            if walk(False, order, positions, paid, ()) == 0:
                return 0  # no completion even with bands alone
        i, j = a+b-1, a+c-1  # AB, AC, BC have indices 0, 1, 2
        seen = list(pending)
        for k, other in [(i, j), (j, i)]:
            seen[k] = contact(seen[k], positions[k], positions[other], refine)
        count = 0
        for moves, new_order in [([i], (b, a, c)), ([i, j], (b, c, a))]:
            if any(positions[k] == end or seen[k] == () for k in moves):
                continue
            pos, now, old = list(positions), seen.copy(), list(history)
            for k in moves:
                pos[k] += 1
                now[k] = ()
                if seen[k] is None:
                    continue
                r, U = positions[k], seen[k]
                # r <= max U and q <= max V are incompatible when q is
                # above every u in U and r is above every v in V.
                if any(A == a and K != k and all((q, u) in above for u in U)
                       and all((r, v) in above for v in V) for A, K, q, V in old):
                    break
                old.append((a, k, r, U))
            else:
                count += walk(refine, new_order, tuple(pos), tuple(now), tuple(old))
        return count

    start = ((0, 1, 2), (0, 0, 0), ((), (), ()), ())
    return walk(False, *start), walk(True, *start)


if __name__ == "__main__":
    for data in PATTERNS:
        before, after = check(*data)
        print("X", data[1], "Y", data[2], "bands only", before, "surviving", after)
        if after:
            raise ValueError("a candidate survived the tests")
    print("All four patterns exclude blue triangles.")
