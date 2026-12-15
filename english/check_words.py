#!/usr/bin/env python3
"""Check the uniform upper bound in Theorem 4.2 using only Python 3.

Use the two certificates and an arbitrary proposed list of domains. Prove
coverage of the entire odd language. No bound is placed on word length.
"""

from functools import lru_cache
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "verificacion"
LETTERS = (1, 2, 3)  # letter values, also indices into a DFA row


def require(condition):
    if not condition:
        raise ValueError("certificate rejected")


# A DFA starts in state 0. Each row gives acceptance and three destinations.
def dfa(start, step, accepts):
    work, index, rows = [start], {start: 0}, []

    def add(s):
        if s not in index:
            index[s] = len(work)
            work.append(s)
        return index[s]

    for s in work:  # includes newly discovered states
        rows.append((accepts(s), *(add(step(s, h)) for h in LETTERS)))

    # Identify states with the same acceptance and equivalent successors.
    ids = [r[0] for r in rows]
    while True:
        q = {}
        new = [q.setdefault((f, ids[x], ids[y], ids[z]), len(q))
               for f, x, y, z in rows]
        if ids == new:
            return tuple(q)
        ids = new


def both(A, B, subtract=False):
    return dfa((0, 0), lambda p, h: (A[p[0]][h], B[p[1]][h]),
               lambda p: A[p[0]][0] and B[p[1]][0] != subtract)


def empty(A):
    return not any(row[0] for row in A)


def mirror(A):
    return dfa(frozenset(i for i, row in enumerate(A) if row[0]),
               lambda s, h: frozenset(i for i, row in enumerate(A) if row[h] in s),
               lambda s: 0 in s)


def joined(parts):
    # A nondeterministic choice at each 3 gives all possible factorizations.
    def step(s, h):
        out = {(j, parts[j][i][h]) for j, i in s}
        if h == 3:
            out.update((j+1, 0) for j, i in s if j+1 < len(parts) and parts[j][i][0])
        return frozenset(out)
    return dfa(frozenset({(0, 0)}), step,
               lambda s: any(j+1 == len(parts) and parts[j][i][0] for j, i in s))


# The tape is 44w44. Expand the implied AB tail and last action of A.
# In each phase one pair reads a run, one consumes a single symbol and
# one waits. The waiting pair is the active pair in the very next phase.
def phases(profile):
    require(0 < len(profile) <= 3*16 and len(profile) % 3 == 0)
    require(profile[-3] == "c")
    a, b, c = "abc"
    profile += "b44"
    for pos in range(0, len(profile), 3):
        actor, x, y = profile[pos:pos+3]
        d, flag = actor.lower(), actor.isupper()
        require(d in (a, b) and x in "1234" and y in "1234")
        o = b if d == a else a
        cap = dict(zip(sorted([a, b]), (int(x), int(y))))
        yield a, b, c, d, o, cap, flag
        a, b, c = o, c, d
    require(a == "a")


def transitions(profile, pair):
    tasks = []
    low, credit = 1, False
    for a, b, c, d, o, cap, flag in phases(profile):
        if a in pair and b in pair:
            need = {v for v in (a, b) if (v == d or flag) and cap[v] < 4}
            tasks.append((a, d, cap, low, credit, need))
        elif d in pair:
            tasks.append((d, cap[d]))
        low, credit = cap[o], flag
    if "a" in pair:
        tasks.append(("a", 4))

    def advance(i, v, seen, h):
        if i == len(tasks):
            return
        other = pair[1] if v == pair[0] else pair[0]
        task = tasks[i]
        # A singleton or a nonempty alternating run ending at d.
        if len(task) == 2:
            if v == task[0] and h in (task[1], 4):
                yield i+1, other, None
            return
        first, d, cap, low, credit, need = task
        if seen is None:  # initial event of a run, subject to the previous cap
            if v != first or h < low or (credit and h not in (low, 4)):
                return
        if h != 4 and h > cap[v] and not (seen is None and credit):
            return
        seen = seen or frozenset()
        if h >= cap[v]:
            seen = seen.union([v])
        yield i, other, seen
        if v == d and need <= seen:
            yield i+1, other, None

    return len(tasks), advance


@lru_cache(maxsize=2048)
def tape(profile, pair):
    end, advance = transitions(profile, pair)

    def step(states, h):
        return frozenset(t for s in states for t in advance(*s, h))

    def pad(states):
        return step(step(states, 4), 4)

    return dfa(pad({(0, pair[0], None)}), step,
               lambda s: any(i == end for i, _, _ in pad(s)))


def readings(t):
    return [tape(t, pair) for pair in ("ab", "ac", "bc")]


def read_dfa(n, nums):
    require(n > 0)
    rows = tuple(tuple(next(nums) for _ in range(4)) for _ in range(n))
    for f, i, j, k in rows:
        require(f in (0, 1) and 0 <= min(i, j, k) and max(i, j, k) < n)
    return rows


def direct(domain, profiles):
    count = int(next(profiles).split()[-1])
    require(count > 0)
    for _ in range(count):
        A, B, C = readings(next(profiles).strip())
        domain = both(domain, both(both(A, B), C), subtract=True)
    require(empty(domain))
    return count


def through(A, starts, B):
    # End states of A from starts after an arbitrary word accepted by B.
    work = [(i, 0) for i in starts]
    reached, ends = set(work), set()
    for i, j in work:
        if B[j][0]:
            ends.add(i)
        for h in LETTERS:
            nxt = A[i][h], B[j][h]
            if nxt not in reached:
                reached.add(nxt)
                work.append(nxt)
    return ends


def inclusion(A, parts):
    s = {0}
    for j, B in enumerate(parts):
        if j:
            s = {A[i][3] for i in s}
        s = through(A, s, B)
    require(all(A[i][0] for i in s))


def derive(row, clauses):
    cut = row.index(0)
    claim, refs = row[:cut], row[cut+1:-1]
    require(row[-1] == 0 and refs)
    false = set(claim)
    require(all(-x not in false for x in false))
    # Make the single remaining literal true in each cited clause.
    for i in refs[:-1]:
        require(0 < i < len(clauses))
        (unit,) = clauses[i] - false
        require(-unit not in false)
        false.add(-unit)
    last = refs[-1]
    require(0 < last < len(clauses) and clauses[last] <= false)
    return claim


def product(base, proof):
    require(next(proof).split()[0] == "caso")
    predicates, clauses = {}, [None]
    profiles = local = derived = 0
    for line in proof:
        tag, *args = line.split()
        row = list(map(int, args))
        if tag == "fin":
            require(not row and clauses[-1] == set())
            return profiles, local, derived
        if tag == "@":
            j, k, n, *raw = row
            require(0 <= j < len(base) and k > 0 and k not in predicates)
            nums = iter(raw)
            predicates[k] = j, both(base[j], read_dfa(n, nums))
            require(not list(nums))
            continue
        if tag == "r":
            row = derive(row, clauses)
            derived += 1
        elif tag == "+":
            j = predicates[abs(row[0])][0]
            rest = base[j]
            for lit in row:
                index, P = predicates[abs(lit)]
                require(j == index)
                rest = both(rest, P, subtract=(lit > 0))
            require(empty(rest))
            local += 1
        else:
            # If this clause fails, all three readings work for the product.
            selected = list(base)
            for lit in row:
                require(lit < 0)
                j, P = predicates[-lit]
                selected[j] = both(selected[j], P)
            if tag.startswith("~"):
                selected = [mirror(P) for P in reversed(selected)]
                tag = tag[1:]
            for A in readings(tag):
                inclusion(A, selected)
            profiles += 1
        require(all(abs(lit) in predicates for lit in row))
        clauses.append(set(row))
    raise ValueError("unterminated product")


def domains():
    for line in (DATA / "dominios.txt").read_text().splitlines():
        tag, *raw = line.split()
        nums = iter(map(int, raw))
        # Each size is followed by that many rows from the same iterator.
        parts = [read_dfa(n, nums) for n in nums]
        require(parts)
        yield tag, parts


def check():
    # The labels in the headers carry no mathematical assumptions.
    # Subtract the actual verified languages, then use reflection.
    rest = ((0, 1, 1, 1), (1, 0, 0, 0))
    profiles = iter((DATA / "perfiles.txt").read_text().splitlines())
    total = local = derived = products = 0
    with (DATA / "factores.txt").open() as proof:
        for tag, parts in domains():
            if tag == "d":
                require(len(parts) == 1)
                total += direct(parts[0], profiles)
            else:
                require(tag == "c")
                count, loc, ded = product(parts, proof)
                total += count
                local += loc
                derived += ded
                products += 1
                print("Product", products, "checked with", count, "profiles.", flush=True)
            rest = both(rest, joined(parts), subtract=True)
        require(next(profiles, None) is None and next(proof, None) is None)
    require(empty(both(rest, mirror(rest))))
    print(total, "profiles,", local, "local clauses,", derived, "derived clauses.")
    print("Every odd ternary word has cost at most 15.")


if __name__ == "__main__":
    check()
