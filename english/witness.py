#!/usr/bin/env python3
"""Build and check a physical coordination of an odd ternary word.

For a fixed certificate the running time is linear in the input length.
The schedule has cost at most 15. It need not minimize the cost.
"""

import argparse
import sys
from itertools import groupby

from check_words import DATA, domains, phases, read_dfa, readings, require, transitions

PAIRS = ("ab", "ac", "bc")


def accepts(table, word):
    i = 0
    for h in word:
        i = table[i][h]
    return table[i][0]


def split(word, parts):
    # Keep one list of separator positions for each reachable state.
    paths = {(0, 0): ()}
    for n, h in enumerate(word):
        new = {}
        for (j, i), cuts in paths.items():
            new[j, parts[j][i][h]] = cuts
            if h == 3 and j+1 < len(parts) and parts[j][i][0]:
                new[j+1, 0] = cuts + (n,)
        paths = new
    for (j, i), cuts in paths.items():
        if j+1 == len(parts) and parts[j][i][0]:
            return [word[a+1:b] for a, b in zip((-1,) + cuts, cuts + (len(word),))]
    return None


def find(word):
    directions = [(word, False), (word[::-1], True)]
    profiles = iter((DATA / "perfiles.txt").read_text().splitlines())
    with (DATA / "factores.txt").open() as products:
        for k, (kind, parts) in enumerate(domains()):
            if kind == "d":
                n = int(next(profiles).split()[-1])
                group = [next(profiles) for _ in range(n)]
                for w, rev in directions:
                    if accepts(parts[0], w):
                        for t in group:
                            if all(accepts(A, w) for A in readings(t)):
                                return t, rev, k
                continue
            require(next(products).startswith("caso "))
            for w, rev in directions:
                chunks = split(w, parts)
                if chunks is not None:
                    break
            values = {}
            for line in products:
                if line.startswith("fin"):
                    break
                if chunks is None or line[0] in "+r":
                    continue
                t, *row = line.split()
                if t == "@":
                    nums = iter(map(int, row))
                    j, i, n = next(nums), next(nums), next(nums)
                    values[i] = accepts(read_dfa(n, nums), chunks[j])
                elif all(values[-int(x)] for x in row):
                    return t.lstrip("~"), rev != t.startswith("~"), k
    raise ValueError("no matching profile")


def cuts(text, pair, tape):
    # An accepting path tells us the length of every task of this pair.
    end, advance = transitions(text, pair)
    paths = {(0, pair[0], None): (0,)}
    for n, h in enumerate(tape, 1):
        new = {}
        for s, bounds in paths.items():
            for t in advance(*s, h):
                new[t] = bounds + (n,) if t[0] > s[0] else bounds
        paths = new
    bounds = next(b for s, b in paths.items() if s[0] == end)
    return iter(y-x for x, y in zip(bounds, bounds[1:]))


def key(v, w):
    return v+w if v < w else w+v


def realize(word, text):
    tape = [4, 4] + word + [4, 4]
    tasks = {p: cuts(text, p, tape) for p in PAIRS}
    pos = dict.fromkeys(PAIRS, 0)
    actions = []
    for a, b, c, d, _, _, _ in phases(text):
        active = key(a, b)
        for turn in range(next(tasks[active])):
            v = a if turn % 2 == 0 else b
            height = min(3, tape[pos[active]], tape[pos[key(v, c)]])
            actions.append((v, height))
            pos[active] += 1
        passive = key(d, c)
        require(actions[-1][0] == d and next(tasks[passive]) == 1)
        pos[passive] += 1
    actions.append(("a", 3))
    return actions


def check_physical(word, actions):
    # This check needs no profiles, automata or knowledge of the search.
    require(len(word) % 2 == 1 and all(h in (1, 2, 3) for h in word))
    require(all(v in ("a", "b", "c") and h in (1, 2, 3) for v, h in actions))
    require(all(x[0] != y[0] for x, y in zip(actions, actions[1:])))
    for pair in PAIRS:
        visible = ((v, h) for v, h in actions if v in pair)
        maxima = []
        for v, run in groupby(visible, key=lambda z: z[0]):
            require(v == pair[len(maxima) % 2])
            maxima.append(max(h for _, h in run))
        require(len(maxima) == len(word)+4 and maxima[2:-2] == word)
    cost = 3*(len(word)+4)-len(actions)-3
    require(0 <= cost <= 15)
    return cost


def solve(word):
    require(len(word) % 2 == 1 and all(h in (1, 2, 3) for h in word))
    text, rev, domain = find(word)
    actions = realize(word[::-1] if rev else word, text)
    if rev:
        actions.reverse()
    return text, rev, domain, actions, check_physical(word, actions)


def example():
    line = (DATA / "ejemplo15.txt").read_text().splitlines()[0]
    n, x, y = line.split()
    require(len(x) == len(y)+1 and len(x)+len(y) == int(n))
    return "".join(a+b for a, b in zip(x, y)) + x[-1]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("word", help="digits 1, 2, 3 or 'example' for the 141-letter witness, '-' for stdin")
    p.add_argument("--brief", action="store_true", help="omit the list of actions")
    args = p.parse_args()
    raw = args.word
    if raw == "example":
        raw = example()
    if raw == "-":
        raw = sys.stdin.read().strip()
    if len(raw) % 2 != 1 or any(x not in "123" for x in raw):
        p.error("enter an odd number of digits from {1, 2, 3}")
    text, rev, domain, actions, cost = solve(list(map(int, raw)))
    print("Length", len(raw), "  Domain (zero-based)", domain)
    print("Profile", ("~" if rev else "") + text)
    print("All three projections checked.", len(actions), "actions.", cost, "doubles.")
    if not args.brief:
        print(" ".join(v.upper()+str(h) for v, h in actions))


if __name__ == "__main__":
    main()
