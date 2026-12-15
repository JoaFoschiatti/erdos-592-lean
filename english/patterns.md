# A short uniform check of the negative patterns

The [paper](partition-ordinals.pdf) gives the three patterns in Table 1 and a fourth in Remark 3.4. The supplementary [Python program](check_patterns.py) verifies all four by one test. It uses the standard library. Run it at the package root.

~~~sh
python3 -B english/check_patterns.py
~~~

The [output](pattern-check.txt) counts paths in a finite directed acyclic graph. The counts in the middle column below include every reading which the band tests permit up to the first termination. The last column imposes a necessary condition on priorities.

| Pattern | Bands alone | After priority tests |
|---|---:|---:|
| Refinement in band 1 | 288 | 0 |
| Refinement in band 2 | 280 | 0 |
| Refinement in band 3 | 6,780,032 | 0 |
| Four bands | 0 | 0 |

## The obstruction

Fix a vertex. Its cuts in the two incident pairs are subsequences of its cuts in the three-word reading. A required separation \(r\) in one view is the maximum of its constituent physical gaps. Each such gap falls in a separation of the opposite view or is unconstrained there. These give upper bounds on the gap.

A higher band or a free contact is enough to skip the priority test at \(r\). If all contacts have smaller band, \(r\) cannot be attained. Otherwise keep the list \(U\) of same-band contacts. It is nonempty, and the priorities must satisfy \(r\le\max U\). For an opposite separation \(q\) with analogous list \(V\) one must also have \(q\le\max V\). If \(q\) is strictly above every member of \(U\) and \(r\) strictly above every member of \(V\), this gives
\[
                       r\le\max U<q\le\max V<r .
\]
Both strict comparisons use only the prescribed order *within* a single view. One need never guess the relative order of priorities from different views. The program tests just this obstruction. For example, the third pattern requires \(x_3>x_6\) and \(y_8>y_7\). A reading that also requires \(x_3\le y_7\) and \(y_8\le x_6\) is eliminated at once.

## The recursion

The three tapes represent \(AB,AC,BC\), in that order. Each tape starts with two free symbols and then alternates the prescribed \(x_i,y_i\) until the last \(x_i\). The extra symbol at the end is a free upper bound. The digit 5 denotes free in this program, including in the four-band example.

* In turn order \((a,b,c)\) the next mark of \(a\) advances \(ab\) only or both \(ab\) and \(ac\). These options give \((b,a,c)\) and \((b,c,a)\). A move in \(ac\) alone would leave a directed cycle of turns.
* Record the current contact in both directions before closing a separation. A pending list is empty until supported, a tuple of contacts when the priorities must be compared, or `None` when the support test needs no further information.
* Every move increases at least one tape index. The recursion stops successfully as soon as \(C\) could terminate, ignoring any later restrictions. This relaxation is safe for an exclusion proof.
* First count completions using bands alone. With priorities enabled, remember the inequalities for closed separations. A state with no band-only completion can be discarded immediately. The memoized recursion sums the numbers of continuations, so counts can be much larger than the number of states.

For a sensitivity check, removing the chain `y8 y7` from the third pattern leaves 2,532 candidates for this test. Omitting all priority comparisons leaves the full middle column. A surviving candidate alone would not establish a realizable triangle.

The paper's [priority-interleaving calculation](../verificacion/superior.py) and the [Lean proof using run times](../lean/Triangulos.lean) provide other checks. The [order-type extraction](proof-map.md) supplies the second half of the negative argument, namely that every full copy contains an edge of the chosen pattern.
