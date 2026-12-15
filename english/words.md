# Checking and using the finite coordination lemma

These supplementary programs use Python 3 and its standard library. The [paper](partition-ordinals.pdf) gives the definitions in Section 4 and the finite proof in Section 11. The [Lean proof](../lean/nucleo/Optimo592.lean) does not depend on these programs. They provide a short implementation to read and a way of inspecting individual witnesses.

## Three ways to use the certificate

From the root of the supplied directory, run any of the following commands.

~~~sh
python3 -B english/check_words.py
python3 -B english/witness.py 12321
python3 -B english/witness.py example --brief
python3 -B english/samples.py
~~~

* [check_words.py](check_words.py) verifies the upper bound for **every odd word**. The recorded run took about eight minutes on one processor. It reads the proposed [domain automata](../verificacion/dominios.txt), [direct profiles](../verificacion/perfiles.txt) and [product certificates](../verificacion/factores.txt).
* [witness.py](witness.py) produces physical actions and checks the three projections of the resulting list. Supply any odd number of digits from 1, 2, 3. A single `-` reads from standard input. The argument `example` selects the [141-letter example](../verificacion/ejemplo15.txt) from Section 11. The flag `--brief` omits the actions. The displayed domain is numbered from zero. A tilde indicates reflection of the input before using the displayed profile.
* [samples.py](samples.py) finds a word in the specified domain for each direct entry. For each product entry it supplies a tuple satisfying all the predicates of that entry. It checks the projected actions on all 46,879 examples, with repeated uses counted separately. The [transcript](word-check.txt) includes this test and the universal calculation.

The witness is chosen by the order of the certificate. A legal witness can have a larger cost than the minimum. The 141-letter example is special because its lower bound has a [separate proof](../lean/minimo/KMinExacto.lean). The example `12321` has several valid witnesses, including the one in Remark 4.3.

## Why the universal check suffices

**Finite-state operations.** Each deterministic machine is a table with initial state 0. A row records acceptance of the empty continuation and the three transitions. The procedure `dfa` explores reachable states and refines a partition by the acceptance bit and the three successor classes. At termination these classes have identical behaviour on every word by induction on length. Numbering begins at the initial state. Intersection, difference, reversal and insertion of a single 3 between factors are given by `both`, `mirror` and `joined`. At a 3 the last construction keeps the option of staying in the same factor.

**Physical tapes.** This implementation uses the full tape \(44w44\), as in the [formal phase relation](../lean/Calendario.lean). Each profile has at most 16 explicit phases, including the end of \(C\). The program appends `b44`, the remaining alternation on \(AB\) through the end of \(B\), and then the final \(A\). Thus at most 18 phases are counted in all. The three terminations cost zero.

On each pair, `transitions` assigns tasks to phases. The active pair reads a nonempty run. The pair of the double actor and the waiting actor reads a single symbol. The remaining pair waits without advancing. Its pending bound is checked at the start of the next run. On a run, `seen` records which actors have attained their obligations, with `None` denoting the position before its first letter. The flag from the preceding phase can excuse that first letter from its upper bound. Each task enforces the alternating actor and the choice of the last actor. A pair containing \(A\) must read the last free symbol at the final \(A\). The determinization starts after the two leading free symbols and checks the two trailing ones for acceptance.

Consequently a simultaneous acceptance on the three tapes gives a legal coordination by Lemma 11.1. The [index of formal proofs](proof-map.md) identifies the exact counting conventions. The three paths can be chosen independently, since each phase has just one active pair deciding its length.

**Coverage.** A direct list subtracts the intersection of the three tape languages for each profile from the proposed domain. A product is checked under the hypothesis of a counterexample. A local clause must hold throughout the relevant factor. If a profile clause fails, `through` and `inclusion` establish that every tuple satisfying the corresponding predicates gives a successful reading on each tape. Thus that clause must hold as well. For each deduction, `derive` assumes the proposed clause false, propagates the specified units and checks a contradiction. An empty final clause excludes the counterexample.

The labels of domains are immaterial to this argument. The last check starts with the language of all odd words, subtracts the languages actually certified, and intersects what remains with its reversal. Emptiness proves that every odd word or its reflection was covered. Reversing a physical action list gives the reversed projected words with the same cost.

## Constructing a schedule in linear time

For a fixed certificate, the number of tables and the number of states of each table are constants. The witness procedure tests each candidate domain in both orientations as necessary. For a product, it retains one possible list of separator positions per reachable state of the factorization machine. Future moves depend only on that state. Once a factorization is found, evaluate the listed predicate tables on the factors. The refutation guarantees a profile whose required predicates all hold, since the actual tuple satisfies every local clause.

For a chosen profile, keep one list of task boundaries per reachable state on each tape. The lists have bounded length. The active lengths now specify the schedule. At each action take the minimum of 3 and the two pending requirements. The final direct check deletes the third actor on each pair, takes maxima on runs, and compares the middle letters with the input. In the usual random-access model, with indices fitting in one machine word, these operations take linear time in the input length with the certificate held fixed. This gives an explicit witness for arbitrary lengths. The proof that the algorithm always has a choice comes from coverage.
