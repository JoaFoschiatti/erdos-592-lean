# The exact criterion for at most three doubles

This supplementary argument explains why the example in Remark 4.3 of the [paper](partition-ordinals.pdf) needs four doubles. It also separates the one- and two-level cases from the ternary problem. It is a direct mathematical argument, independent of the computational proof of the classification. We use the physical description in Section 4.

## A counting identity

Let \(w=x_1y_1\cdots x_{N-1}y_{N-1}x_N\), \(N\ge1\), with positive heights at most \(h\). Write \(*\) for a free position. On each of the pairs \(AB,AC,BC\) the desired runs alternate from the smaller actor with heights \({*}{*}w{*}{*}\). In a physical list of actions, consecutive actors differ. To read a pair, delete the remaining actor and replace each run by its maximum. The common number of runs is \(m=2N+3\). A list of length \(s\) has cost \(3m-s-3\).

Split the list at every action of \(C\). There are \(k\) nonempty alternating blocks on \(A,B\) and \(k-1\) separators. The first and last blocks contain both actors, since both \(AC\) and \(BC\) start and end at the smaller vertex. Call a block containing both actors joint. Let \(d\) count the joint blocks and let \(g\) count the boundaries at which the last actor of the preceding block and the first actor of the next block differ.

Each block containing \(A\) gives exactly one \(A\)-run on \(AC\), and likewise for \(B\) on \(BC\). Each of these counts is \(N+2\). Thus \(k+d=2(N+2)\). On \(AB\), deleting the separators merges one pair of runs at each of the \(k-1-g\) matching boundaries. Hence
\[
 m=s-(k-1)-(k-1-g),\qquad
 \boxed{\text{cost}=2d+g-3}.
\]
We have \(d\ge2\). If \(d=2\), the internal blocks are \(N\) singleton \(A\)'s and \(N\) singleton \(B\)'s in some order, so \(g\ge1\). Every coordination therefore costs at least two.

## Two tests

Write \(H=\max_i x_i\) and let \(y_0=y_N=*\), with \(*\ge H\). Use the following names for the runs on \(AB\).
\[
 A_0\,B_0\,A_1\,B_1\,\cdots\,A_N\,B_N\,A_{N+1}.
\]
The heights are \(x_i\) on \(A_i\) and \(y_i\) on \(B_i\), with \(A_0,A_{N+1}\) also free.

**Cost two.** A coordination of cost two exists exactly when some \(x_i=H\) has \(y_{i-1}\ge H\) or \(y_i\ge H\).

**Cost three.** If the first test fails, a coordination of cost three exists exactly when, on \(w\) or its reversal, there are \(0\le i<j\le N\) with
\[
 y_i\ge H,\qquad x_j=H,\qquad
 x_t\le x_1\ \text{and}\ y_t\le x_N\quad(i<t<j).
\]

### Necessity

If \(d=2\) and the cost is at most three, the internal singleton blocks change actor at most twice. One actor therefore has all its singletons consecutively, and each stretch of the other actor's singletons is adjacent to this stretch. On \(AC\) or \(BC\), the heights of the singletons of each actor form the entire list \(X=(x_1,\ldots,x_N)\). On \(AB\) there are consequently adjacent runs, one of each actor, both reaching at least \(H\). The \(A\)-run is internal, since the first and last joint blocks contain \(B\) and start and end the entire word at \(A\). The \(B\)-run may be free. This gives the first test. This argument uses only that each boundary with a change among the singletons contributes to \(g\).

Suppose the first test fails and the cost is three. Then \(d=3\), \(g=0\), and the maximum of \(X\) is attained away from both ends. Each actor has \(N-1>0\) singleton blocks. There are only two spaces between the three joint blocks. Neither space can have a change of actor. By reversal we may assume the left space contains all the singleton \(B\)'s and the right space all the singleton \(A\)'s.

The middle joint block must start with \(B\) and end with \(A\). Write its interval of runs on \(AB\) as \(B_i,\ldots,A_j\). It joins the two stretches at its ends. The left stretch has heights \(x_1,\ldots,x_{N-1}\) on \(BC\), and the right has \(x_2,\ldots,x_N\) on \(AC\). Each reaches \(H\), so \(y_i\ge H\) and \(x_j=H\). Within the middle block the \(A\)'s have maximum \(x_1\) on \(AC\), and the \(B\)'s have maximum \(x_N\) on \(BC\). Each strictly internal run is a single action in this block. This gives the remaining inequalities.

### Sufficiency

Brackets denote one joint block with the indicated interval of \(AB\)-runs, one action per run. Use the displayed run heights, assigning height 1 at free positions unless otherwise specified. A vertical bar denotes a single action of \(C\). The notation \(A(t)\) or \(B(t)\) denotes a singleton of height \(t\).

For the first test, reverse if needed to have \(x_i=H\), \(y_i\ge H\). Use
\[
 [A_0\cdots A_i]\mid A(x_1)\mid\cdots\mid A(x_N)
 \mid B(x_1)\mid\cdots\mid B(x_N)\mid[B_i\cdots A_{N+1}].
\]
The two stretches merge into \(A_i\) and \(B_i\) respectively without changing an imposed maximum. Here \(d=2\), \(g=1\).

In the second test use
\[
 [A_0\cdots B_i]\mid B(x_1)\mid\cdots\mid B(x_{N-1})
 \mid[B_i\cdots A_j]\mid A(x_2)\mid\cdots\mid A(x_N)
 \mid[A_j\cdots A_{N+1}].
\]
In the **middle block only**, give the first action height \(x_N\) and the last height \(x_1\). Its two maxima are now exactly \(x_N\) for \(B\) and \(x_1\) for \(A\). On \(AB\) its boundary actions merge with the two stretches, which join the outer occurrences of \(B_i,A_j\). The two imposed maxima are preserved whenever required. Here \(d=3\), \(g=0\).

In either construction, give a separator the required \(C\)-height whenever it belongs to an internal \(C\)-run on \(AC\) or \(BC\). Each such run consists of just that separator, and the other pair then sees a free \(C\)-run. Indeed the internal separators for the two pairs lie on opposite sides of the central switch or middle joint block. Give all remaining separators height 1. This checks all three projections. Reversing the physical list reverses the projected words and preserves cost.

## Consequences

* On one level the exact uniform bound is 2. On two levels it is 3. When the first test fails over \(\{1,2\}\), take the first \(x_j=2\) and the last earlier \(y_i=2\), or \(i=0\) if there is none. This satisfies the second test. The word \(11211\) requires three.
* For \(12321\), \(X=131\) and \(Y=22\). The peak is internal and neither neighbour reaches 3. The second test forces \(i=0,j=2\), but \(y_1=2>x_3=1\), in both orientations. Thus at least four doubles are needed. The [twenty-action example](word-check.txt) gives equality.
* At three levels the exact uniform bound is [15](../lean/nucleo/Optimo592.lean). Starting at four levels there is no uniform bound, since \(X=11421\), \(Y=1323\) already admit no coordination. The [bands-only check](patterns.md) gives zero readings. Allowing higher physical heights cannot help, since truncating them to 4 preserves the required maxima.

## Independent checks and scope

The hand criterion above is supplementary. Only the three-level upper bound enters the new ordinal transfer. The [example proofs](../lean/cortas/Cortas592.lean) prove the exact minima for \(1\), \(11211\) and \(12321\) by a different method. The files [DosNiveles](../lean/cortas/DosNiveles.lean) and [AjustarAltura](../lean/cortas/AjustarAltura.lean) also verify the two smaller uniform bounds, including the physical height restriction, by closing a small set of states under all possible next letters. See the [Lean output](../lean/cortas/registro.txt). From the package root, run

~~~sh
cd lean
bash comprobar_cortas.sh replay
~~~

The [C++17 cross-check](short_check.cpp) compares the criterion with a search over actors and physical heights and checks the projected runs of every constructed list. The [transcript](short-check.txt) reports 576,212 tests, including repeated inputs across alphabets and 5,000 seeded examples. To rerun them from the root on a system with a C++17 compiler, use

~~~sh
c++ -std=c++17 -O3 english/short_check.cpp -o short_check
./short_check
~~~
