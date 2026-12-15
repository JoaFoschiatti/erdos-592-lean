# A classification of countable partition ordinals for triangles

This research draft proposes a solution of [Erdős Problem 592](https://github.com/google-deepmind/formal-conjectures/blob/4e127f6ac19a4dab364af1e8d6cb43a23d47067a/FormalConjectures/ErdosProblems/592.lean). It is supplied for independent review. No claim of publication priority or peer review is made.

* [Manuscript](english/partition-ordinals.pdf) and [LaTeX source](english/partition-ordinals.tex)
* [Verification instructions](english/checking.md) and [index from paper to Lean](english/proof-map.md)
* [Short coordinations](english/short.md) and [small Lean examples](lean/cortas/Cortas592.lean)
* [Python checkers for the four negative patterns](english/patterns.md) and [the universal word bound and individual witnesses](english/words.md)
* [Equivalent criterion using Mathlib's Cantor normal form](lean/cantor/Cantor592.lean) and [output](lean/cantor/teoremas.txt)
* [Full build transcript](lean/nucleo/registro.txt) and [kernel replay of all main results](lean/nucleo/relectura-conjunta.txt)
* [Main Lean theorem](lean/nucleo/Nucleo592.lean) and [axiom report](lean/nucleo/teorema.txt)
* [Equivalent formulation with colourings](lean/nucleo/Colores592.lean), [criterion on the Cantor summands](lean/nucleo/Terminos592.lean) and [axiom audit](lean/nucleo/Auditoria592.lean)

Let \(\beta\) be countable. The claimed classification of \(\omega^\beta\to(\omega^\beta,3)^2\) consists of \(0,1,2\) and the powers \(\beta=\omega^\gamma\) for which the expanded Cantor normal form of \(\gamma\) has one or two terms, or has three terms each of which is 1 or an epsilon number. Terms are counted with multiplicity. The main theorem is `Erdos592.erdos_592`.

All computations used by that theorem are verified in the Lean kernel. The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`. There is a separate, optional shorter check involving native evaluation. The manuscript and the verification guide describe the distinction. Lean4Lean checked [all 537 modules](lean/nucleo/contraste.txt) and replayed [the entire import closure](lean/nucleo/externo/fresco.txt) in a single run. The [Rust checker report](lean/nucleo/externo/nanoda/prueba592.txt) records successful verification of the twelve selected theorems and their dependencies with Nanoda. See the [proof guide](english/checking.md) for the scope and tool versions.

To check the integrity of this archive and repeat the C++ and Java calculations, use

~~~sh
sha256sum -c --quiet SHA256SUMS
bash verificacion/comprobar.sh
~~~

To verify the main theorem from source, follow the [preparation instructions](english/checking.md). With the specified Mathlib checkout already prepared, run

~~~sh
cd lean
bash comprobar_nucleo.sh /path/to/mathlib --replay
~~~

A human requester selected the problem. An OpenAI Codex agent developed the arguments, search, software, formal proofs and draft. The Methodology subsection in the paper gives details. The draft has no assigned human authors. The imported predicate from Formal Conjectures retains its original [licence](lean/original/LICENSE).
