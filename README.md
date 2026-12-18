# Countable partition ordinals for triangles

**18 December 2026 · Research draft for independent review**

**[Read the 44-page manuscript](manuscript/countable-partition-ordinals.pdf)** · [LaTeX](manuscript/main.tex) · [Verification supplement](manuscript/verification/) · [Versioned downloads](https://github.com/JoaFoschiatti/erdos-592-lean/releases/tag/review-2026-12-18)

Theorem 1.1 gives a proposed classification for [Erdős problem 592](https://www.erdosproblems.com/592). Corollary 1.2 gives a counterexample to [Darby's Conjecture 6.9](https://doi.org/10.1006/jctb.1999.1903) at $\gamma=\omega+2$. There is a triangle-free graph on $\omega^{\omega^{\omega+2}}$ with no independent set of the same order type. See [the reading and verification guide](manuscript/README.md) for a short route through the negative case.

Joaquín Sanchez Foschiatti selected the problem, coordinated the project, published the proof files and sought independent review. OpenAI Codex developed the mathematical arguments, proofs, software and text, drawing on the work credited in the manuscript. Gemini 4 Neon reviewed earlier drafts automatically. Academic authorship remains unassigned. Human mathematical review is pending. No claim of priority is made.

## Original proof archive

The [15 December revision](https://github.com/JoaFoschiatti/erdos-592-lean/tree/b6c438f492801be37ade1e77672deb34932993a9) already contains the classification and the [negative instance at omega plus two](lean/nucleo/Terminos592.lean#L78-L83). The 18 December manuscript identifies its implication for Darby's conjecture explicitly. The original proof files, certificates and earlier manuscript are unchanged.

This research draft proposes a solution of [Erdős Problem 592](https://github.com/google-deepmind/formal-conjectures/blob/4e127f6ac19a4dab364af1e8d6cb43a23d47067a/FormalConjectures/ErdosProblems/592.lean). It is supplied for independent review. No claim of publication priority or peer review is made.

* [15 December manuscript](english/partition-ordinals.pdf) and [its LaTeX source](english/partition-ordinals.tex)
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

The imported predicate from Formal Conjectures retains its original [licence](lean/original/LICENSE). See §1.5 of the 18 December manuscript for contributions and use of computational tools.
