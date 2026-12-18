# Source checks for the three-term case

The page numbers below are the printed journal pages. The checks concern the cited statements and notation. They do not constitute a separate proof of every theorem in either article. The journal PDFs were supplied by the project coordinator for consultation and are excluded from this package.

## Carl Darby (1999)

[Negative Partition Relations for Ordinals $\omega^{\omega^\alpha}$](https://doi.org/10.1006/jctb.1999.1903), Journal of Combinatorial Theory, Series B 76, 205–222. The PDF examined has 18 pages and SHA-256 8c3f2859e6690eeaa2ae3efe00d0ee4a168031b1f7e2b64e2fa0088d711581a4.

- Theorem 1.1 on p. 206 announces the two bounds. Page 207 defines the additive and multiplicative decompositions. Theorem 6.1 on p. 221 gives the negative relations for cliques of size six and four. For that theorem set $\alpha=\omega^\gamma$. If $\gamma=\lambda_1+\cdots+\lambda_k$ is in expanded Cantor form, then $\alpha=\omega^{\lambda_1}\cdots\omega^{\lambda_k}$. Each factor is multiplicatively indecomposable. Removing the final factor gives Darby's $\bar\alpha$ when there are at least two factors. Thus the two hypotheses of multiplicative decomposability occur at $k\ge 2$ and $k\ge 3$, respectively.
- Conjecture 6.9 on p. 222 uses $\alpha$ in the role of the present $\gamma$. Its proposed triangle relation for every additive normal form of length three fails at $\omega+2=\omega^1+\omega^0+\omega^0$. The first term is greater than one and satisfies $\omega^\omega>\omega$. The file Darby69.lean checks the counterexample and the negation of the universal statement directly using the original proof of Erdos592.omega_mas_dos. This is a corollary of the classification, with no separate priority claim.
- On p. 205 Darby's use of the term “partition ordinal” requires the relation for every finite target. This article specifies triangles throughout.
- Darby69Direct.lean proves the same witness and refutation using the explicit pair of complementary graphs. Its build omits the finite coordination certificates. The original Darby69.lean imports them indirectly through Terminos592, although its argument does not use the bound.

## Rene Schipperus (2010)

[Countable partition ordinals](https://doi.org/10.1016/j.apal.2009.12.007), Annals of Pure and Applied Logic 161, 1195–1215. The PDF examined has 21 pages and SHA-256 38cf388cb0c842bf8125a322451cbb00c4d0694da771b641014f84bb5b5c424f.

- Theorem 28 on p. 1212 gives the positive triangle relation for one or two indecomposable summands. Schipperus's $\beta$ corresponds to our $\gamma$.
- Theorem 29 on p. 1213 gives the negative relations with targets 6, 4 and 3 for two, three, and at least four summands, respectively. The three-term assertion with target 4 leaves the triangle case open. The same list appears in Theorem 4 on p. 1197.
- The sections Conclusion and Negative Results of the [archived source](https://users.math.cas.cz/~jech/library/schipperus/countable.tex) state the same bounds. The numbers cited in the article refer to the journal edition.

## Further references

The discussion in [J. A. Larson's survey](https://people.clas.ufl.edu/jal/files/jal30g.pdf#page=171), pp. 171–172 of the author's PDF, places the negative relations in context. The DOI of [Ali Uyar's related work](https://doi.org/10.5281/zenodo.24765123) was matched to the author and title in Zenodo and DataCite.
