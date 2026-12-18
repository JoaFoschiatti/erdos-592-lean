# Countable partition ordinals for triangles

**Research draft · 18 December 2026 · 44 pages**
[PDF](countable-partition-ordinals.pdf) · [LaTeX](main.tex) · [Verification records](verification/) · [Versioned downloads](https://github.com/JoaFoschiatti/erdos-592-lean/releases/tag/review-2026-12-18)

The manuscript addresses [Erdős problem 592](https://www.erdosproblems.com/592). It gives a classification for countable ordinals, a proposed counterexample to [Carl Darby's Conjecture 6.9](https://doi.org/10.1006/jctb.1999.1903) and a sharp bound of 15 for the finite coordination problem used in the positive direction.

## How to read the counterexample

* **Page 2, Corollary 1.2.** The inner exponent is $\gamma=\omega+2=\omega^1+\omega^0+\omega^0$. Repetition is allowed in additive normal form. The graph is on $\omega^{\omega^{\omega+2}}$.
* **Pages 4–7.** Row 1 of Table 1 and equation (3) specify the blue edges. Lemma 2.1 rules out blue triangles.
* **Pages 8–11.** The first-band case of Proposition 3.3 forces a blue edge in every subset of the full order type. Its two grouping steps use Lemma 3.2. Together with Lemma 2.1 this rules out both alternatives of the proposed relation.
* **Pages 39 and 42.** The direct Lean check uses the [graph obstruction](../lean/Grafos.lean#L129) without the coordination certificates. The shorter reading applies only to the counterexample. The full classification also needs the positive argument.

## How to check the files

The public [proof revision of 15 December](https://github.com/JoaFoschiatti/erdos-592-lean/tree/b6c438f492801be37ade1e77672deb34932993a9) contains the [negative example](../lean/nucleo/Terminos592.lean#L78-L83). The 18 December edition makes the connection to Darby's conjecture explicit and includes a [direct corollary check](verification/checks/Darby69Direct.lean) and [its log](verification/checks/darby-direct.log).

Follow the [verification guide](verification/README.md) for tool versions, prerequisites and scope. Run the direct check from the root of this release using a **separate copy** of the original proof at the pinned commit. The second path below denotes a prepared Lake project with the matching Mathlib. The script checks the revision and source bytes before compiling the selected modules.

~~~sh
python3 -B manuscript/verification/checks/check_darby_direct.py /path/to/proof-at-b6c438f /path/to/prepared-project
~~~

The [mechanical report](verification/lean-4.37.0/mechanical-report.json) records the preflight for the [Lean 4.37.0 port](https://github.com/JoaFoschiatti/erdos-592-palomar/tree/61f09883ff124fd1f89a752eedf6a4b7effb2203). It concerns the classification only. Section 13 describes the scope of the earlier checks. No claim of registry acceptance or human peer review is made.

The LaTeX file is self-contained. Compile it with pdfLaTeX, with shell escape disabled, until the cross-references stabilize. To check the downloaded release files together, place the five assets and their SHA256SUMS manifest in one directory and run `sha256sum -c SHA256SUMS`. The top-level repository and the verification supplement each have their own manifest for their own directory.

## Attribution

Joaquín Sanchez Foschiatti selected the problem, coordinated the project, published the files and sought independent review. OpenAI Codex (gpt-6.3-astra) developed the arguments, Lean formalization, software, certificates and manuscript. Gemini 4 Neon performed automated reviews of earlier drafts. See §§1.4–1.5 for related work and contributions.

Academic authorship is pending. To identify this version, use the title *Countable partition ordinals for triangles*, project coordinated by Joaquín Sanchez Foschiatti, research draft, 18 December 2026, GitHub tag `review-2026-12-18`. Please retain the disclosure of AI contributions.
