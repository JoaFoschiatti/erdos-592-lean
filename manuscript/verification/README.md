# Countable partition ordinals for triangles
Verification records for the review copy dated 18 December 2026.

LaTeX source SHA-256   69f543ab244ed7c5bda83103c3fc46b9ae735bca49187b690c5ef1f67c596bb6
PDF SHA-256            06f6fce6242847ddbca030c12332bc24c4ca3d078ee3ede34de1404d364882e7

This local supplement is separate from the TeX source bundle. It preserves selected reports and test outputs. To reproduce the proofs, obtain the source archives at the revisions below. The logs do not substitute for replaying a proof or for assessing the manuscript and its attribution. The two versioned directories hold historical reports. Any subsequent full rebuild is documented separately.

## Original classification and optimal bound

[Source and instructions](https://github.com/JoaFoschiatti/erdos-592-lean/blob/b6c438f492801be37ade1e77672deb34932993a9/english/checking.md)

The files in lean-4.34.1/ are unchanged extracts from lean/nucleo/ at the revision above. The theorem statements and axiom audit are in teorema.txt. The joint leanchecker replay is recorded in relectura-conjunta.txt. The fresh Lean4Lean replay in externo/fresco.txt covers Auditoria592 and its imports. The Nanoda report in externo/nanoda/prueba592.txt covers the twelve selected theorems and their dependencies.

## Port of the classification

[Source and instructions](https://github.com/JoaFoschiatti/erdos-592-palomar/tree/61f09883ff124fd1f89a752eedf6a4b7effb2203)

The file lean-4.37.0/mechanical-report.json is the unchanged [preflight report](https://github.com/JoaFoschiatti/erdos-592-palomar/actions/runs/50027385143). Its SHA-256 digest is printed in Section 13.5. Lean and con-leche accepted the classification. The con-ron attempt timed out and the advisory Nanoda run reached its memory limit. This report provides no evidence of registration or editorial acceptance. The port does not include the sharpness proof.

## Checking Corollary 1.2 in isolation

Use Lean 4.34.1 with Elan, Git, Python 3 and a Lake project prepared with the Mathlib revision d13f23b723b8a846827a245b89c10fc7d3f11612. See the original instructions above for the Mathlib cache. Run the following command from this package's checks directory. The first argument is the root of a Git checkout of revision b6c438f492801be37ade1e77672deb34932993a9. The second is the directory of the prepared Lake project.

    python3 -B check_darby_direct.py /path/to/erdos-592-lean /path/to/project

Darby69Direct.lean uses the graph obstruction directly. The script checks the source files against Git, compiles 35 modules of the archive and the additional file in a temporary directory, and checks the axiom output for both declarations. The corresponding record is darby-direct.log. The script reuses prepared Mathlib dependencies. It does not load the positive argument, the large coordination tables or UCompleto. This check covers only the counterexample and the refutation. A fresh kernel replay of the full classification is a separate check.

## Checks performed for this edition

The checks/ directory contains the following records.

- bibliography.md gives the page and theorem references checked against the two journal PDFs supplied for this review. It contains their digests. Neither PDF is redistributed here.
- Darby69.lean formalizes Corollary 1.2. Darby69.witness gives the negative instance at omega + 2 and Darby69.refutation rejects the universal statement. Run lean -DwarningAsError=true Darby69.lean with the retained Lean 4.34.1 build on LEAN_PATH followed by the pinned Mathlib search path. The result recorded in darby69.log used the previously compiled modules.
- comparator-verified.json extends the pinned comparator.json with a single external checker in verified mode. In a fresh copy of the Lean 4.37.0 port, use an unprivileged account on Linux with Bubblewrap installed. Run the following commands. Omit --paranoid to avoid registering con-leche twice. The historical preflight invoked this checker separately on the export.

      export PATH="$(lean --print-prefix)/bin:$PATH"
      lake comparator --config /absolute/path/to/checks/comparator-verified.json

- reference-versions.json records hashes of the versioned Gil Cañete manuscript and selected public files at pinned revisions. The digests identify the copies checked. They do not guarantee continued hosting.
- contrast.json records byte comparisons of the formal statements and of a freshly downloaded copy of the GitHub preflight report.
- marcas.out records the direct minimum-cost search for the 141-letter example. The repeated check_words.py run matched words.out exactly.
- nanoda-smoke.log covers the conditional ordinal reduction only. It was run to validate the rebuilt exporter and checker, and cannot establish finite coverage by itself.
- patterns.out and priority.out report the negative checks from english/check_patterns.py and verificacion/patron.py.
- words.out and example.out cover the Python word check and the 141-letter witness. cert.out records the C++ and Java checks from verificacion/comprobar.sh.
- resolution.json and extra.txt record clause counts, resolution steps and cross-checks against the certificates.
- optimality.log covers the Lean 4.34.1 proof of the finite optimum and its fresh replay. axioms-4.37.0.log reports the axioms of the classification in a prebuilt environment.
- qa.txt and compile.txt summarize the consistency checks on the manuscript and compilation of its source ZIP in an empty directory.
- link-check.txt, criterion.json and doi-verification.json document link and bibliographic checks. Successful URL resolution alone cannot establish a mathematical attribution.

To check the integrity of these files after extraction run sha256sum -c SHA256SUMS in the extracted directory.
