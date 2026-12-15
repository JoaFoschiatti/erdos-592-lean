# Verifying the classification of countable partition ordinals

The [paper](partition-ordinals.pdf) and its [LaTeX source](partition-ordinals.tex) accompany a Lean proof of the classification, including the finite calculation. The English and Spanish editions use the same formal development. The English article follows the auxiliary processes and projections used in Lean.

## Statement and scope

* [Nucleo592.lean](../lean/nucleo/Nucleo592.lean) defines the answer in ordinal arithmetic. The type of `Erdos592.erdos_592` matches [Formal Conjectures, Problem 592](https://github.com/google-deepmind/formal-conjectures/blob/4e127f6ac19a4dab364af1e8d6cb43a23d47067a/FormalConjectures/ErdosProblems/592.lean), including the universe parameter. The file imports the [original definition of the two-graph predicate](../lean/original/SimpleGraph.lean), without importing the open declarations. Its theorem for arbitrary countable starting ordinals is `Erdos592.todos_los_ordinales`.
* [Colores592.lean](../lean/nucleo/Colores592.lean) gives an equivalent statement directly in terms of a Boolean colouring, a strictly increasing map and three points in increasing order. [Terminos592.lean](../lean/nucleo/Terminos592.lean) expresses the criterion on the summands themselves and checks the three examples.
* [The axiom report](../lean/nucleo/teorema.txt) lists `propext`, `Classical.choice` and `Quot.sound` for the classification. [Auditoria592.lean](../lean/nucleo/Auditoria592.lean) checks that no additional axiom occurs in the dependencies of twelve theorems. The [supplementary output](../lean/nucleo/formulaciones.txt) includes the statement with colours and the result of that check. The main proof does not depend on `native_decide`.
* Countability is the only hypothesis on the exponent. An independent proof of the [one- and two-term result](../lean/DosSumandos.lean) is included. The formulas with additional premises in `TresConex.lean` and `PerfilesConex.lean` are intermediate reductions.

## Reproduction

Start at the root of the supplied `erdos592` directory, one level above this guide. On Linux with Bash, check the manifest there.

~~~sh
sha256sum -c --quiet SHA256SUMS
~~~

### Main proof

Use Lean 4.34.1, the [pinned Mathlib revision](../lean/lakefile.toml), Python 3 and a C++17 compiler. If Mathlib has been prepared in a separate checkout of that revision, change to `lean` and run the following command with the path to the checkout.

~~~sh
cd lean
bash comprobar_nucleo.sh /path/to/mathlib --replay
~~~

Alternatively the environment can be prepared with Lake from the `lean` directory. This preparation requires network access or the corresponding caches. The [Lake manifest](../lean/lake-manifest.json) records the dependency revisions. The environment variable on the first command suppresses automatic retrieval of the whole Mathlib cache.

~~~sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Clique Mathlib.SetTheory.Ordinal.Principal Mathlib.SetTheory.Cardinal.Ordinal Mathlib.Data.Nat.Pairing Mathlib.Data.Fintype.Powerset Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.Sigma Mathlib.Data.Fintype.Option Mathlib.Data.Fintype.Sum Mathlib.Order.Filter.Ultrafilter.Basic Mathlib.Data.List.Sort
bash comprobar_nucleo.sh --replay
~~~

The [driver](../lean/nucleo/verificar.py) takes the Lean source files as supplied and builds the binary inputs in a fresh working directory. Allow several hours and at least 20 GB of working disk space in addition to the prepared toolchain. It runs at most two Lean processes at once by default. Use `--trabajos 1` to reduce peak memory, or `--conservar /new/path` to keep the build, including a log per module. With `--replay` it additionally runs `leanchecker --fresh`, which rechecks the compiled declarations in an initially empty kernel environment.

The [full build transcript](../lean/nucleo/registro.txt) is from a fresh run of `bash comprobar_nucleo.sh --conservar /new/path` in the prepared Lake environment. This run took about two hours and nine minutes with up to two concurrent jobs. It includes data generation, all 537 modules and the axiom audit. It excludes the installation of dependencies and the extra `--replay` step. Runtime will vary. The retained working files took about 15 GiB.

The [joint replay](../lean/nucleo/relectura-conjunta.txt) completed `leanchecker --fresh --verbose Auditoria592`. It includes both directions of the classification, the statements with colours and summands, and the sharp bound for the finite problem. The build preceding this replay was interrupted. The 96 finished modules were checked against a clean build before compilation resumed. The joint replay itself ran without interruption.

The [classification replay](../lean/nucleo/relectura.txt) ran `leanchecker --fresh --verbose Nucleo592` on the earlier build of 534 modules, before adding `Colores592`, `Terminos592` and `Auditoria592`. The main theorem and its imports are unchanged. The classification does not require the lower bound for optimality.

To resume a local build interrupted during module checking, use `bash comprobar_nucleo.sh /path/to/mathlib --continuar /path/to/retained/build --replay`. Keep the same environment and, if applicable, repeat the `--solo-palabras` flag. The [checkpoint code](../lean/nucleo/continuidad.py) checks the project sources, toolchain, environment paths, generated inputs and compiled objects against the retained build. It reuses a successful module only with its transitive local imports. It always repeats the final modules that report the theorems and axioms. The ordinary verification from source starts in a new directory.

The [intermediate hashes](../lean/nucleo/datos.sha256) are for comparisons. In a retained build directory they can be checked with `sha256sum -c --quiet /path/to/lean/nucleo/datos.sha256`. No file digest is a premise of the proof.

The separate [compiled-object hashes](../lean/nucleo/objetos.sha256) cover 539 files, including two additional object files for the imported graph predicate. Three local reconstructions produced identical object files. This comparison is optional and specific to the build environment. To check it, run `sha256sum -c --quiet /path/to/lean/nucleo/objetos.sha256` in the retained directory.

### Optional check using Mathlib's Cantor normal form

[LecturaCNF](../lean/cantor/LecturaCNF.lean) proves that the answer agrees with a direct test using `Ordinal.CNF` with coefficients expanded by `List.replicate`. It imports only Mathlib. [Cantor592](../lean/cantor/Cantor592.lean) links the test to both formulations of the partition property. It includes a corollary about three equal summands. See the [theorem report](../lean/cantor/teoremas.txt). These two files are supplementary to the main build.

Fetch `Mathlib.SetTheory.Ordinal.CantorNormalForm` with `lake exe cache get Mathlib.SetTheory.Ordinal.CantorNormalForm` in the prepared Mathlib environment. From the problem's `lean` directory, run either of the following commands. The second also checks the link to the previously retained build.

~~~sh
bash comprobar_cantor.sh /path/to/mathlib
bash comprobar_cantor.sh /path/to/mathlib /path/to/retained/build
~~~

### Optional second type checker

[Lean4Lean](https://github.com/digama0/lean4lean/tree/0048ed71e784ecb5344de3c056cc415e8564f016) is a second implementation of the type checker, derived from Lean's C++ kernel. Their code may share bugs. The recorded test used the indicated source without changes, built with Lean 4.34.1 to match the project. The repository's default toolchain is 4.34.0. With Elan, set `ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1` when running `lake build lean4lean` in the indicated checkout.

Use a retained build of this proof. From the `lean` directory, run

~~~sh
python3 -B nucleo/externo/comprobar_base.py /path/to/lean4lean/.lake/build/bin/lean4lean /path/to/mathlib
python3 -B nucleo/contraste.py /path/to/retained/build /path/to/lean4lean/.lake/build/bin/lean4lean /path/to/mathlib
~~~

The first [script](../lean/nucleo/externo/comprobar_base.py) checks the list of external imports against the dependency graph and uses `--fresh` for the [library base](../lean/nucleo/externo/BaseDependencias592.lean). See the [abbreviated log](../lean/nucleo/externo/base.txt). The [second script](../lean/nucleo/contraste.py) checks the project's own modules individually. It assumes each module's compiled imports for that invocation. It accepts `--trabajos 2` for two concurrent workers. These extra checks are separate from the ordinary build and axiom audit.

The [module report](../lean/nucleo/contraste.txt) records all 537 checks, with 273,591 declarations reported by Lean4Lean. `Auditoria592` performs a command at elaboration time and adds no declaration, hence its count of zero. This run resumed after an interruption with identical object and checker fingerprints. Four modules that differed at the binary level between builds were also rechecked against the clean build. All passed.

In a single pass with `--fresh`, Lean4Lean accepted 557,103 declarations for `Auditoria592` and its imports. See the [log extract](../lean/nucleo/externo/fresco.txt). From the prepared Mathlib environment, use

~~~sh
(
    cd /path/to/mathlib
    export LEAN_PATH="/path/to/retained/build:$(lake env printenv LEAN_PATH)"
    ulimit -s 524288
    /path/to/lean4lean/.lake/build/bin/lean4lean --fresh --verbose Auditoria592
    lean --run /path/to/project/lean/nucleo/externo/Cuenta.lean /path/to/project/lean/nucleo/contraste.txt
)
~~~

The per-module counts include [eight repeated project names and one name shared with the library](../lean/nucleo/externo/coincidencias.txt). Thus the combined count is 273,591 + 283,521 − 9. The [counting utility](../lean/nucleo/externo/Cuenta.lean) checks the per-module numbers against the imported modules. The axiom audit is performed at elaboration time.

### Optional verification in Rust

[Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) accepted **281,674 declarations with no errors** in the full export of the twelve audited theorems, including the classification, the finite upper bound and its sharpness. The [complete report](../lean/nucleo/externo/nanoda/prueba592.txt) prints four definitions, all twelve statements and the admitted axioms. The underscores in the printed theorem bodies suppress the proofs after checking. The [driver](../lean/nucleo/externo/nanoda/comprobar.py) rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`. The export contains the transitive dependencies of the selected declarations. Lean4Lean checks a different set, since it replays whole imported modules.

Build the indicated revision of Nanoda with `cargo build --locked --release --bin nanoda_bin`. The checker itself was used without modifications. In a separate checkout of [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680), apply the supplied patches in order, then build with the same version of Lean as the proof.

~~~sh
git apply /path/to/project/lean/nucleo/externo/nanoda/decimal.patch
git apply /path/to/project/lean/nucleo/externo/nanoda/indices.patch
ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1 lake build lean4export
~~~

The [first patch](../lean/nucleo/externo/nanoda/decimal.patch) accelerates decimal conversion for large numerals. The [second](../lean/nucleo/externo/nanoda/indices.patch) improves the distribution of keys in the exporter's hash tables while retaining Lean's expression equality. The original and patched exporters gave identical files on the `ordinal` test. The `ordinal` and `minopt` exports also agreed byte for byte with and without the second patch.

Use the retained directory created by the main verification and run the following from the problem's `lean` directory.

~~~sh
python3 -B nucleo/externo/nanoda/comprobar.py prueba592 /path/to/build /path/to/lean4export /path/to/nanoda_bin /path/to/mathlib
~~~

Allow extra disk space. The intermediate file was 16,860,335,698 bytes. Export and checking together took about four hours and eleven minutes in the recorded run. The [tool notes](../lean/nucleo/externo/nanoda/README.md) give the versions and export digest. The first argument can instead be `ordinal` for the [reduction assuming finite coverage](../lean/nucleo/externo/nanoda/ordinal.txt) or `minopt` for [both bounds for the 141-letter word](../lean/nucleo/externo/nanoda/minopt.txt).

### A small Lean verification with no Mathlib or external data

Run `bash comprobar_cortas.sh` from the `lean` directory. The optional argument `replay` checks the declarations again from an empty environment. This [supplement](../lean/cortas/README.md) provides exact bounds of 2 and 3 for the one- and two-level versions, and proves that the five-letter example of Remark 4.3 costs exactly 4. The [log](../lean/cortas/registro.txt) prints the statements and axioms. The [hand argument](short.md) identifies exactly which words can be coordinated with at most three doubles.

### Finite argument only

From `lean` one can verify the finite lemma and the matching lower bound without installing Mathlib.

~~~sh
bash comprobar_nucleo.sh --solo-palabras
~~~

[UCompleto.lean](../lean/nucleo/UCompleto.lean) proves coverage of all odd ternary words. [Optimo592.lean](../lean/nucleo/Optimo592.lean) also proves the optimum. For just the 141-letter example, use `bash comprobar_minimo.sh replay`. The [log](../lean/minimo/registro.txt) shows the exact theorem and its axioms. The proof checks a proposed potential over a grid of 24,642,171 positions, and checks an explicit trace of 417 physical actions.

### Checking the negative patterns

A [short Python check](check_patterns.py) verifies the absence of blue triangles in each of the four patterns. It uses a single pair of opposing inequalities to discard a reading. See the [argument](patterns.md) and [counts](pattern-check.txt). From the package root, run `python3 -B english/check_patterns.py`.

### Checking the finite upper bound with Python alone

For a short implementation of the universal word check, use the [Python guide](words.md). The [checker](check_words.py) takes the domain tables as candidates, verifies every list or product, then subtracts the verified domains from the odd language and tests reflection. It uses the standard library. The [witness constructor](witness.py) takes an arbitrary odd ternary word and checks the three resulting projections. Run these examples from the package root.

~~~sh
python3 -B english/check_words.py
python3 -B english/witness.py example --brief
~~~

The [transcript](word-check.txt) also contains the results of constructing one example for every profile entry.

### Independent calculations and shorter checks

From the root directory, use a C++17 compiler and JDK 17 or later.

~~~sh
bash verificacion/comprobar.sh
~~~

Both implementations check the two certificates, covering 46,879 profile entries including repeated uses. One verifies the residual classes by the origins of occurrences of the letter 3. The other starts with the whole odd ternary language and subtracts verified domains. See the [transcript](../verificacion/comprobacion.txt). No SAT solver or network access is needed for these runs.

A separate implementation in Lean checks three input strings. The [soundness theorem](../lean/Comprobar.lean) and the [reduction from an affirmative answer](../lean/puente/DatosConex.lean) hold for arbitrary input strings. Run `bash comprobar_datos.sh` from `lean` for the compiled executable or `bash comprobar_datos.sh interprete` for the interpreter. The [compiled](../lean/datos.txt) and [interpreted](../lean/interprete.txt) runs both return `true`.

For a shorter formal check using Mathlib and `leanc`, run `bash comprobar_solucion.sh /path/to/mathlib replay`. The theorem in this version is [`Erdos592.Nativa.erdos_592`](../lean/nativo/Solucion592.lean). This alternative uses `native_decide` once and trusts compiled evaluation of a closed equality. Its [log](../lean/nativo/registro.txt) prints the additional axiom. The main proof in `Nucleo592.lean` establishes the universal word assertion using table inclusions, resolution and arithmetic checked by the kernel.

## Structure of the kernel proof

The [generators](../lean/nucleo/generador/) supply candidates, including automata, state correspondences, deduction chains and routing masks. [LeerBrutoK](../lean/nucleo/LeerBrutoK.lean) turns binary values into Lean numerals. [EmitirK](../lean/nucleo/EmitirK.lean) and [CopiasK](../lean/nucleo/CopiasK.lean) construct applications of ordinary Lean theorems. Their calls to `addDecl` supply theorem declarations with proof terms. The kernel checks those terms and the reductions in `decide +kernel`.

The [twenty case directories](../lean/nucleo/pruebas/) are numbered from zero in the order of `factores.txt`. In each, `ResCaso` verifies a refutation from its input clauses. `LocCaso` and `LigaCaso` justify the local clauses. The `ProCaso` files validate the profile clauses. `ConCaso` deduces coverage of the product. `UDom` verifies the extraction of admissible factors from every word of the given domain. The final argument combines 50 direct domains and these 20 products with a check on reflection.

## Guide to the proof

The [index of results](proof-map.md) connects the lemmas of the paper to the corresponding definitions and proofs in Lean. It also explains the rank conventions and indexing of the ultrafilter tower.

| Argument | Main files |
|---|---|
| Global negative result | [Necesidad](../lean/Necesidad.lean), [PruebaConex](../lean/puente/PruebaConex.lean) |
| Three-term negative colourings | [Negativo](../lean/Negativo.lean), [Triangulos](../lean/Triangulos.lean) |
| Ultrafilter tower and coherence | [Capacidad](../lean/Capacidad.lean), [Conservacion](../lean/Conservacion.lean) |
| Projection of duels | [Entornos](../lean/Entornos.lean), [Proyectar](../lean/Proyectar.lean), [Selecciones](../lean/Selecciones.lean) |
| Coupling and legal turns | [Frentes](../lean/Frentes.lean), [TresPartidas](../lean/TresPartidas.lean) |
| Red set of full order type | [Crecimiento](../lean/Crecimiento.lean), [AporteLista](../lean/AporteLista.lean), [Superficie](../lean/Superficie.lean) |
| Three-term positive transfer | [Transferir](../lean/Transferir.lean), [Cobertura](../lean/Cobertura.lean) |
| Earlier positive cases | [Sumando](../lean/Sumando.lean), [CortesDos](../lean/CortesDos.lean), [DosSumandos](../lean/DosSumandos.lean) |
| Checking all odd words | [AgotarK](../lean/nucleo/AgotarK.lean), [UCompleto](../lean/nucleo/UCompleto.lean) |
| Arbitrary universes | [Universos](../lean/Universos.lean), [CambiarUniverso](../lean/CambiarUniverso.lean) |

The computational proof, implementation, search and exposition were developed by an OpenAI Codex agent following a human request. The manuscript has not been independently refereed.
