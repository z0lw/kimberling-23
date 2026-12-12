# Reproducing the proofs and computations

The general answer is a theorem about **every real number**. To audit it, first compare the [sponsor's question](SOURCES.md) with the left sides in [Answer.lean](SpecialNumbers/Answer.lean) and [Selection.lean](SpecialNumbers/Selection.lean). Then inspect the finite arithmetic on the right in [Codes.lean](SpecialNumbers/Codes.lean) and [Interval.lean](SpecialNumbers/Interval.lean). Only the sign, the precision and the integer magnitude prefix are passed to `firstCode`. The first theorem fixes the sign argument to zero.

## 1. Clean reproduction

The tested environment is x86-64 Linux with Python 3.12, Bash, Git, curl, tar and zstd. The proof and arithmetic checks use Python's standard library (3.10+). The shell script uses Bash 4 or later. A first build needs network access to GitHub and the mathlib cache. Allow several GiB for dependencies and temporary proof exports. The PDF has a separate build.

Start in an empty directory. If Lean 4.36.0 is already selected by the repository's [lean-toolchain](lean-toolchain), skip the toolchain download block. Otherwise the following commands install it only inside the current directory and change `PATH` only for the present shell.

```sh
asset=lean-4.36.0-linux.tar.zst
curl -fL --retry 2 -o "$asset" "https://github.com/leanprover/lean4/releases/download/v4.36.0/$asset"
echo "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb  $asset" | sha256sum --check
tar --zstd -xf "$asset"
export PATH="$PWD/lean-4.36.0-linux/bin:$PATH"
```

Clone the repository and run the full check. Setting `MATHLIB_CACHE_DIR` here keeps the local download cache separate from any previous build.

```sh
export MATHLIB_CACHE_DIR="$PWD/mathlib-cache"
git clone https://github.com/z0lw/kimberling-23.git
cd kimberling-23
git rev-parse HEAD
lean --version
bash scripts/verify.sh --all
```

Lean should report version 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. [lakefile.toml](lakefile.toml) pins mathlib to [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). [lake-manifest.json](lake-manifest.json) pins the transitive dependencies. No `lake update` is needed. No compiled proof objects are tracked.

Other useful modes are

```sh
bash scripts/verify.sh --main           # Main theorems only, one replay
bash scripts/verify.sh --main --all     # Main theorems only, six replays
bash scripts/verify.sh                  # Full build, one replay and arithmetic tests
```

The two `--main` modes print the statements and finite definitions with [Review.lean](scripts/Review.lean), then export the two characterizations, monotonicity and recovery of the least permanent code. These modes skip the separate examples and extended results. The default build uses three Lean threads unless `LEAN_NUM_THREADS` is set. For a repeat on the same checkout after the cache has been fetched, `SKIP_MATHLIB_CACHE=1 bash scripts/verify.sh --all` skips only the cache download.

## 2. What a successful check means

1. [verify.sh](scripts/verify.sh) fetches the imported mathlib modules and asks Lake to build the selected target. In the full run [SpecialNumbers.lean](SpecialNumbers.lean) prints the axioms of 92 theorem roots.
2. [check_export.py](scripts/check_export.py) checks the list of names, uses `leanexport` on those roots, confirms that the exported declarations include each theorem, and rejects axioms outside `Classical.choice`, `Quot.sound` and `propext`. In particular, a proof using `sorryAx` would fail the check.
3. The script replays the export with `leanchecker --from-export`. With `--all` it also runs `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche` and `con-ron` from this Lean release. Every command must exit successfully. These tools share parts of the toolchain and the same exported statements. They are not six independent mathematical reviews. Declaration counters can differ by one because of the special treatment of `Lean.Syntax`. The temporary export is removed at the end.
4. Full mode also runs [crosscheck.py](scripts/crosscheck.py) against [FiniteValues.lean](scripts/FiniteValues.lean), then the [Python unit tests](tests). Expect agreement on the masks, scores, cutoffs, order tests, recurrence extension, least codes and decoded words. The final test runner should end in `OK`. An error at any step gives a nonzero exit status.

The checks establish derivability of the formal statements relative to their definitions and the underlying logic. They cannot decide whether a reader accepts a particular form of characterization, whether a source has been missed, or whether a prize will be awarded.

## 3. Proof map

Names below are in the namespace `SpecialNumbers`. Each link points to a source file, so the formal assumptions can be read without a Lean installation.

| Claim | Main formal statements |
|---|---|
| All real slopes, positive order, arbitrary constant real coefficients, digits of magnitude alone | [`kimberling23`](SpecialNumbers/Answer.lean) |
| All real slopes, monic integer recurrence, signed digits, least code | [`Codes.answer`, `Codes.selected_monotone`, `Codes.recover_least`](SpecialNumbers/Selection.lean) |
| Exact code and multiplier tests | [`Codes.Trial` and `Codes.firstCode`](SpecialNumbers/Codes.lean), [`Fast.mask_iff`](SpecialNumbers/Interval.lean) |
| Actual floor values and strictly increasing indices when $\lvert r\rvert\gt1$ | [`Codes.residue_correction`](SpecialNumbers/Endpoints.lean), [`Codes.learn_indices`](SpecialNumbers/Recovery.lean) |
| Matrix criterion, integer recurrence, polynomially capped statistic | [`bounded_score_iff`](SpecialNumbers/Score.lean), [`integer_bounded_score_iff`](SpecialNumbers/Coefficients.lean), [`positive_order_stabilization`](SpecialNumbers/Prefix.lean) |
| Same finite answer via invertible seeds | [`Fast.short_seed`](SpecialNumbers/Minimal.lean), [`Fast.fastCost_eq`](SpecialNumbers/Seeds.lean) |
| Recurrent indices as well as values, degree bound | [`recurrent_indices_and_values_iff`](SpecialNumbers/Synchronized.lean), [`algebraic_shared_order`](SpecialNumbers/Algebraic.lean) |
| Size, local dimension, continuous reductions | [`special_closed_union`](SpecialNumbers/Closed.lean), [`special_volume` and category](SpecialNumbers/Size.lean), [`special_dimension`](SpecialNumbers/Dimension.lean), [`fixed_ratio_complete` and `liouville_complete`](SpecialNumbers/Completeness.lean) |
| Hankel jump identity and iteration | [`Fast.square_add` and `Fast.jumps_exact`](SpecialNumbers/Jumps.lean) |
| Coefficient threshold and fixed-ratio transition | [`indices_forced` and `fixed_ratio_iff_rational`](SpecialNumbers/Threshold.lean), [`fixed_ratio_positive_dimension`](SpecialNumbers/FixedRatio.lean), [`fixed_ratio_liouville`](SpecialNumbers/Liouville.lean) |
| Order preservation and order-filtered test | [`Lattice.preserve_order`](SpecialNumbers/Lattice.lean), [`atMost_iff_integer`](SpecialNumbers/Order.lean), [`Codes.bounded_answer`](SpecialNumbers/Bounded.lean) |
| Golden ratio examples, both signs | [`Golden.plus_forever`, `Golden.minus_forever`, `Golden.minus_two`](SpecialNumbers/Golden.lean) |
| Every minimum order and its complexity | [`Layers.escape_within`](SpecialNumbers/Escape.lean), [`exact_order_dimension`](SpecialNumbers/ExactDimension.lean), [`exact_order_complete`](SpecialNumbers/ExactComplexity.lean) |
| Reflection, the joint order spectrum, continuation after any finite prefix | [`special_neg`](SpecialNumbers/Reflection.lean), [`sign_pair_dimension` and `sign_pair_iff`](SpecialNumbers/SignPairs.lean), [`same_prefix_opposite_answers` and `same_prefix_orders`](SpecialNumbers/Continuation.lean) |

**Scope.** Theorem 1, the main digit test, the mathematical equivalence in Proposition 2, Theorems 3, 5, 8, 10 and 11, and the continuous version of Theorem 6 have Lean proofs. The formal proof of Theorem 5 uses a density argument for nullity. The trace construction in Theorem 3 uses units. These differ from the paper proofs.

The complexity estimates, doubling and counting in Theorem 4, explicit diagonal formulas, effective reduction and program-index assertion in Theorem 6, exact common order in Theorem 7, dimension formula in Proposition 9 and the torus criterion in Theorem 12 have ordinary mathematical proofs. The finite smaller-code exclusions in [GOLDEN.md](GOLDEN.md) are exact exhaustive computations in Python. Lean proves the infinite success of the two stated codes. Neither the equivalence of the Python source with the Lean implementation on every input nor the printed prose is asserted to be machine checked.

## 4. Standalone arithmetic examples

Run from the repository root. No Python packages or network are needed for these commands.

```sh
python3 -m unittest discover -s tests -v
python3 -m scripts.codes --rational 2 --bits 16
python3 -m scripts.codes --phi --bits 10 --trace
python3 -m scripts.codes --phi --bits 32 --max-order 2
python3 -m scripts.codes --prefix 6949403065 --bits 32 --code 1048709
python3 -m scripts.golden
python3 -m scripts.criterion --phi --bits 32 --limit 3
python3 -m scripts.nonmember --places 72
python3 -m scripts.layers --order 3 --places 50
python3 -m scripts.reduction 001101000000100010101 --negative --ratio 2 --depth 2 --cell 5
```

* For $r=2$ the limit code 3 gives the first actual pairs $(1,2),(2,4),(8,16),(32,64)$. At $\varphi$ the code statistic jumps from 5 to 10 at nine bits. At 32 bits, the order-filtered example returns the fallback 33. Specifying code 1,048,709 separately gives a passing trial with coefficients $(-1,3)$. `--prefix` accepts decimal, `0b` or `0x` input, and `--negative` supplies the sign.
* The exhaustive tests at 64 bits leave the codes 1,048,709 and 4,211,288. For the other criterion, `--limit 3` gives $C_{32}=3$ at $\varphi$. A lower bound printed as `>=` means that the full score has not been computed. `--capped` gives $D_n$ and `--doubling` switches to the variant of Theorem 4.
* The nonspecial number starts with `1.96923250277519470378`. The least-order-three example starts with `1.50000000000000225000`. The stream example gives `-1.01101110100000000000000` in binary. The conclusions concern the infinite limits. The finite decimal or binary displays are rational approximations.

## 5. Rebuild the PDF

In the repository root, using Python 3.12 with `venv` and pip, run

```sh
python3 -m venv ../pdf-env
../pdf-env/bin/python -m pip install -r doc/requirements.txt
../pdf-env/bin/python scripts/build_pdf.py --check
```

With `uv`, the first two commands can instead be `uv venv --python 3.12 ../pdf-env` and `uv pip install --python ../pdf-env/bin/python -r doc/requirements.txt`. The check compares the generated bytes with [SpecialNumbers.pdf](output/pdf/SpecialNumbers.pdf) without overwriting it. Running [build_pdf.py](scripts/build_pdf.py) without `--check` regenerates the PDF from [paper.typ](doc/paper.typ). The build uses bundled fonts, a fixed timestamp and the pinned [requirements](doc/requirements.txt).
