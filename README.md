# Exact diagnosis code supplement

[![Lean](https://github.com/SZabolotnii/Exact-Diagnosis-code-supplement/actions/workflows/lean.yml/badge.svg)](https://github.com/SZabolotnii/Exact-Diagnosis-code-supplement/actions/workflows/lean.yml)
[![Checks](https://github.com/SZabolotnii/Exact-Diagnosis-code-supplement/actions/workflows/checks.yml/badge.svg)](https://github.com/SZabolotnii/Exact-Diagnosis-code-supplement/actions/workflows/checks.yml)

Certificates, checkers, finite checks and Lean sources for the manuscript

**The Cost of Exact Diagnosis in Distributed Veto Systems under Silent Observation Loss**
*Serhii Zabolotnii* (manuscript in preparation; the link will be added when it is posted).

Numbers of theorems, tables and sections are those of the manuscript.

## Contents

| Path | What it is |
|---|---|
| `certificates/small/` | 15 certificates for `c(n,d)`, gzip-compressed JSON |
| `certificates/large/` | 2 certificates, `c(8,2)` and `c(9,2)`, xz-compressed JSON |
| `checkers/run_price.py` | first checker: Python, exact fractions |
| `checkers/check_price.c` | second checker: C, integers, no code shared with the first |
| `scripts/` | finite checks of the paper and a negative control |
| `expected/` | expected output of the programs that print JSON |
| `tests/` | tests of the checkers and of the five-agent enumeration |
| `Lean/` | Lean 4 sources, library `ExactDiagnosis` |

The format of a certificate and why it proves a lower bound are explained in Appendix B of the paper. A file holds the
numbers `n`, `d`, the price, the weights and the case trees. The programs that searched for the trees are not included.
Nothing about the search has to be trusted.

## Requirements

- Python 3, standard library only.
- A C compiler available as `cc` (GCC or Clang on a 64-bit system; the second checker uses `__int128`).
- For Lean: `elan`. The files `lean-toolchain` and `lake-manifest.json` fix Lean 4.26.0 and Mathlib v4.26.0. The first
  build needs a network connection and several GB of disk space for Mathlib.
- `gzip` and `xz` to feed the C checker.

## Commands

Run all commands from the top folder of the repository. Times were measured on a 10-core Apple M5 laptop with 16 GB,
Python 3.13 and Apple Clang 21. They are indications only.

Certificates, first checker. `cmp` prints nothing if the output is the expected one. A rejected certificate gives a
line `REJECTED ...` and exit code 1.

```
python3 -B checkers/run_price.py | cmp - expected/prices_small.json                      # about 1 s
python3 -B checkers/run_price.py certificates/large | cmp - expected/prices_large.json   # 1 to 4 min
```

Certificates, second checker. It reads one certificate and prints `n d price leaves`, for example `5 2 14/3 14`.
It prints `rejected: ...` and returns 1 otherwise. The loop prints 17 lines.

```
cc -O2 -o check_price checkers/check_price.c
for f in certificates/small/*.json.gz; do gzip -dc "$f" | ./check_price || echo "FAILED $f"; done
for f in certificates/large/*.json.xz; do xz -dc "$f" | ./check_price || echo "FAILED $f"; done
```

The two large files take about 10 s each, the other fifteen about 1 s together.

Negative control: both checkers must reject a certificate with a missing case, a wrong multiplier or a repeated pair.
The last line is `all damaged certificates rejected`.

```
python3 -B scripts/negative_control.py                                                   # about 1 s
```

Finite checks:

```
python3 -B scripts/assumptions.py                                                        # < 1 s
python3 -B scripts/six_agents.py                                                         # < 1 s
python3 -B scripts/formulas.py                                                           # < 1 s
python3 -B scripts/binary_blocking.py                                                    # < 1 s
python3 -B scripts/five_agents.py | cmp - expected/five_agents.json                      # < 1 s
python3 -B scripts/exhaustive_minima.py | cmp - expected/exhaustive_minima.json          # 20 to 50 s, 4 processes
```

Expected output of the first three:

- `assumptions.py` prints five rows with the values 6, `none with multiplicities up to 4`, 5, 4, 3.
- `six_agents.py` prints `1984 cases, 0 failures; total multiplicity 11q + 6r`.
- `formulas.py` prints three lines that report agreement and exits with code 0.
- `binary_blocking.py` prints five lines confirming the equivalence for (3,2,1), (3,2,2), (4,2,1), the constructions for 3 <= n <= 16, and the overhead identity for 6 <= n <= 100, and exits with code 0.

`python3 -B scripts/six_agents.py --break` removes one copy from the scheme. It must print a counterexample
(`FAIL at case 201: ...`) and exit with code 1.

Tests (16 tests, `OK`, 20 to 35 s):

```
python3 -B -m unittest discover -s tests
```

Lean:

```
lake exe cache get
lake build
bash <(curl -sL https://raw.githubusercontent.com/SZabolotnii/lean-ci/v1/scripts/audit-axioms.sh) ExactDiagnosis
```

The build ends with `Build completed successfully`. The root file `ExactDiagnosis.lean` prints the axioms of the main
theorems. Only `propext`, `Classical.choice` and `Quot.sound` appear. The sources contain no `sorry`, no
`native_decide` and no axiom of their own. CI
([lean-ci](https://github.com/SZabolotnii/lean-ci)) repeats the build and audits the axioms of every declaration. A passing
run does not show that the Lean statements match the theorems of the paper.

## Claims of the paper and where they are checked

Lean names are given without the prefix `ExactDiagnosis.`; file names are in `Lean/ExactDiagnosis/`. "Proof" means that
the paper gives a proof that needs no program.

| Claim | Status in the paper | Program or files | Lean |
|---|---|---|---|
| Theorem 2.3, local criterion | proof | | `solvable_iff_exact` (`LocalCriterion`) |
| Table 1, cost of each assumption | exhaustive search | `scripts/assumptions.py` | not formalized |
| Theorem 3.2, criterion (∗) | proof | | `exact_iff`, `exact_iff_sufficient` (`Criterion`) |
| Lemma 3.3(c)–(e) | proof | | `Star.heavy_pair` (`Criterion`), `M_succ_le` (`Attach`), `Exact.glue` (`Gluing`) |
| Example 4.2, `M(6,4,2) = 29` | from Theorem 6.2 | `scripts/formulas.py` | `M_eq_cost` (`SurplusTwo`) |
| Proposition 4.3, rounding is eventually periodic | proof | | not formalized |
| Theorem 4.4, limit in `n` | proof | | `exists_slope` (`Slope`), `slope_one` (`Attach`) |
| Theorem 5.1, `n = 3` | proof | | `M_boundary` (`SurplusOne`) |
| Theorem 5.1, `n = 4` | proof | | `M_eq_cost` (`SurplusTwo`) |
| Theorem 5.1, `n = 5`; Proposition 5.5 | proof | `scripts/five_agents.py` (independent check) | `M_five` (`Criterion`) |
| Theorem 5.1, `6 ≤ n ≤ 9`, upper bound; Proposition 5.6 | proof | `scripts/six_agents.py` (Algorithm 1, independent check) | `M_two_labels_le` (`Gluing`) |
| Theorem 5.1, `6 ≤ n ≤ 9`, lower bound; Proposition 5.3 | computer-assisted | `certificates/`, both checkers (`n6d2`, `n7d2`, `n8d2`, `n9d2`) | not formalized |
| Proposition 5.2, `c(3,2)`, `c(4,2)`, `c(5,2)` | proof | `certificates/`, both checkers (`n3d2`, `n4d2`, `n5d2`) | integer bounds only, for `n = 5`: `size_ge_five`, `M_five` (`Criterion`) |
| Table 2, values of `M(n,2,f)` | from Theorem 5.1 | `scripts/formulas.py` (formulas against `⌈c(n,2)t⌉`) | as for Theorem 5.1 |
| Theorem 5.7, one loss | proof | | `size_ge`, `M_two_labels` (`OneLoss`) |
| Section 5.4, `M(4,2,1) = 8`, `M(5,2,1) = 10` | stated | `scripts/exhaustive_minima.py` | `M_eq_cost`, `M_five` |
| Proposition 5.12, binary blocking vs exact diagnosis | proof | `scripts/binary_blocking.py` (independent check) | not formalized |
| Theorem 6.1 | proof | | `M_boundary`, `boundary_unique` (`SurplusOne`) |
| Theorem 6.2 | proof | | `M_eq_cost` (`SurplusTwo`) |
| Theorem 6.3 | proof | `scripts/formulas.py` (misprint check) | `bounds_all` (`Uniform`) |
| Corollary 6.4 | proof | `scripts/formulas.py` (misprint check) | `relative_error_two` (`Slope`) |
| Theorem A.1 | proof | | `size_ge_linear` (`LinearBound`) |
| Figure B.1, part of a certificate | illustration | `certificates/small/n5d2.json.gz` | `size_ge_five` |
| Table B.1, seventeen prices and leaf counts | certificates | `certificates/`, both checkers | integer bounds only, for `n = 5`, `d = 2`: `size_ge_five`, `M_five` |
| Appendix B, 21 minima by direct enumeration | exhaustive search | `scripts/exhaustive_minima.py` | not formalized |

`exhaustive_minima.py` searches all multigraphs, using the reductions of Lemma 3.3 that are described in
`scripts/exhaust.c`. It does not use the certificates.

## What is not formalized

The paper as a whole is not formalized. In particular, Lean contains none of the following:

- the price `c(n,d)` as a minimum, Propositions 4.1 and 4.3 and the limit as `f` grows;
- the reduction to star forests for general `n` and the case trees for `n ≥ 6`. The lower bounds of Theorem 5.1 for
  `6 ≤ n ≤ 9` and `f ≥ 2` therefore depend on the two checkers;
- the certified values of Table B.1. For `n = 5` and `d = 2` Lean proves the integer bounds `14(f + 1) ≤ 3M` and the exact `M`;
  the step to `c(5,2) = 14/3` uses Proposition 4.1;
- Propositions 5.10 and 5.12, and Remark 5.11;
- Table 1 and the exhaustive search of Appendix B.

Conjectures 5.8 and 5.9 are open. A formal proof says nothing about whether the model is adequate.

The Lean sources also contain statements that the paper does not use: the local criterion for arbitrary compatibility
tests, further bounds (`GeneralBounds.lean`), and an example showing that a stronger statement without losses is false
(`without_loss_false`).

To trust a Lean theorem it is enough to read its statement and the definitions it uses: the sections "Definitions" of
`OneLoss.lean`, `LocalCriterion.lean` and `Criterion.lean`, `equality` and `Comparisons.Test` in `LocalCriterion.lean`,
and `cost` in `SurplusTwo.lean`. Lean checks the rest.

## Licence

MIT, see `LICENSE`.
