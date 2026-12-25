# Three two-orbit minimizers of the p-frame energy

Bailian He, Zhejiang University, hebailian@zju.edu.cn, ORCID 0009-0001-2804-6161

This repository contains the paper *Optimal measures for the p-frame energy: three two-orbit minimizers on
their full exponent intervals* (`paper/pframe_energy.tex`) and the Lean 4 formalizations for two of its three
cases. Version 1.0.0.

For a Borel probability measure `mu` on the unit sphere `S^(m-1)` of `R^m` let `I_p(mu)` be the double integral of
`|<x, y>|^p` with respect to `mu x mu`.

## Results

In each case the least value of `I_p` is `E(p) = (A B - C^2) / (A + B - 2 C)`. It is attained by the measure which
gives total mass `w_1(p) = (B - C) / (A + B - 2 C)` to the first set of lines and `1 - w_1(p)` to the second one,
uniformly on each set.

| Case | Exponents | Lines | A | B | C |
|---|---|---|---|---|---|
| `E_7 + E_7*` in `R^7` | `4 < p < 6` | 63 + 28 | `(1 + 32*2^(-p))/63` | `(1 + 27*3^(-p))/28` | `(3/7)*3^(-p/2)` |
| icosahedron + dodecahedron in `R^3` | `6 < p < 8` | 6 + 10 | `(1 + 5*5^(-p/2))/6` | `(1 + 6*3^(-p) + 3*(sqrt(5)/3)^p)/10` | `(alpha^p + beta^p)/2` |
| `E_6 + E_6*` in `R^6` | `4 < p < 6` | 36 + 27 | `(1 + 20*2^(-p))/36` | `(1 + 16*4^(-p) + 10*2^(-p))/27` | `(4/9)*(3/8)^(p/2)` |

Here `alpha^2 = (5 + 2 sqrt(5))/15` and `beta^2 = (5 - 2 sqrt(5))/15`.

* **Uniqueness.** The minimizer is unique as a Borel probability measure on real projective space, up to orthogonal
  transformations. On the sphere it is not unique, because the mass of a line can be split between `x` and `-x`.
* **Open intervals.** The theorems hold for every real `p` in the open intervals. At `p = 4, 6, 8` all projective
  designs of sufficient strength have the same least energy.
* **Relation to the literature.** The three configurations are among the ten in Table 1 of Bilyk, Glazyrin, Matzke,
  Park and Vlasiuk, *Optimal measures for p-frame energies on spheres*, Rev. Mat. Iberoam. 38 (2022), no. 4,
  1129-1160 ([arXiv:1908.00885](https://arxiv.org/abs/1908.00885)) whose optimality was not proved there. The other
  seven remain open: `R^3` with 11 lines, `R^4` with 11 and 24, `R^5` with 16 and 41, `R^6` with 22, `R^8` with 36.

## How the results are verified

| Tier | Statement | Exponents | Where |
|---|---|---|---|
| Lean 4 | least energy and its attainment | `p = 5`, `p = 7`, `p = 5` | `pframe-energy`, `pframe-r3-p7` |
| interval arithmetic with outward rounding | lower bound `I_p(mu) >= E(p)` | all `p` in the open intervals | `pframe-intervals` |
| proofs in the paper, with exact algebra | formulas, uniqueness | all `p` in the open intervals | this paper, `src/exact_configurations.py` |

The theorems for whole intervals are not formalized in Lean, and uniqueness is not formalized. They depend on the
interval computation, whose assumptions are listed in Section 3.9 of the paper. There is no second, independently
written implementation of the interval computation.

| Repository | Content |
|---|---|
| [pframe-energy](https://github.com/HABAI182/pframe-energy) | this repository: Lean proofs for `E_7 + E_7*` and `E_6 + E_6*` at `p = 5`, paper |
| [pframe-r3-p7](https://github.com/HABAI182/pframe-r3-p7) | Lean proof for the icosahedron and the dodecahedron at `p = 7` |
| [pframe-intervals](https://github.com/HABAI182/pframe-intervals) | interval verification for `(4,6)`, `(6,8)` and `(4,6)` |

### Lean 4

| Theorem | Constant |
|---|---|
| `PFrameEnergy.e7_p5_isLeast` | `(36 + 16 sqrt(3))/2079 = 0.0306458936...` |
| `PFrameEnergy.E6Dim6P5.e6_p5_isLeast` | `(7661 + 2538 sqrt(6))/326628 = 0.0424881056...` |
| `PFrameR3P7.r3_p7_isLeast` | an element of `Q(alpha)`, `0.1248671437...` |

The modules `PFrameEnergy.Export` and `PFrameR3P7.Export` write the minimizing measures as explicit sums of point
masses.

| Part | Lean files | Lines | Shards |
|---|---|---|---|
| `E_7 + E_7*` | 72 | 12,936 | 48 |
| `E_6 + E_6*` | 69 | 23,901 | 48 |
| `PFrameEnergy.Export` | 1 | 45 | 0 |
| icosahedron + dodecahedron | 87 | 21,396 | 40 |
| `PFrameR3P7.Export` | 1 | 39 | 0 |
| total | 230 | 58,317 | 136 |

`PFrameEnergy` has 142 files with 36,882 lines, and `PFrameR3P7` has 88 files with 21,435 lines (136 certificate
shard modules in total). The toolchain is `leanprover/lean4:v4.36.0` with Mathlib `v4.36.0`. The libraries contain
no `sorry` and no `native_decide`. Verbatim `#print axioms` output (confirming only `propext`, `Classical.choice`
and `Quot.sound` across all 13 main and export theorems) and standalone `leanchecker` replay output for all five
top-level theorem and export modules are recorded in `workspace/axioms_and_checker.txt`.

SHA-256 digests of the files with the definitions and constants:

```
6be4c371c48dfb47058482c63f56a33e942df150a325472b40180df896d1eae8  PFrameEnergy/Statement.lean
c0fab8cad052b985534243d8359d685ffc93ea1f9bd8a9e7a65f6cde01362b59  PFrameEnergy/E6Dim6P5/Statement.lean
120cba3b0ccd561a0510f29417919f89293d20210ef1cc7a248e6d81a65ffd19  PFrameR3P7/Statement.lean
```

### Interval verification

| | `E_7 + E_7*` | `R^3` | `E_6 + E_6*` |
|---|---|---|---|
| cells in `p` | 18 | 16 | 20 |
| lower bound for the eigenvalues of the reduced blocks | 4.205e-05 | 3.146e-06 | 1.032e-06 |
| boxes | 3,520,458 | 5,682,510 | 26,968,930 |
| unresolved boxes | 0 | 0 | 0 |
| damaged certificates rejected | 279/279 | 256/256 | 412/412 |
| undamaged certificates accepted | 3/3 | 3/3 | 20/20 |

In total there are 36,171,898 boxes; 947/947 damaged certificates were rejected and 26/26 undamaged ones accepted.

SHA-256 digests of the source files in `src/` of `pframe-intervals`:

```
773cece9bfdaa713627b635482279a9ab07e1d333ca9c10887cdeae70ab53ba1  pfcore.py
4a066990f96d78588310a32993ed62293a9bad62bd16f255b0fdd071401a95f3  pfcert.py
48f569713b1093fe9cab27e9746615910912e7a8062b37ff76d2657aa13aa655  exact_checks.py
b5228c5a04c1e3299e958b0e771039ee4271528b877fa55f005b5b1366dbc4b6  make_baseline.py
a4fa3f7f43099613fb51af1e602ff4a12e5199c2e36534df692f350661474ce4  build_cells.py
60a514e778be56d1f5475b2079c71b3c2e286c9aff70026b8b3189fa85fd5d34  export_bb.py
c3f10a13ac9dd81350bb2cc085edf25d743caad3e1c20acc055689ea433ab567  verify_core.py
97c0dec500f3c7d82f37327dd695e9932e3d500201da38d88c66c3dc717dcc21  bb/main.rs
feff0671e091e8bc808b824ff3d3287d52ef7fa41e3a18fd58e4a01f0911d2f0  bb/bb.exe
```

## Reproduction

**Lean.** Run in this repository. The certificate modules need a large amount of memory, so the number of parallel
jobs may have to be limited.

```
lake exe cache get
lake build PFrameEnergy PFrameEnergy.E6Dim6P5 PFrameEnergy.Export
lake env leanchecker PFrameEnergy.Main
```

For the third case run `lake build PFrameR3P7 PFrameR3P7.Export` in `pframe-r3-p7`.

**Interval verification.** Run in `pframe-intervals`, with Python 3.14, `mpmath` 1.3.0, `numpy`, `sympy` and
rustc 1.98.1:

```
cd src/bb && rustc --edition 2021 -C opt-level=3 -C target-cpu=native -o bb.exe main.rs && cd ../..
python src/verify_e7_interval_4_6.py
python src/verify_r3_interval_6_8.py
python src/verify_e6_interval_4_6.py
python src/negative_controls.py E7 R3 E6
```

A new build of `bb.exe` on another machine will in general have a different digest; the source file `bb/main.rs` is
the reference. The programs use many processes. Their input, the files
`workspace/*_baseline.json` and `workspace/*_cells.json`, is part of that repository; the numerical optimization which
produced it is not included and is not needed for the verification. The results are stored in `workspace/*_verified.json`,
`workspace/*_block_margins.json`, `workspace/negative_controls.json` and `workspace/e6_negative_controls.json`.

**Exact computations and consistency of the paper.** These two programs use only the Python standard library and one
process, and take less than a minute:

```
python src/exact_configurations.py
python src/check_pframe_paper.py
```

The first one recomputes the inner products, contact triples and constants of the three configurations and the
enumeration in `R^3` used for uniqueness. The second one compares the numbers, names and digests in the paper and in
this file with the three repositories, which it expects in the neighbouring directories `../pframe_r3_p7` and
`../pframe_intervals` (options `--r3` and `--intervals`). It also checks that deliberately damaged copies of the
texts are rejected.

**Paper.** `tectonic -X compile paper/pframe_energy.tex`, or any recent LaTeX distribution.

## License

MIT, see `LICENSE`. To cite this work, see `CITATION.cff`.
