You are an expert Lean 4 (v4.36.0) and Mathlib mathematician and computational certification engineer working in `D:\AutoMath\pframe_energy`.
Use 100% pure English in all code, comments, files, and output.

## Context & Mission (Step 2): Finalize Exact Verification Report + Launch Unconditional Lean 4 Formalization of Open Rows of the 2019 BGMPV $p$-Frame Energy Conjecture Table

In Step 1, you ALREADY produced and verified (`workspace/phase3_verified.json`, `all_verified: true`, 0 failures, 12/12 negative controls rejected!) exact algebraic 3-point PSD certificates for THREE genuinely open rows of the 2019 Bilyk–Glazyrin–Matzke–Park–Vlasiuk conjecture table:
1. **`m7_p5` ($\mathbb{R}^7$, $E_7 + E_7^*$ root/weight system, 91 lines, $p = 5$)**: algebraic field $\mathbb{Q}(\sqrt{3})$, cert size 108 KB, ONLY 2,733 B&B splits, verified in 38.5s!
2. **`m6_p5` ($\mathbb{R}^6$, $E_6 + E_6^*$, 63 lines, $p = 5$)**: algebraic field $\mathbb{Q}(\sqrt{6})$, cert size 88.8 KB, ONLY 3,317 B&B splits, verified in 60.6s!
3. **`m3_p7` ($\mathbb{R}^3$, icosahedron + dodecahedron, 16 lines, $p = 7$)**: algebraic field $\mathbb{Q}(\alpha)$ ($45\alpha^4 - 30\alpha^2 + 1 = 0$), cert size 1.03 MB, 4,405 B&B splits, verified in 74.9s!

## Two-Part Sprint Objectives

### Part A (Quick, ~5 min): Write `workspace/report.md`
Write a concise, rigorous, self-contained technical report `workspace/report.md` summarizing Step 1's verified results (`phase1_baseline.json`, `phase2_exactness.json`, `phase3_verified.json`), including exact algebraic target energies $E^*$, exact weights on both orbits, algebraic fields, block dimensions/ranks/min pivots, contact-point counts, B&B split counts, and all 12/12 negative control outcomes.

### Part B (Main Thrust): Complete Unconditional Lean 4 Formalization of `m7_p5` ($E_7 + E_7^*$ in $\mathbb{R}^7$ at $p = 5$) — and if time permits, `m6_p5` ($E_6 + E_6^*$ in $\mathbb{R}^6$ at $p = 5$)!

Notice why `m7_p5` is an DREAM Lean 4 target:
- The energy is $E_5(\mu) = \iint_{S^6 \times S^6} |\langle x, y \rangle|^5 \, d\mu(x)\,d\mu(y)$ — PURE POLYNOMIAL on each sign sector (NO `arccos`, NO transcendental functions at all!!).
- The algebraic field is simply $\mathbb{Q}(\sqrt{3})$!
- The 3-point PSD kernel has ONLY 7 blocks ($K = 6$, degree $d = 8$, i.e. $9 \times 9$ symmetric matrices over $\mathbb{Q}(\sqrt{3})$), and the global interval B&B tree has ONLY ~2,733 splits (~20,000 leaves — HALF the size of `fejes_toth`, and polynomial evaluation is 10x faster than `arccos`!).

#### Lean 4 Setup & Architecture
1. Reuse the local Lean `v4.36.0` + Mathlib `v4.36.0` setup (check `lakefile.toml` and `lean-toolchain` already prepared in this directory; NEVER run `lake update` or touch `D:\AutoMath\fejes_toth`!).
2. Build a clean, modular Lean 4 library `PFrameEnergy/`:
   - `PFrameEnergy/Statement.lean`: Clean, faithful, minimal statement of the $p$-frame energy integral lower bound on $S^{m-1}$ (`Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1`):
     - `pFrameEnergy (m : ℕ) (p : ℝ) (μ : ProbabilityMeasure (Sp m)) : ℝ`
     - Exact rational/algebraic constant `E7_p5_bound : ℝ` (exact closed form in $\mathbb{Q}(\sqrt{3})$!)
     - Exact explicit 91-line attaining measure `E7_p5_measure : ProbabilityMeasure (Sp 7)` proving the bound is **TIGHT** (attained with equality!)
     - Target theorem: `theorem e7_p5_lower_bound (μ : ProbabilityMeasure (Sp 7)) : E7_p5_bound ≤ pFrameEnergy 7 5 μ` (and tightness `theorem e7_p5_attained : pFrameEnergy 7 5 E7_p5_measure = E7_p5_bound`)!
   - `PFrameEnergy/Gegenbauer.lean` / `PSD.lean`: Exact $O(7)$-invariant 3-point PSD kernel from the 7 exact blocks over $\mathbb{Q}(\sqrt{3})$, proved PSD via exact $LDL^T$ / rational Cholesky certificates (with strictly positive pivots!).
   - `PFrameEnergy/PolySlack.lean`: Exact polynomial identity reducing the 3-point slack on $S^6 \times S^6 \times S^6$ to the 3-variable polynomial inequality on $(u, v, w) \in [0, 1]^3$ (using exact Gram nonnegativity $1 + 2 s u v w - u^2 - v^2 - w^2 \ge 0$!).
   - `PFrameEnergy/IntervalCert.lean` + `PFrameEnergy/Certs/Shard*.lean`: Pure integer interval arithmetic (`decide +kernel` shards — batch at most 4 shards per `lake build` to stay strictly under 32 GB RAM!) + exact local Hessian/Taylor contact certificates proving global nonnegativity of the slack!
   - `PFrameEnergy/Main.lean` + `PFrameEnergy.lean`: Unconditional assembly of `e7_p5_lower_bound` and `e7_p5_attained` (and if `m7_p5` finishes cleanly with time to spare, add `m6_p5` $E_6 + E_6^*$ in $\mathbb{R}^6$ at $p = 5$ in `PFrameEnergy/E6Dim6P5/`!).

## Hard Zero-Trust Hygiene Rules (Non-Negotiable)
- ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`.
- ONLY standard Lean axioms `[propext, Classical.choice, Quot.sound]` verified via `#print axioms`.
- RAM SAFETY: We have 30 CPU cores and 32 GB RAM (and sibling Lean processes may run in other directories!). NEVER launch >4 `decide +kernel` shards in one `lake build`; compile shards in small batches of 2–4!
- Run `lake build PFrameEnergy` (exit 0, 0 warnings) and `lake env leanchecker` one module per process on all modules with declarations.
- Record progress and final status in `workspace/step2_lean_report.md` and `workspace/step2_lean_verdict.json`.
