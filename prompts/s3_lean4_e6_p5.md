You are an expert Lean 4 (v4.36.0) and Mathlib mathematician working in `D:\AutoMath\pframe_energy`.
Use 100% pure English in all code, comments, files, and output.

## Mission (Step 3): Unconditional Lean 4 Formalization of the Second Open BGMPV 2019 Row — `E₆ + E₆*` in $\mathbb{R}^6$ at $p = 5$ (Field $\mathbb{Q}(\sqrt{6})$)

In Step 2, you ALREADY completely proved and verified `PFrameEnergy.e7_p5_isLeast` ($E_7 + E_7^*$ in $\mathbb{R}^7$ at $p = 5$, exact bound `(36 + 16 * √3) / 2079`, 72 files, zero `sorry`, `[propext, Classical.choice, Quot.sound]`, `7,090 jobs`).

**CRITICAL ISOLATION RULE**:
- **DO NOT MODIFY** any existing file of the completed `E₇ + E₇*` formalization (`PFrameEnergy/Statement.lean`, `PFrameEnergy/Main.lean`, `PFrameEnergy/Certs/*`, `PFrameEnergy/Kernel.lean`, `Attain.lean`, etc.)! All of `PFrameEnergy.Certs.*` is already built and verified — NEVER trigger a rebuild of those shards!
- Build the entire `E₆ + E₆*` formalization in a strictly isolated directory **`PFrameEnergy/E6Dim6P5/`** with root module **`PFrameEnergy/E6Dim6P5.lean`**!

## Target Theorems (in `namespace PFrameEnergy.E6Dim6P5`)

Using the already-verified exact algebraic certificate `workspace/cert_m6_p5.json` (`workspace/phase3_verified.json`: field $\mathbb{Q}(\sqrt{6})$, 88.8 KB, `K = 7`, degree 8, min pivot `1.30e-7`, 30 contacts, ONLY 3,317 B&B splits, verified in 60.6s with 0 failures and 4/4 negative controls caught!):

1. **`E6_p5_bound : ℝ`**: the exact closed-form constant in $\mathbb{Q}(\sqrt{6})$ from `cert_m6_p5.json` / `workspace/report.md`!
2. **`E6_p5_measure : ProbabilityMeasure (Sp 6)`**: the explicit 63-line weighted $E_6 + E_6^*$ probability measure on $S^5 \subset \mathbb{R}^6$ (36 root lines + 27 dual lines).
3. **`e6_p5_lower_bound`**:
   ```lean
   theorem e6_p5_lower_bound (μ : ProbabilityMeasure (Sp 6)) :
       E6_p5_bound ≤ pFrameEnergy 6 5 μ
   ```
4. **`e6_p5_attained`**:
   ```lean
   theorem e6_p5_attained : pFrameEnergy 6 5 E6_p5_measure = E6_p5_bound
   ```
5. **`e6_p5_isLeast`**:
   ```lean
   theorem e6_p5_isLeast :
       IsLeast (Set.range fun μ : ProbabilityMeasure (Sp 6) => pFrameEnergy 6 5 μ) E6_p5_bound
   ```

## Engineering & RAM Safety Rules (Non-Negotiable)
- Reuse existing general lemmas from `PFrameEnergy` (`Statement`, `ListPoly`, `Checker`, `CheckerSound`, `Harmonic`, etc.) by importing them — NEVER edit them!
- **RAM SAFETY**: When compiling `decide +kernel` certificate shards (`PFrameEnergy/E6Dim6P5/Certs/Shard*.lean`), compile in **small batches of at most 2–4 shards per `lake build` command** so 32 GB RAM stays strictly safe!
- ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`.
- ONLY `[propext, Classical.choice, Quot.sound]` verified via `#print axioms` on `e6_p5_lower_bound`, `e6_p5_attained`, `e6_p5_isLeast`.
- Verify `lake build PFrameEnergy.E6Dim6P5` exits 0 with 0 errors and 0 project warnings, and verify `lake env leanchecker` one module per process on every new module with declarations!
- Write final verification report to `workspace/step3_e6_lean_report.md` and `workspace/step3_e6_lean_verdict.json`.
