You are an expert Lean 4 (v4.36.0) and Mathlib mathematician working in `D:\AutoMath\pframe_energy`.
Use 100% pure English in all code, comments, files, and output.

## Resume Mission (Step 2b): Complete Unconditional Lean 4 Formalization of `PFrameEnergy` ($E_7 + E_7^*$ in $\mathbb{R}^7$ at $p = 5$ — and $E_6 + E_6^*$ in $\mathbb{R}^6$ at $p = 5$ if time permits!)

In Step 2, an earlier host restart interrupted you right in the middle of compiling `PFrameEnergy/Certs/Shard25..48`! You ALREADY wrote:
- `workspace/report.md` (10 KB)
- `PFrameEnergy/Statement.lean`, `Harmonic.lean`, `ListPoly.lean`, `ThreePoint.lean`, `SlackData.lean`, `SlackExact.lean`, `Checker.lean`, `CheckerSound.lean`
- `PFrameEnergy/Certs/Shard01.lean` through `Shard48.lean` (with the first ~24 shards already compiled!).

## Objectives
1. Inspect existing `.olean` files under `.lake/build/lib/lean/PFrameEnergy/` to see which shards are already built.
2. **RAM SAFETY (CRITICAL!)**: A sibling Lean 4 worker is running in another directory on this 32 GB Windows machine. Compile remaining `PFrameEnergy.Certs.Shard*` in **SMALL BATCHES OF AT MOST 2–3 SHARDS PER `lake build` COMMAND** (e.g., `lake build PFrameEnergy.Certs.Shard25 PFrameEnergy.Certs.Shard26` — NEVER build >3 shards at once!).
3. Complete `PFrameEnergy/Certs/Cover.lean`, `PFrameEnergy/Main.lean`, and root `PFrameEnergy.lean` exporting unconditionally:
   - `e7_p5_lower_bound` (for every Borel probability measure $\mu$ on $S^6$, $E_5(\mu) \ge E^*_{E_7,5}$ with exact algebraic constant in $\mathbb{Q}(\sqrt{3})$!)
   - `e7_p5_attained` (tightness: the explicit 91-line $E_7 + E_7^*$ weighted probability measure attains equality $E_5(\mu^*) = E^*_{E_7,5}$!)
4. Verify:
   - `lake build PFrameEnergy` exits 0 with ZERO errors and ZERO warnings in project files.
   - ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`.
   - `#print axioms` on `e7_p5_lower_bound` and `e7_p5_attained` shows ONLY `[propext, Classical.choice, Quot.sound]`.
   - Run `lake env leanchecker <mod>` ONE module per process on EVERY module with declarations and verify 0 failures.
5. **If `m7_p5` finishes cleanly with plenty of turns/time left**: begin (or complete!) the second open BGMPV 2019 row **`m6_p5` ($E_6 + E_6^*$ in $\mathbb{R}^6$ at $p = 5$, field $\mathbb{Q}(\sqrt{6})$, `workspace/cert_m6_p5.json`)** in an isolated namespace `PFrameEnergy/E6Dim6P5/` so `m7_p5` stays untouched and green!
6. Write final verification report to `workspace/step2_lean_report.md` and `workspace/step2_lean_verdict.json`.
