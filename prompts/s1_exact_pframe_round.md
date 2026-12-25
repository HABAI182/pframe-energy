You are an expert computational mathematician and algebraic/SDP certification engineer working in `D:\AutoMath\pframe_energy`.
Use 100% pure English in all code, comments, files, and output.

## Context & Mission: Exact Algebraic Rounding + Rigorous Certification Feasibility Test for Open $p$-Frame Energy Conjectures (2019 Bilyk–Glazyrin–Matzke–Park–Vlasiuk Table)

Our Duet Phase-0 exploration (`phase0/`) just discovered an extraordinary signal on three genuinely open rows of the 2019 $p$-frame energy conjecture table (for the energy $E_p(\mu) = \iint_{S^{m-1} \times S^{m-1}} |\langle x, y \rangle|^p \, d\mu(x)\,d\mu(y)$):

1. **Case A ($\mathbb{R}^3$, icosahedron + dodecahedron, 16 lines, $p = 7$)**:
   - Floating-point 3-point $O(3)$-invariant PSD kernel (`phase0/sol_3_7.0_6_8.npy`) achieved **gap `3.8e-8`** (vs 2-point LP gap `2.7e-5`) with just **7 blocks of $7 \times 7$**!
   - Target minimizer: icosahedron (6 lines, weight $w_I$) + dodecahedron (10 lines, weight $w_D$), exact weights in the degree-4 number field $\mathbb{Q}(\sqrt{(5+2\sqrt{5})/15})$ (containing $\sqrt{5}$).
   - Also check $p = 6.5, 7.5, 7.9$ (open row is $6 < p < 8$).
2. **Case B ($\mathbb{R}^7$, $E_7 + E_7^*$, 91 lines, $p = 5$)**:
   - Floating-point 3-point $O(7)$-invariant PSD kernel (`phase0/sol_7_5.0_6_8.npy`) achieved **gap `6.8e-7`** (vs 2-point LP gap `4.2e-5`)!
   - Crucially, $E_7 + E_7^*$ has **MUCH SIMPLER** inner products (check exact algebraic field of inner products and weights in `phase0/cfg.py`!). Also check $p = 4.5, 5.5$.
3. **Case C ($\mathbb{R}^6$, $E_6 + E_6^*$, 63 lines, $p = 5$)**:
   - Floating-point 3-point $O(6)$-invariant PSD kernel (`phase0/sol_6_5.0_6_8.npy`) achieved **gap `8.3e-7`** (vs 2-point LP gap `8.6e-5`)!

## Crucial Scientific Question (Stop-or-Go Gate)

Before investing in a full Lean 4 formalization, we MUST answer with 100% mathematical rigor:
**Are these 3-point PSD bounds ACTUALLY EXACT (algebraically sharp with zero gap), or only close approximations (~$10^{-8}$)?**

Your mission is to test exact algebraic rounding AND rigorous interval-arithmetic global verification on **Case A ($m=3, p=7$)** and **Case B ($m=7, p=5$)** (and Case C $m=6, p=5$ if time permits):

### Phase 1: Inspect `phase0/` and Run Independent Reproduction
1. Read `phase0/README.txt`, `phase0/cfg.py`, `phase0/cont.py`, `phase0/verify.py`, `phase0/ranks.py`, `phase0/refine.py`.
2. Run `phase0/verify.py` on the saved `.npy` solutions (`m=3 p=7 K=6 d=8`, `m=7 p=5 K=6 d=8`, `m=6 p=5 K=6 d=8`) to reproduce the baseline gaps and inspect the exact numerical block ranks, eigenvalues, and active contact triples!

### Phase 2: Exact Structural Analysis of Active Constraints & Block Ranks
For **Case A ($m=3, p=7$)** AND **Case B ($m=7, p=5$)** (prioritize whichever has the cleanest algebraic field / lowest degree / smallest block size — test BOTH!):
1. Determine the **exact algebraic values** of:
   - The candidate measure weights ($w_1, w_2$) and exact target energy $E^*$ (using `sympy` / high-precision `mpmath` + PSLQ/exact linear system from the Euler–Lagrange equality of potentials on the two orbits!).
   - All distinct triple Gram invariants $(u, v, t)$ (or $(|x\cdot z|, |y\cdot z|, \cos\phi)$) realized by triples of lines in the candidate configuration.
2. Solve the **high-precision equality-constrained SDP** (using `cvxpy` / `clarabel` / `scipy` / custom interior-point or augmented Lagrangian in `mpmath` / `float64` -> Newton polish to 50+ decimal digits!) where:
   - Every Gram block $A_k \succeq 0$ has its nullspace forced by the exact equality conditions on the configuration (remember: for an exact sharp certificate, $\sum_{y,z} w_y w_z K_x(y,z) = 0$ for each $x$ in the support, so the vector $\sum_y w_y \phi_k(x,y)$ MUST lie in $\ker(A_k)$ for every $k$ and every orbit of $x$! Plus pointwise slack $= 0$ AND gradient $= 0$ at every active configuration triple!).
   - Check whether imposing the EXACT forced equality/zero-gradient constraints **still achieves gap $< 10^{-14}$ (and `< 10^{-30}` under high-precision refinement)**, OR whether an irreducible positive gap (e.g., $10^{-9}$) appears!
   - **CRITICAL STOP SIGNAL**: If imposing exact equality constraints yields a strictly positive irreducible gap (say $> 10^{-10}$ even as $K, d$ grow), document that rigorously as a **NO-GO** (approximate sharpness only)!

### Phase 3: Exact Rational / Algebraic Kernel Construction & Rigorous Interval Verification (IF Phase 2 Shows Exact Sharpness!)
For EVERY case that passes Phase 2 with exact sharpness ($< 10^{-14}$ gap under exact equality constraints):
1. Construct an **EXACT** certificate (all matrix entries in $\mathbb{Q}$ or the exact small algebraic number field $\mathbb{Q}(\alpha)$, with exact rational/algebraic $LDL^T$ / Cholesky witness proving $A_k \succeq 0$ strictly on the orthogonal complement of the exact nullspace!).
   - Note: For **Case B ($E_7 + E_7^*, p=5$)** or **Case C ($E_6 + E_6^*, p=5$)**, check if the weights and $E^*$ are **purely rational or quadratic** (that would make exact rational rounding over $\mathbb{Q}$ or $\mathbb{Q}(\sqrt{2}, \sqrt{3})$ dramatically simpler than $\mathbb{R}^3, p=7$!).
   - Also check whether **Case A ($m=3, p=7$)** can be rounded cleanly over $\mathbb{Q}(\sqrt{5}, \sqrt{15+6\sqrt{5}})$ or even whether an exact **rational** lower bound (or exact algebraic bound) works!
   - **BONUS**: Notice that for **$m=3, p=7$**, the three-variable inequality is on $(u, v, c) \in [0, 1] \times [0, 1] \times [-1, 1]$ (ONLY 3 scalar variables, and $|x\cdot y|^7$ is a degree-7 polynomial in $\langle x, y\rangle$ on each sign sector — NO `arccos` at all!!)!
   - Even better: check if the **3-variable polynomial/algebraic slack function** is literally a **SUM OF SQUARES (SOS)** or certifiable by a TINY interval branch-and-bound tree (say $< 5,000$ boxes!) with strict positive margin everywhere away from the exact contact triples (and positive-definite Hessian at every contact triple!).
2. Run an **independent rigorous interval-arithmetic verifier** (using `mpmath.iv` or pure integer/rational arithmetic) verifying:
   - Exact PSD of every block $A_k$ (exact Cholesky / $LDL^T$ with strictly positive pivots on the complement of the exact nullspace).
   - Exact vanishing of the slack at ALL configuration triples (algebraically $= 0$, not floating point!).
   - Rigorous global nonnegativity of the slack over the entire compact 3-variable domain $(u, v, c) \in [0,1]^2 \times [-1,1]$ (via interval B&B + local Taylor/Hessian certificates around the finitely many contact triples!).

### Deliverables
Save all scripts and results in `D:\AutoMath\pframe_energy\src\` and `D:\AutoMath\pframe_energy\workspace\`:
1. `workspace/phase1_baseline.json`: exact reproduced gaps, ranks, and contact-triple statistics for $m=3\,(p=7)$, $m=7\,(p=5)$, $m=6\,(p=5)$.
2. `workspace/phase2_exactness.json`: high-precision equality-constrained SDP test results answering conclusively whether each case is **EXACT** or **APPROXIMATE ONLY**.
3. If EXACT for at least one case:
   - Exact algebraic/rational certificate file(s) (`workspace/cert_*.json`)
   - Rigorous independent verification script (`src/verify_exact_cert.py`) and result (`workspace/phase3_verified.json`)
   - Complete engineering report (`workspace/report.md`) with exact box counts, algebraic field, certificate size, and Lean 4 formalization readiness!
4. If ALL tested cases fail exactness: write a crisp, indisputable `NO-GO` report in `workspace/report.md` with the exact irreducible lower bound on the gap.
