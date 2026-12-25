module

public import PFrameEnergy.Finite
public import PFrameEnergy.E6Dim6P5.Statement

/-!
# The `E₆ + E₆*` configuration of 63 lines and its energy

The lattice `E₆` has determinant `3`, so it has no integral coordinates in `ℝ⁶`.  An integer vector
`v` represents the point `(v₀, v₁, v₂, v₃, v₄, √3 v₅)`, whose inner products are given by the form
`diag (1, 1, 1, 1, 1, 3)`.  The 36 root lines have squared norm `8` and the 27 lines of minimal
vectors of the dual lattice have squared norm `48`.
-/

@[expose] public section

open MeasureTheory

namespace PFrameEnergy.E6Dim6P5

/-- the 36 lines spanned by the roots of `E₆` -/
def e6Root : Fin 36 → Fin 6 → ℤ :=
  ![![2, 2, 0, 0, 0, 0], ![2, -2, 0, 0, 0, 0], ![2, 0, 2, 0, 0, 0], ![2, 0, -2, 0, 0, 0],
    ![2, 0, 0, 2, 0, 0], ![2, 0, 0, -2, 0, 0], ![2, 0, 0, 0, 2, 0], ![2, 0, 0, 0, -2, 0],
    ![0, 2, 2, 0, 0, 0], ![0, 2, -2, 0, 0, 0], ![0, 2, 0, 2, 0, 0], ![0, 2, 0, -2, 0, 0],
    ![0, 2, 0, 0, 2, 0], ![0, 2, 0, 0, -2, 0], ![0, 0, 2, 2, 0, 0], ![0, 0, 2, -2, 0, 0],
    ![0, 0, 2, 0, 2, 0], ![0, 0, 2, 0, -2, 0], ![0, 0, 0, 2, 2, 0], ![0, 0, 0, 2, -2, 0],
    ![1, 1, 1, 1, 1, 1], ![1, 1, 1, -1, -1, 1], ![1, 1, -1, 1, -1, 1], ![1, 1, -1, -1, 1, 1],
    ![1, -1, 1, 1, -1, 1], ![1, -1, 1, -1, 1, 1], ![1, -1, -1, 1, 1, 1], ![1, -1, -1, -1, -1, 1],
    ![-1, 1, 1, 1, -1, 1], ![-1, 1, 1, -1, 1, 1], ![-1, 1, -1, 1, 1, 1], ![-1, 1, -1, -1, -1, 1],
    ![-1, -1, 1, 1, 1, 1], ![-1, -1, 1, -1, -1, 1], ![-1, -1, -1, 1, -1, 1],
    ![-1, -1, -1, -1, 1, 1]]

/-- the 27 lines spanned by the minimal vectors of the dual lattice `E₆*` -/
def e6Dual : Fin 27 → Fin 6 → ℤ :=
  ![![0, 0, 0, 0, 0, 4], ![6, 0, 0, 0, 0, -2], ![-6, 0, 0, 0, 0, -2], ![0, 6, 0, 0, 0, -2],
    ![0, -6, 0, 0, 0, -2], ![0, 0, 6, 0, 0, -2], ![0, 0, -6, 0, 0, -2], ![0, 0, 0, 6, 0, -2],
    ![0, 0, 0, -6, 0, -2], ![0, 0, 0, 0, 6, -2], ![0, 0, 0, 0, -6, -2], ![3, 3, 3, 3, -3, 1],
    ![3, 3, 3, -3, 3, 1], ![3, 3, -3, 3, 3, 1], ![3, 3, -3, -3, -3, 1], ![3, -3, 3, 3, 3, 1],
    ![3, -3, 3, -3, -3, 1], ![3, -3, -3, 3, -3, 1], ![3, -3, -3, -3, 3, 1], ![-3, 3, 3, 3, 3, 1],
    ![-3, 3, 3, -3, -3, 1], ![-3, 3, -3, 3, -3, 1], ![-3, 3, -3, -3, 3, 1],
    ![-3, -3, 3, 3, -3, 1], ![-3, -3, 3, -3, 3, 1], ![-3, -3, -3, 3, 3, 1],
    ![-3, -3, -3, -3, -3, 1]]

/-- the integral quadratic form `diag (1, 1, 1, 1, 1, 3)` -/
def form (v w : Fin 6 → ℤ) : ℤ := ∑ k, (![1, 1, 1, 1, 1, 3] : Fin 6 → ℤ) k * (v k * w k)

theorem e6Root_sq : ∀ i, form (e6Root i) (e6Root i) = (8 : ℕ) := by decide +kernel
theorem e6Dual_sq : ∀ i, form (e6Dual i) (e6Dual i) = (48 : ℕ) := by decide +kernel

/-- the 63 lines are pairwise distinct: no two of the unit vectors are parallel -/
theorem e6_lines_distinct :
    (∀ i j, i ≠ j → |form (e6Root i) (e6Root j)| ≤ 4)
    ∧ (∀ i j, |form (e6Root i) (e6Dual j)| ≤ 12)
    ∧ (∀ i j, i ≠ j → |form (e6Dual i) (e6Dual j)| ≤ 24) := by
  decide +kernel

theorem e6_sum_rr : ∑ i, ∑ j, |form (e6Root i) (e6Root j)| ^ 5 = 1916928 := by decide +kernel
theorem e6_sum_rd : ∑ i, ∑ j, |form (e6Root i) (e6Dual j)| ^ 5 = 107495424 := by decide +kernel
theorem e6_sum_dd : ∑ i, ∑ j, |form (e6Dual i) (e6Dual j)| ^ 5 = 9137111040 := by decide +kernel

/-! ### Points with coordinates in the form `diag (1, 1, 1, 1, 1, 3)` -/

/-- the vector `(v₀, v₁, v₂, v₃, v₄, √3 v₅)` -/
noncomputable def embed (v : Fin 6 → ℤ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 fun k => (![1, 1, 1, 1, 1, √3] : Fin 6 → ℝ) k * v k

theorem inner_embed (v w : Fin 6 → ℤ) : inner ℝ (embed v) (embed w) = (form v w : ℝ) := by
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [embed, form, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_six,
    Matrix.cons_val]
  push_cast
  linear_combination ((v 5 : ℝ) * w 5) * hs

/-- the unit vector on the line of an integer vector of squared norm `N` -/
noncomputable def formPoint (N : ℕ) (hN : 0 < N) (v : Fin 6 → ℤ) (h : form v v = N) : Sp 6 :=
  ⟨(1 / √(N : ℝ)) • embed v, by
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h1 : ‖embed v‖ = √(N : ℝ) := by
      rw [norm_eq_sqrt_real_inner, inner_embed, h, Int.cast_natCast]
    rw [mem_sphere_zero_iff_norm, norm_smul, h1, Real.norm_eq_abs, abs_of_pos (by positivity),
      one_div, inv_mul_cancel₀ (Real.sqrt_pos.2 hN').ne']⟩

theorem inner_formPoint {N M : ℕ} {hN : 0 < N} {hM : 0 < M} {v w : Fin 6 → ℤ}
    {h : form v v = N} {h' : form w w = M} :
    inner ℝ (formPoint N hN v h : EuclideanSpace ℝ (Fin 6)) (formPoint M hM w h')
      = 1 / (√(N : ℝ) * √(M : ℝ)) * (form v w : ℝ) := by
  simp only [formPoint, real_inner_smul_left, real_inner_smul_right, inner_embed]
  ring

/-- contribution of a pair of orbits to the energy -/
theorem form_block {N M a b : ℕ} {hN : 0 < N} {hM : 0 < M} {v : Fin a → Fin 6 → ℤ}
    {w : Fin b → Fin 6 → ℤ} {h : ∀ i, form (v i) (v i) = N} {h' : ∀ i, form (w i) (w i) = M}
    {c s p q : ℝ} (hc : 1 / (√(N : ℝ) * √(M : ℝ)) = c) (hc0 : 0 ≤ c)
    (hs : ∑ i, ∑ j, |(form (v i) (w j) : ℝ)| ^ 5 = s) :
    ∑ i, ∑ j, p * (q * |inner ℝ (formPoint N hN (v i) (h i) : EuclideanSpace ℝ (Fin 6))
      (formPoint M hM (w j) (h' j))| ^ 5) = p * q * c ^ 5 * s := by
  rw [← hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_formPoint, hc, abs_mul, abs_of_nonneg hc0]
  ring

/-- the same with the orbits exchanged -/
theorem form_block' {N M a b : ℕ} {hN : 0 < N} {hM : 0 < M} {v : Fin a → Fin 6 → ℤ}
    {w : Fin b → Fin 6 → ℤ} {h : ∀ i, form (v i) (v i) = N} {h' : ∀ i, form (w i) (w i) = M}
    {c s p q : ℝ} (hc : 1 / (√(N : ℝ) * √(M : ℝ)) = c) (hc0 : 0 ≤ c)
    (hs : ∑ i, ∑ j, |(form (v i) (w j) : ℝ)| ^ 5 = s) :
    ∑ j, ∑ i, q * (p * |inner ℝ (formPoint M hM (w j) (h' j) : EuclideanSpace ℝ (Fin 6))
      (formPoint N hN (v i) (h i))| ^ 5) = p * q * c ^ 5 * s := by
  rw [← form_block (hN := hN) (hM := hM) (h := h) (h' := h') hc hc0 hs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm]; ring

/-! ### The measure -/

/-- the 63 unit vectors -/
noncomputable def e6Point : Fin 36 ⊕ Fin 27 → Sp 6 :=
  Sum.elim (fun i => formPoint 8 (by norm_num) (e6Root i) (e6Root_sq i))
    (fun j => formPoint 48 (by norm_num) (e6Dual j) (e6Dual_sq j))

/-- the weight of each root line and of each dual line -/
noncomputable def e6Weight : Fin 36 ⊕ Fin 27 → ℝ :=
  Sum.elim (fun _ => (5107 + 189 * √6) / 9073 / 36) (fun _ => (3966 - 189 * √6) / 9073 / 27)

theorem sqrt6_lt : √6 < 3 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem e6Weight_pos : ∀ i, 0 < e6Weight i := by
  have h := sqrt6_lt
  have h0 := Real.sqrt_nonneg 6
  rintro (i | j)
  · simp only [e6Weight, Sum.elim_inl]; positivity
  · simp only [e6Weight, Sum.elim_inr]
    exact div_pos (div_pos (by linarith) (by norm_num)) (by norm_num)

theorem e6Weight_sum : ∑ i, e6Weight i = 1 := by
  simp only [Fintype.sum_sum_type, e6Weight, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- the weighted measure on the 63 lines of `E₆ + E₆*` -/
noncomputable def E6_p5_measure : ProbabilityMeasure (Sp 6) :=
  atomicMeasure e6Weight (fun i => (e6Weight_pos i).le) e6Weight_sum e6Point

theorem e6_energy : pFrameEnergy 6 5 E6_p5_measure = E6_p5_bound := by
  have hs : √6 * √6 = 6 := Real.mul_self_sqrt (by norm_num)
  have rr := congrArg (Int.cast (R := ℝ)) e6_sum_rr
  have rd := congrArg (Int.cast (R := ℝ)) e6_sum_rd
  have dd := congrArg (Int.cast (R := ℝ)) e6_sum_dd
  push_cast at rr rd dd
  have c1 : 1 / (√((8 : ℕ) : ℝ) * √((8 : ℕ) : ℝ)) = 1 / 8 := by
    rw [Real.mul_self_sqrt (by positivity)]; norm_num
  have c2 : 1 / (√((8 : ℕ) : ℝ) * √((48 : ℕ) : ℝ)) = √6 / 48 := by
    have h6 : √6 ≠ 0 := by positivity
    have : √((8 : ℕ) : ℝ) * √((48 : ℕ) : ℝ) = 8 * √6 := by
      rw [← Real.sqrt_mul (by positivity),
        show ((8 : ℕ) : ℝ) * ((48 : ℕ) : ℝ) = 8 ^ 2 * 6 by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [this]; field_simp; linarith
  have c3 : 1 / (√((48 : ℕ) : ℝ) * √((48 : ℕ) : ℝ)) = 1 / 48 := by
    rw [Real.mul_self_sqrt (by positivity)]; norm_num
  have h5 : (√6 / 48) ^ 5 = √6 * 36 / 48 ^ 5 := by
    linear_combination (√6 / 48 ^ 5 * (√6 * √6 + 6)) * hs
  rw [E6_p5_measure, energy_atomic]
  simp only [Fintype.sum_sum_type, e6Weight, e6Point, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_add_distrib]
  rw [form_block c1 (by norm_num) rr, form_block c2 (by positivity) rd,
    form_block' c2 (by positivity) rd, form_block c3 (by norm_num) dd, h5]
  unfold E6_p5_bound
  linear_combination (-215649 / 5268437056 - 35721 / 2634218528 * √6) * hs

end PFrameEnergy.E6Dim6P5
