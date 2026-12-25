module

public import PFrameEnergy.Finite

/-!
# The `E₇ + E₇*` configuration of 91 lines and its energy

Coordinates come from the Fano plane with lines `{i, i + 1, i + 3}` modulo `7`.  The 63 roots (up to
sign) are `2 e_i` and the signed indicator vectors of the complements of the lines (squared norm 4);
the 28 minimal vectors of the dual (up to sign) are the signed indicator vectors of the lines
(squared norm 3).
-/

@[expose] public section

open MeasureTheory

namespace PFrameEnergy

/-- the 63 lines spanned by the roots of `E₇` -/
def e7Root : Fin 63 → Fin 7 → ℤ :=
  ![![2, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0],
    ![0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 2, 0],
    ![0, 0, 0, 0, 0, 0, 2], ![0, 0, 1, 0, 1, 1, 1], ![0, 0, 1, 0, 1, 1, -1],
    ![0, 0, 1, 0, 1, -1, 1], ![0, 0, 1, 0, 1, -1, -1], ![0, 0, 1, 0, -1, 1, 1],
    ![0, 0, 1, 0, -1, 1, -1], ![0, 0, 1, 0, -1, -1, 1], ![0, 0, 1, 0, -1, -1, -1],
    ![1, 0, 0, 1, 0, 1, 1], ![1, 0, 0, 1, 0, 1, -1], ![1, 0, 0, 1, 0, -1, 1],
    ![1, 0, 0, 1, 0, -1, -1], ![1, 0, 0, -1, 0, 1, 1], ![1, 0, 0, -1, 0, 1, -1],
    ![1, 0, 0, -1, 0, -1, 1], ![1, 0, 0, -1, 0, -1, -1], ![1, 1, 0, 0, 1, 0, 1],
    ![1, 1, 0, 0, 1, 0, -1], ![1, 1, 0, 0, -1, 0, 1], ![1, 1, 0, 0, -1, 0, -1],
    ![1, -1, 0, 0, 1, 0, 1], ![1, -1, 0, 0, 1, 0, -1], ![1, -1, 0, 0, -1, 0, 1],
    ![1, -1, 0, 0, -1, 0, -1], ![1, 1, 1, 0, 0, 1, 0], ![1, 1, 1, 0, 0, -1, 0],
    ![1, 1, -1, 0, 0, 1, 0], ![1, 1, -1, 0, 0, -1, 0], ![1, -1, 1, 0, 0, 1, 0],
    ![1, -1, 1, 0, 0, -1, 0], ![1, -1, -1, 0, 0, 1, 0], ![1, -1, -1, 0, 0, -1, 0],
    ![0, 1, 1, 1, 0, 0, 1], ![0, 1, 1, 1, 0, 0, -1], ![0, 1, 1, -1, 0, 0, 1],
    ![0, 1, 1, -1, 0, 0, -1], ![0, 1, -1, 1, 0, 0, 1], ![0, 1, -1, 1, 0, 0, -1],
    ![0, 1, -1, -1, 0, 0, 1], ![0, 1, -1, -1, 0, 0, -1], ![1, 0, 1, 1, 1, 0, 0],
    ![1, 0, 1, 1, -1, 0, 0], ![1, 0, 1, -1, 1, 0, 0], ![1, 0, 1, -1, -1, 0, 0],
    ![1, 0, -1, 1, 1, 0, 0], ![1, 0, -1, 1, -1, 0, 0], ![1, 0, -1, -1, 1, 0, 0],
    ![1, 0, -1, -1, -1, 0, 0], ![0, 1, 0, 1, 1, 1, 0], ![0, 1, 0, 1, 1, -1, 0],
    ![0, 1, 0, 1, -1, 1, 0], ![0, 1, 0, 1, -1, -1, 0], ![0, 1, 0, -1, 1, 1, 0],
    ![0, 1, 0, -1, 1, -1, 0], ![0, 1, 0, -1, -1, 1, 0], ![0, 1, 0, -1, -1, -1, 0]]

/-- the 28 lines spanned by the minimal vectors of the dual lattice `E₇*` -/
def e7Dual : Fin 28 → Fin 7 → ℤ :=
  ![![1, 1, 0, 1, 0, 0, 0], ![1, 1, 0, -1, 0, 0, 0], ![1, -1, 0, 1, 0, 0, 0],
    ![1, -1, 0, -1, 0, 0, 0], ![0, 1, 1, 0, 1, 0, 0], ![0, 1, 1, 0, -1, 0, 0],
    ![0, 1, -1, 0, 1, 0, 0], ![0, 1, -1, 0, -1, 0, 0], ![0, 0, 1, 1, 0, 1, 0],
    ![0, 0, 1, 1, 0, -1, 0], ![0, 0, 1, -1, 0, 1, 0], ![0, 0, 1, -1, 0, -1, 0],
    ![0, 0, 0, 1, 1, 0, 1], ![0, 0, 0, 1, 1, 0, -1], ![0, 0, 0, 1, -1, 0, 1],
    ![0, 0, 0, 1, -1, 0, -1], ![1, 0, 0, 0, 1, 1, 0], ![1, 0, 0, 0, 1, -1, 0],
    ![1, 0, 0, 0, -1, 1, 0], ![1, 0, 0, 0, -1, -1, 0], ![0, 1, 0, 0, 0, 1, 1],
    ![0, 1, 0, 0, 0, 1, -1], ![0, 1, 0, 0, 0, -1, 1], ![0, 1, 0, 0, 0, -1, -1],
    ![1, 0, 1, 0, 0, 0, 1], ![1, 0, 1, 0, 0, 0, -1], ![1, 0, -1, 0, 0, 0, 1],
    ![1, 0, -1, 0, 0, 0, -1]]

theorem e7Root_sq : ∀ i, ∑ k, e7Root i k * e7Root i k = ((4 : ℕ) : ℤ) := by decide +kernel
theorem e7Dual_sq : ∀ i, ∑ k, e7Dual i k * e7Dual i k = ((3 : ℕ) : ℤ) := by decide +kernel

/-- the 91 lines are pairwise distinct: no two of the unit vectors are parallel -/
theorem e7_lines_distinct :
    (∀ i j, i ≠ j → |∑ k, e7Root i k * e7Root j k| ≤ 2)
    ∧ (∀ i j, |∑ k, e7Root i k * e7Dual j k| ≤ 2)
    ∧ (∀ i j, i ≠ j → |∑ k, e7Dual i k * e7Dual j k| ≤ 1) := by
  decide +kernel

theorem e7_sum_rr : ∑ i, ∑ j, |∑ k, e7Root i k * e7Root j k| ^ 5 = 129024 := by decide +kernel
theorem e7_sum_rd : ∑ i, ∑ j, |∑ k, e7Root i k * e7Dual j k| ^ 5 = 24192 := by decide +kernel
theorem e7_sum_dd : ∑ i, ∑ j, |∑ k, e7Dual i k * e7Dual j k| ^ 5 = 7560 := by decide +kernel

/-- the 91 unit vectors -/
noncomputable def e7Point : Fin 63 ⊕ Fin 28 → Sp 7 :=
  Sum.elim (fun i => scaledPoint 4 (by norm_num) (e7Root i) (e7Root_sq i))
    (fun j => scaledPoint 3 (by norm_num) (e7Dual j) (e7Dual_sq j))

/-- the weight of each root line and of each dual line -/
noncomputable def e7Weight : Fin 63 ⊕ Fin 28 → ℝ :=
  Sum.elim (fun _ => (7 / 11 + 2 * √3 / 33) / 63) (fun _ => (4 / 11 - 2 * √3 / 33) / 28)

theorem sqrt3_lt : √3 < 2 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem e7Weight_pos : ∀ i, 0 < e7Weight i := by
  have h := sqrt3_lt
  have h0 := Real.sqrt_nonneg 3
  rintro (i | j)
  · simp only [e7Weight, Sum.elim_inl]; positivity
  · simp only [e7Weight, Sum.elim_inr]; apply div_pos <;> linarith

theorem e7Weight_sum : ∑ i, e7Weight i = 1 := by
  simp only [Fintype.sum_sum_type, e7Weight, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- the weighted measure on the 91 lines of `E₇ + E₇*` -/
noncomputable def E7_p5_measure : ProbabilityMeasure (Sp 7) :=
  atomicMeasure e7Weight (fun i => (e7Weight_pos i).le) e7Weight_sum e7Point

theorem e7_energy : pFrameEnergy 7 5 E7_p5_measure = E7_p5_bound := by
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have rr := congrArg (Int.cast (R := ℝ)) e7_sum_rr
  have rd := congrArg (Int.cast (R := ℝ)) e7_sum_rd
  have dd := congrArg (Int.cast (R := ℝ)) e7_sum_dd
  push_cast at rr rd dd
  have s4 : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 * 2 by norm_num]; exact Real.sqrt_mul_self (by norm_num)
  have s3 : √((3 : ℕ) : ℝ) = √3 := by simp
  have c1 : 1 / (√((4 : ℕ) : ℝ) * √((4 : ℕ) : ℝ)) = 1 / 4 := by rw [s4]; norm_num
  have c2 : 1 / (√((4 : ℕ) : ℝ) * √((3 : ℕ) : ℝ)) = √3 / 6 := by
    have : √3 ≠ 0 := by positivity
    rw [s4, s3]; field_simp; linarith
  have c3 : 1 / (√((3 : ℕ) : ℝ) * √((3 : ℕ) : ℝ)) = 1 / 3 := by rw [s3, hs]
  have h5 : (√3 / 6) ^ 5 = √3 / 864 := by
    linear_combination (√3 / 7776 * (√3 * √3 + 3)) * hs
  rw [E7_p5_measure, energy_atomic]
  simp only [Fintype.sum_sum_type, e7Weight, e7Point, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_add_distrib]
  rw [energy_block c1 (by norm_num) rr, energy_block c2 (by positivity) rd,
    energy_block' c2 (by positivity) rd, energy_block c3 (by norm_num) dd, h5]
  unfold E7_p5_bound
  linear_combination (-2/7623 - 8/68607 * √3) * hs

end PFrameEnergy
