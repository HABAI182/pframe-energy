module

public import PFrameEnergy.Statement
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Energy of finitely supported measures at integer points
-/

@[expose] public section

open MeasureTheory

namespace PFrameEnergy

variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- the probability measure with mass `w i` at `x i` -/
noncomputable def atomicMeasure (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : ι → Sp m) : ProbabilityMeasure (Sp m) :=
  ⟨∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i), ⟨by
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hw i, hs, ENNReal.ofReal_one]⟩⟩

theorem integral_atomic (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (x : ι → Sp m)
    (f : Sp m → ℝ) :
    ∫ y, f y ∂(atomicMeasure w hw hs x : Measure (Sp m)) = ∑ i, w i * f (x i) := by
  change ∫ y, f y ∂(∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)) = _
  rw [integral_finsetSum_measure fun i _ =>
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul]

theorem energy_atomic (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (x : ι → Sp m) :
    pFrameEnergy m 5 (atomicMeasure w hw hs x) = ∑ i, ∑ j, w i * (w j *
      |inner ℝ (x i : EuclideanSpace ℝ (Fin m)) (x j)| ^ 5) := by
  have e5 : ∀ t : ℝ, |t| ^ (5 : ℝ) = |t| ^ 5 := fun t => by exact_mod_cast Real.rpow_natCast |t| 5
  simp only [pFrameEnergy, integral_atomic, e5, Finset.mul_sum]

/-- the unit vector `v / √N` for an integer vector of squared norm `N` -/
noncomputable def scaledPoint (N : ℕ) (hN : 0 < N) (v : Fin m → ℤ) (h : ∑ k, v k * v k = N) :
    Sp m :=
  ⟨(1 / √(N : ℝ)) • WithLp.toLp 2 fun k => (v k : ℝ), by
    have h' : ∑ k, (v k : ℝ) * v k = N := by exact_mod_cast h
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    rw [mem_sphere_zero_iff_norm, norm_smul, EuclideanSpace.norm_eq]
    have : ∑ k, ‖(WithLp.toLp 2 fun k => (v k : ℝ) : EuclideanSpace ℝ (Fin m)) k‖ ^ 2 = N := by
      rw [← h']; exact Finset.sum_congr rfl fun k _ => by simp [sq]
    rw [this, Real.norm_eq_abs, abs_of_pos (by positivity), one_div,
      inv_mul_cancel₀ (Real.sqrt_pos.2 hN').ne']⟩

theorem inner_scaled {N M : ℕ} {hN : 0 < N} {hM : 0 < M} {v w : Fin m → ℤ}
    {h : ∑ k, v k * v k = N} {h' : ∑ k, w k * w k = M} :
    inner ℝ (scaledPoint N hN v h : EuclideanSpace ℝ (Fin m)) (scaledPoint M hM w h')
      = 1 / (√(N : ℝ) * √(M : ℝ)) * ∑ k, (v k : ℝ) * w k := by
  simp only [scaledPoint, PiLp.inner_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- contribution of a pair of orbits to the energy -/
theorem energy_block {N M a b : ℕ} {hN : 0 < N} {hM : 0 < M} {v : Fin a → Fin m → ℤ}
    {w : Fin b → Fin m → ℤ} {h : ∀ i, ∑ k, v i k * v i k = N} {h' : ∀ i, ∑ k, w i k * w i k = M}
    {c s p q : ℝ} (hc : 1 / (√(N : ℝ) * √(M : ℝ)) = c) (hc0 : 0 ≤ c)
    (hs : ∑ i, ∑ j, |∑ k, (v i k : ℝ) * w j k| ^ 5 = s) :
    ∑ i, ∑ j, p * (q * |inner ℝ (scaledPoint N hN (v i) (h i) : EuclideanSpace ℝ (Fin m))
      (scaledPoint M hM (w j) (h' j))| ^ 5) = p * q * c ^ 5 * s := by
  rw [← hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_scaled, hc, abs_mul, abs_of_nonneg hc0]
  ring

/-- the same with the orbits exchanged -/
theorem energy_block' {N M a b : ℕ} {hN : 0 < N} {hM : 0 < M} {v : Fin a → Fin m → ℤ}
    {w : Fin b → Fin m → ℤ} {h : ∀ i, ∑ k, v i k * v i k = N} {h' : ∀ i, ∑ k, w i k * w i k = M}
    {c s p q : ℝ} (hc : 1 / (√(N : ℝ) * √(M : ℝ)) = c) (hc0 : 0 ≤ c)
    (hs : ∑ i, ∑ j, |∑ k, (v i k : ℝ) * w j k| ^ 5 = s) :
    ∑ j, ∑ i, q * (p * |inner ℝ (scaledPoint M hM (w j) (h' j) : EuclideanSpace ℝ (Fin m))
      (scaledPoint N hN (v i) (h i))| ^ 5) = p * q * c ^ 5 * s := by
  rw [← energy_block (hN := hN) (hM := hM) (h := h) (h' := h') hc hc0 hs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm]; ring

end PFrameEnergy
