module

public import PFrameEnergy.Reduction
public import PFrameEnergy.E6Dim6P5.Statement
public import PFrameEnergy.E6Dim6P5.Harmonic
public import PFrameEnergy.E6Dim6P5.ExactData

/-!
# The eight certificate blocks form a positive semidefinite kernel on `S⁵`
-/

@[expose] public section

namespace PFrameEnergy.E6Dim6P5

open Chk

theorem tm0_eq (a b t : ℝ) :
    tmV a b t tm0 = 1 * Z5 0 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z5]
  push_cast
  ring

theorem tm1_eq (a b t : ℝ) :
    tmV a b t tm1 = 1 * Z5 1 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z5]
  push_cast
  ring

theorem tm2_eq (a b t : ℝ) :
    tmV a b t tm2 = 4 * Z5 2 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z5]
  push_cast
  ring

theorem tm3_eq (a b t : ℝ) :
    tmV a b t tm3 = 4 * Z5 3 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z5]
  push_cast
  ring

theorem tm4_eq (a b t : ℝ) :
    tmV a b t tm4 = 8 * Z5 4 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z5]
  push_cast
  ring

theorem tm5_eq (a b t : ℝ) :
    tmV a b t tm5 = 8 * Z5 5 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z5]
  push_cast
  ring

theorem tm6_eq (a b t : ℝ) :
    tmV a b t tm6 = 64 * Z5 6 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z5]
  push_cast
  ring

theorem tm7_eq (a b t : ℝ) :
    tmV a b t tm7 = 64 * Z57 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z57]
  push_cast
  ring

theorem blocks_ok : blOK sr blocks = true := by decide +kernel

theorem blocks_kerSOS (h : Root 6 sr √6) : KerSOS 5 √6 blocks := by
  have hw : ∀ k ∈ blocks, ∀ q ∈ k.sq, 0 ≤ ez √6 q.w := fun k hk q hq =>
    znn_sound h (List.all_eq_true.1 (List.all_eq_true.1 blocks_ok k hk) q hq)
  have h7 :
      KerSOS 5 √6 [⟨1, tm7, sq7⟩] :=
    KerSOS.nil.cons Z57 (c := 64) (by norm_num) sos57 tm7_eq (hw _ (by simp [blocks]))
  have h6 :
      KerSOS 5 √6 [⟨0, tm6, sq6⟩, ⟨1, tm7, sq7⟩] :=
    h7.cons (Z5 6) (c := 64) (by norm_num) (sos5 6) tm6_eq (hw _ (by simp [blocks]))
  have h5 :
      KerSOS 5 √6 [⟨1, tm5, sq5⟩, ⟨0, tm6, sq6⟩, ⟨1, tm7, sq7⟩] :=
    h6.cons (Z5 5) (c := 8) (by norm_num) (sos5 5) tm5_eq (hw _ (by simp [blocks]))
  have h4 :
      KerSOS 5 √6 [⟨0, tm4, sq4⟩, ⟨1, tm5, sq5⟩, ⟨0, tm6, sq6⟩, ⟨1, tm7, sq7⟩] :=
    h5.cons (Z5 4) (c := 8) (by norm_num) (sos5 4) tm4_eq (hw _ (by simp [blocks]))
  have h3 :
      KerSOS 5 √6 [⟨1, tm3, sq3⟩, ⟨0, tm4, sq4⟩, ⟨1, tm5, sq5⟩, ⟨0, tm6, sq6⟩, ⟨1, tm7, sq7⟩] :=
    h4.cons (Z5 3) (c := 4) (by norm_num) (sos5 3) tm3_eq (hw _ (by simp [blocks]))
  have h2 :
      KerSOS 5 √6 [⟨0, tm2, sq2⟩, ⟨1, tm3, sq3⟩, ⟨0, tm4, sq4⟩, ⟨1, tm5, sq5⟩, ⟨0, tm6, sq6⟩,
      ⟨1, tm7, sq7⟩] :=
    h3.cons (Z5 2) (c := 4) (by norm_num) (sos5 2) tm2_eq (hw _ (by simp [blocks]))
  have h1 :
      KerSOS 5 √6 [⟨1, tm1, sq1⟩, ⟨0, tm2, sq2⟩, ⟨1, tm3, sq3⟩, ⟨0, tm4, sq4⟩, ⟨1, tm5, sq5⟩,
      ⟨0, tm6, sq6⟩, ⟨1, tm7, sq7⟩] :=
    h2.cons (Z5 1) (c := 1) (by norm_num) (sos5 1) tm1_eq (hw _ (by simp [blocks]))
  have h0 :
      KerSOS 5 √6 [⟨0, tm0, sq0⟩, ⟨1, tm1, sq1⟩, ⟨0, tm2, sq2⟩, ⟨1, tm3, sq3⟩, ⟨0, tm4, sq4⟩,
      ⟨1, tm5, sq5⟩, ⟨0, tm6, sq6⟩, ⟨1, tm7, sq7⟩] :=
    h1.cons (Z5 0) (c := 1) (by norm_num) (sos5 0) tm0_eq (hw _ (by simp [blocks]))
  exact h0

theorem blocks_symm (a b t : ℝ) : kerV √6 a b t blocks = kerV √6 b a t blocks := by
  refine kerV_symm (fun k hk a b t => ?_) a b t
  simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [tm0_eq, mul_comm a b, mul_comm (1 - a ^ 2)]
  · simp only [tm1_eq, mul_comm a b, mul_comm (1 - a ^ 2)]
  · simp only [tm2_eq, mul_comm a b, mul_comm (1 - a ^ 2)]
  · simp only [tm3_eq, mul_comm a b, mul_comm (1 - a ^ 2)]
  · simp only [tm4_eq, mul_comm a b, mul_comm (1 - a ^ 2)]
  · simp only [tm5_eq, mul_comm a b, mul_comm (1 - a ^ 2)]
  · simp only [tm6_eq, mul_comm a b, mul_comm (1 - a ^ 2)]
  · simp only [tm7_eq, mul_comm a b, mul_comm (1 - a ^ 2)]

theorem bound_eq : ez √6 lcst = -(3 * (den3 : ℝ) * E6_p5_bound) := by
  have h1 : lcst.a * 326628 = -(3 * den3 * 7661) := by decide +kernel
  have h2 : lcst.b * 326628 = -(3 * den3 * 2538) := by decide +kernel
  have h1' : (lcst.a : ℝ) * 326628 = -(3 * den3 * 7661) := by exact_mod_cast h1
  have h2' : (lcst.b : ℝ) * 326628 = -(3 * den3 * 2538) := by exact_mod_cast h2
  simp only [ez, E6_p5_bound]
  linear_combination (1 / 326628 : ℝ) * h1' + (√6 / 326628) * h2'

end PFrameEnergy.E6Dim6P5
