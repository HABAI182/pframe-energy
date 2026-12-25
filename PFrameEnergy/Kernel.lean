module

public import PFrameEnergy.Reduction
public import PFrameEnergy.ExactData

/-!
# The seven certificate blocks form a positive semidefinite kernel on `S⁶`
-/

@[expose] public section

namespace PFrameEnergy

open Chk

theorem tm0_eq (a b t : ℝ) :
    tmV a b t tm0 = 1 * Z6 0 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z6]
  push_cast
  ring

theorem tm1_eq (a b t : ℝ) :
    tmV a b t tm1 = 1 * Z6 1 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z6]
  push_cast
  ring

theorem tm2_eq (a b t : ℝ) :
    tmV a b t tm2 = 5 * Z6 2 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z6]
  push_cast
  ring

theorem tm3_eq (a b t : ℝ) :
    tmV a b t tm3 = 5 * Z6 3 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z6]
  push_cast
  ring

theorem tm4_eq (a b t : ℝ) :
    tmV a b t tm4 = 35 * Z6 4 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z6]
  push_cast
  ring

theorem tm5_eq (a b t : ℝ) :
    tmV a b t tm5 = 7 * Z6 5 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z6]
  push_cast
  ring

theorem tm6_eq (a b t : ℝ) :
    tmV a b t tm6 = 21 * Z6 6 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z6]
  push_cast
  ring

theorem blocks_ok : blOK sr blocks = true := by decide +kernel

theorem blocks_kerSOS (h : Root 3 sr √3) : KerSOS 6 √3 blocks := by
  have hw : ∀ k ∈ blocks, ∀ q ∈ k.sq, 0 ≤ ez √3 q.w := fun k hk q hq =>
    znn_sound h (List.all_eq_true.1 (List.all_eq_true.1 blocks_ok k hk) q hq)
  have h6 : KerSOS 6 √3 [⟨0, tm6, sq6⟩] :=
    KerSOS.nil.cons (Z6 6) (c := 21) (by norm_num) (sos6 6) tm6_eq
      (hw _ (by simp [blocks]))
  have h5 : KerSOS 6 √3 [⟨1, tm5, sq5⟩, ⟨0, tm6, sq6⟩] :=
    h6.cons (Z6 5) (c := 7) (by norm_num) (sos6 5) tm5_eq
      (hw _ (by simp [blocks]))
  have h4 : KerSOS 6 √3 [⟨0, tm4, sq4⟩, ⟨1, tm5, sq5⟩, ⟨0, tm6, sq6⟩] :=
    h5.cons (Z6 4) (c := 35) (by norm_num) (sos6 4) tm4_eq
      (hw _ (by simp [blocks]))
  have h3 : KerSOS 6 √3 [⟨1, tm3, sq3⟩, ⟨0, tm4, sq4⟩, ⟨1, tm5, sq5⟩, ⟨0, tm6, sq6⟩] :=
    h4.cons (Z6 3) (c := 5) (by norm_num) (sos6 3) tm3_eq
      (hw _ (by simp [blocks]))
  have h2 : KerSOS 6 √3
      [⟨0, tm2, sq2⟩, ⟨1, tm3, sq3⟩, ⟨0, tm4, sq4⟩, ⟨1, tm5, sq5⟩, ⟨0, tm6, sq6⟩] :=
    h3.cons (Z6 2) (c := 5) (by norm_num) (sos6 2) tm2_eq
      (hw _ (by simp [blocks]))
  have h1 : KerSOS 6 √3
      [⟨1, tm1, sq1⟩, ⟨0, tm2, sq2⟩, ⟨1, tm3, sq3⟩, ⟨0, tm4, sq4⟩, ⟨1, tm5, sq5⟩, ⟨0, tm6, sq6⟩] :=
    h2.cons (Z6 1) (c := 1) (by norm_num) (sos6 1) tm1_eq
      (hw _ (by simp [blocks]))
  have h0 : KerSOS 6 √3
      [⟨0, tm0, sq0⟩, ⟨1, tm1, sq1⟩, ⟨0, tm2, sq2⟩, ⟨1, tm3, sq3⟩, ⟨0, tm4, sq4⟩, ⟨1, tm5, sq5⟩,
        ⟨0, tm6, sq6⟩] :=
    h1.cons (Z6 0) (c := 1) (by norm_num) (sos6 0) tm0_eq
      (hw _ (by simp [blocks]))
  exact h0

theorem blocks_symm (a b t : ℝ) : kerV √3 a b t blocks = kerV √3 b a t blocks := by
  refine kerV_symm (fun k hk a b t => ?_) a b t
  simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [tm0_eq, mul_comm a b, mul_comm (1 - a ^ 2)]
  · simp only [tm1_eq, mul_comm a b, mul_comm (1 - a ^ 2)]
  · simp only [tm2_eq, mul_comm a b, mul_comm (1 - a ^ 2)]
  · simp only [tm3_eq, mul_comm a b, mul_comm (1 - a ^ 2)]
  · simp only [tm4_eq, mul_comm a b, mul_comm (1 - a ^ 2)]
  · simp only [tm5_eq, mul_comm a b, mul_comm (1 - a ^ 2)]
  · simp only [tm6_eq, mul_comm a b, mul_comm (1 - a ^ 2)]

theorem bound_eq : ez √3 lcst = -(3 * (den3 : ℝ) * E7_p5_bound) := by
  have h1 : lcst.a * 2079 = -(3 * den3 * 36) := by decide +kernel
  have h2 : lcst.b * 2079 = -(3 * den3 * 16) := by decide +kernel
  have h1' : (lcst.a : ℝ) * 2079 = -(3 * den3 * 36) := by exact_mod_cast h1
  have h2' : (lcst.b : ℝ) * 2079 = -(3 * den3 * 16) := by exact_mod_cast h2
  simp only [ez, E7_p5_bound]
  linear_combination (1 / 2079 : ℝ) * h1' + (√3 / 2079) * h2'

end PFrameEnergy
