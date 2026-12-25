module

public import PFrameEnergy.Harmonic

/-!
# Degree seven zonal kernels of `ℝ^2`, ..., `ℝ^5` as finite sums of squares (generated)
-/

@[expose] public section

namespace PFrameEnergy.E6Dim6P5

/-- degree seven zonal kernel of `ℝ^2` -/
noncomputable def Z27 (t w : ℝ) : ℝ :=
  (64)*t^7 + (-112)*t^5*w^1 + (56)*t^3*w^2 + (-7)*t^1*w^3

/-- degree seven zonal kernel of `ℝ^3` -/
noncomputable def Z37 (t w : ℝ) : ℝ :=
  (429/16)*t^7 + (-693/16)*t^5*w^1 + (315/16)*t^3*w^2 + (-35/16)*t^1*w^3

/-- degree seven zonal kernel of `ℝ^4` -/
noncomputable def Z47 (t w : ℝ) : ℝ :=
  (16)*t^7 + (-24)*t^5*w^1 + (10)*t^3*w^2 + (-1)*t^1*w^3

/-- degree seven zonal kernel of `ℝ^5` -/
noncomputable def Z57 (t w : ℝ) : ℝ :=
  (715/64)*t^7 + (-1001/64)*t^5*w^1 + (385/64)*t^3*w^2 + (-35/64)*t^1*w^3

theorem sos27 : SOS fun x y : Fin 2 → ℝ => Z27 (ip 2 x y) (ip 2 x x * ip 2 y y) := by
  refine ⟨2, ![fun x => (1)*(x 0)^7 + (-21)*(x 0)^5*(x 1)^2 + (35)*(x 0)^3*(x 1)^4 + (-7)*(x
      0)^1*(x 1)^6, fun x => (7)*(x 0)^6*(x 1)^1 + (-35)*(x 0)^4*(x 1)^3 + (21)*(x 0)^2*(x 1)^5 +
      (-1)*(x 1)^7], ?_, ?_⟩
  · intro i
    fin_cases i <;>
      (simp only [Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
       fun_prop)
  · intro x y
    simp only [Z27, ip, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

theorem sos37 : SOS fun x y : Fin 3 → ℝ => Z37 (ip 3 x y) (ip 3 x x * ip 3 y y) := by
  have hu : Continuous fun (x : Fin 3 → ℝ) (i : Fin 2) => x i.succ := by fun_prop
  have hn := continuous_ip_self 3
  have H := fun j => (sos2 j).comp hu
  have H7 := sos27.comp hu
  have G0 := (H 0).smul (c := 1/1) (by norm_num) (g := fun x => (429/16)*(x 0)^7 + (-693/16)*(x
    0)^5*(ip 3 x x)^1 + (315/16)*(x 0)^3*(ip 3 x x)^2 + (-35/16)*(x 0)^1*(ip 3 x x)^3) (by
    fun_prop)
  have G1 := (H 1).smul (c := 1/28) (by norm_num) (g := fun x => (3003/16)*(x 0)^6 + (-3465/16)*(x
    0)^4*(ip 3 x x)^1 + (945/16)*(x 0)^2*(ip 3 x x)^2 + (-35/16)*(ip 3 x x)^3) (by fun_prop)
  have G2 := (H 2).smul (c := 1/168) (by norm_num) (g := fun x => (3003/8)*(x 0)^5 + (-1155/4)*(x
    0)^3*(ip 3 x x)^1 + (315/8)*(x 0)^1*(ip 3 x x)^2) (by fun_prop)
  have G3 := (H 3).smul (c := 1/336) (by norm_num) (g := fun x => (3003/8)*(x 0)^4 + (-693/4)*(x
    0)^2*(ip 3 x x)^1 + (63/8)*(ip 3 x x)^2) (by fun_prop)
  have G4 := (H 4).smul (c := 7/2112) (by norm_num) (g := fun x => (429/2)*(x 0)^3 + (-99/2)*(x
    0)^1*(ip 3 x x)^1) (by fun_prop)
  have G5 := (H 5).smul (c := 21/2816) (by norm_num) (g := fun x => (143/2)*(x 0)^2 + (-11/2)*(ip
    3 x x)^1) (by fun_prop)
  have G6 := (H 6).smul (c := 231/6656) (by norm_num) (g := fun x => (13)*(x 0)^1) (by fun_prop)
  have G7 := H7.smul (c := 429/1024) (by norm_num) (g := fun x => (1)) (by fun_prop)
  refine (G0.add (G1.add (G2.add (G3.add (G4.add (G5.add (G6.add G7))))))).congr fun x y => ?_
  simp only [ip_succ 2, Z37, Z27, Z2]
  ring

theorem sos47 : SOS fun x y : Fin 4 → ℝ => Z47 (ip 4 x y) (ip 4 x x * ip 4 y y) := by
  have hu : Continuous fun (x : Fin 4 → ℝ) (i : Fin 3) => x i.succ := by fun_prop
  have hn := continuous_ip_self 4
  have H := fun j => (sos3 j).comp hu
  have H7 := sos37.comp hu
  have G0 := (H 0).smul (c := 1/64) (by norm_num) (g := fun x => (128)*(x 0)^7 + (-192)*(x
    0)^5*(ip 4 x x)^1 + (80)*(x 0)^3*(ip 4 x x)^2 + (-8)*(x 0)^1*(ip 4 x x)^3) (by fun_prop)
  have G1 := (H 1).smul (c := 1/336) (by norm_num) (g := fun x => (448)*(x 0)^6 + (-480)*(x
    0)^4*(ip 4 x x)^1 + (120)*(x 0)^2*(ip 4 x x)^2 + (-4)*(ip 4 x x)^3) (by fun_prop)
  have G2 := (H 2).smul (c := 1/756) (by norm_num) (g := fun x => (672)*(x 0)^5 + (-480)*(x
    0)^3*(ip 4 x x)^1 + (60)*(x 0)^1*(ip 4 x x)^2) (by fun_prop)
  have G3 := (H 3).smul (c := 1/825) (by norm_num) (g := fun x => (560)*(x 0)^4 + (-240)*(x
    0)^2*(ip 4 x x)^1 + (10)*(ip 4 x x)^2) (by fun_prop)
  have G4 := (H 4).smul (c := 4/1925) (by norm_num) (g := fun x => (280)*(x 0)^3 + (-60)*(x
    0)^1*(ip 4 x x)^1) (by fun_prop)
  have G5 := (H 5).smul (c := 16/2457) (by norm_num) (g := fun x => (84)*(x 0)^2 + (-6)*(ip 4 x
    x)^1) (by fun_prop)
  have G6 := (H 6).smul (c := 64/1617) (by norm_num) (g := fun x => (14)*(x 0)^1) (by fun_prop)
  have G7 := H7.smul (c := 256/429) (by norm_num) (g := fun x => (1)) (by fun_prop)
  refine (G0.add (G1.add (G2.add (G3.add (G4.add (G5.add (G6.add G7))))))).congr fun x y => ?_
  simp only [ip_succ 3, Z47, Z37, Z3]
  ring

theorem sos57 : SOS fun x y : Fin 5 → ℝ => Z57 (ip 5 x y) (ip 5 x x * ip 5 y y) := by
  have hu : Continuous fun (x : Fin 5 → ℝ) (i : Fin 4) => x i.succ := by fun_prop
  have hn := continuous_ip_self 5
  have H := fun j => (sos4 j).comp hu
  have H7 := sos47.comp hu
  have G0 := (H 0).smul (c := 1/1296) (by norm_num) (g := fun x => (6435/16)*(x 0)^7 +
    (-9009/16)*(x 0)^5*(ip 5 x x)^1 + (3465/16)*(x 0)^3*(ip 5 x x)^2 + (-315/16)*(x 0)^1*(ip 5 x
    x)^3) (by fun_prop)
  have G1 := (H 1).smul (c := 1/2520) (by norm_num) (g := fun x => (15015/16)*(x 0)^6 +
    (-15015/16)*(x 0)^4*(ip 5 x x)^1 + (3465/16)*(x 0)^2*(ip 5 x x)^2 + (-105/16)*(ip 5 x x)^3)
    (by fun_prop)
  have G2 := (H 2).smul (c := 5/14784) (by norm_num) (g := fun x => (9009/8)*(x 0)^5 +
    (-3003/4)*(x 0)^3*(ip 5 x x)^1 + (693/8)*(x 0)^1*(ip 5 x x)^2) (by fun_prop)
  have G3 := (H 3).smul (c := 7/14256) (by norm_num) (g := fun x => (6435/8)*(x 0)^4 +
    (-1287/4)*(x 0)^2*(ip 5 x x)^1 + (99/8)*(ip 5 x x)^2) (by fun_prop)
  have G4 := (H 4).smul (c := 175/146432) (by norm_num) (g := fun x => (715/2)*(x 0)^3 +
    (-143/2)*(x 0)^1*(ip 5 x x)^1) (by fun_prop)
  have G5 := (H 5).smul (c := 33/6656) (by norm_num) (g := fun x => (195/2)*(x 0)^2 + (-13/2)*(ip
    5 x x)^1) (by fun_prop)
  have G6 := (H 6).smul (c := 7007/184320) (by norm_num) (g := fun x => (15)*(x 0)^1) (by fun_prop)
  have G7 := H7.smul (c := 715/1024) (by norm_num) (g := fun x => (1)) (by fun_prop)
  refine (G0.add (G1.add (G2.add (G3.add (G4.add (G5.add (G6.add G7))))))).congr fun x y => ?_
  simp only [ip_succ 4, Z57, Z47, Z4]
  ring

end PFrameEnergy.E6Dim6P5
