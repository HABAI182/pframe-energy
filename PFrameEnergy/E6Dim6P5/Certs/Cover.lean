module

public import PFrameEnergy.ContactSound
public import PFrameEnergy.E6Dim6P5.Certs.Shard01
public import PFrameEnergy.E6Dim6P5.Certs.Shard02
public import PFrameEnergy.E6Dim6P5.Certs.Shard03
public import PFrameEnergy.E6Dim6P5.Certs.Shard04
public import PFrameEnergy.E6Dim6P5.Certs.Shard05
public import PFrameEnergy.E6Dim6P5.Certs.Shard06
public import PFrameEnergy.E6Dim6P5.Certs.Shard07
public import PFrameEnergy.E6Dim6P5.Certs.Shard08
public import PFrameEnergy.E6Dim6P5.Certs.Shard09
public import PFrameEnergy.E6Dim6P5.Certs.Shard10
public import PFrameEnergy.E6Dim6P5.Certs.Shard11
public import PFrameEnergy.E6Dim6P5.Certs.Shard12
public import PFrameEnergy.E6Dim6P5.Certs.Shard13
public import PFrameEnergy.E6Dim6P5.Certs.Shard14
public import PFrameEnergy.E6Dim6P5.Certs.Shard15
public import PFrameEnergy.E6Dim6P5.Certs.Shard16
public import PFrameEnergy.E6Dim6P5.Certs.Shard17
public import PFrameEnergy.E6Dim6P5.Certs.Shard18
public import PFrameEnergy.E6Dim6P5.Certs.Shard19
public import PFrameEnergy.E6Dim6P5.Certs.Shard20
public import PFrameEnergy.E6Dim6P5.Certs.Shard21
public import PFrameEnergy.E6Dim6P5.Certs.Shard22
public import PFrameEnergy.E6Dim6P5.Certs.Shard23
public import PFrameEnergy.E6Dim6P5.Certs.Shard24
public import PFrameEnergy.E6Dim6P5.Certs.Shard25
public import PFrameEnergy.E6Dim6P5.Certs.Shard26
public import PFrameEnergy.E6Dim6P5.Certs.Shard27
public import PFrameEnergy.E6Dim6P5.Certs.Shard28
public import PFrameEnergy.E6Dim6P5.Certs.Shard29
public import PFrameEnergy.E6Dim6P5.Certs.Shard30
public import PFrameEnergy.E6Dim6P5.Certs.Shard31
public import PFrameEnergy.E6Dim6P5.Certs.Shard32
public import PFrameEnergy.E6Dim6P5.Certs.Shard33
public import PFrameEnergy.E6Dim6P5.Certs.Shard34
public import PFrameEnergy.E6Dim6P5.Certs.Shard35
public import PFrameEnergy.E6Dim6P5.Certs.Shard36
public import PFrameEnergy.E6Dim6P5.Certs.Shard37
public import PFrameEnergy.E6Dim6P5.Certs.Shard38
public import PFrameEnergy.E6Dim6P5.Certs.Shard39
public import PFrameEnergy.E6Dim6P5.Certs.Shard40
public import PFrameEnergy.E6Dim6P5.Certs.Shard41
public import PFrameEnergy.E6Dim6P5.Certs.Shard42
public import PFrameEnergy.E6Dim6P5.Certs.Shard43
public import PFrameEnergy.E6Dim6P5.Certs.Shard44
public import PFrameEnergy.E6Dim6P5.Certs.Shard45
public import PFrameEnergy.E6Dim6P5.Certs.Shard46
public import PFrameEnergy.E6Dim6P5.Certs.Shard47
public import PFrameEnergy.E6Dim6P5.Certs.Shard48
public import PFrameEnergy.E6Dim6P5.Certs.Contact1
public import PFrameEnergy.E6Dim6P5.Certs.Contact2
public import PFrameEnergy.E6Dim6P5.Certs.Contact3
public import PFrameEnergy.E6Dim6P5.Certs.Contact4
public import PFrameEnergy.E6Dim6P5.Certs.Contact5
public import PFrameEnergy.E6Dim6P5.Certs.Contact6
public import PFrameEnergy.E6Dim6P5.Certs.SlackP
public import PFrameEnergy.E6Dim6P5.Certs.SlackM

/-!
# The search trees cover the cube: nonnegativity of the slack on the sorted region (generated)
-/

@[expose] public section

set_option maxRecDepth 100000

namespace PFrameEnergy.E6Dim6P5

open Chk

theorem root_ok : srOK 6 sr = true := by decide +kernel
theorem den3_pos : 0 < den3 := by decide +kernel

theorem root : Root 6 sr √6 := by
  have h := root_of_ok root_ok
  simpa using h

theorem cover_p : ∀ a b c, a ≤ b → b ≤ c → c < 8 →
    ∃ T, start Rp Dp 4913 a b c (chk Bp T) = true := by
  intro a b c h1 h2 h3
  interval_cases c <;> interval_cases b <;> interval_cases a
  exacts [⟨_, cp_000⟩, ⟨_, cp_001⟩, ⟨_, cp_011⟩, ⟨_, cp_111⟩, ⟨_, cp_002⟩,
    ⟨_, cp_012⟩, ⟨_, cp_112⟩, ⟨_, cp_022⟩, ⟨_, cp_122⟩, ⟨_, cp_222⟩,
    ⟨_, cp_003⟩, ⟨_, cp_013⟩, ⟨_, cp_113⟩, ⟨_, cp_023⟩, ⟨_, cp_123⟩,
    ⟨_, cp_223⟩, ⟨_, cp_033⟩, ⟨_, cp_133⟩, ⟨_, cp_233⟩, ⟨_, cp_333⟩,
    ⟨_, cp_004⟩, ⟨_, cp_014⟩, ⟨_, cp_114⟩, ⟨_, cp_024⟩, ⟨_, cp_124⟩,
    ⟨_, cp_224⟩, ⟨_, cp_034⟩, ⟨_, cp_134⟩, ⟨_, cp_234⟩, ⟨_, cp_334⟩,
    ⟨_, cp_044⟩, ⟨_, cp_144⟩, ⟨_, cp_244⟩, ⟨_, cp_344⟩, ⟨_, cp_444⟩,
    ⟨_, cp_005⟩, ⟨_, cp_015⟩, ⟨_, cp_115⟩, ⟨_, cp_025⟩, ⟨_, cp_125⟩,
    ⟨_, cp_225⟩, ⟨_, cp_035⟩, ⟨_, cp_135⟩, ⟨_, cp_235⟩, ⟨_, cp_335⟩,
    ⟨_, cp_045⟩, ⟨_, cp_145⟩, ⟨_, cp_245⟩, ⟨_, cp_345⟩, ⟨_, cp_445⟩,
    ⟨_, cp_055⟩, ⟨_, cp_155⟩, ⟨_, cp_255⟩, ⟨_, cp_355⟩, ⟨_, cp_455⟩,
    ⟨_, cp_555⟩, ⟨_, cp_006⟩, ⟨_, cp_016⟩, ⟨_, cp_116⟩, ⟨_, cp_026⟩,
    ⟨_, cp_126⟩, ⟨_, cp_226⟩, ⟨_, cp_036⟩, ⟨_, cp_136⟩, ⟨_, cp_236⟩,
    ⟨_, cp_336⟩, ⟨_, cp_046⟩, ⟨_, cp_146⟩, ⟨_, cp_246⟩, ⟨_, cp_346⟩,
    ⟨_, cp_446⟩, ⟨_, cp_056⟩, ⟨_, cp_156⟩, ⟨_, cp_256⟩, ⟨_, cp_356⟩,
    ⟨_, cp_456⟩, ⟨_, cp_556⟩, ⟨_, cp_066⟩, ⟨_, cp_166⟩, ⟨_, cp_266⟩,
    ⟨_, cp_366⟩, ⟨_, cp_466⟩, ⟨_, cp_566⟩, ⟨_, cp_666⟩, ⟨_, cp_007⟩,
    ⟨_, cp_017⟩, ⟨_, cp_117⟩, ⟨_, cp_027⟩, ⟨_, cp_127⟩, ⟨_, cp_227⟩,
    ⟨_, cp_037⟩, ⟨_, cp_137⟩, ⟨_, cp_237⟩, ⟨_, cp_337⟩, ⟨_, cp_047⟩,
    ⟨_, cp_147⟩, ⟨_, cp_247⟩, ⟨_, cp_347⟩, ⟨_, cp_447⟩, ⟨_, cp_057⟩,
    ⟨_, cp_157⟩, ⟨_, cp_257⟩, ⟨_, cp_357⟩, ⟨_, cp_457⟩, ⟨_, cp_557⟩,
    ⟨_, cp_067⟩, ⟨_, cp_167⟩, ⟨_, cp_267⟩, ⟨_, cp_367⟩, ⟨_, cp_467⟩,
    ⟨_, cp_567⟩, ⟨_, cp_667⟩, ⟨_, cp_077⟩, ⟨_, cp_177⟩, ⟨_, cp_277⟩,
    ⟨_, cp_377⟩, ⟨_, cp_477⟩, ⟨_, cp_577⟩, ⟨_, cp_677⟩, ⟨_, cp_777⟩]

theorem contacts_p : ∀ b ∈ Bp, ∃ c K, ctOKs 6 sr 4 16 false Ep c K b = true := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
  have hi' : i < 18 := hi
  have key : ∀ j, j < 18 → ctsOKs 6 sr 4 16 false Ep (((ctsp.zip ksp).drop j).take 1)
      ((Bp.drop j).take 1) = true := by
    intro j hj
    interval_cases j
    exacts [ctp_0, ctp_1, ctp_2, ctp_3, ctp_4, ctp_5,
      ctp_6, ctp_7, ctp_8, ctp_9, ctp_10, ctp_11,
      ctp_12, ctp_13, ctp_14, ctp_15, ctp_16, ctp_17]
  refine ctsOKs_mem _ _ (key i hi') _ ?_
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons]
  exact List.mem_cons_self

theorem close_p : ∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 →
    |1208925819614629174706176 *
      (f3 √6 x y z Ep / ((3 * den3 : ℤ) : ℝ)) - e3 x y z Rp| ≤ ((4913 : ℕ) : ℝ) :=
  fun _ _ _ hx hy hz =>
    near3_sound root (mul_pos (by norm_num) den3_pos) near_p hx hy hz

theorem sector_p {x y z : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ 1)
    (h4 : 0 ≤ 1 + 2 * sgn false * (x * y * z) - x ^ 2 - y ^ 2 - z ^ 2) :
    0 ≤ slackV √6 den3 lcst false blocks x y z := by
  have hd : (0 : ℝ) < ((3 * den3 : ℤ) : ℝ) := Int.cast_pos.2 (mul_pos (by norm_num) den3_pos)
  have h := sector_nonneg (H := 1208925819614629174706176)
    (S := fun x y z => f3 √6 x y z Ep / ((3 * den3 : ℤ) : ℝ))
    (D := fun x y z => 1 + 2 * sgn false * (x * y * z) - x ^ 2 - y ^ 2 - z ^ 2) (by norm_num)
    close_p (fun x y z => by simp [e3, e2, e1, lev, Dp, sgn]; ring)
    (fun b hb X Y Z hB h1 h2 h3 h4 => by
      obtain ⟨c, K, hc⟩ := contacts_p b hb
      exact div_nonneg
        (ctOKs_sound root (by norm_num) hc hB (h1.trans (h2.trans h3)) (h2.trans h3) h3 h4) hd.le)
    cover_p h0 h1 h2 h3 h4
  have he := eq_p
  rw [fr3_eq] at he
  have ab : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → |t| ≤ 1 := fun a b => abs_le.2 ⟨by linarith, b⟩
  rw [← f3_slack root.sq, eq3_sound he (ab h0 (h1.trans (h2.trans h3)))
    (ab (h0.trans h1) (h2.trans h3)) (ab (h0.trans (h1.trans h2)) h3)]
  have := mul_nonneg h hd.le
  rwa [div_mul_cancel₀ _ hd.ne'] at this

theorem cover_m : ∀ a b c, a ≤ b → b ≤ c → c < 8 →
    ∃ T, start Rm Dm 4913 a b c (chk Bm T) = true := by
  intro a b c h1 h2 h3
  interval_cases c <;> interval_cases b <;> interval_cases a
  exacts [⟨_, cm_000⟩, ⟨_, cm_001⟩, ⟨_, cm_011⟩, ⟨_, cm_111⟩, ⟨_, cm_002⟩,
    ⟨_, cm_012⟩, ⟨_, cm_112⟩, ⟨_, cm_022⟩, ⟨_, cm_122⟩, ⟨_, cm_222⟩,
    ⟨_, cm_003⟩, ⟨_, cm_013⟩, ⟨_, cm_113⟩, ⟨_, cm_023⟩, ⟨_, cm_123⟩,
    ⟨_, cm_223⟩, ⟨_, cm_033⟩, ⟨_, cm_133⟩, ⟨_, cm_233⟩, ⟨_, cm_333⟩,
    ⟨_, cm_004⟩, ⟨_, cm_014⟩, ⟨_, cm_114⟩, ⟨_, cm_024⟩, ⟨_, cm_124⟩,
    ⟨_, cm_224⟩, ⟨_, cm_034⟩, ⟨_, cm_134⟩, ⟨_, cm_234⟩, ⟨_, cm_334⟩,
    ⟨_, cm_044⟩, ⟨_, cm_144⟩, ⟨_, cm_244⟩, ⟨_, cm_344⟩, ⟨_, cm_444⟩,
    ⟨_, cm_005⟩, ⟨_, cm_015⟩, ⟨_, cm_115⟩, ⟨_, cm_025⟩, ⟨_, cm_125⟩,
    ⟨_, cm_225⟩, ⟨_, cm_035⟩, ⟨_, cm_135⟩, ⟨_, cm_235⟩, ⟨_, cm_335⟩,
    ⟨_, cm_045⟩, ⟨_, cm_145⟩, ⟨_, cm_245⟩, ⟨_, cm_345⟩, ⟨_, cm_445⟩,
    ⟨_, cm_055⟩, ⟨_, cm_155⟩, ⟨_, cm_255⟩, ⟨_, cm_355⟩, ⟨_, cm_455⟩,
    ⟨_, cm_555⟩, ⟨_, cm_006⟩, ⟨_, cm_016⟩, ⟨_, cm_116⟩, ⟨_, cm_026⟩,
    ⟨_, cm_126⟩, ⟨_, cm_226⟩, ⟨_, cm_036⟩, ⟨_, cm_136⟩, ⟨_, cm_236⟩,
    ⟨_, cm_336⟩, ⟨_, cm_046⟩, ⟨_, cm_146⟩, ⟨_, cm_246⟩, ⟨_, cm_346⟩,
    ⟨_, cm_446⟩, ⟨_, cm_056⟩, ⟨_, cm_156⟩, ⟨_, cm_256⟩, ⟨_, cm_356⟩,
    ⟨_, cm_456⟩, ⟨_, cm_556⟩, ⟨_, cm_066⟩, ⟨_, cm_166⟩, ⟨_, cm_266⟩,
    ⟨_, cm_366⟩, ⟨_, cm_466⟩, ⟨_, cm_566⟩, ⟨_, cm_666⟩, ⟨_, cm_007⟩,
    ⟨_, cm_017⟩, ⟨_, cm_117⟩, ⟨_, cm_027⟩, ⟨_, cm_127⟩, ⟨_, cm_227⟩,
    ⟨_, cm_037⟩, ⟨_, cm_137⟩, ⟨_, cm_237⟩, ⟨_, cm_337⟩, ⟨_, cm_047⟩,
    ⟨_, cm_147⟩, ⟨_, cm_247⟩, ⟨_, cm_347⟩, ⟨_, cm_447⟩, ⟨_, cm_057⟩,
    ⟨_, cm_157⟩, ⟨_, cm_257⟩, ⟨_, cm_357⟩, ⟨_, cm_457⟩, ⟨_, cm_557⟩,
    ⟨_, cm_067⟩, ⟨_, cm_167⟩, ⟨_, cm_267⟩, ⟨_, cm_367⟩, ⟨_, cm_467⟩,
    ⟨_, cm_567⟩, ⟨_, cm_667⟩, ⟨_, cm_077⟩, ⟨_, cm_177⟩, ⟨_, cm_277⟩,
    ⟨_, cm_377⟩, ⟨_, cm_477⟩, ⟨_, cm_577⟩, ⟨_, cm_677⟩, ⟨_, cm_777⟩]

theorem contacts_m : ∀ b ∈ Bm, ∃ c K, ctOKs 6 sr 4 16 true Em c K b = true := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
  have hi' : i < 12 := hi
  have key : ∀ j, j < 12 → ctsOKs 6 sr 4 16 true Em (((ctsm.zip ksm).drop j).take 1)
      ((Bm.drop j).take 1) = true := by
    intro j hj
    interval_cases j
    exacts [ctm_0, ctm_1, ctm_2, ctm_3, ctm_4, ctm_5,
      ctm_6, ctm_7, ctm_8, ctm_9, ctm_10, ctm_11]
  refine ctsOKs_mem _ _ (key i hi') _ ?_
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons]
  exact List.mem_cons_self

theorem close_m : ∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 →
    |1208925819614629174706176 *
      (f3 √6 x y z Em / ((3 * den3 : ℤ) : ℝ)) - e3 x y z Rm| ≤ ((4913 : ℕ) : ℝ) :=
  fun _ _ _ hx hy hz =>
    near3_sound root (mul_pos (by norm_num) den3_pos) near_m hx hy hz

theorem sector_m {x y z : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ 1)
    (h4 : 0 ≤ 1 + 2 * sgn true * (x * y * z) - x ^ 2 - y ^ 2 - z ^ 2) :
    0 ≤ slackV √6 den3 lcst true blocks x y z := by
  have hd : (0 : ℝ) < ((3 * den3 : ℤ) : ℝ) := Int.cast_pos.2 (mul_pos (by norm_num) den3_pos)
  have h := sector_nonneg (H := 1208925819614629174706176)
    (S := fun x y z => f3 √6 x y z Em / ((3 * den3 : ℤ) : ℝ))
    (D := fun x y z => 1 + 2 * sgn true * (x * y * z) - x ^ 2 - y ^ 2 - z ^ 2) (by norm_num)
    close_m (fun x y z => by simp [e3, e2, e1, lev, Dm, sgn]; ring)
    (fun b hb X Y Z hB h1 h2 h3 h4 => by
      obtain ⟨c, K, hc⟩ := contacts_m b hb
      exact div_nonneg
        (ctOKs_sound root (by norm_num) hc hB (h1.trans (h2.trans h3)) (h2.trans h3) h3 h4) hd.le)
    cover_m h0 h1 h2 h3 h4
  have he := eq_m
  rw [fr3_eq] at he
  have ab : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → |t| ≤ 1 := fun a b => abs_le.2 ⟨by linarith, b⟩
  rw [← f3_slack root.sq, eq3_sound he (ab h0 (h1.trans (h2.trans h3)))
    (ab (h0.trans h1) (h2.trans h3)) (ab (h0.trans (h1.trans h2)) h3)]
  have := mul_nonneg h hd.le
  rwa [div_mul_cancel₀ _ hd.ne'] at this

end PFrameEnergy.E6Dim6P5
