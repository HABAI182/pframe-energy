module

public import PFrameEnergy.SlackSound

/-!
# Soundness of the contact checks and of the start of the search
-/

@[expose] public section

namespace PFrameEnergy.Chk

variable {α β : Type} {θ x y z t : ℝ} {r s : ℕ}

theorem pow_cast_succ (M n : ℕ) : ((Nat.pow M (Nat.succ n) : ℕ) : ℝ) = (M : ℝ) ^ (n + 1) := by
  have : Nat.pow M (Nat.succ n) = M ^ (n + 1) := rfl
  rw [this]; push_cast; rfl

theorem fit_iff {n : ℕ} {p : List α} : fit n p = true ↔ p.length ≤ n + 1 := by
  simp only [fit, Nat.ble_eq]

theorem lev_shN {sq : α → List α → List α} {add : α → α → α} {mc : α → α} {sk : ℕ → α → α}
    {e : α → ℝ} {z : α} {c u : ℝ} {M : ℕ} (hs : ∀ x l, sq x l = x :: l)
    (h : ∀ a b, e (add a b) = e a + e b) (hm : ∀ a, e (mc a) = c * e a)
    (hk : ∀ k a, e (sk k a) = k * e a) (hz : e z = 0) (hu : (M : ℝ) * u = c + t) (n : ℕ) :
    ∀ p : List α, p.length ≤ n + 1 → lev e t (shN sq add mc sk z M n p) = M ^ n * lev e u p := by
  induction n with
  | zero =>
    intro p hp
    have : shN sq add mc sk z M 0 p = [hd z p] := rfl
    rw [this, lev_split hz p]
    have : tl p = [] := by
      rcases p with _ | ⟨a, _ | ⟨b, l⟩⟩
      · rfl
      · rfl
      · simp at hp
    rw [this]; simp [lev]
  | succ n ih =>
    intro p hp
    have : shN sq add mc sk z M (n + 1) p
        = go sq add mc (sk (Nat.pow M (Nat.succ n)) (hd z p)) (shN sq add mc sk z M n (tl p)) := rfl
    have hp' : (tl p).length ≤ n + 1 := by
      cases p with
      | nil => simp [tl]
      | cons a l => simpa [tl] using hp
    rw [this, lev_go hs h hm, hk, ih _ hp', pow_cast_succ, lev_split hz p]
    linear_combination -((M : ℝ) ^ n * lev e u (tl p)) * hu

theorem lev_smap_mem {f : α → β} {e : α → ℝ} {e' : β → ℝ} {c : ℝ} (l : List α)
    (h : ∀ a ∈ l, e' (f a) = c * e a) : lev e' t (smap List.cons f l) = c * lev e t l := by
  induction l with
  | nil => simp [smap_nil, lev]
  | cons a l ih =>
    have : lev e' t (smap List.cons f (a :: l))
        = e' (f a) + t * lev e' t (smap List.cons f l) := rfl
    rw [this, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
    simp only [lev]; ring

theorem isz_sound {C : Zr} (h : isz C = true) : C.a = 0 ∧ C.b = 0 := by
  obtain ⟨a, b⟩ := C
  simp only [isz, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · split at h1
    · rfl
    · cases h1
  · split at h2
    · rfl
    · cases h2
theorem isz_ez {C : Zr} (h : isz C = true) : ez θ C = 0 := by
  simp [ez, (isz_sound h).1, (isz_sound h).2]

theorem lev_cz {e : β → ℝ} {C : Zr} {f : α → List β} {e' : α → ℝ}
    (h : ∀ a, lev e t (f a) = ez θ C * e' a) (a : α) :
    lev e t (cz C f a) = ez θ C * e' a := by
  unfold cz
  rcases hc : isz C with _ | _
  · exact h a
  · rw [isz_ez hc]; simp [lev]

variable {C : Zr} {M n : ℕ} {u : ℝ}

theorem f3_sh0 (h : θ * θ = r) (hu : (M : ℝ) * u = ez θ C + x) {W : Q3} (hW : fit n W = true) :
    f3 θ x y z (sh0 r C M n W) = M ^ n * f3 θ u y z W :=
  lev_shN (e := f2 θ y z) (z := []) (add := qa2) (mc := cz C (qm2 r C))
    (sk := fun k => qs2 (.ofNat k)) cons_eq f2_add
    (fun a => lev_cz (e := f1 θ z) (e' := f2 θ y z) (fun a => f2_mul h C a) a)
    (fun k a => by simp [f2_sc]) rfl hu n W (fit_iff.1 hW)

theorem f3_sh1 (h : θ * θ = r) (hu : (M : ℝ) * u = ez θ C + y) {W : Q3}
    (hW : W.all (fit n) = true) :
    f3 θ x y z (sh1 r C M n W) = M ^ n * f3 θ x u z W :=
  lev_smap_mem (e := f2 θ u z) (e' := f2 θ y z) W fun a ha =>
    lev_shN (e := f1 θ z) (z := []) (add := qa1) (mc := cz C (qm1 r C))
      (sk := fun k => qs1 (.ofNat k)) cons_eq f1_add
      (fun a => lev_cz (e := ez θ) (e' := f1 θ z) (fun a => f1_mul h C a) a)
      (fun k a => by simp [f1_sc]) rfl hu n a (fit_iff.1 (List.all_eq_true.1 hW a ha))

theorem f3_sh2 (h : θ * θ = r) (hu : (M : ℝ) * u = ez θ C + z) {W : Q3}
    (hW : (W.all fun q => q.all (fit n)) = true) :
    f3 θ x y z (sh2 r C M n W) = M ^ n * f3 θ x y u W :=
  lev_smap_mem (e := f2 θ y u) (e' := f2 θ y z) W fun q hq =>
    lev_smap_mem (e := f1 θ u) (e' := f1 θ z) q fun a ha =>
      lev_shN (e := ez θ) (z := z0) (add := zradd) (mc := zrmul r C)
        (sk := fun k => zrsc (.ofNat k)) zcons_eq ez_add (ez_mul h C)
        (fun k a => by simp [ez_sc]) ez_z0 hu n a
        (fit_iff.1 (List.all_eq_true.1 (List.all_eq_true.1 hW q hq) a ha))

theorem f3_qLin (h : θ * θ = r) (m0 : Zr) (m1 m2 m3 : ℤ) (q : Q3) :
    f3 θ x y z (qLin r m0 m1 m2 m3 q)
      = (ez θ m0 + m1 * x + m2 * y + m3 * z) * f3 θ x y z q := by
  have h1 : ∀ p : Q3, f3 θ x y z ([] :: p) = x * f3 θ x y z p := fun p => by
    simp [f3, f2, lev]
  have h2 : ∀ p : Q3, f3 θ x y z (smap List.cons (fun v => [] :: v) p) = y * f3 θ x y z p :=
    lev_smap (e := f2 θ y z) (e' := f2 θ y z) cons_eq fun a => by simp [f2, f1, lev]
  have h3 : ∀ p : Q3,
      f3 θ x y z (smap List.cons (smap List.cons fun v => z0 :: v) p) = z * f3 θ x y z p :=
    lev_smap (e := f2 θ y z) (e' := f2 θ y z) cons_eq
      (lev_smap (e := f1 θ z) (e' := f1 θ z) cons_eq fun a => by simp [f1, lev, ez_z0])
  simp only [qLin, f3_add, h1, h2, h3, f3_mul h, f3_sc]
  ring

/-! ### Second order expansion -/

theorem zab_bound (h : Root r s θ) (x : Zr) : p3 * |ez θ x| ≤ zab s x := by
  have h1 := zlo_bounds h x
  have h2 : ((zab s x : ℕ) : ℝ) = |(zlo s x : ℝ)| + (x.b.natAbs : ℕ) := by
    simp only [zab]; push_cast [Nat.cast_natAbs]; rfl
  have h6 : (p3 : ℝ) * |ez θ x| = |p3 * ez θ x| := by rw [abs_mul, abs_of_pos p3_pos]
  rw [h2, h6]
  have h3 := le_abs_self (zlo s x : ℝ)
  have h4 := neg_abs_le (zlo s x : ℝ)
  have h5 : (0 : ℝ) ≤ (x.b.natAbs : ℕ) := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2]

theorem lev_abs' {e : α → ℝ} {f : α → ℕ} {H : ℝ} (hH : 0 ≤ H) (ht : |t| ≤ 1)
    (h : ∀ a, H * |e a| ≤ f a) (l : List α) : H * |lev e t l| ≤ lsum f l := by
  induction l with
  | nil => simp [lev, lsum_nil]
  | cons a l ih =>
    simp only [lev, lsum_cons]
    push_cast
    have h1 := abs_add_le (e a) (t * lev e t l)
    have h2 : |t * lev e t l| ≤ |lev e t l| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ht
    calc _ ≤ H * (|e a| + |lev e t l|) := mul_le_mul_of_nonneg_left (by linarith) hH
      _ ≤ _ := by rw [mul_add]; exact add_le_add (h a) ih

theorem za1_abs (h : Root r s θ) (hz : |z| ≤ 1) (p : Q1) : p3 * |f1 θ z p| ≤ za1 s p :=
  lev_abs' p3_pos.le hz (zab_bound h) p
theorem za2_abs (h : Root r s θ) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (p : Q2) :
    p3 * |f2 θ y z p| ≤ za2 s p := lev_abs' p3_pos.le hy (za1_abs h hz) p
theorem za3_abs (h : Root r s θ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (p : Q3) :
    p3 * |f3 θ x y z p| ≤ za3 s p := lev_abs' p3_pos.le hx (za2_abs h hy hz) p

/-- quadratic part -/
def LowZ.val (θ : ℝ) (l : LowZ) (x y z : ℝ) : ℝ :=
  ez θ l.a + ez θ l.g0 * x + ez θ l.g1 * y + ez θ l.g2 * z + ez θ l.h00 * x ^ 2
    + ez θ l.h11 * y ^ 2 + ez θ l.h22 * z ^ 2 + ez θ l.h01 * (x * y) + ez θ l.h02 * (x * z)
    + ez θ l.h12 * (y * z)

theorem f1_split (p : Q1) : f1 θ z p = ez θ (hd z0 p) + z * f1 θ z (tl p) := lev_split ez_z0 p
theorem f2_split (p : Q2) : f2 θ y z p = f1 θ z (hd [] p) + y * f2 θ y z (tl p) :=
  lev_split (e := f1 θ z) rfl p
theorem f3_split (p : Q3) : f3 θ x y z p = f2 θ y z (hd [] p) + x * f3 θ x y z (tl p) :=
  lev_split (e := f2 θ y z) rfl p

theorem mbN {m A H N : ℝ} {k : ℕ} (hm : |m| ≤ N) (hA : H * |A| ≤ k) (hH : 0 ≤ H) :
    H * |m * A| ≤ k * N := by
  have hN : 0 ≤ N := (abs_nonneg m).trans hm
  calc H * |m * A| = |m| * (H * |A|) := by rw [abs_mul]; ring
    _ ≤ N * k := mul_le_mul hm hA (by positivity) hN
    _ = k * N := mul_comm _ _

theorem two_mbN {A N : ℝ} {k : ℕ} (h : p3 * |A| ≤ k * (2 * N)) :
    p3 * |A| ≤ ((2 * k : ℕ) : ℝ) * N := by push_cast; linarith

/-- the terms of order at least three are bounded by `rest * N` -/
theorem lowZ_sound (h : Root r s θ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) {N : ℝ}
    (hc : ∀ a : ℝ, (a = x ∨ a = y ∨ a = z) → |a * (a * a)| ≤ 2 * N)
    (hN : ∀ a : ℝ, (a = x ∨ a = y ∨ a = z) →
      |a * (x * y)| ≤ N ∧ |a * (x * z)| ≤ N ∧ |a * (y * z)| ≤ N) (p : Q3) :
    p3 * |f3 θ x y z p - (lowZ s p).val θ x y z| ≤ (lowZ s p).rest * N := by
  have key : f3 θ x y z p - (lowZ s p).val θ x y z =
      (z * (z * z)) * f1 θ z (tl (tl (tl (hd [] (hd [] p)))))
      + ((z * (y * z)) * f1 θ z (tl (tl (hd [] (tl (hd [] p)))))
      + ((y * (y * z)) * f1 θ z (tl (hd [] (tl (tl (hd [] p)))))
      + ((y * (y * y)) * f2 θ y z (tl (tl (tl (hd [] p))))
      + ((z * (x * z)) * f1 θ z (tl (tl (hd [] (hd [] (tl p)))))
      + ((x * (y * z)) * f1 θ z (tl (hd [] (tl (hd [] (tl p)))))
      + ((y * (x * y)) * f2 θ y z (tl (tl (hd [] (tl p))))
      + ((x * (x * z)) * f1 θ z (tl (hd [] (hd [] (tl (tl p)))))
      + ((x * (x * y)) * f2 θ y z (tl (hd [] (tl (tl p))))
      + (x * (x * x)) * f3 θ x y z (tl (tl (tl p))))))))))) := by
    rw [f3_split p, f3_split (tl p), f3_split (tl (tl p)), f2_split (hd [] p),
      f2_split (tl (hd [] p)), f2_split (tl (tl (hd [] p))), f2_split (hd [] (tl p)),
      f2_split (tl (hd [] (tl p))), f2_split (hd [] (tl (tl p))),
      f1_split (hd [] (hd [] p)), f1_split (tl (hd [] (hd [] p))),
      f1_split (tl (tl (hd [] (hd [] p)))),
      f1_split (hd [] (tl (hd [] p))), f1_split (tl (hd [] (tl (hd [] p)))),
      f1_split (hd [] (tl (tl (hd [] p)))), f1_split (hd [] (hd [] (tl p))),
      f1_split (tl (hd [] (hd [] (tl p)))), f1_split (hd [] (tl (hd [] (tl p)))),
      f1_split (hd [] (hd [] (tl (tl p))))]
    simp only [lowZ, LowZ.val]
    ring
  rw [key]
  have hH := p3_pos.le
  have ad : ∀ {a b : ℝ} {k l : ℕ}, p3 * |a| ≤ k * N → p3 * |b| ≤ l * N →
      p3 * |a + b| ≤ ((k + l : ℕ) : ℝ) * N := fun {a b k l} h1 h2 => by
    push_cast
    have := mul_le_mul_of_nonneg_left (abs_add_le a b) hH
    linarith
  have b1 := fun q => za1_abs h hz q
  have b2 := fun q => za2_abs h hy hz q
  have b3 := fun q => za3_abs h hx hy hz q
  have ix := hN x (by simp)
  have iy := hN y (by simp)
  have iz := hN z (by simp)
  exact ad (two_mbN (mbN (hc z (by simp)) (b1 _) hH)) (ad (mbN iz.2.2 (b1 _) hH)
    (ad (mbN iy.2.2 (b1 _) hH) (ad (two_mbN (mbN (hc y (by simp)) (b2 _) hH))
    (ad (mbN iz.2.1 (b1 _) hH) (ad (mbN ix.2.2 (b1 _) hH) (ad (mbN iy.1 (b2 _) hH)
    (ad (mbN ix.2.1 (b1 _) hH) (ad (mbN ix.1 (b2 _) hH)
      (two_mbN (mbN (hc x (by simp)) (b3 _) hH))))))))))

theorem zlo_mul (h : Root r s θ) (g : Zr) {m N : ℝ} (hm : |m| ≤ N) :
    (zlo s g : ℝ) * m - g.b.natAbs * N ≤ p3 * (ez θ g * m) := by
  obtain ⟨h1, h2⟩ := zlo_bounds h g
  have h3 : |(p3 * ez θ g - zlo s g) * m| ≤ g.b.natAbs * N := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) hm (abs_nonneg _) (Nat.cast_nonneg _)
  linarith [(abs_le.1 h3).1]

theorem minOK_sound (h : Root r s θ) {W : Q3} (H : minOK s (lowZ s W) = true)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) : 0 ≤ f3 θ x y z W := by
  simp only [minOK, seqN_eq, seqI_eq, Bool.and_eq_true] at H
  obtain ⟨ha, h0, h1, h2, hp⟩ := H
  set N : ℝ := (x ^ 2 + y ^ 2 + z ^ 2) / 2 with hNd
  have tw : ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 → |a * b| ≤ N := by
    intro a b c hs
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (a - b), sq_nonneg (a + b), sq_nonneg c]
  have t01 : |x * y| ≤ N := tw x y z (by ring)
  have t02 : |x * z| ≤ N := tw x z y (by ring)
  have t12 : |y * z| ≤ N := tw y z x (by ring)
  have hle : ∀ a : ℝ, (a = x ∨ a = y ∨ a = z) → |a| ≤ 1 := by
    rintro a (rfl | rfl | rfl) <;> assumption
  have sm : ∀ {a b : ℝ}, (a = x ∨ a = y ∨ a = z) → |b| ≤ N → |a * b| ≤ N := fun ha hb => by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hle _ ha)).trans hb
  have hl := lowZ_sound h hx hy hz (N := N) (fun a ha => by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hle a ha)).trans ?_
    rw [abs_of_nonneg (mul_self_nonneg a)]
    rcases ha with h | h | h <;> rw [h] <;>
      linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z])
    (fun a ha => ⟨sm ha t01, sm ha t02, sm ha t12⟩) W
  have hq := pd_sound hp x y z
  push_cast [Int.ofNat_eq_natCast] at hq
  simp only [← Int.cast_abs, ← Nat.cast_natAbs] at hq
  set l := lowZ s W
  have e0 := zlo_mul h l.h01 t01
  have e1 := zlo_mul h l.h02 t02
  have e2 := zlo_mul h l.h12 t12
  have d0 := mul_le_mul_of_nonneg_right (zlo_bounds h l.h00).1 (sq_nonneg x)
  have d1 := mul_le_mul_of_nonneg_right (zlo_bounds h l.h11).1 (sq_nonneg y)
  have d2 := mul_le_mul_of_nonneg_right (zlo_bounds h l.h22).1 (sq_nonneg z)
  have hv : l.val θ x y z = ez θ l.h00 * x ^ 2 + ez θ l.h11 * y ^ 2 + ez θ l.h22 * z ^ 2
      + ez θ l.h01 * (x * y) + ez θ l.h02 * (x * z) + ez θ l.h12 * (y * z) := by
    simp only [LowZ.val, isz_ez ha, isz_ez h0, isz_ez h1, isz_ez h2]; ring
  have hf : p3 * l.val θ x y z - l.rest * N ≤ p3 * f3 θ x y z W := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le (f3 θ x y z W - l.val θ x y z)) p3_pos.le
    linarith
  refine nonneg_of_mul_nonneg_right (le_trans ?_ hf) p3_pos
  rw [hv]
  rw [hNd] at e0 e1 e2 ⊢
  linarith

theorem corOK_sound (h : Root r s θ) {W : Q3} (H : corOK s (lowZ s W) = true)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (hx0 : x ≤ 0) (hy0 : y ≤ 0) (hz0 : z ≤ 0) :
    0 ≤ f3 θ x y z W := by
  simp only [corOK, seqN_eq, Bool.and_eq_true, nonneg_iff] at H
  obtain ⟨ha, h0, h1, h2⟩ := H
  have hle : ∀ a : ℝ, (a = x ∨ a = y ∨ a = z) → |a| ≤ 1 := by
    rintro a (rfl | rfl | rfl) <;> assumption
  set N : ℝ := -(x + y + z) / 2 with hNd
  have on : ∀ a : ℝ, (a = x ∨ a = y ∨ a = z) → |a| ≤ 2 * N := by
    rintro a (rfl | rfl | rfl) <;> rw [abs_of_nonpos (by assumption)] <;> linarith
  have tw : ∀ a b c : ℝ, |a| ≤ 1 → |b| ≤ 1 → a ≤ 0 → b ≤ 0 → c ≤ 0 → a + b + c = x + y + z →
      |a * b| ≤ N := fun a b c ha hb a0 b0 c0 hs => by
    have h3 : |a * b| ≤ |a| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hb
    have h4 : |a * b| ≤ |b| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha
    rw [abs_of_nonpos a0] at h3
    rw [abs_of_nonpos b0] at h4
    linarith
  have t01 : |x * y| ≤ N := tw x y z hx hy hx0 hy0 hz0 (by ring)
  have t02 : |x * z| ≤ N := tw x z y hx hz hx0 hz0 hy0 (by ring)
  have t12 : |y * z| ≤ N := tw y z x hy hz hy0 hz0 hx0 (by ring)
  have sm : ∀ {a b B : ℝ}, (a = x ∨ a = y ∨ a = z) → |b| ≤ B → |a * b| ≤ B := fun ha hb => by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hle _ ha)).trans hb
  have hl := lowZ_sound h hx hy hz (N := N) (fun a ha => sm ha (sm ha (on a ha)))
    (fun a ha => ⟨sm ha t01, sm ha t02, sm ha t12⟩) W
  set l := lowZ s W
  have hH := p3_pos.le
  have low : ∀ (g : Zr) {m B : ℝ}, |m| ≤ B →
      -(zab s g * B) ≤ p3 * (ez θ g * m) := fun g m B hm => by
    have h3 := mbN hm (zab_bound h g) hH
    rw [mul_comm m] at h3
    have := mul_le_mul_of_nonneg_left (neg_abs_le (ez θ g * m)) hH
    linarith
  have a0 := low l.h00 (sm (a := x) (by simp) (on x (by simp)))
  have a1 := low l.h11 (sm (a := y) (by simp) (on y (by simp)))
  have a2 := low l.h22 (sm (a := z) (by simp) (on z (by simp)))
  have a3 := low l.h01 t01
  have a4 := low l.h02 t02
  have a5 := low l.h12 t12
  have gr : ∀ (g : Zr) (T : ℕ) {m : ℝ}, 0 ≤ 2 * zlo s (zrsc (-1) g) - Int.ofNat T → m ≤ 0 →
      (T : ℝ) * -m ≤ 2 * (p3 * (ez θ g * m)) := fun g T m hg hm => by
    have h3 := (Int.cast_le (R := ℝ)).2 hg
    push_cast [Int.ofNat_eq_natCast] at h3
    have h4 := (zlo_bounds h (zrsc (-1) g)).1
    rw [ez_sc] at h4
    push_cast at h4
    have h5 : (T : ℝ) * -m ≤ (2 * (p3 * (-1 * ez θ g))) * -m :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have g0 := gr l.g0 _ h0 hx0
  have g1 := gr l.g1 _ h1 hy0
  have g2 := gr l.g2 _ h2 hz0
  push_cast at g0 g1 g2
  have hv : l.val θ x y z = ez θ l.g0 * x + ez θ l.g1 * y + ez θ l.g2 * z + ez θ l.h00 * (x * x)
      + ez θ l.h11 * (y * y) + ez θ l.h22 * (z * z)
      + ez θ l.h01 * (x * y) + ez θ l.h02 * (x * z) + ez θ l.h12 * (y * z) := by
    simp only [LowZ.val, isz_ez ha]; ring
  have hf : p3 * l.val θ x y z - l.rest * N ≤ p3 * f3 θ x y z W := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le (f3 θ x y z W - l.val θ x y z)) hH
    linarith
  refine nonneg_of_mul_nonneg_right (le_trans ?_ hf) p3_pos
  rw [hv]
  rw [hNd] at a0 a1 a2 a3 a4 a5 ⊢
  linarith

/-! ### Contacts -/

theorem bxOK_sound (h : Root r s θ) {M : ℕ} {l u : ℤ} (H : bxOK s C M l u = true) {X : ℝ}
    (h1 : (l : ℝ) ≤ 67108864 * X) (h2 : 67108864 * X ≤ u) : |(M : ℝ) * X - ez θ C| ≤ 1 := by
  simp only [bxOK, Bool.and_eq_true] at H
  have a := znn_sound h H.1
  have b := znn_sound h H.2
  simp only [ez] at a b ⊢
  push_cast at a b
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have c := mul_le_mul_of_nonneg_left h1 hM
  have d := mul_le_mul_of_nonneg_left h2 hM
  rw [abs_le]; constructor <;> linarith

theorem muOK_sound (h : Root r s θ) {N E : ℕ} {c : Ct} (hN : 0 < N) (hE : 0 < E)
    (H : muOK s N E c = true) {X Y Z : ℝ} (hx : |((c.M0 * E : ℕ) : ℝ) * X - E * ez θ c.C0| ≤ 1)
    (hy : |((c.M1 * E : ℕ) : ℝ) * Y - E * ez θ c.C1| ≤ 1)
    (hz : |((c.M2 * E : ℕ) : ℝ) * Z - E * ez θ c.C2| ≤ 1) :
    0 ≤ ez θ c.m0 + c.m1 * X + c.m2 * Y + c.m3 * Z := by
  simp only [muOK, Bool.and_eq_true, Nat.beq_eq, nonneg_iff] at H
  obtain ⟨⟨h0, h1, h2⟩, h3⟩ := H
  generalize N / c.M0 = q0 at *
  generalize N / c.M1 = q1 at *
  generalize N / c.M2 = q2 at *
  have h3' := (Int.cast_le (R := ℝ)).2 h3
  push_cast [Int.ofNat_eq_natCast] at h3'
  have h4 := (zlo_bounds h (zradd (zrsc (.ofNat (N * E)) c.m0) (zradd (zrsc (c.m1 * (q0 * E)) c.C0)
    (zradd (zrsc (c.m2 * (q1 * E)) c.C1) (zrsc (c.m3 * (q2 * E)) c.C2))))).1
  simp only [ez_add, ez_sc, Int.ofNat_eq_natCast] at h4
  push_cast at h4 hx hy hz
  have t : ∀ (m : ℤ) (q : ℕ) {w : ℝ}, |w| ≤ 1 → -(q * |(m : ℝ)|) ≤ m * q * w := fun m q w hw => by
    have h5 : |(m : ℝ) * q * w| ≤ q * |(m : ℝ)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q), mul_comm |(m : ℝ)|]
      exact mul_le_of_le_one_right (by positivity) hw
    linarith [neg_abs_le ((m : ℝ) * q * w)]
  have t0 := t c.m1 q0 hx
  have t1 := t c.m2 q1 hy
  have t2 := t c.m3 q2 hz
  have k0 : (q0 : ℝ) * c.M0 = N := by exact_mod_cast h0
  have k1 : (q1 : ℝ) * c.M1 = N := by exact_mod_cast h1
  have k2 : (q2 : ℝ) * c.M2 = N := by exact_mod_cast h2
  have key : (N * E : ℝ) * (ez θ c.m0 + c.m1 * X + c.m2 * Y + c.m3 * Z)
      = (N * E * ez θ c.m0 + (c.m1 * (q0 * E) * ez θ c.C0 + (c.m2 * (q1 * E) * ez θ c.C1
        + c.m3 * (q2 * E) * ez θ c.C2)))
        + (c.m1 * q0 * (c.M0 * E * X - E * ez θ c.C0) + c.m2 * q1 * (c.M1 * E * Y - E * ez θ c.C1)
        + c.m3 * q2 * (c.M2 * E * Z - E * ez θ c.C2)) := by
    linear_combination -(E * c.m1 * X : ℝ) * k0 - (E * c.m2 * Y : ℝ) * k1 - (E * c.m3 * Z : ℝ) * k2
  have hp := p3_pos
  have h6 : (q0 * |(c.m1 : ℝ)| + q1 * |(c.m2 : ℝ)| + q2 * |(c.m3 : ℝ)|)
      ≤ N * E * ez θ c.m0 + (c.m1 * (q0 * E) * ez θ c.C0 + (c.m2 * (q1 * E) * ez θ c.C1
        + c.m3 * (q2 * E) * ez θ c.C2)) := by
    refine le_of_mul_le_mul_left ?_ hp
    linarith
  have hNE : (0 : ℝ) < N * E := by positivity
  refine nonneg_of_mul_nonneg_right ?_ hNE
  rw [key]; linarith

theorem ctOK_sound (h : Root r s θ) {N : ℕ} (hN : 0 < N) {neg : Bool} {S : Q3} {c : Ct} {b : Bx}
    (H : ctOK r s N n neg S c b = true) {X Y Z : ℝ} (hb : InBx b X Y Z) (hX : X ≤ 1) (hY : Y ≤ 1)
    (hZ : Z ≤ 1) (hD : 0 ≤ 1 + 2 * sgn neg * (X * Y * Z) - X ^ 2 - Y ^ 2 - Z ^ 2) :
    0 ≤ f3 θ X Y Z S := by
  simp only [ctOK, seqN_eq, fr3_eq, Bool.and_eq_true, Nat.blt_eq] at H
  obtain ⟨⟨⟨⟨p0, p1, p2, pf⟩, b0, b1, b2⟩, hm⟩, hc⟩ := H.1
  obtain ⟨w0, w1, w2, w3⟩ := H.2
  have hE : 0 < c.E := Nat.pos_of_mul_pos_left p0
  have x0 := bxOK_sound h b0 hb.1.1 hb.1.2
  have x1 := bxOK_sound h b1 hb.2.1.1 hb.2.1.2
  have x2 := bxOK_sound h b2 hb.2.2.1 hb.2.2.2
  have eC : ∀ C : Zr, ez θ (zrsc (.ofNat c.E) C) = c.E * ez θ C := fun C => by simp [ez_sc]
  have hmu := muOK_sound h hN hE hm (by rw [← eC]; exact x0) (by rw [← eC]; exact x1)
    (by rw [← eC]; exact x2)
  have s2 := f3_sh2 (x := ((c.M0 * c.E : ℕ) : ℝ) * X - ez θ (zrsc (.ofNat c.E) c.C0))
    (y := ((c.M1 * c.E : ℕ) : ℝ) * Y - ez θ (zrsc (.ofNat c.E) c.C1))
    (z := ((c.M2 * c.E : ℕ) : ℝ) * Z - ez θ (zrsc (.ofNat c.E) c.C2)) (u := Z) h.sq (by ring) w2
  rw [f3_sh1 (u := Y) h.sq (by ring) w1, f3_sh0 (u := X) h.sq (by ring) w0, f3_add, f3_sc,
    f3_qLin h.sq, f3_Dq, ez_sc (-1) c.m0] at s2
  have hfin := (show 0 ≤ f3 θ _ _ _ _ from by
    rcases hcc : c.cor with _ | _
    · rw [hcc] at w3
      exact minOK_sound h w3 x0 x1 x2
    · rw [hcc] at w3 hc
      simp only [Bool.cond_true, Bool.and_eq_true] at hc
      have hs : ∀ {M : ℕ} {C : Zr} {X : ℝ}, isz ⟨M - C.a, C.b⟩ = true → X ≤ 1 →
          (M : ℝ) * X - ez θ C ≤ 0 := fun {M C X} hi hX => by
        have h1 : (M : ℤ) - C.a = 0 := (isz_sound hi).1
        have h2 : C.b = 0 := (isz_sound hi).2
        have h3 : (C.a : ℝ) = M := by
          have : C.a = (M : ℤ) := by linarith
          rw [this]; push_cast; rfl
        simp only [ez, h2, h3]
        have := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg (α := ℝ) M)
        push_cast; linarith
      exact corOK_sound h w3 x0 x1 x2 (hs hc.1 hX) (hs hc.2.1 hY) (hs hc.2.2 hZ))
  rw [s2] at hfin
  have pw : ∀ {M : ℕ}, 0 < M → (0 : ℝ) < (M : ℝ) ^ n := fun hM => by positivity
  have h1 := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right hfin (pw p2)) (pw p1)) (pw p0)
  push_cast [Int.ofNat_eq_natCast] at h1
  have h2 := mul_nonneg hmu hD
  refine nonneg_of_mul_nonneg_right (a := (c.f : ℝ)) ?_ (by exact_mod_cast pf)
  linarith

theorem ctsOK_mem {r s N n : ℕ} {neg : Bool} {S : Q3} (l : List Ct) :
    ∀ bs, ctsOK r s N n neg S l bs = true → ∀ b ∈ bs, ∃ c, ctOK r s N n neg S c b = true := by
  induction l with
  | nil =>
    intro bs h b hb
    have h' : bs.isEmpty = true := h
    rw [List.isEmpty_iff.1 h'] at hb
    cases hb
  | cons c l ih =>
    intro bs h b hb
    cases bs with
    | nil => cases hb
    | cons b' bs =>
      have h' : (ctOK r s N n neg S c b' && ctsOK r s N n neg S l bs) = true := h
      simp only [Bool.and_eq_true] at h'
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨c, h'.1⟩
      · exact ih bs h'.2 b hb

/-! ### Start of the search -/

variable {S D : ℝ → ℝ → ℝ → ℝ} {H : ℝ}

theorem start_sound (hH : 0 < H) {R Dp : P3} {E : ℕ} {bs : List Bx} {T : Tr} {a b c : ℕ}
    (ha : a < 8) (hb : b < 8) (hc : c < 8)
    (hR : ∀ x y z, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → |H * S x y z - e3 x y z R| ≤ E)
    (hDp : ∀ x y z, e3 x y z Dp = H * D x y z)
    (hbx : ∀ b ∈ bs, ∀ X Y Z, InBx b X Y Z → X ≤ Y → Y ≤ Z → Z ≤ 1 → 0 ≤ D X Y Z → 0 ≤ S X Y Z)
    (h : start R Dp E a b c (chk bs T) = true) {X Y Z : ℝ} (hX : InB (2 * a + 1) 16 X)
    (hY : InB (2 * b + 1) 16 Y) (hZ : InB (2 * c + 1) 16 Z) (h1 : X ≤ Y) (h2 : Y ≤ Z) (h3 : Z ≤ 1)
    (h4 : 0 ≤ D X Y Z) : 0 ≤ S X Y Z := by
  simp only [start, mkSt, seqI_eq, seqN_eq] at h
  refine chk_sound (S := S) (D := D) hH hbx T _ ⟨by simp, by simp, by simp, ?_⟩ h X Y Z hX hY hZ
    h1 h2 h3 h4
  intro x y z X Y Z hx hy hz e0 e1 e2
  have bd : ∀ {k : ℕ} {t U : ℝ}, k < 8 → |t| ≤ 1 → ((16 : ℕ) : ℝ) * U = ((2 * k + 1 : ℤ) : ℝ) + t →
      |U| ≤ 1 := fun {k t U} hk ht hU => by
    push_cast at hU
    have hk1 : (k : ℝ) ≤ 7 := by exact_mod_cast Nat.lt_succ_iff.1 hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [abs_le] at ht ⊢; constructor <;> linarith [ht.1, ht.2]
  have hY' := bd hb hy e1
  have hZ' := bd hc hz e2
  have hX' := bd ha hx e0
  have p16 : 0 < 16 := by norm_num
  constructor
  · exact tri (tri (tri (hR X Y Z hX' hY' hZ') (ax0_close p16 hx hY' hZ' e0 R))
      (ax1_close p16 hx hy hZ' e1 _)) (ax2_close p16 hx hy hz e2 _)
  · have h0 := ax0_close p16 hx hY' hZ' e0 Dp
    rw [hDp] at h0
    rw [abs_sub_comm] at h0
    have h1 := ax1_close p16 hx hy hZ' e1 (ax0 (2 * a + 1) 16 Dp)
    exact tri (tri h0 h1) (ax2_close p16 hx hy hz e2 _)

theorem exists_cell {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 1) :
    InB (2 * (min ⌊8 * X⌋₊ 7 : ℕ) + 1) 16 X := by
  have a := Nat.floor_le (by positivity : 0 ≤ 8 * X)
  have b := Nat.lt_floor_add_one (8 * X)
  rcases le_total ⌊8 * X⌋₊ 7 with h | h
  · rw [min_eq_left h]
    refine ⟨?_, ?_, Or.inl ?_⟩ <;> push_cast <;> linarith
  · rw [min_eq_right h]
    have h' : (7 : ℝ) ≤ ⌊8 * X⌋₊ := by exact_mod_cast h
    refine ⟨?_, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
    · rcases h1.lt_or_eq with h2 | h2
      · left; push_cast; linarith
      · exact Or.inr h2

/-- the global conclusion in one sector on the sorted region -/
theorem sector_nonneg (hH : 0 < H) {R Dp : P3} {E : ℕ} {bs : List Bx}
    (hR : ∀ x y z, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → |H * S x y z - e3 x y z R| ≤ E)
    (hDp : ∀ x y z, e3 x y z Dp = H * D x y z)
    (hbx : ∀ b ∈ bs, ∀ X Y Z, InBx b X Y Z → X ≤ Y → Y ≤ Z → Z ≤ 1 → 0 ≤ D X Y Z → 0 ≤ S X Y Z)
    (cover : ∀ a b c, a ≤ b → b ≤ c → c < 8 → ∃ T, start R Dp E a b c (chk bs T) = true)
    {X Y Z : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ Y) (h2 : Y ≤ Z) (h3 : Z ≤ 1) (h4 : 0 ≤ D X Y Z) :
    0 ≤ S X Y Z := by
  have mono : ∀ {U V : ℝ}, U ≤ V → min ⌊8 * U⌋₊ 7 ≤ min ⌊8 * V⌋₊ 7 := fun h =>
    min_le_min_right _ (Nat.floor_le_floor (by linarith))
  have lt : ∀ U : ℝ, min ⌊8 * U⌋₊ 7 < 8 := fun U => Nat.lt_succ_iff.2 (min_le_right _ _)
  obtain ⟨T, hT⟩ := cover _ _ _ (mono h1) (mono h2) (lt Z)
  exact start_sound hH (lt X) (lt Y) (lt Z) hR hDp hbx hT (exists_cell h0 (by linarith))
    (exists_cell (by linarith) (by linarith)) (exists_cell (by linarith) h3) h1 h2 h3 h4

end PFrameEnergy.Chk
