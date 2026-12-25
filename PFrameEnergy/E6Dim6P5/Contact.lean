module

public import PFrameEnergy.ContactSound

/-!
# Contact checks after an exact rescaling

The contacts of `E₆ + E₆*` have denominators `1`, `2` and `4`.  Substituting `X = M x` first, and
dividing the coefficients exactly, leaves a shift by an integral point of `ℤ[√6]` at an odd scale.
This avoids coefficients divisible by large powers of two, which the kernel caches badly.  The
rescaled polynomial is an untrusted candidate that is compared with the original one.
-/

@[expose] public section

namespace PFrameEnergy.E6Dim6P5

open Chk

noncomputable section

/-- candidate for the coefficients `K x / (p g ^ k)` -/
def dq1 (K g : Nat) (l : Q1) : Nat → Q1 :=
  List.rec (motive := fun _ => Nat → Q1) (fun _ => []) (fun x _ ih p =>
    zcons ⟨fdiv (zmul (.ofNat K) x.a) p, fdiv (zmul (.ofNat K) x.b) p⟩
      (seqN (Nat.mul p g) fun p => ih p)) l
def dq2 (K g1 g2 : Nat) (l : Q2) : Nat → Q2 :=
  List.rec (motive := fun _ => Nat → Q2) (fun _ => []) (fun x _ ih p =>
    dq1 K g2 x p :: seqN (Nat.mul p g1) fun p => ih p) l
def dq3 (K g0 g1 g2 : Nat) (l : Q3) : Nat → Q3 :=
  List.rec (motive := fun _ => Nat → Q3) (fun _ => []) (fun x _ ih p =>
    dq2 K g1 g2 x p :: seqN (Nat.mul p g0) fun p => ih p) l

/-- entrywise comparison `f a b p`, where `p` is multiplied by `g` along the list -/
def rel {α β : Type} (f : α → β → Nat → Bool) (g : Nat) (l : List α) : List β → Nat → Bool :=
  List.rec (motive := fun _ => List β → Nat → Bool) (fun q _ => q.isEmpty)
    (fun a _ ih q p => List.rec (motive := fun _ => Bool) false
      (fun b q _ => f a b p && seqN (Nat.mul p g) fun p => ih q p) q) l
/-- `K x = p u` -/
def rel0 (K : Nat) (x u : Zr) (p : Nat) : Bool :=
  isz (zradd (zrsc (.ofNat K) x) (zrsc (nn p) u))
/-- `K W(x, y, z) = T(g0 x, g1 y, g2 z)` coefficientwise -/
def rel3 (K g0 g1 g2 : Nat) (W T : Q3) : Bool :=
  rel (rel (rel (rel0 K) g2) g1) g0 W T 1

/-- equality of two polynomials of degree less than `n` in each variable -/
def eq3 (n : Nat) (S T : Q3) : Bool :=
  nearN [] [] (nearN [] [] (nearN z0 z0 (fun x y => isz (zradd x (zrsc (.negSucc 0) y))) n) n) n S T

/-- the shift in all three variables -/
def sh3 (r n : Nat) (C0 C1 C2 : Zr) (M0 M1 M2 : Nat) (W : Q3) (k : Q3 → Bool) : Bool :=
  fit n W && fr3 (sh0 r C0 M0 n W) fun W => W.all (fit n) && fr3 (sh1 r C1 M1 n W)
    fun W => (W.all fun q => q.all (fit n)) && fr3 (sh2 r C2 M2 n W) k

/-- `Chk.ctOK` after rescaling; `K` clears the remaining denominators -/
def ctOKs (r s N n : Nat) (neg : Bool) (S : Q3) (c : Ct) (K : Nat) (b : Bx) : Bool :=
  seqN c.E fun E => seqN (c.M0 * E) fun M0 => seqN (c.M1 * E) fun M1 =>
  seqN (c.M2 * E) fun M2 =>
  let C0 := zrsc (.ofNat E) c.C0; let C1 := zrsc (.ofNat E) c.C1; let C2 := zrsc (.ofNat E) c.C2
  (Nat.blt 0 M0 && (Nat.blt 0 M1 && (Nat.blt 0 M2 && (Nat.blt 0 c.f && Nat.blt 0 K)))) &&
  (bxOK s C0 M0 b.l0 b.h0 && (bxOK s C1 M1 b.l1 b.h1 && bxOK s C2 M2 b.l2 b.h2)) &&
  muOK s N E c && (cond c.cor (isz ⟨M0 - C0.a, C0.b⟩ && (isz ⟨M1 - C1.a, C1.b⟩ &&
    isz ⟨M2 - C2.a, C2.b⟩)) true) &&
  fr3 (qa3 (qs3 (.ofNat c.f) S) (qLin r (zrsc (-1) c.m0) (-c.m1) (-c.m2) (-c.m3) (Dq neg)))
    fun W => fr3 (dq3 K c.M0 c.M1 c.M2 W 1) fun T => rel3 K c.M0 c.M1 c.M2 W T &&
      sh3 r n C0 C1 C2 E E E T fun W =>
        cond c.cor (corOK s (lowZ s W)) (minOK s (lowZ s W))

/-- all contacts of a list against the corresponding boxes -/
def ctsOKs (r s N n : Nat) (neg : Bool) (S : Q3) (l : List (Ct × Nat)) (bs : List Bx) : Bool :=
  List.rec (motive := fun _ => List Bx → Bool) (fun bs => bs.isEmpty)
    (fun c _ ih bs => match bs with
      | [] => false
      | b :: bs => ctOKs r s N n neg S c.1 c.2 b && ih bs) l bs

end

variable {θ x y z X Y Z : ℝ} {r s n : ℕ}

theorem sh3_sound (h : θ * θ = r) {C0 C1 C2 : Zr} {M0 M1 M2 : ℕ} {W : Q3} {k : Q3 → Bool}
    (H : sh3 r n C0 C1 C2 M0 M1 M2 W k = true) (hx : (M0 : ℝ) * X = ez θ C0 + x)
    (hy : (M1 : ℝ) * Y = ez θ C1 + y) (hz : (M2 : ℝ) * Z = ez θ C2 + z) :
    ∃ V, k V = true ∧ f3 θ x y z V
      = (M2 : ℝ) ^ n * ((M1 : ℝ) ^ n * ((M0 : ℝ) ^ n * f3 θ X Y Z W)) := by
  simp only [sh3, fr3_eq, Bool.and_eq_true] at H
  obtain ⟨w0, w1, w2, w3⟩ := H
  refine ⟨_, w3, ?_⟩
  rw [f3_sh2 h hz w2, f3_sh1 h hy w1, f3_sh0 h hx w0]

theorem rel_sound {α β : Type} {e : α → ℝ} {e' : β → ℝ} {f : α → β → ℕ → Bool} {g : ℕ} {K t : ℝ}
    (hf : ∀ a b p, f a b p = true → (p : ℝ) * e' b = K * e a) (l : List α) :
    ∀ q p, rel f g l q p = true → (p : ℝ) * lev e' (g * t) q = K * lev e t l := by
  induction l with
  | nil =>
    intro q p H
    have H' : q.isEmpty = true := H
    rw [List.isEmpty_iff.1 H']; simp [lev]
  | cons a l ih =>
    intro q p H
    cases q with
    | nil => cases H
    | cons b q =>
      have H' : (f a b p && seqN (Nat.mul p g) fun p => rel f g l q p) = true := H
      simp only [Bool.and_eq_true, seqN_eq] at H'
      have h1 := hf _ _ _ H'.1
      have h2 := ih _ _ H'.2
      have h3 : ((Nat.mul p g : ℕ) : ℝ) = p * g := Nat.cast_mul p g
      rw [h3] at h2
      simp only [lev]
      linear_combination h1 + t * h2

theorem rel0_sound {K : ℕ} (x u : Zr) (p : ℕ) (H : rel0 K x u p = true) :
    (p : ℝ) * ez θ u = K * ez θ x := by
  have h := isz_ez (θ := θ) H
  rw [ez_add, ez_sc, ez_sc, nn_eq] at h
  push_cast [Int.ofNat_eq_natCast] at h
  linarith

theorem rel3_sound {K g0 g1 g2 : ℕ} {W T : Q3} (H : rel3 K g0 g1 g2 W T = true) :
    f3 θ (g0 * x) (g1 * y) (g2 * z) T = K * f3 θ x y z W := by
  have h := rel_sound (e := f2 θ y z) (e' := f2 θ (g1 * y) (g2 * z)) (t := x)
    (rel_sound (e := f1 θ z) (e' := f1 θ (g2 * z)) (t := y)
      (rel_sound (e := ez θ) (e' := ez θ) (t := z) rel0_sound)) W T 1 H
  rw [Nat.cast_one, one_mul] at h
  exact h

theorem eq3_sound {S T : Q3} (H : eq3 n S T = true) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hz : |z| ≤ 1) : f3 θ x y z S = f3 θ x y z T := by
  have h0 : ∀ a b : Zr, isz (zradd a (zrsc (.negSucc 0) b)) = true →
      |1 * ez θ a - 1 * ez θ b| ≤ 0 := fun a b h => by
    have h := isz_ez (θ := θ) h
    rw [ez_add, ez_sc] at h
    simp only [Int.cast_negSucc, zero_add, Nat.cast_one] at h
    rw [show 1 * ez θ a - 1 * ez θ b = 0 by linarith, abs_zero]
  have h1 := nearN_sound (e := ez θ) (e' := ez θ) ez_z0 ez_z0 h0 hz n
  have h2 := nearN_sound (e := f1 θ z) (e' := f1 θ z) (za := []) (wb := []) rfl rfl h1 hy n
  have h3 := nearN_sound (e := f2 θ y z) (e' := f2 θ y z) (za := []) (wb := []) rfl rfl h2 hx n
    _ _ H
  simp only [mul_zero, one_mul] at h3
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h3)

theorem ctOKs_sound (h : Root r s θ) {N : ℕ} (hN : 0 < N) {neg : Bool} {S : Q3} {c : Ct} {K : ℕ}
    {b : Bx} (H : ctOKs r s N n neg S c K b = true) {X Y Z : ℝ} (hb : InBx b X Y Z)
    (hX : X ≤ 1) (hY : Y ≤ 1) (hZ : Z ≤ 1)
    (hD : 0 ≤ 1 + 2 * sgn neg * (X * Y * Z) - X ^ 2 - Y ^ 2 - Z ^ 2) :
    0 ≤ f3 θ X Y Z S := by
  simp only [ctOKs, seqN_eq, fr3_eq, Bool.and_eq_true, Nat.blt_eq] at H
  obtain ⟨⟨⟨⟨p0, p1, p2, pf, pK⟩, b0, b1, b2⟩, hm⟩, hc⟩ := H.1
  have hE : 0 < c.E := Nat.pos_of_mul_pos_left p0
  have x0 := bxOK_sound h b0 hb.1.1 hb.1.2
  have x1 := bxOK_sound h b1 hb.2.1.1 hb.2.1.2
  have x2 := bxOK_sound h b2 hb.2.2.1 hb.2.2.2
  have eC : ∀ C : Zr, ez θ (zrsc (.ofNat c.E) C) = c.E * ez θ C := fun C => by simp [ez_sc]
  have hmu := muOK_sound h hN hE hm (by rw [← eC]; exact x0) (by rw [← eC]; exact x1)
    (by rw [← eC]; exact x2)
  obtain ⟨hT, hs⟩ := H.2
  obtain ⟨V, w3, s2⟩ := sh3_sound (X := c.M0 * X) (Y := c.M1 * Y) (Z := c.M2 * Z)
    (x := ((c.M0 * c.E : ℕ) : ℝ) * X - ez θ (zrsc (.ofNat c.E) c.C0))
    (y := ((c.M1 * c.E : ℕ) : ℝ) * Y - ez θ (zrsc (.ofNat c.E) c.C1))
    (z := ((c.M2 * c.E : ℕ) : ℝ) * Z - ez θ (zrsc (.ofNat c.E) c.C2)) h.sq hs
    (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  rw [rel3_sound hT, f3_add, f3_sc, f3_qLin h.sq, f3_Dq, ez_sc (-1) c.m0] at s2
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
  have pE : (0 : ℝ) < (c.E : ℝ) ^ n := by positivity
  have pK' : (0 : ℝ) < K := by exact_mod_cast pK
  have h1 := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hfin pE) pE) pE) pK'
  push_cast [Int.ofNat_eq_natCast] at h1
  have h2 := mul_nonneg hmu hD
  refine nonneg_of_mul_nonneg_right (a := (c.f : ℝ)) ?_ (by exact_mod_cast pf)
  linarith

theorem ctsOKs_mem {r s N n : ℕ} {neg : Bool} {S : Q3} (l : List (Ct × ℕ)) :
    ∀ bs, ctsOKs r s N n neg S l bs = true →
      ∀ b ∈ bs, ∃ c K, ctOKs r s N n neg S c K b = true := by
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
      have h' : (ctOKs r s N n neg S c.1 c.2 b' && ctsOKs r s N n neg S l bs) = true := h
      simp only [Bool.and_eq_true] at h'
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨_, _, h'.1⟩
      · exact ih bs h'.2 b hb

end PFrameEnergy.E6Dim6P5
