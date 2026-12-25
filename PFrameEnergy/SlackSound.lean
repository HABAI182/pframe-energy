module

public import PFrameEnergy.CheckerSound
public import PFrameEnergy.SlackExact

/-!
# Soundness of the exact slack and contact checks
-/

@[expose] public section

namespace PFrameEnergy.Chk

variable {α β : Type}

/-- `θ = √r` together with its integer approximation at scale `2^3000` -/
structure Root (r s : ℕ) (θ : ℝ) : Prop where
  sq : θ * θ = r
  lo : (s : ℝ) ≤ p3 * θ
  hi : (p3 : ℝ) * θ ≤ s + 1

theorem root_of_ok {r s : ℕ} (h : srOK r s = true) : Root r s √r := by
  simp only [srOK, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : ((s : ℝ)) * s ≤ r * (p3 * p3) := by exact_mod_cast h1
  have h2' : (r : ℝ) * (p3 * p3) ≤ (s + 1) * (s + 1) := by exact_mod_cast h2
  have hr : √(r : ℝ) * √r = r := Real.mul_self_sqrt (Nat.cast_nonneg r)
  have e : (p3 : ℝ) * √r * (p3 * √r) = r * (p3 * p3) := by linear_combination (p3 : ℝ) * p3 * hr
  refine ⟨hr, ?_, ?_⟩
  · exact (mul_self_le_mul_self_iff (Nat.cast_nonneg s) (by positivity)).2 (h1'.trans e.ge)
  · exact (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 (e.le.trans h2')

/-- real value of `a + b √r` -/
def ez (θ : ℝ) (x : Zr) : ℝ := x.a + x.b * θ
/-- evaluation of polynomials over `ℤ[√r]` -/
def f1 (θ z : ℝ) : Q1 → ℝ := lev (ez θ) z
def f2 (θ y z : ℝ) : Q2 → ℝ := lev (f1 θ z) y
def f3 (θ x y z : ℝ) : Q3 → ℝ := lev (f2 θ y z) x

variable {θ x y z a b t : ℝ} {r s : ℕ}

theorem ez_z0 : ez θ z0 = 0 := by simp [ez, z0]
theorem zcons_eq (x : Zr) (l : Q1) : zcons x l = x :: l := by simp only [zcons, seqI_eq]
theorem ez_add (x y : Zr) : ez θ (zradd x y) = ez θ x + ez θ y := by
  simp only [ez, zradd, zadd_cast]; ring
theorem ez_mul (h : θ * θ = r) (x y : Zr) : ez θ (zrmul r x y) = ez θ x * ez θ y := by
  simp only [ez, zrmul, zadd_cast, zmul_cast, Int.ofNat_eq_natCast, Int.cast_natCast, ← h]; ring
theorem ez_sc (c : ℤ) (x : Zr) : ez θ (zrsc c x) = c * ez θ x := by
  simp only [ez, zrsc, zmul_cast]; ring

theorem f1_add (p q : Q1) : f1 θ z (qa1 p q) = f1 θ z p + f1 θ z q := lev_ladd zcons_eq ez_add p q
theorem f2_add (p q : Q2) : f2 θ y z (qa2 p q) = f2 θ y z p + f2 θ y z q :=
  lev_ladd cons_eq f1_add p q
theorem f3_add (p q : Q3) : f3 θ x y z (qa3 p q) = f3 θ x y z p + f3 θ x y z q :=
  lev_ladd cons_eq f2_add p q
theorem f1_mul (h : θ * θ = r) (c : Zr) (p : Q1) : f1 θ z (qm1 r c p) = ez θ c * f1 θ z p :=
  lev_smap zcons_eq (ez_mul h c) p
theorem f2_mul (h : θ * θ = r) (c : Zr) (p : Q2) : f2 θ y z (qm2 r c p) = ez θ c * f2 θ y z p :=
  lev_smap cons_eq (f1_mul h c) p
theorem f3_mul (h : θ * θ = r) (c : Zr) (p : Q3) :
    f3 θ x y z (qm3 r c p) = ez θ c * f3 θ x y z p := lev_smap cons_eq (f2_mul h c) p
theorem f1_sc (c : ℤ) (p : Q1) : f1 θ z (qs1 c p) = c * f1 θ z p := lev_smap zcons_eq (ez_sc c) p
theorem f2_sc (c : ℤ) (p : Q2) : f2 θ y z (qs2 c p) = c * f2 θ y z p := lev_smap cons_eq (f1_sc c) p
theorem f3_sc (c : ℤ) (p : Q3) : f3 θ x y z (qs3 c p) = c * f3 θ x y z p :=
  lev_smap cons_eq (f2_sc c) p

/-! ### The kernel -/

/-- value of a sum of weighted squares -/
def sqV (θ a b : ℝ) (l : List Sq) : ℝ := (l.map fun s => ez θ s.w * (f1 θ a s.v * f1 θ b s.v)).sum
/-- value of a list of monomials -/
def tmV (a b t : ℝ) (l : List Tm) : ℝ :=
  (l.map fun m => (m.c : ℝ) * (a ^ m.i * b ^ m.j * t ^ m.l)).sum
/-- value of the kernel -/
def kerV (θ a b t : ℝ) (l : List Blk) : ℝ :=
  (l.map fun k => a ^ k.e * b ^ k.e * (tmV a b t k.tm * sqV θ a b k.sq)).sum
/-- sign of a sector -/
def sgn (neg : Bool) : ℝ := bif neg then -1 else 1

theorem f2_gram (h : θ * θ = r) (l : List Sq) : f2 θ a b (gram r l) = sqV θ a b l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have e : f2 θ a b (outer r s) = (ez θ s.w * f1 θ b s.v) * f1 θ a s.v :=
      lev_smap (e := ez θ) (e' := f1 θ b) cons_eq
        (fun x => by rw [f1_mul h, ez_mul h]; ring) s.v
    have : f2 θ a b (gram r (s :: l)) = f2 θ a b (outer r s) + f2 θ a b (gram r l) := f2_add _ _
    rw [this, ih, e]
    simp only [sqV, List.map_cons, List.sum_cons]
    ring

theorem lev_pad {e : α → ℝ} {z : α} (hz : e z = 0) (n : ℕ) (l : List α) :
    lev e t (pad z n l) = t ^ n * lev e t l := by
  induction n with
  | zero => simp [pad]
  | succ n ih =>
    have : lev e t (pad z (n + 1) l) = e z + t * lev e t (pad z n l) := rfl
    rw [this, ih, hz]; ring

theorem sgc_cast (neg : Bool) (l : ℕ) (c : ℤ) :
    ((sgc neg l c : ℤ) : ℝ) * t ^ l = c * (sgn neg * t) ^ l := by
  cases neg with
  | false => simp [sgc, sgn]
  | true =>
    rcases Nat.mod_two_eq_zero_or_one l with h | h
    · have e : Even l := Nat.even_iff.2 h
      have hb : Nat.beq (Nat.mod l 2) 1 = false := by
        have : Nat.mod l 2 = 0 := h
        rw [this]; rfl
      have h' : sgc true l c = c := by simp only [sgc, hb]; rfl
      rw [h', mul_pow]; simp [sgn, e.neg_one_pow]
    · have e : Odd l := Nat.odd_iff.2 h
      have hb : Nat.beq (Nat.mod l 2) 1 = true := by
        have : Nat.mod l 2 = 1 := h
        rw [this]; rfl
      have h' : sgc true l c = -c := by
        have : sgc true l c = zmul (.negSucc 0) c := by simp only [sgc, hb]; rfl
        rw [this, zmul_eq]; simp
      rw [h', mul_pow]; simp [sgn, e.neg_one_pow]

theorem f3_tmQ (neg : Bool) (e : ℕ) (M : Q2) (m : Tm) : f3 θ t a b (tmQ neg e M m) =
    a ^ e * b ^ e * ((m.c * (a ^ m.i * b ^ m.j * (sgn neg * t) ^ m.l)) * f2 θ a b M) := by
  have h1 : f2 θ a b (smap List.cons
      (fun r => pad z0 (m.j + e) (qs1 (sgc neg m.l m.c) r)) M)
      = (b ^ (m.j + e) * (sgc neg m.l m.c : ℤ)) * f2 θ a b M :=
    lev_smap (e := f1 θ b) (e' := f1 θ b) cons_eq (fun r => by
      have := lev_pad (t := b) (e := ez θ) ez_z0 (m.j + e) (qs1 (sgc neg m.l m.c) r)
      rw [f1, this, ← f1, f1_sc]; ring) M
  unfold tmQ f3
  rw [lev_pad (e := f2 θ a b) (z := []) rfl]
  simp only [lev]
  have h2 := lev_pad (t := a) (e := f1 θ b) (z := []) rfl (m.i + e) (smap List.cons
      (fun r => pad z0 (m.j + e) (qs1 (sgc neg m.l m.c) r)) M)
  have h2' := h2.trans (congrArg (a ^ (m.i + e) * ·) h1)
  simp only [f2] at h2' ⊢
  rw [h2', pow_add, pow_add]
  linear_combination (a ^ m.i * a ^ e * (b ^ m.j * b ^ e) * lev (f1 θ b) a M) *
    sgc_cast (t := t) neg m.l m.c

theorem f3_tmsQ (neg : Bool) (e : ℕ) (M : Q2) (l : List Tm) : f3 θ t a b (tmsQ neg e M l) =
    a ^ e * b ^ e * (tmV a b (sgn neg * t) l * f2 θ a b M) := by
  induction l with
  | nil => simp [tmsQ, tmV, f3, lev]
  | cons m l ih =>
    have : f3 θ t a b (tmsQ neg e M (m :: l))
        = f3 θ t a b (tmQ neg e M m) + f3 θ t a b (tmsQ neg e M l) := f3_add _ _
    rw [this, ih, f3_tmQ]
    simp only [tmV, List.map_cons, List.sum_cons]
    ring

theorem fr1_eq (p : Q1) (k : Q1 → β) : ker.fr1 p k = k p := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih =>
    have : ker.fr1 (a :: p) k
        = ker.fr1 p fun l => seqI a.a fun x => seqI a.b fun y => k (⟨x, y⟩ :: l) := rfl
    rw [this, ih, seqI_eq, seqI_eq]
theorem fr2_eq (p : Q2) (k : Q2 → β) : ker.fr2 p k = k p := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih =>
    have : ker.fr2 (a :: p) k = ker.fr2 p fun l => ker.fr1 a fun a' => k (a' :: l) := rfl
    rw [this, ih, fr1_eq]
theorem fr3_eq (p : Q3) (k : Q3 → β) : fr3 p k = k p := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih =>
    have : fr3 (a :: p) k = fr3 p fun l => ker.fr2 a fun a' => k (a' :: l) := rfl
    rw [this, ih, fr2_eq]

theorem f3_ker (h : θ * θ = r) (neg : Bool) (l : List Blk) :
    f3 θ t a b (ker r neg l) = kerV θ a b (sgn neg * t) l := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    have : ker r neg (k :: l)
        = ker.fr2 (gram r k.sq) fun M => qa3 (tmsQ neg k.e M k.tm) (ker r neg l) := rfl
    rw [this, fr2_eq, f3_add, ih, f3_tmsQ, f2_gram h]
    simp only [kerV, List.map_cons, List.sum_cons]

/-! ### Rotation -/

theorem lev_mrg {e : α → ℝ} {z : α} (hz : e z = 0) (p : List α) (q : List (List α)) :
    lev (lev e x) t (mrg z p q) = lev e t p + x * lev (lev e x) t q := by
  induction p generalizing q with
  | nil =>
    have := lev_smap (sb := List.cons) (e := lev e x) (e' := lev e x) (t := t) (c := x)
      (f := fun r => z :: r) cons_eq (fun r => by simp [lev, hz]) q
    have h0 : lev e t ([] : List α) = 0 := rfl
    rw [h0, zero_add]
    exact this
  | cons a p ih =>
    cases q with
    | nil =>
      have : mrg z (a :: p) [] = [a] :: mrg z p [] := rfl
      rw [this]; simp only [lev, ih]; ring
    | cons r q =>
      have : mrg z (a :: p) (r :: q) = (a :: r) :: mrg z p q := rfl
      rw [this]; simp only [lev, ih]; ring

theorem f3_mrg2 (p : Q2) (q : Q3) : f3 θ y z x (mrg2 p q) = f2 θ y z p + x * f3 θ y z x q := by
  have h0 := fun (u : Q1) (v : Q2) => lev_mrg (x := x) (t := z) (e := ez θ) ez_z0 u v
  induction p generalizing q with
  | nil =>
    have := lev_smap (sb := List.cons) (e := f2 θ z x) (e' := f2 θ z x) (t := y) (c := x)
      (f := mrg z0 []) cons_eq (fun r => by
        have := h0 [] r
        simp only [lev, zero_add] at this
        exact this) q
    have h : f2 θ y z [] = 0 := rfl
    rw [h, zero_add]
    exact this
  | cons a p ih =>
    cases q with
    | nil =>
      have h1 : f3 θ y z x (mrg2 (a :: p) [])
        = f2 θ z x (mrg z0 a []) + y * f3 θ y z x (mrg2 p []) := rfl
      have h4 : f3 θ y z x [] = 0 := rfl
      have h2 : f2 θ z x (mrg z0 a []) = f1 θ z a + x * 0 := h0 a []
      have h3 : f2 θ y z (a :: p) = f1 θ z a + y * f2 θ y z p := rfl
      rw [h1, h2, ih, h3, h4]; ring
    | cons r q =>
      have h1 : f3 θ y z x (mrg2 (a :: p) (r :: q))
        = f2 θ z x (mrg z0 a r) + y * f3 θ y z x (mrg2 p q) := rfl
      have h2 : f2 θ z x (mrg z0 a r) = f1 θ z a + x * f2 θ z x r := h0 a r
      have h3 : f2 θ y z (a :: p) = f1 θ z a + y * f2 θ y z p := rfl
      have h4 : f3 θ y z x (r :: q) = f2 θ z x r + y * f3 θ y z x q := rfl
      rw [h1, h2, ih, h3, h4]; ring

theorem f3_rot (p : Q3) : f3 θ y z x (rot p) = f3 θ x y z p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have h1 : f3 θ y z x (rot (a :: p)) = f3 θ y z x (mrg2 a (rot p)) := rfl
    have h2 : f3 θ x y z (a :: p) = f2 θ y z a + x * f3 θ x y z p := rfl
    rw [h1, f3_mrg2, ih, h2]

/-- the slack in one sector, multiplied by the common denominator -/
def slackV (θ : ℝ) (d : ℤ) (l : Zr) (neg : Bool) (bl : List Blk) (x y z : ℝ) : ℝ :=
  d * (x ^ 5 + y ^ 5 + z ^ 5) + ez θ l - (kerV θ y z (sgn neg * x) bl + kerV θ x y (sgn neg * z) bl
    + kerV θ z x (sgn neg * y) bl)

theorem f3_slack (h : θ * θ = r) (d : ℤ) (l : Zr) (neg : Bool) (bl : List Blk) :
    f3 θ x y z (slackQ r d l neg bl) = slackV θ d l neg bl x y z := by
  simp only [slackQ, fr3_eq, f3_add, f3_sc, f3_rot, f3_ker h, slackV]
  have : f3 θ x y z (pow5 d l) = d * (x ^ 5 + y ^ 5 + z ^ 5) + ez θ l := by
    simp only [f3, f2, f1, lev, pow5, ez_z0]
    simp only [ez]; push_cast; ring
  rw [this]; push_cast; ring

theorem f3_Dq (neg : Bool) : f3 θ x y z (Dq neg)
    = 1 + 2 * sgn neg * (x * y * z) - x ^ 2 - y ^ 2 - z ^ 2 := by
  cases neg <;> simp [f3, f2, f1, lev, Dq, ez, z0, sgn] <;> ring

/-! ### Signs and rounding -/

theorem pow_cast_pos (n : ℕ) : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.two_pow_pos n)
theorem p3_eq : ∃ n, p3 = p3.pw n := ⟨3000, rfl⟩
theorem p3_pos : (0 : ℝ) < p3 := by
  obtain ⟨n, hn⟩ := p3_eq
  rw [hn]; exact pow_cast_pos n

theorem zlo_bounds (h : Root r s θ) (x : Zr) :
    (zlo s x : ℝ) ≤ p3 * ez θ x ∧ p3 * ez θ x ≤ zlo s x + x.b.natAbs := by
  have hb : ((x.b.natAbs : ℕ) : ℝ) = |(x.b : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hb]
  unfold zlo ez
  rcases hn : nonneg x.b with _ | _
  · have hx : (x.b : ℝ) < 0 := by
      have : ¬ 0 ≤ x.b := fun k => by rw [nonneg_iff.2 k] at hn; cases hn
      exact_mod_cast not_le.1 this
    simp only [Bool.cond_false, zadd_cast, zmul_cast, Int.ofNat_eq_natCast, Int.cast_natCast]
    push_cast
    rw [abs_of_neg hx]
    constructor <;> nlinarith [h.lo, h.hi]
  · have hx : (0 : ℝ) ≤ x.b := by exact_mod_cast nonneg_iff.1 hn
    simp only [Bool.cond_true, zadd_cast, zmul_cast, Int.ofNat_eq_natCast, Int.cast_natCast]
    rw [abs_of_nonneg hx]
    constructor <;> nlinarith [h.lo, h.hi]

theorem znn_sound (h : Root r s θ) {x : Zr} (hx : znn s x = true) : 0 ≤ ez θ x := by
  have h1 : (0 : ℝ) ≤ zlo s x := by exact_mod_cast nonneg_iff.1 hx
  exact nonneg_of_mul_nonneg_right (h1.trans (zlo_bounds h x).1) p3_pos

theorem near_sound (h : Root r s θ) {d : ℤ} {x : Zr} {n : ℤ} (hx : near s d x n = true) :
    |1208925819614629174706176 * ez θ x - d * n| ≤ d := by
  simp only [near, Bool.and_eq_true] at hx
  have h1 := znn_sound h hx.1
  have h2 := znn_sound h hx.2
  have hn : ∀ a : ℤ, Int.neg a = -a := fun _ => rfl
  simp only [ez, zrsc, zadd_cast, zmul_cast, hn, Int.ofNat_eq_natCast] at h1 h2 ⊢
  push_cast [zmul_cast] at h1 h2
  rw [abs_le]; constructor <;> linarith

theorem nearN_sound {e : α → ℝ} {e' : β → ℝ} {za : α} {wb : β} {f : α → β → Bool} {c d B : ℝ}
    (hz : e za = 0) (hw : e' wb = 0) (hf : ∀ a b, f a b = true → |c * e a - d * e' b| ≤ B)
    (ht : |t| ≤ 1) (n : ℕ) :
    ∀ p q, nearN za wb f n p q = true → |c * lev e t p - d * lev e' t q| ≤ n * B := by
  induction n with
  | zero =>
    intro p q h
    have h' : (p.isEmpty && q.isEmpty) = true := h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h'
    simp [h'.1, h'.2, lev]
  | succ n ih =>
    intro p q h
    have h' : (f (hd za p) (hd wb q) && nearN za wb f n (tl p) (tl q)) = true := h
    simp only [Bool.and_eq_true] at h'
    have := step_close ht (hf _ _ h'.1) (ih _ _ h'.2)
    rw [lev_split hz, lev_split hw]
    push_cast
    calc _ = |(c * e (hd za p) + t * (c * lev e t (tl p)))
          - (d * e' (hd wb q) + t * (d * lev e' t (tl q)))| := by ring_nf
      _ ≤ _ := this.trans (by linarith)

theorem near3_sound (h : Root r s θ) {n : ℕ} {d : ℤ} (hd : 0 < d) {p : Q3} {q : P3}
    (H : near3 s n d p q = true) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |1208925819614629174706176 * (f3 θ x y z p / d) - e3 x y z q| ≤ ((n * (n * n) : ℕ) : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := nearN_sound (e := ez θ) (e' := fun a : ℤ => (a : ℝ)) (f := near s d) ez_z0
    Int.cast_zero (fun a b hab => near_sound h hab) hz n
  have h2 := nearN_sound (e := f1 θ z) (e' := e1 z) (za := []) (wb := []) rfl rfl h1 hy n
  have h3 := nearN_sound (e := f2 θ y z) (e' := e2 y z) (za := []) (wb := []) rfl rfl h2 hx n _ _ H
  have e : 1208925819614629174706176 * (f3 θ x y z p / d) - e3 x y z q
      = (1208925819614629174706176 * lev (f2 θ y z) x p - d * lev (e2 y z) x q) / d := by
    unfold f3 e3; field_simp
  rw [e, abs_div, abs_of_pos hd', div_le_iff₀ hd']
  push_cast
  linarith

end PFrameEnergy.Chk
