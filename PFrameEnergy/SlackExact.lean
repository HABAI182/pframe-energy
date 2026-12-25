module

public import PFrameEnergy.Checker

/-!
# Exact slack polynomial and contact checks over `ℤ[√r]` (core Lean only)

A polynomial in `(t, a, b)` is a nested list with `t` outermost.  Soundness is proved in
`PFrameEnergy.SlackSound`.
-/

@[expose] public section

namespace PFrameEnergy.Chk

variable {α β : Type}

noncomputable section

/-- `a + b √r` -/
structure Zr where
  (a b : Int)
abbrev Q1 := List Zr
abbrev Q2 := List Q1
abbrev Q3 := List Q2

def z0 : Zr := ⟨.ofNat 0, .ofNat 0⟩
def zcons (x : Zr) (l : Q1) : Q1 := seqI x.a fun a => seqI x.b fun b => ⟨a, b⟩ :: l
def zradd (x y : Zr) : Zr := ⟨zadd x.a y.a, zadd x.b y.b⟩
/-- multiplication in `ℤ[√r]` -/
def zrmul (r : Nat) (x y : Zr) : Zr :=
  ⟨zadd (zmul x.a y.a) (zmul (.ofNat r) (zmul x.b y.b)), zadd (zmul x.a y.b) (zmul x.b y.a)⟩
def zrsc (c : Int) (x : Zr) : Zr := ⟨zmul c x.a, zmul c x.b⟩
def qa1 : Q1 → Q1 → Q1 := ladd zcons zradd
def qa2 : Q2 → Q2 → Q2 := ladd List.cons qa1
def qa3 : Q3 → Q3 → Q3 := ladd List.cons qa2
def qm1 (r : Nat) (c : Zr) : Q1 → Q1 := smap zcons (zrmul r c)
def qm2 (r : Nat) (c : Zr) : Q2 → Q2 := smap List.cons (qm1 r c)
def qm3 (r : Nat) (c : Zr) : Q3 → Q3 := smap List.cons (qm2 r c)
def qs1 (c : Int) : Q1 → Q1 := smap zcons (zrsc c)
def qs2 (c : Int) : Q2 → Q2 := smap List.cons (qs1 c)
def qs3 (c : Int) : Q3 → Q3 := smap List.cons (qs2 c)

/-- weighted square `w v(a) v(b)` -/
structure Sq where
  (w : Zr) (v : Q1)
def outer (r : Nat) (s : Sq) : Q2 := smap List.cons (fun x => qm1 r (zrmul r s.w x) s.v) s.v
def gram (r : Nat) (l : List Sq) : Q2 :=
  List.rec (motive := fun _ => Q2) [] (fun s _ ih => qa2 (outer r s) ih) l

/-- multiplication by a power of the variable -/
def pad (z : α) (n : Nat) (l : List α) : List α :=
  Nat.rec (motive := fun _ => List α) l (fun _ ih => z :: ih) n
/-- the monomial `c a^i b^j t^l` -/
structure Tm where
  (c : Int) (i j l : Nat)
/-- sign of `(-1)^l` in the negative sector -/
def sgc (neg : Bool) (l : Nat) (c : Int) : Int :=
  cond (neg && Nat.beq (Nat.mod l 2) 1) (zmul (.negSucc 0) c) c
def tmQ (neg : Bool) (e : Nat) (M : Q2) (t : Tm) : Q3 :=
  pad [] t.l [pad [] (t.i + e)
    (smap List.cons (fun r => pad z0 (t.j + e) (qs1 (sgc neg t.l t.c) r)) M)]
def tmsQ (neg : Bool) (e : Nat) (M : Q2) (l : List Tm) : Q3 :=
  List.rec (motive := fun _ => Q3) [] (fun t _ ih => qa3 (tmQ neg e M t) ih) l
/-- one block: parity, monomials of the zonal polynomial, weighted squares -/
structure Blk where
  (e : Nat) (tm : List Tm) (sq : List Sq)
def ker (r : Nat) (neg : Bool) (l : List Blk) : Q3 :=
  List.rec (motive := fun _ => Q3) []
    (fun b _ ih => fr2 (gram r b.sq) fun M => qa3 (tmsQ neg b.e M b.tm) ih) l
where
  /-- full evaluation in one variable -/
  fr1 {β : Type} (p : Q1) : (Q1 → β) → β :=
    List.rec (motive := fun _ => (Q1 → β) → β) (fun k => k [])
      (fun a _ ih k => ih fun l => seqI a.a fun x => seqI a.b fun y => k (⟨x, y⟩ :: l)) p
  /-- full evaluation in two variables -/
  fr2 {β : Type} (p : Q2) : (Q2 → β) → β :=
    List.rec (motive := fun _ => (Q2 → β) → β) (fun k => k [])
      (fun a _ ih k => ih fun l => fr1 a fun a' => k (a' :: l)) p
/-- full evaluation in three variables -/
def fr3 (p : Q3) : (Q3 → β) → β :=
  List.rec (motive := fun _ => (Q3 → β) → β) (fun k => k [])
    (fun a _ ih k => ih fun l => ker.fr2 a fun a' => k (a' :: l)) p

/-- cyclic rotation of the variables -/
def mrg (z : α) (p : List α) : List (List α) → List (List α) :=
  List.rec (motive := fun _ => List (List α) → List (List α))
    (fun q => smap List.cons (fun r => z :: r) q)
    (fun a _ ih q => List.rec (motive := fun _ => List (List α)) ([a] :: ih [])
      (fun r q _ => (a :: r) :: ih q) q) p
def mrg2 (p : Q2) : List Q2 → List Q2 :=
  List.rec (motive := fun _ => List Q2 → List Q2) (fun q => smap List.cons (mrg z0 []) q)
    (fun a _ ih q => List.rec (motive := fun _ => List Q2) (mrg z0 a [] :: ih [])
      (fun r q _ => mrg z0 a r :: ih q) q) p
def rot (p : Q3) : Q3 := List.rec (motive := fun _ => Q3) [] (fun a _ ih => mrg2 a ih) p

/-- `d (x^5 + y^5 + z^5) + l` -/
def pow5 (d : Int) (l : Zr) : Q3 :=
  [[[l, z0, z0, z0, z0, ⟨d, 0⟩], [], [], [], [], [⟨d, 0⟩]], [], [], [], [], [[⟨d, 0⟩]]]
def slackQ (r : Nat) (d : Int) (l : Zr) (neg : Bool) (bl : List Blk) : Q3 :=
  fr3 (ker r neg bl) fun G => fr3 (rot G) fun G1 =>
    qa3 (pow5 d l) (qs3 (.negSucc 0) (qa3 G (qa3 G1 (rot G1))))

/-- scale of the approximation of `√r` -/
def p3 : Nat := pw 3000
where
  /-- power of two -/
  pw (n : Nat) : Nat := 2 ^ n
/-- `s = floor (2^3000 √r)` -/
def srOK (r s : Nat) : Bool :=
  Nat.ble (s * s) (r * (p3 * p3)) && Nat.ble (r * (p3 * p3)) ((s + 1) * (s + 1))
/-- lower bound of `2^3000 (a + b √r)`, exact up to `|b|` -/
def zlo (s : Nat) (x : Zr) : Int :=
  zadd (zmul x.a (.ofNat p3)) (zmul x.b (cond (nonneg x.b) (.ofNat s) (.ofNat (Nat.succ s))))
def znn (s : Nat) (x : Zr) : Bool := nonneg (zlo s x)
def blOK (s : Nat) (l : List Blk) : Bool := l.all fun b => b.sq.all fun q => znn s q.w

/-- comparison with rounded coefficients: `|2^80 x - d r| ≤ d` -/
def near (s : Nat) (d : Int) (x : Zr) (r : Int) : Bool :=
  let y := zrsc (.ofNat 1208925819614629174706176) x
  znn s ⟨zadd y.a (zmul d (zadd (Int.neg r) 1)), y.b⟩ &&
  znn s ⟨zadd (Int.neg y.a) (zmul d (zadd r 1)), Int.neg y.b⟩
/-- entrywise comparison of lists of length at most `n` -/
def nearN (z : α) (w : β) (f : α → β → Bool) (n : Nat) : List α → List β → Bool :=
  Nat.rec (motive := fun _ => List α → List β → Bool) (fun p q => p.isEmpty && q.isEmpty)
    (fun _ ih p q => f (hd z p) (hd w q) && ih (tl p) (tl q)) n
def near3 (s n : Nat) (d : Int) : Q3 → P3 → Bool :=
  nearN [] [] (nearN [] [] (nearN z0 0 (near s d) n) n) n

/-! ### Contacts -/

section shift
variable (sq : α → List α → List α) (add : α → α → α) (mc : α → α) (sk : Nat → α → α) (z : α)

/-- `M^n p((C + t) / M)` for a polynomial of degree at most `n` -/
def shN (M n : Nat) : List α → List α :=
  Nat.rec (motive := fun _ => List α → List α) (fun p => [hd z p])
    (fun n ih p => go sq add mc (sk (Nat.pow M (Nat.succ n)) (hd z p)) (ih (tl p))) n
end shift
def fit (n : Nat) (p : List α) : Bool := Nat.ble p.length (Nat.succ n)
def isz (x : Zr) : Bool := (match x.a with | .ofNat 0 => true | _ => false) &&
  (match x.b with | .ofNat 0 => true | _ => false)
def cz (C : Zr) (f : α → List β) (x : α) : List β := cond (isz C) [] (f x)
def sh0 (r : Nat) (C : Zr) (M n : Nat) : Q3 → Q3 :=
  shN List.cons qa2 (cz C (qm2 r C)) (fun k => qs2 (.ofNat k)) [] M n
def sh1 (r : Nat) (C : Zr) (M n : Nat) : Q3 → Q3 :=
  smap List.cons (shN List.cons qa1 (cz C (qm1 r C)) (fun k => qs1 (.ofNat k)) [] M n)
def sh2 (r : Nat) (C : Zr) (M n : Nat) : Q3 → Q3 :=
  smap List.cons (smap List.cons
    (shN zcons zradd (zrmul r C) (fun k => zrsc (.ofNat k)) z0 M n))

/-- the Gram determinant `1 ± 2xyz - x² - y² - z²` -/
def Dq (neg : Bool) : Q3 :=
  [[[⟨1, 0⟩, z0, ⟨-1, 0⟩], [], [⟨-1, 0⟩]], [[], [z0, ⟨cond neg (-2) 2, 0⟩]], [[⟨-1, 0⟩]]]
/-- multiplication by `m0 + m1 x + m2 y + m3 z` -/
def qLin (r : Nat) (m0 : Zr) (m1 m2 m3 : Int) (q : Q3) : Q3 :=
  qa3 (qm3 r m0 q) (qa3 ([] :: qs3 m1 q)
    (qa3 (smap List.cons (fun v => [] :: v) (qs3 m2 q))
      (smap List.cons (smap List.cons (fun v => z0 :: v)) (qs3 m3 q))))

/-- upper bound of `2^3000 |x|` -/
def zab (s : Nat) (x : Zr) : Nat := (zlo s x).natAbs + x.b.natAbs
def za1 (s : Nat) : Q1 → Nat := lsum (zab s)
def za2 (s : Nat) : Q2 → Nat := lsum (za1 s)
def za3 (s : Nat) : Q3 → Nat := lsum (za2 s)

/-- the ten coefficients of order at most two, and a weighted bound of the others -/
structure LowZ where
  (a g0 g1 g2 h00 h11 h22 h01 h02 h12 : Zr) (rest : Nat)
def lowZ (s : Nat) (p : Q3) : LowZ :=
  let p0 := hd [] p; let p1 := hd [] (tl p); let p2 := hd [] (tl (tl p))
  let p00 := hd [] p0; let p01 := hd [] (tl p0); let p02 := hd [] (tl (tl p0))
  let p10 := hd [] p1; let p11 := hd [] (tl p1); let p20 := hd [] p2
  { a := hd z0 p00, g2 := hd z0 (tl p00), h22 := hd z0 (tl (tl p00))
    g1 := hd z0 p01, h12 := hd z0 (tl p01), h11 := hd z0 p02
    g0 := hd z0 p10, h02 := hd z0 (tl p10), h01 := hd z0 p11, h00 := hd z0 p20
    rest := 2 * za1 s (tl (tl (tl p00))) + (za1 s (tl (tl p01)) + (za1 s (tl p02)
      + (2 * za2 s (tl (tl (tl p0))) + (za1 s (tl (tl p10)) + (za1 s (tl p11)
      + (za2 s (tl (tl p1)) + (za1 s (tl p20) + (za2 s (tl p2)
      + 2 * za3 s (tl (tl (tl p))))))))))) }

/-- local minimum with vanishing gradient and positive definite second order part -/
def minOK (s : Nat) (l : LowZ) : Bool :=
  isz l.a && (isz l.g0 && (isz l.g1 && (isz l.g2 &&
  seqN (l.rest + (l.h01.b.natAbs + (l.h02.b.natAbs + l.h12.b.natAbs))) fun t =>
  seqI (2 * zlo s l.h00 - Int.ofNat t) fun a => seqI (2 * zlo s l.h11 - Int.ofNat t) fun b =>
  seqI (2 * zlo s l.h22 - Int.ofNat t) fun c => seqI (2 * zlo s l.h01) fun d =>
  seqI (2 * zlo s l.h02) fun e => seqI (2 * zlo s l.h12) fun f => pd a b c d e f)))
/-- local minimum at a corner with strictly negative gradient -/
def corOK (s : Nat) (l : LowZ) : Bool :=
  isz l.a && seqN (l.rest + (2 * zab s l.h00 + (2 * zab s l.h11 + (2 * zab s l.h22 + (zab s l.h01
    + (zab s l.h02 + zab s l.h12)))))) fun t =>
  nonneg (2 * zlo s (zrsc (-1) l.g0) - Int.ofNat t) && (nonneg (2 * zlo s (zrsc (-1) l.g1) - Int.ofNat t)
    && nonneg (2 * zlo s (zrsc (-1) l.g2) - Int.ofNat t))

/-- contact `C / M`, box `|M x - C| ≤ 1 / E`, factor `f`, multiplier `m0 + m1 x + m2 y + m3 z` -/
structure Ct where
  (C0 C1 C2 : Zr) (M0 M1 M2 E f : Nat) (m0 : Zr) (m1 m2 m3 : Int) (cor : Bool)

/-- the box side `l ≤ 2^26 x ≤ h` lies in `|M x - C| ≤ 1` -/
def bxOK (s : Nat) (C : Zr) (M : Nat) (l h : Int) : Bool :=
  znn s ⟨M * l - 67108864 * (C.a - 1), -67108864 * C.b⟩ &&
  znn s ⟨67108864 * (C.a + 1) - M * h, 67108864 * C.b⟩
/-- the multiplier is nonnegative on the box; `N` is a common multiple of the denominators -/
def muOK (s N : Nat) (E : Nat) (c : Ct) : Bool :=
  let q0 := N / c.M0; let q1 := N / c.M1; let q2 := N / c.M2
  (Nat.beq (q0 * c.M0) N && (Nat.beq (q1 * c.M1) N && Nat.beq (q2 * c.M2) N)) &&
  nonneg (zlo s (zradd (zrsc (.ofNat (N * E)) c.m0) (zradd (zrsc (c.m1 * (q0 * E)) c.C0)
    (zradd (zrsc (c.m2 * (q1 * E)) c.C1) (zrsc (c.m3 * (q2 * E)) c.C2))))
    - Int.ofNat ((q0 * c.m1.natAbs + q1 * c.m2.natAbs + q2 * c.m3.natAbs) * p3))

def ctOK (r s N n : Nat) (neg : Bool) (S : Q3) (c : Ct) (b : Bx) : Bool :=
  seqN c.E fun E => seqN (c.M0 * E) fun M0 => seqN (c.M1 * E) fun M1 =>
  seqN (c.M2 * E) fun M2 =>
  let C0 := zrsc (.ofNat E) c.C0; let C1 := zrsc (.ofNat E) c.C1; let C2 := zrsc (.ofNat E) c.C2
  (Nat.blt 0 M0 && (Nat.blt 0 M1 && (Nat.blt 0 M2 && Nat.blt 0 c.f))) &&
  (bxOK s C0 M0 b.l0 b.h0 && (bxOK s C1 M1 b.l1 b.h1 && bxOK s C2 M2 b.l2 b.h2)) &&
  muOK s N E c && (cond c.cor (isz ⟨M0 - C0.a, C0.b⟩ && (isz ⟨M1 - C1.a, C1.b⟩ &&
    isz ⟨M2 - C2.a, C2.b⟩)) true) &&
  fr3 (qa3 (qs3 (.ofNat c.f) S) (qLin r (zrsc (-1) c.m0) (-c.m1) (-c.m2) (-c.m3) (Dq neg)))
    fun W => fit n W && fr3 (sh0 r C0 M0 n W) fun W => W.all (fit n) && fr3 (sh1 r C1 M1 n W)
    fun W => (W.all fun q => q.all (fit n)) && fr3 (sh2 r C2 M2 n W) fun W =>
      cond c.cor (corOK s (lowZ s W)) (minOK s (lowZ s W))

/-- all contacts of a list against the corresponding boxes -/
def ctsOK (r s N n : Nat) (neg : Bool) (S : Q3) (l : List Ct) (bs : List Bx) : Bool :=
  List.rec (motive := fun _ => List Bx → Bool) (fun bs => bs.isEmpty)
    (fun c _ ih bs => match bs with
      | [] => false
      | b :: bs => ctOK r s N n neg S c b && ih bs) l bs

end

end PFrameEnergy.Chk
