import Distinctions.Couplings
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.LinearCombination

/-!
# Time and space from three foundations

A foundation closes to void and to unit, so its sides square to `-1`. Take three. Couple two of them, `a` and `b`, by `0`,
which gives the quaternions, and let the third, `c`, commute with both.

* `c` with `a` is a pair of foundations that commute, which gives the tessarines: `c * a` squares to `1` (`tessarines`).
  There are three such units, `c * a`, `c * b` and `c * (a * b)`, and no two of them commute (`Trio.boosts`).
* An event is `T + X(c a) + Y(c b) + Z(c a b)`. Times its mirror it is `T² - X² - Y² - Z²` (`event_mirror`).
* **Events are what does not depend on which side is which**: exchange the sides of all three foundations, read backwards,
  and exactly the events are unchanged (`flip_iff`). Moving one by `A · A†` gives an event, with the form scaled
  (`move_event`, `move_form`), and `2 + c a b` is a boost (`boost`).
* **Of the eight ways to couple three foundations by `0` or let them commute, three have such units**, and they are the
  three with one coupled pair (`boosts_iff`). With two or three coupled pairs there is a commuting unit that squares to `1`
  instead (`two_coupled`, `three_coupled`), which cuts the whole in two, and quaternions side by side have no such units
  whatever combination is tried (`no_boosts`).

The biquaternions are long known, and so is this use of them. What is chosen here is that `a` and `b` are coupled by `0` and
that `c` commutes.
-/

namespace Distinctions

/-- Three foundations: two coupled by `0`, and one that commutes with both. -/
structure Trio {A : Type*} [Ring A] (a b c : A) : Prop where
  pair : Coupled 0 1 0 1 0 a b
  sq : c * c = -1
  left : c * a = a * c
  right : c * b = b * c

/-- Three units that square to `1`, no two of which commute. -/
structure Boosts {A : Type*} [Ring A] (u v w : A) : Prop where
  u_sq : u * u = 1
  v_sq : v * v = 1
  w_sq : w * w = 1
  uv : v * u = -(u * v)
  uw : w * u = -(u * w)
  vw : w * v = -(v * w)

section

variable {A : Type*} [Ring A] {a b c : A}

/-- Two foundations that commute: their product squares to `1`, and it commutes with both. -/
theorem tessarines (ha : a * a = -1) (hc : c * c = -1) (h : c * a = a * c) :
    c * a * (c * a) = 1 ∧ c * a * a = a * (c * a) ∧ c * a * c = c * (c * a) := by
  refine ⟨?_, by rw [h, mul_assoc, h], by rw [mul_assoc, ← h]⟩
  rw [show c * a * (c * a) = c * (a * c) * a by noncomm_ring, ← h,
    show c * (c * a) * a = c * c * (a * a) by noncomm_ring, ha, hc]
  noncomm_ring

/-- A unit that commutes with `x` and `y` and squares to `-1` turns quarter turns into boosts, and keeps their order. -/
theorem lift (hc : c * c = -1) {x y : A} (hx : c * x = x * c) :
    c * x * (c * y) = -(x * y) := by
  rw [show c * x * (c * y) = c * (x * c) * y by noncomm_ring, ← hx,
    show c * (c * x) * y = c * c * (x * y) by noncomm_ring, hc]
  noncomm_ring

theorem Trio.boosts (h : Trio a b c) : Boosts (c * a) (c * b) (c * (a * b)) := by
  obtain ⟨ha, hb, hab⟩ := h.pair.quaternion_anticommute
  have hba : b * a = -(a * b) := by rw [hab, neg_neg]
  have hc : c * (a * b) = a * b * c := by rw [← mul_assoc, h.left, mul_assoc, h.right, mul_assoc]
  have e₁ : a * (a * b) = -b := by rw [← mul_assoc, ha]; noncomm_ring
  have e₂ : a * b * a = b := by rw [mul_assoc, hba, mul_neg, e₁, neg_neg]
  have e₃ : a * b * b = -a := by rw [mul_assoc, hb]; noncomm_ring
  have e₄ : b * (a * b) = a := by rw [← mul_assoc, hba, neg_mul, e₃, neg_neg]
  constructor
  · rw [lift h.sq h.left, ha, neg_neg]
  · rw [lift h.sq h.right, hb, neg_neg]
  · rw [lift h.sq hc, ← mul_assoc, e₂, hb, neg_neg]
  · rw [lift h.sq h.right, lift h.sq h.left, hba]
  · rw [lift h.sq hc, lift h.sq h.left, e₁, e₂, neg_neg]
  · rw [lift h.sq hc, lift h.sq h.right, e₃, e₄]

/-- **Minkowski's form**: an event times its mirror, for any three such units. -/
theorem Boosts.form {u v w : A} (h : Boosts u v w) (T X Y Z : ℤ) :
    (T • 1 + (X • u + Y • v + Z • w)) * (T • 1 - (X • u + Y • v + Z • w)) =
      (T ^ 2 - X ^ 2 - Y ^ 2 - Z ^ 2) • (1 : A) := by
  simp only [mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h.u_sq, h.v_sq, h.w_sq, h.uv,
    h.uw, h.vw]
  module

/-- **One time and three of space, from three foundations.** -/
theorem event_mirror (h : Trio a b c) (T X Y Z : ℤ) :
    (T • 1 + (X • (c * a) + Y • (c * b) + Z • (c * (a * b)))) *
      (T • 1 - (X • (c * a) + Y • (c * b) + Z • (c * (a * b)))) = (T ^ 2 - X ^ 2 - Y ^ 2 - Z ^ 2) • (1 : A) :=
  h.boosts.form T X Y Z

end

/-! ## Events are what does not depend on the sides

In whole numbers: quaternions whose four parts are pairs `x + y c`. -/

/-- Everything three foundations make, over the integers. -/
abbrev Biq := Quaternion GaussianInt

namespace Biq

/-- The side of the third foundation. -/
def c : GaussianInt := ⟨0, 1⟩

theorem neg_eq (p q r s : GaussianInt) : -(⟨p, q, r, s⟩ : Biq) = ⟨-p, -q, -r, -s⟩ := rfl

theorem mul_eq (p q : Biq) : p * q =
    ⟨p.re * q.re - p.imI * q.imI - p.imJ * q.imJ - p.imK * q.imK, p.re * q.imI + p.imI * q.re + p.imJ * q.imK - p.imK * q.imJ,
      p.re * q.imJ - p.imI * q.imK + p.imJ * q.re + p.imK * q.imI, p.re * q.imK + p.imI * q.imJ - p.imJ * q.imI + p.imK * q.re⟩ := by
  ext <;> simp

theorem trio : Trio (⟨0, 1, 0, 0⟩ : Biq) ⟨0, 0, 1, 0⟩ ⟨c, 0, 0, 0⟩ := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> ext <;> simp [c]

/-- Exchange the two sides of every foundation, and read every product backwards. -/
def flip (q : Biq) : Biq := ⟨star q.re, -star q.imI, -star q.imJ, -star q.imK⟩

/-- `T + X(c a) + Y(c b) + Z(c a b)`. -/
def event (T X Y Z : ℤ) : Biq := ⟨⟨T, 0⟩, ⟨0, X⟩, ⟨0, Y⟩, ⟨0, Z⟩⟩

/-- It does exchange the sides, and reads backwards. -/
theorem flip_sides : flip ⟨0, 1, 0, 0⟩ = -⟨0, 1, 0, 0⟩ ∧ flip ⟨0, 0, 1, 0⟩ = -⟨0, 0, 1, 0⟩ ∧
    flip ⟨c, 0, 0, 0⟩ = -⟨c, 0, 0, 0⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> rfl

theorem flip_mul (p q : Biq) : flip (p * q) = flip q * flip p := by
  rw [mul_eq, mul_eq]
  ext <;> simp [flip] <;> ring

theorem flip_flip (q : Biq) : flip (flip q) = q := by
  ext <;> simp [flip]

/-- **Exactly the events are unchanged.** -/
theorem flip_iff (q : Biq) : flip q = q ↔ ∃ T X Y Z, q = event T X Y Z := by
  constructor
  · intro h
    have h₀ := congrArg (fun r : Biq => r.re.im) h
    have h₁ := congrArg (fun r : Biq => r.imI.re) h
    have h₂ := congrArg (fun r : Biq => r.imJ.re) h
    have h₃ := congrArg (fun r : Biq => r.imK.re) h
    change -q.re.im = q.re.im at h₀
    change -q.imI.re = q.imI.re at h₁
    change -q.imJ.re = q.imJ.re at h₂
    change -q.imK.re = q.imK.re at h₃
    refine ⟨q.re.re, q.imI.im, q.imJ.im, q.imK.im, ?_⟩
    ext <;> simp only [event] <;> omega
  · rintro ⟨T, X, Y, Z, rfl⟩
    ext <;> simp [flip, event]

/-- What a value and its mirror close to. -/
def form (q : Biq) : GaussianInt := q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2

theorem form_event (T X Y Z : ℤ) : form (event T X Y Z) = ((T ^ 2 - X ^ 2 - Y ^ 2 - Z ^ 2 : ℤ) : GaussianInt) := by
  ext <;> simp [form, event, pow_two] ; ring

theorem form_mul (p q : Biq) : form (p * q) = form p * form q := by
  simp only [form, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]; ring

theorem form_flip (q : Biq) : form (flip q) = star (form q) := by
  simp [form, flip]

/-- An event is moved to an event. -/
theorem move_event (p : Biq) (T X Y Z : ℤ) : ∃ T' X' Y' Z', p * event T X Y Z * flip p = event T' X' Y' Z' := by
  rw [← flip_iff, flip_mul, flip_mul, flip_flip, (flip_iff _).2 ⟨T, X, Y, Z, rfl⟩, mul_assoc]

/-- And the form is only scaled, by the size of what `p` closes to. -/
theorem move_form (p q : Biq) : form (p * q * flip p) = form p * star (form p) * form q := by
  rw [form_mul, form_mul, form_flip]; ring

/-- `2 + c a b`. -/
def push : Biq := ⟨2, 0, 0, c⟩

/-- **A boost**: `2 + c a b` mixes time with one direction, `5² - 4² = 3²`, and scales the others by `3`. -/
theorem boost (T X Y Z : ℤ) : push * event T X Y Z * flip push =
    event (5 * T + 4 * Z) (3 * X) (3 * Y) (4 * T + 5 * Z) := by
  rw [mul_eq, mul_eq]
  ext <;> simp [push, event, flip, c] <;> ring

end Biq

/-! ## All the ways to fit three together -/

/-- Which of the three pairs are coupled by `0`. The others commute. -/
structure Fit where
  ab : Bool
  ac : Bool
  bc : Bool
  deriving DecidableEq, Fintype

/-- A product of the sides, each used once or not at all, in the order `a`, `b`, `c`. -/
abbrev Word := Bool × Bool × Bool

/-- Whether `w * v` is `-1` times the word of what is left. A sign for every coupled pair put in order, and for every square. -/
def Fit.minus (f : Fit) (w v : Word) : Bool :=
  ((w.2.1 && v.1 && f.ab) ^^ (w.2.2 && v.1 && f.ac) ^^ (w.2.2 && v.2.1 && f.bc)) ^^
    ((w.1 && v.1) ^^ (w.2.1 && v.2.1) ^^ (w.2.2 && v.2.2))

/-- Squares to `1`. -/
def Fit.plain (f : Fit) (w : Word) : Bool := !f.minus w w

/-- `w * v = -(v * w)`. -/
def Fit.turns (f : Fit) (w v : Word) : Bool := f.minus w v != f.minus v w

def Fit.coupled (f : Fit) : ℕ := f.ab.toNat + f.ac.toNat + f.bc.toNat

set_option maxRecDepth 20000 in
/-- **Three words that square to `1`, no two commuting: exactly when one pair is coupled.** -/
theorem boosts_iff : ∀ f : Fit, (∃ u v w : Word, f.plain u ∧ f.plain v ∧ f.plain w ∧ f.turns u v ∧ f.turns u w ∧ f.turns v w) ↔
    f.coupled = 1 := by decide

/-- One way with none coupled, three with one, three with two and one with three. -/
theorem fits_count : (List.range 4).map (fun n => (Finset.univ.filter fun f : Fit => f.coupled = n).card) = [1, 3, 3, 1] := by
  decide

section

variable {A : Type*} [Ring A] {a b c : A}

/-- `a` coupled to both `b` and `c`, which commute: `b * c` commutes with everything and squares to `1`. -/
theorem two_coupled (hb : b * b = -1) (hc : c * c = -1) (hab : b * a = -(a * b)) (hac : c * a = -(a * c))
    (hbc : c * b = b * c) :
    b * c * (b * c) = 1 ∧ b * c * a = a * (b * c) ∧ b * c * b = b * (b * c) ∧ b * c * c = c * (b * c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show b * c * (b * c) = b * (c * b) * c by noncomm_ring, hbc,
      show b * (b * c) * c = b * b * (c * c) by noncomm_ring, hb, hc]; noncomm_ring
  · rw [mul_assoc, hac, mul_neg, ← mul_assoc, hab]; noncomm_ring
  · rw [mul_assoc, hbc]
  · rw [← mul_assoc, hbc]

/-- All three coupled: `a * b * c` commutes with everything and squares to `1`. -/
theorem three_coupled (ha : a * a = -1) (hb : b * b = -1) (hc : c * c = -1) (hab : b * a = -(a * b))
    (hac : c * a = -(a * c)) (hbc : c * b = -(b * c)) :
    a * b * c * (a * b * c) = 1 ∧ a * b * c * a = a * (a * b * c) ∧ a * b * c * b = b * (a * b * c) ∧
      a * b * c * c = c * (a * b * c) := by
  have h₁ : a * b * c * a = a * (a * b * c) := by
    rw [mul_assoc (a * b), hac, mul_neg, ← mul_assoc, mul_assoc a b a, hab]; noncomm_ring
  have h₂ : a * b * c * b = b * (a * b * c) := by
    rw [mul_assoc (a * b), hbc, mul_neg, show b * (a * b * c) = b * a * (b * c) by noncomm_ring, hab]; noncomm_ring
  have h₃ : a * b * c * c = c * (a * b * c) := by
    rw [show c * (a * b * c) = c * a * (b * c) by noncomm_ring, hac,
      show -(a * c) * (b * c) = -(a * (c * b) * c) by noncomm_ring, hbc]; noncomm_ring
  refine ⟨?_, h₁, h₂, h₃⟩
  rw [show a * b * c * (a * b * c) = a * b * c * a * b * c by noncomm_ring, h₁,
    show a * (a * b * c) * b * c = a * (a * b * c * b) * c by noncomm_ring, h₂,
    show a * (b * (a * b * c)) * c = a * (b * a) * b * (c * c) by noncomm_ring, hab, hc,
    show a * -(a * b) * b * -1 = a * a * (b * b) by noncomm_ring, ha, hb]
  noncomm_ring

end

/-- **Where everything but void can be divided by, only `1` and `-1` square to `1`.** So two of them side by side, as the
quaternions are when there is such a commuting unit, have no two boosts that do not commute. -/
theorem no_boosts {D : Type*} [DivisionRing D] (h2 : (2 : D) ≠ 0) (x y : D × D) (hx : x * x = 1) (hy : y * y = 1) :
    y * x ≠ -(x * y) := by
  intro h
  have h₁ : x.1 * x.1 = 1 := congrArg Prod.fst hx
  have h₂ : y.1 * y.1 = 1 := congrArg Prod.fst hy
  have h₃ : y.1 * x.1 = -(x.1 * y.1) := congrArg Prod.fst h
  have k : x.1 * y.1 ≠ 0 := by
    intro k
    have : x.1 * (x.1 * y.1) * y.1 = 1 := by rw [← mul_assoc, h₁, one_mul, h₂]
    rw [k] at this; simp at this
  apply k
  have h₄ : y.1 * x.1 = x.1 * y.1 := by
    rcases mul_self_eq_one_iff.1 h₁ with e | e <;> simp [e]
  have : (2 : D) * (x.1 * y.1) = 0 := by rw [two_mul]; nth_rw 1 [← h₄]; rw [h₃]; simp
  exact (mul_eq_zero.1 this).resolve_left h2

end Distinctions
