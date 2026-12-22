import Distinctions.Naturals
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.CharZero.Defs

/-!
# Two-sided numbers: one construction, closed two ways

Put a number on each side of a distinction. Closing under `split` identifies pairs with the same net, and gives
negatives (`Balance`). Closing under `polarize` identifies pairs with the same rate, and gives reciprocals
(`Rate`). The identification is the same relation, `SameClosing`, with a different operation.
-/

namespace Distinctions

/-- Two pairs of sides close alike if crossing them agrees: `here ∘ there' = here' ∘ there`. -/
def SameClosing {M : Type*} (op : M → M → M) (x y : M × M) : Prop := op x.1 y.2 = op y.1 x.2

/-- What is needed of the numbers on the sides. Counts have it (`Count.instAmounts`), and so do rates. -/
class Amounts (R : Type*) [CommSemiring R] : Prop where
  add_cancel : ∀ {a b c : R}, a + c = b + c → a = b
  total : ∀ a b : R, (∃ r, a = b + r) ∨ ∃ r, b = a + r
  mul_eq_zero : ∀ {a b : R}, a * b = 0 → a = 0 ∨ b = 0
  one_ne_zero : (1 : R) ≠ 0

instance Count.instAmounts : Amounts Count where
  add_cancel {a b c} h := Count.add_left_cancel' (a := c) (by rw [add_comm c a, add_comm c b]; exact h)
  total := Count.total
  mul_eq_zero := Count.eq_zero_or_of_mul
  one_ne_zero := Count.succ_ne_zero 0

namespace Amounts
variable {R : Type*} [CommSemiring R] [Amounts R]

theorem mul_cancel {a b c : R} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have key : ∀ {a r : R}, (a + r) * c = a * c → r = 0 := fun {a r} h => by
    have : r * c + a * c = 0 + a * c := by
      calc r * c + a * c = (a + r) * c := by ring
        _ = 0 + a * c := by rw [h, zero_add]
    exact (mul_eq_zero (add_cancel this)).resolve_right hc
  rcases total a b with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [key h, add_zero]
  · rw [key h.symm, add_zero]

theorem mul_ne {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  fun h => (mul_eq_zero h).elim ha hb

end Amounts

open Amounts

variable (R : Type*) [CommSemiring R] [Amounts R]

/-! ## Closed under `split`: balances -/

instance balanceSetoid : Setoid (R × R) where
  r := SameClosing (· + ·)
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := by
        rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ (h1 : a + d = c + b) (h2 : c + f = e + d)
        change a + f = e + b
        apply add_cancel (c := c + d)
        calc a + f + (c + d) = (a + d) + (c + f) := by ring
          _ = (c + b) + (e + d) := by rw [h1, h2]
          _ = e + b + (c + d) := by ring }

/-- A credit and a debit, up to their net. -/
def Balance : Type _ := Quotient (balanceSetoid R)

namespace Balance
variable {R}

def mk (here there : R) : Balance R := Quotient.mk (balanceSetoid R) (here, there)

theorem mk_eq {a b c d : R} : mk a b = mk c d ↔ a + d = c + b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem ind {P : Balance R → Prop} (h : ∀ a b, P (mk a b)) (x : Balance R) : P x :=
  Quotient.inductionOn x fun ⟨a, b⟩ => h a b

instance : Zero (Balance R) := ⟨mk 0 0⟩
instance : One (Balance R) := ⟨mk 1 0⟩

instance : Add (Balance R) := ⟨Quotient.map₂ (fun x y => (x.1 + y.1, x.2 + y.2)) (by
  rintro ⟨a, b⟩ ⟨a', b'⟩ (h : a + b' = a' + b) ⟨c, d⟩ ⟨c', d'⟩ (k : c + d' = c' + d)
  change a + c + (b' + d') = a' + c' + (b + d)
  calc a + c + (b' + d') = (a + b') + (c + d') := by ring
    _ = (a' + b) + (c' + d) := by rw [h, k]
    _ = _ := by ring)⟩

/-- Changing sides is negation. -/
instance : Neg (Balance R) := ⟨Quotient.map (fun x => (x.2, x.1)) (by
  rintro ⟨a, b⟩ ⟨a', b'⟩ (h : a + b' = a' + b)
  change b + a' = b' + a
  rw [add_comm b, ← h, add_comm])⟩

/-- The other operation, carried across the sides. That it respects the net uses distributivity. -/
instance : Mul (Balance R) := ⟨Quotient.map₂
    (fun x y => (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)) (by
  rintro ⟨a, b⟩ ⟨a', b'⟩ (h : a + b' = a' + b) ⟨c, d⟩ ⟨c', d'⟩ (k : c + d' = c' + d)
  change a * c + b * d + (a' * d' + b' * c') = a' * c' + b' * d' + (a * d + b * c)
  apply add_cancel (c := b' * c + a' * d)
  calc a * c + b * d + (a' * d' + b' * c') + (b' * c + a' * d)
      = (a + b') * c + (a' + b) * d + a' * d' + b' * c' := by ring
    _ = (a' + b) * c + (a + b') * d + a' * d' + b' * c' := by rw [h]
    _ = a' * (c + d') + b' * (c' + d) + a * d + b * c := by ring
    _ = a' * (c' + d) + b' * (c + d') + a * d + b * c := by rw [k]
    _ = _ := by ring)⟩

theorem add_mk (a b c d : R) : mk a b + mk c d = mk (a + c) (b + d) := rfl
theorem neg_mk (a b : R) : -mk a b = mk b a := rfl
theorem mul_mk (a b c d : R) : mk a b * mk c d = mk (a * c + b * d) (a * d + b * c) := rfl
theorem zero_def : (0 : Balance R) = mk 0 0 := rfl
theorem one_def : (1 : Balance R) = mk 1 0 := rfl

instance : CommRing (Balance R) where
  add_assoc x y z := by
    induction x using ind; induction y using ind; induction z using ind
    simp only [add_mk, add_assoc]
  zero_add x := by induction x using ind; simp only [zero_def, add_mk, zero_add]
  add_zero x := by induction x using ind; simp only [zero_def, add_mk, add_zero]
  add_comm x y := by
    induction x using ind; induction y using ind
    rw [add_mk, add_mk, mk_eq]; ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by
    induction x using ind
    rw [neg_mk, add_mk, zero_def, mk_eq]; ring
  left_distrib x y z := by
    induction x using ind; induction y using ind; induction z using ind
    simp only [add_mk, mul_mk, mk_eq]; ring
  right_distrib x y z := by
    induction x using ind; induction y using ind; induction z using ind
    simp only [add_mk, mul_mk, mk_eq]; ring
  zero_mul x := by induction x using ind; simp only [zero_def, mul_mk, mk_eq]; ring
  mul_zero x := by induction x using ind; simp only [zero_def, mul_mk, mk_eq]; ring
  mul_assoc x y z := by
    induction x using ind; induction y using ind; induction z using ind
    simp only [mul_mk, mk_eq]; ring
  one_mul x := by induction x using ind; simp only [one_def, mul_mk, mk_eq]; ring
  mul_one x := by induction x using ind; simp only [one_def, mul_mk, mk_eq]; ring
  mul_comm x y := by
    induction x using ind; induction y using ind
    simp only [mul_mk, mk_eq]; ring

/-- An amount, all on one side. -/
def of : R →+* Balance R where
  toFun a := mk a 0
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := by rw [add_mk, add_zero]
  map_mul' a b := by rw [mul_mk, mk_eq]; ring

theorem of_injective : Function.Injective (of (R := R)) := fun a b h => by
  simpa using mk_eq.mp h

/-- Every balance is an amount on one side or on the other. -/
theorem eq_of_or_neg (x : Balance R) : ∃ r : R, x = of r ∨ x = -of r := by
  induction x using ind with | _ a b
  rcases total a b with ⟨r, h⟩ | ⟨r, h⟩
  · exact ⟨r, .inl (mk_eq.mpr (by rw [h]; ring))⟩
  · exact ⟨r, .inr (mk_eq.mpr (by rw [h]; ring))⟩

end Balance

/-! ## Closed under `polarize`: rates -/

/-- What is got, for what is given, which is not nothing. -/
def Terms : Type _ := R × {g : R // g ≠ 0}

/-- The terms as a bare pair of sides. -/
def Terms.pair {R : Type*} [CommSemiring R] (x : Terms R) : R × R := (x.1, x.2.1)

instance rateSetoid : Setoid (Terms R) where
  r x y := SameClosing (· * ·) x.pair y.pair
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := by
        rintro ⟨a, b, hb⟩ ⟨c, d, hd⟩ ⟨e, f, hf⟩ (h1 : a * d = c * b) (h2 : c * f = e * d)
        change a * f = e * b
        apply mul_cancel hd
        calc a * f * d = (a * d) * f := by ring
          _ = (c * f) * b := by rw [h1]; ring
          _ = e * b * d := by rw [h2]; ring }

/-- Terms of trade, up to their rate. -/
def Rate : Type _ := Quotient (rateSetoid R)

namespace Rate
variable {R}

def mk (gets gives : R) (h : gives ≠ 0) : Rate R := Quotient.mk (rateSetoid R) (gets, ⟨gives, h⟩)

theorem mk_eq {a b c d : R} {hb : b ≠ 0} {hd : d ≠ 0} : mk a b hb = mk c d hd ↔ a * d = c * b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem ind {P : Rate R → Prop} (h : ∀ a b hb, P (mk a b hb)) (x : Rate R) : P x :=
  Quotient.inductionOn x fun ⟨a, b, hb⟩ => h a b hb

instance : Zero (Rate R) := ⟨mk 0 1 Amounts.one_ne_zero⟩
instance : One (Rate R) := ⟨mk 1 1 Amounts.one_ne_zero⟩

/-- Chaining two trades. -/
instance : Mul (Rate R) := ⟨Quotient.map₂
    (fun x y => (x.1 * y.1, ⟨x.2.1 * y.2.1, mul_ne x.2.2 y.2.2⟩)) (by
  rintro ⟨a, b, hb⟩ ⟨a', b', hb'⟩ (h : a * b' = a' * b) ⟨c, d, hd⟩ ⟨c', d', hd'⟩ (k : c * d' = c' * d)
  change a * c * (b' * d') = a' * c' * (b * d)
  calc a * c * (b' * d') = (a * b') * (c * d') := by ring
    _ = (a' * b) * (c' * d) := by rw [h, k]
    _ = _ := by ring)⟩

/-- The other operation, carried across: scale both trades to give the same, then add what they get. That it
respects the rate uses distributivity. -/
instance : Add (Rate R) := ⟨Quotient.map₂
    (fun x y => (x.1 * y.2.1 + y.1 * x.2.1, ⟨x.2.1 * y.2.1, mul_ne x.2.2 y.2.2⟩)) (by
  rintro ⟨a, b, hb⟩ ⟨a', b', hb'⟩ (h : a * b' = a' * b) ⟨c, d, hd⟩ ⟨c', d', hd'⟩ (k : c * d' = c' * d)
  change (a * d + c * b) * (b' * d') = (a' * d' + c' * b') * (b * d)
  calc (a * d + c * b) * (b' * d') = (a * b') * (d * d') + (c * d') * (b * b') := by ring
    _ = (a' * b) * (d * d') + (c' * d) * (b * b') := by rw [h, k]
    _ = _ := by ring)⟩

theorem mul_mk (a b c d : R) (hb : b ≠ 0) (hd : d ≠ 0) :
    mk a b hb * mk c d hd = mk (a * c) (b * d) (mul_ne hb hd) := rfl
theorem add_mk (a b c d : R) (hb : b ≠ 0) (hd : d ≠ 0) :
    mk a b hb + mk c d hd = mk (a * d + c * b) (b * d) (mul_ne hb hd) := rfl
theorem zero_def : (0 : Rate R) = mk 0 1 Amounts.one_ne_zero := rfl
theorem one_def : (1 : Rate R) = mk 1 1 Amounts.one_ne_zero := rfl

instance : CommSemiring (Rate R) where
  add_assoc x y z := by
    induction x using ind; induction y using ind; induction z using ind
    simp only [add_mk, mk_eq]; ring
  zero_add x := by induction x using ind; simp only [zero_def, add_mk, mk_eq]; ring
  add_zero x := by induction x using ind; simp only [zero_def, add_mk, mk_eq]; ring
  add_comm x y := by
    induction x using ind; induction y using ind
    simp only [add_mk, mk_eq]; ring
  nsmul := nsmulRec
  left_distrib x y z := by
    induction x using ind; induction y using ind; induction z using ind
    simp only [add_mk, mul_mk, mk_eq]; ring
  right_distrib x y z := by
    induction x using ind; induction y using ind; induction z using ind
    simp only [add_mk, mul_mk, mk_eq]; ring
  zero_mul x := by induction x using ind; simp only [zero_def, mul_mk, mk_eq]; ring
  mul_zero x := by induction x using ind; simp only [zero_def, mul_mk, mk_eq]; ring
  mul_assoc x y z := by
    induction x using ind; induction y using ind; induction z using ind
    simp only [mul_mk, mk_eq]; ring
  one_mul x := by induction x using ind; simp only [one_def, mul_mk, mk_eq]; ring
  mul_one x := by induction x using ind; simp only [one_def, mul_mk, mk_eq]; ring
  mul_comm x y := by
    induction x using ind; induction y using ind
    simp only [mul_mk, mk_eq]; ring

theorem mk_eq_zero {a b : R} {hb : b ≠ 0} : mk a b hb = 0 ↔ a = 0 := by
  rw [zero_def, mk_eq, mul_one, zero_mul]

/-- Rates are themselves amounts, so they can be put on two sides again. -/
instance : Amounts (Rate R) where
  add_cancel {x y z} := by
    induction x using ind with | _ a b hb
    induction y using ind with | _ c d hd
    induction z using ind with | _ e f hf
    simp only [add_mk, mk_eq]
    intro h
    apply mul_cancel (mul_ne hf hf)
    apply add_cancel (c := e * b * (d * f))
    calc a * d * (f * f) + e * b * (d * f) = (a * f + e * b) * (d * f) := by ring
      _ = (c * f + e * d) * (b * f) := h
      _ = _ := by ring
  total x y := by
    induction x using ind with | _ a b hb
    induction y using ind with | _ c d hd
    rcases total (a * d) (c * b) with ⟨r, h⟩ | ⟨r, h⟩
    · refine .inl ⟨mk r (b * d) (mul_ne hb hd), ?_⟩
      rw [add_mk, mk_eq]
      calc a * (d * (b * d)) = (a * d) * (b * d) := by ring
        _ = _ := by rw [h]; ring
    · refine .inr ⟨mk r (b * d) (mul_ne hb hd), ?_⟩
      rw [add_mk, mk_eq]
      calc c * (b * (b * d)) = (c * b) * (b * d) := by ring
        _ = _ := by rw [h]; ring
  mul_eq_zero {x y} := by
    induction x using ind with | _ a b hb
    induction y using ind with | _ c d hd
    simp only [mul_mk, mk_eq_zero]
    exact Amounts.mul_eq_zero
  one_ne_zero h := Amounts.one_ne_zero (mk_eq_zero.mp h)

/-- Changing sides is the reciprocal. Only nothing has none. -/
theorem exists_inv {x : Rate R} (hx : x ≠ 0) : ∃ y, x * y = 1 := by
  induction x using ind with | _ a b hb
  have ha : a ≠ 0 := fun h => hx (mk_eq_zero.mpr h)
  exact ⟨mk b a ha, by rw [mul_mk, one_def, mk_eq]; ring⟩

/-- An amount, at one for one. -/
def of : R →+* Rate R where
  toFun a := mk a 1 Amounts.one_ne_zero
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := by rw [add_mk, mk_eq]; ring
  map_mul' a b := by rw [mul_mk, mk_eq]; ring

theorem of_injective : Function.Injective (of (R := R)) := fun a b h => by
  simpa using mk_eq.mp h

end Rate

end Distinctions
