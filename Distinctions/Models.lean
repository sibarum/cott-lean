import Distinctions.Foundation
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Models of a value pair: what it does and does not force

A `ValuePair` is the special case of the foundation with the same values in both readings.

* `clock`: four values, void, a, unit, b at 0, 1, 2, 3. `{a, b}` is a value pair and `a * a = -1` fails.
* `ring R`: ordinary arithmetic. In the Gaussian integers a value pair is `{i, -i}`, and `a * a = -1`
  holds. In the integers there is no value pair.
* So `a * a = -1` is independent of having a value pair. Distributivity and an absorbing void give it.
-/

namespace Distinctions

/-- "`a * a = -1`", said without a `-1`: `a * a` cancels unit under `split`. -/
def SquareIsMinusUnit {V : Type*} (A : Reading V) (a : V) : Prop :=
  A.join .split (A.join .polarize a a) A.unit = A.void

/-- Distributivity and an absorbing void are enough to bring `a * a = -1` out of a value pair. -/
theorem squareIsMinusUnit_of_distrib {V : Type*} {A : Reading V} {a b : V} (h : ValuePair A a b)
    (distrib : ∀ x y z, A.join .polarize x (A.join .split y z) =
      A.join .split (A.join .polarize x y) (A.join .polarize x z))
    (absorb : ∀ x, A.join .polarize x A.void = A.void) : SquareIsMinusUnit A a := by
  have := distrib a a b
  rw [h.cancel, h.cancel, absorb] at this
  exact this.symm

/-! ## The clock -/

/-- The four-hour clock: `split` joins by adding, `polarize` by adding and 2 more. -/
def clock : Reading (ZMod 4) where
  join
    | .split => fun x y => x + y
    | .polarize => fun x y => x + y + 2
  neutral
    | .split => 0
    | .polarize => 2
  join_comm o x y := by cases o <;> simp [add_comm]
  neutral_join o := by cases o <;> decide

theorem clock_valuePair : ValuePair clock 1 3 := ⟨by decide, fun o => by cases o <;> decide⟩

theorem clock_void_ne_unit : clock.void ≠ clock.unit := by decide

/-- Each operation of the clock is associative, so asking for that as well would change nothing. -/
theorem clock_assoc (o : Op) :
    ∀ x y z, clock.join o (clock.join o x y) z = clock.join o x (clock.join o y z) := by
  cases o <;> decide

/-- **`a * a = -1` does not follow from having a value pair.** -/
theorem clock_not_square : ¬ SquareIsMinusUnit clock 1 := by unfold SquareIsMinusUnit; decide

/-- On the clock, repeating either operation on `a` crosses to the other's neutral. -/
theorem clock_cross : clock.join .split 1 1 = clock.unit ∧ clock.join .polarize 1 1 = clock.void := by
  decide

/-! ## Ordinary arithmetic -/

/-- Ordinary arithmetic as a reading. -/
def ring (R : Type*) [CommRing R] : Reading R where
  join
    | .split => fun x y => x + y
    | .polarize => fun x y => x * y
  neutral
    | .split => 0
    | .polarize => 1
  join_comm o x y := by cases o <;> simp [add_comm, mul_comm]
  neutral_join o x := by cases o <;> simp

/-- In the Gaussian integers `{i, -i}` is a value pair: sum zero, product one. -/
theorem gaussian_valuePair : ValuePair (ring GaussianInt) ⟨0, 1⟩ ⟨0, -1⟩ :=
  ⟨by decide, fun o => by cases o <;> decide⟩

/-- There, and in any commutative ring, `a * a = -1` does hold. -/
theorem ring_square {R : Type*} [CommRing R] {a b : R} (h : ValuePair (ring R) a b) :
    SquareIsMinusUnit (ring R) a :=
  squareIsMinusUnit_of_distrib h (fun x y z => mul_add x y z) (fun x => mul_zero x)

/-- The integers have no value pair. -/
theorem int_no_valuePair (a b : ℤ) : ¬ ValuePair (ring ℤ) a b := by
  intro h
  have h1 : a + b = 0 := h.cancel .split
  have h2 : a * b = 1 := h.cancel .polarize
  nlinarith [sq_nonneg a, eq_neg_of_add_eq_zero_right h1, mul_self_nonneg (a - b)]

/-- **`~>` becomes `=>`.** Two different integers never have the same sum and product, so a pair and the
value of its node determine the operation. -/
theorem int_op_determined {x y : ℤ} (hxy : x ≠ y) {o o' : Op}
    (h : (ring ℤ).join o x y = (ring ℤ).join o' x y) : o = o' := by
  have key : x + y ≠ x * y := by
    intro e
    have : (x - 1) * (y - 1) = 1 := by linear_combination -e
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  cases o <;> cases o' <;> first | rfl | exact absurd h key | exact absurd h.symm key

/-- `{-1, 1} & {0, 1} = 0` has one consistent reading: `-1 + 1 = 0` and `0 * 1 = 0`. -/
theorem int_link (o : Op) :
    (Labelled.link o (0 : ℤ) (.leaf (-1)) (.leaf 1) (.leaf 0) (.leaf 1)).Consistent (ring ℤ) ↔
      o = .split := by
  cases o <;> simp [Labelled.Consistent, Labelled.value, ring, Op.other]

/-- A perspective need not collapse any two values: `1 + 2 = 3` shows three. -/
theorem int_no_collapse :
    (Labelled.part .split (3 : ℤ) (.leaf 1) (.leaf 2)).Consistent (ring ℤ) := by
  simp [Labelled.Consistent, Labelled.value, ring]

end Distinctions
