import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# A family of particles from five pairs of ports

Each pair is filled or empty. Pairs `0 1 2` are the ports of a quark, `3 4` belong to the weak force. Charge is counted
in thirds: `1` for each of the first three, `-3` for pair `3`, and `0` for pair `4`. All 32 states are built as matrices in
`tools/quark-loop/family.py`. Here are the steps that need no matrices.

* `charge_is_turn`: the charge in thirds and the leftover third of a turn agree, up to whole charges.
* `weak_one_half`: pair `4` joins two halves of one particle, and a weak turn moves exactly one of them.
* `charges`: a neutral neutrino, a neutral pair `4` and an electron of `-1` fix all charges.
* `joint`: the product of the three ports turns by `J`, the determinant.

This is a known pattern (the sixteen of `SO(10)`).
-/

namespace AlgebraicPhysics.FivePairs

abbrev State := Fin 5 → Bool

/-- How many of a quark's pairs are filled. -/
def count (s : State) : ℤ := (s 0).toNat + (s 1).toNat + (s 2).toNat

/-- Three times the charge. -/
def charge (s : State) : ℤ := count s - 3 * (s 3).toNat

/-- A weak turn moves a filling between pairs `3` and `4`, so it needs exactly one of them filled. -/
def weakMoves (s : State) : Bool := s 3 != s 4

/-- The mass pair fills pair `4` or empties it. -/
def massFlip (s : State) : State := Function.update s 4 (!s 4)

/-- The charge, in thirds, leaves the same remainder as the leftover thirds of a turn. -/
theorem charge_is_turn (s : State) : (charge s - count s) % 3 = 0 := by
  have : charge s - count s = 3 * (-((s 3).toNat : ℤ)) := by unfold charge; ring
  omega

/-- The two states that the mass joins have one charge and one set of ports, and a weak turn moves just one of them. -/
theorem weak_one_half (s : State) :
    charge (massFlip s) = charge s ∧ count (massFlip s) = count s ∧ weakMoves (massFlip s) = !weakMoves s := by
  revert s; decide

/-- Let a filled quark pair carry `q` and the fourth pair `w`, and shift all so that opposites have opposite charge. A
neutral neutrino (nothing filled) and an electron of `-1` (the fourth pair filled) leave `2/3` and `-1/3`. -/
theorem charges {q w up down : ℚ} (neutrino : -(3 * q + w) / 2 = 0) (electron : w - (3 * q + w) / 2 = -1)
    (hu : up = 2 * q - (3 * q + w) / 2) (hd : down = 2 * q + w - (3 * q + w) / 2) :
    q = 1 / 3 ∧ up = 2 / 3 ∧ down = -1 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Ports that change sign when swapped. Turn them by any `M`, and their product is multiplied by the determinant. -/
theorem joint {A : Type*} [Ring A] [Algebra ℚ A] {a b c : A} (aa : a * a = 0) (bb : b * b = 0) (cc : c * c = 0)
    (ba : b * a = -(a * b)) (ca : c * a = -(a * c)) (cb : c * b = -(b * c)) (x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : ℚ) :
    (x₁ • a + x₂ • b + x₃ • c) * (y₁ • a + y₂ • b + y₃ • c) * (z₁ • a + z₂ • b + z₃ • c) =
      (x₁ * y₂ * z₃ + x₂ * y₃ * z₁ + x₃ * y₁ * z₂ - x₁ * y₃ * z₂ - x₂ * y₁ * z₃ - x₃ * y₂ * z₁) • (a * b * c) := by
  have first : (x₁ • a + x₂ • b + x₃ • c) * (y₁ • a + y₂ • b + y₃ • c) =
      (x₁ * y₂ - x₂ * y₁) • (a * b) + (x₁ * y₃ - x₃ * y₁) • (a * c) + (x₂ * y₃ - x₃ * y₂) • (b * c) := by
    simp only [add_mul, mul_add, smul_mul_smul_comm, aa, bb, cc, ba, ca, cb]; module
  have e1 : a * b * a = 0 := by rw [mul_assoc, ba, mul_neg, ← mul_assoc, aa, zero_mul, neg_zero]
  have e2 : a * b * b = 0 := by rw [mul_assoc, bb, mul_zero]
  have e3 : a * c * a = 0 := by rw [mul_assoc, ca, mul_neg, ← mul_assoc, aa, zero_mul, neg_zero]
  have e4 : a * c * b = -(a * b * c) := by rw [mul_assoc, cb, mul_neg, ← mul_assoc]
  have e5 : a * c * c = 0 := by rw [mul_assoc, cc, mul_zero]
  have e6 : b * c * a = a * b * c := by rw [mul_assoc, ca, mul_neg, ← mul_assoc, ba, neg_mul, neg_neg]
  have e7 : b * c * b = 0 := by rw [mul_assoc, cb, mul_neg, ← mul_assoc, bb, zero_mul, neg_zero]
  have e8 : b * c * c = 0 := by rw [mul_assoc, cc, mul_zero]
  rw [first]
  simp only [add_mul, mul_add, smul_mul_smul_comm, e1, e2, e3, e4, e5, e6, e7, e8]; module

end AlgebraicPhysics.FivePairs
