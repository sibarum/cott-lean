import AlgebraicPhysics.FivePairs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Ways to have a family more than once

The searches are in `tools/quark-loop/three.py`. None gives a reason for three.

* `mirrored`: one more pair of the same kind brings a mirrored partner for every state: same charge, same side, and the weak
  force on the other half. Nature has no such partners.
* `thirds`: three numbers `M (1 + 2 X)`, `M (1 - X + Y)`, `M (1 - X - Y)`, which is what three places a third of a turn
  apart on a circle give. Their squares add to `3 M² (1 + 2 X²) + 2 M² Y²`.
* `half`: the squares add to `2/3` of the square of the sum exactly when they add to four times the products of two. For the
  roots of the masses of electron, muon and tau this holds as far as it is measured (Koide, 1981). Nobody knows why.
-/

namespace AlgebraicPhysics.Copies

open FivePairs

/-- Fill or empty both the mass pair and one more pair `e`. -/
def partner (s : State) (e : Bool) : State × Bool := (massFlip s, !e)

def side (s : State) (e : Bool) : Bool := !(s 0 ^^ s 1 ^^ s 2 ^^ s 3 ^^ s 4 ^^ e)

theorem mirrored (s : State) (e : Bool) :
    charge (partner s e).1 = charge s ∧ side (partner s e).1 (partner s e).2 = side s e ∧
      weakMoves (partner s e).1 = !weakMoves s := by
  revert s e; decide

theorem thirds (M X Y : ℝ) :
    (M * (1 + 2 * X)) ^ 2 + (M * (1 - X + Y)) ^ 2 + (M * (1 - X - Y)) ^ 2 =
      3 * M ^ 2 * (1 + 2 * X ^ 2) + 2 * M ^ 2 * Y ^ 2 := by ring

theorem half (a b c : ℝ) :
    a ^ 2 + b ^ 2 + c ^ 2 = 2 / 3 * (a + b + c) ^ 2 ↔ a ^ 2 + b ^ 2 + c ^ 2 = 4 * (a * b + b * c + c * a) := by
  constructor <;> intro h <;> nlinarith [h]

end AlgebraicPhysics.Copies
