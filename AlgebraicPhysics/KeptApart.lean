import AlgebraicPhysics.FivePairs

/-!
# What keeps quarks from turning into electrons

States are those of `FivePairs.lean`. A turn that is not ruled out moves a filling from one pair to another. All 45 turns,
also those that fill or empty two pairs at once, are in `tools/quark-loop/keep.py`.

* `matter_kept`: a move keeps matter apart from antimatter exactly when it stays among pairs `0 1 2` or among `3 4`.
* `quarks_kept`: and then the number filled among `0 1 2` stays, so a quark stays a quark.
* `weak_side`: the same distinction says which half a weak turn moves: one side for matter, the other for antimatter.
* `split`: five pairs in two groups, each with something to move between: only two and three.
-/

namespace AlgebraicPhysics.KeptApart

open FivePairs

/-- Matter has an even number filled among a quark's pairs. -/
def matter (s : State) : Bool := !(s 0 ^^ s 1 ^^ s 2)

/-- The side: even or odd number filled among all five. -/
def side (s : State) : Bool := !(s 0 ^^ s 1 ^^ s 2 ^^ s 3 ^^ s 4)

/-- Move a filling from pair `k` to pair `l`. -/
def move (k l : Fin 5) (s : State) : State := Function.update (Function.update s k false) l true

set_option maxRecDepth 4000 in
theorem matter_kept : ∀ (k l : Fin 5) (s : State), s k = true → s l = false →
    (matter (move k l s) = matter s ↔ (k.val < 3 ↔ l.val < 3)) := by decide

set_option maxRecDepth 4000 in
theorem quarks_kept : ∀ (k l : Fin 5) (s : State), s k = true → s l = false →
    matter (move k l s) = matter s → count (move k l s) = count s := by decide

theorem weak_side : ∀ s : State, weakMoves s = (matter s != side s) := by decide

theorem split {m n : ℕ} (five : m + n = 5) (hm : 2 ≤ m) (hn : m ≤ n) : m = 2 ∧ n = 3 := by omega

end AlgebraicPhysics.KeptApart
