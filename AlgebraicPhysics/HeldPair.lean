import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# What holds the mass pair at a size

`OpenMass.lean` makes the mass two ports `x` and `y` that turn oppositely. Something has to hold `x y` away from zero.
The searches are in `tools/quark-loop/hold.py`.

* `empty_fits`: **everything zero satisfies every graph of `+` and `×`** in which no number is typed in.
* `empty_is_lowest`: so a rule that adds up mismatch never puts "empty" above anything else.
* `held_or_empty`: `x y = p`, `p x = x` leave two cases only: `x = 0`, or `x y = 1`. No number is typed in.
* `held_turns`: when it is held, the pair can still be turned by any amount.
-/

namespace AlgebraicPhysics.HeldPair

/-- A node on ports named by `ι`: `a + b = c` or `a × b = c`. -/
inductive Node (ι : Type*)
  | add (a b c : ι)
  | mul (a b c : ι)

/-- By how much a node is off. -/
def Node.off {ι : Type*} (z : ι → ℂ) : Node ι → ℂ
  | .add a b c => z a + z b - z c
  | .mul a b c => z a * z b - z c

/-- The mismatch of a graph: the squares of what its nodes are off by, added up. -/
noncomputable def mismatch {ι : Type*} (graph : List (Node ι)) (z : ι → ℂ) : ℝ :=
  (graph.map fun n => Complex.normSq (n.off z)).sum

theorem empty_fits {ι : Type*} (n : Node ι) : n.off (fun _ => 0) = 0 := by
  cases n <;> simp [Node.off]

theorem empty_is_lowest {ι : Type*} (graph : List (Node ι)) (z : ι → ℂ) :
    mismatch graph (fun _ => 0) = 0 ∧ 0 ≤ mismatch graph z := by
  constructor
  · simp [mismatch, empty_fits]
  · refine List.sum_nonneg fun r hr => ?_
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hr
    exact Complex.normSq_nonneg _

theorem held_or_empty {x y p : ℂ} (size : x * y = p) (hold : p * x = x) : x = 0 ∨ x * y = 1 := by
  have : x * (p - 1) = 0 := by linear_combination hold
  rcases mul_eq_zero.mp this with h | h
  · exact .inl h
  · exact .inr (by linear_combination size + h)

theorem held_turns {x y p s : ℂ} (size : x * y = p) (hold : p * x = x) (hs : s ≠ 0) :
    (s * x) * (y / s) = p ∧ p * (s * x) = s * x :=
  ⟨by rw [← size]; field_simp, by linear_combination s * hold⟩

end AlgebraicPhysics.HeldPair
