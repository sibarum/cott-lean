import Distinctions.Meaningful
import Mathlib.Logic.Equiv.Basic

/-!
# A perspective as a place to stand

No values here. From a node `x`, another node is seen only by how it lies relative to `x`. Two nodes are
`Alike` from `x` if some rearrangement of the graph that leaves `x` in place carries one to the other. What
collapses is what can be exchanged unnoticed, so it depends on where one stands.
-/

namespace Distinctions
variable {N : Type*}

/-- A rearrangement of the nodes that keeps every opening. -/
def Net.Keeps (G : Net N) (σ : Equiv.Perm N) : Prop :=
  ∀ x p, G.opens (σ x) (p.map σ) ↔ G.opens x p

/-- `y` and `z` cannot be told apart by someone standing on `x`. -/
def Alike (G : Net N) (x y z : N) : Prop := ∃ σ, G.Keeps σ ∧ σ x = x ∧ σ y = z

/-- `y` and `z` cannot be told apart from outside, standing nowhere. -/
def AlikeOutside (G : Net N) (y z : N) : Prop := ∃ σ, G.Keeps σ ∧ σ y = z

/-- Where one stands is told apart from everything else. -/
theorem alike_self {G : Net N} {x z : N} (h : Alike G x x z) : z = x := by
  obtain ⟨σ, -, h1, h2⟩ := h
  exact h2.symm.trans h1

/-- Standing somewhere never hides what can be told apart from outside. -/
theorem Alike.outside {G : Net N} {x y z : N} (h : Alike G x y z) : AlikeOutside G y z := by
  obtain ⟨σ, h0, -, h2⟩ := h
  exact ⟨σ, h0, h2⟩

/-! ## The foundation -/

private theorem keeps_swap_vu : foundationNet.Keeps (Equiv.swap .void .unit) := by
  intro x p
  induction p with | _ l r
  cases x <;> cases l <;> cases r <;> simp [foundationNet, Equiv.swap_apply_def]

private theorem keeps_swap_ab : foundationNet.Keeps (Equiv.swap .a .b) := by
  intro x p
  induction p with | _ l r
  cases x <;> cases l <;> cases r <;> simp [foundationNet, Equiv.swap_apply_def]

/-- From outside, neither distinction of the foundation is seen. -/
theorem foundation_outside :
    AlikeOutside foundationNet .void .unit ∧ AlikeOutside foundationNet .a .b :=
  ⟨⟨_, keeps_swap_vu, by simp⟩, ⟨_, keeps_swap_ab, by simp⟩⟩

/-- From void, void is told from unit, and `a` is not told from `b`. -/
theorem foundation_from_void :
    ¬ Alike foundationNet .void .void .unit ∧ Alike foundationNet .void .a .b :=
  ⟨fun h => by simpa using alike_self h, ⟨_, keeps_swap_ab, by decide, by simp⟩⟩

/-- From `a`, `a` is told from `b`, and void is not told from unit. -/
theorem foundation_from_a :
    ¬ Alike foundationNet .a .a .b ∧ Alike foundationNet .a .void .unit :=
  ⟨fun h => by simpa using alike_self h, ⟨_, keeps_swap_vu, by decide, by simp⟩⟩

/-! ## Any number of nodes on one pair -/

/-- Rearranging the sharing nodes among themselves keeps the fan. -/
theorem fan_keeps {I : Type*} (τ : Equiv.Perm I) :
    (fan I).Keeps (Equiv.sumCongr τ (Equiv.refl Bool)) := by
  intro x p
  induction p with | _ l r
  rcases x with x | x <;> rcases l with l | l <;> rcases r with r | r <;> simp [fan]

/-- From one of the nodes sharing a pair, all the others look alike. -/
theorem fan_others_alike {I : Type*} {i j k : I} (hj : i ≠ j) (hk : i ≠ k) :
    Alike (fan I) (.inl i) (.inl j) (.inl k) := by
  classical
  exact ⟨_, fan_keeps (Equiv.swap j k), congrArg Sum.inl (Equiv.swap_apply_of_ne_of_ne hj hk),
    congrArg Sum.inl (Equiv.swap_apply_left j k)⟩

/-- And it is itself told apart from them. -/
theorem fan_self_apart {I : Type*} {i j : I} (h : i ≠ j) :
    ¬ Alike (fan I) (.inl i) (.inl i) (.inl j) :=
  fun e => h (Sum.inl_injective (alike_self e)).symm

end Distinctions
