import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.NormNum

/-!
# Starting anywhere, and the linking rule from one step

Nodes with moves that can be undone. No node is a beginning, and induction can start at any of them. With that, the
linking rule `a * (b + c) = a * b + a * c` need only be asked for a single step.
-/

namespace Distinctions

/-- **Induction from any node.** What holds at `x`, and is passed on by every move in both directions, holds at every
node the moves reach from `x`. -/
theorem induction_from {X : Type*} (moves : Set (Equiv.Perm X)) {P : X → Prop} (x : X) (start : P x)
    (pass : ∀ g ∈ moves, ∀ y, P y ↔ P (g y)) {y : X} (hy : y ∈ MulAction.orbit (Subgroup.closure moves) x) : P y := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := hy
  have h : ∀ z, P z ↔ P (g z) := by
    clear start
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact pass g hg
    | one => exact fun z => Iff.rfl
    | mul g k _ _ ihg ihk => exact fun z => (ihk z).trans (ihg (k z))
    | inv g _ ih =>
      intro z
      have := ih (g⁻¹ z)
      rw [show g (g⁻¹ z) = z from g.apply_symm_apply z] at this
      exact this.symm
  exact (h x).1 start

/-- On the integers the move is `+ 1`, and any integer will do as the start. -/
theorem int_induction_from {P : ℤ → Prop} (k : ℤ) (start : P k) (pass : ∀ n, P n ↔ P (n + 1)) (n : ℤ) : P n := by
  let g : Equiv.Perm ℤ := Equiv.addRight 1
  have hg : g ∈ Subgroup.closure {g} := Subgroup.subset_closure (Set.mem_singleton g)
  refine induction_from {g} k start (fun h hh => by rw [Set.mem_singleton_iff.1 hh]; exact pass) ?_
  refine ⟨⟨g ^ (n - k), Subgroup.zpow_mem _ hg _⟩, ?_⟩
  change (g ^ (n - k)) k = n
  simp [g]

/-- **The linking rule from single steps**, on any carrier. If adding a step `s` before `f` is adding `f s` after it,
for each of some steps that reach everything, the same holds for every value. -/
theorem linked_of_steps {B C : Type*} [AddGroup B] [AddGroup C] (steps : Set B) (hne : steps.Nonempty)
    (reach : AddSubgroup.closure steps = ⊤) (f : B → C) (one_step : ∀ s ∈ steps, ∀ b, f (b + s) = f b + f s) (b c : B) :
    f (b + c) = f b + f c := by
  have zero : f 0 = 0 := by
    obtain ⟨s, hs⟩ := hne
    simpa using one_step s hs 0
  have hc : c ∈ AddSubgroup.closure steps := reach ▸ AddSubgroup.mem_top c
  induction hc using AddSubgroup.closure_induction generalizing b with
  | mem s hs => exact one_step s hs b
  | zero => rw [add_zero, zero, add_zero]
  | add c d _ _ ihc ihd => rw [← add_assoc, ihd, ihc, ihd, add_assoc]
  | neg c _ ih =>
    have h₁ : ∀ b, f (b + -c) = f b - f c := fun b => by
      rw [eq_sub_iff_add_eq, ← ih, neg_add_cancel_right]
    have h₂ : f (-c) = -f c := by simpa [zero] using h₁ 0
    rw [h₁, h₂, sub_eq_add_neg]

/-- **On the integers one step is enough.** If multiplying by `b + 1` is one more `a`, and `1` changes nothing, the
operation is linked to `+`, and is ordinary multiplication. -/
theorem int_linked_of_step (m : ℤ → ℤ → ℤ) (one : ∀ a, m a 1 = a) (step : ∀ a b, m a (b + 1) = m a b + a) :
    (∀ a b c, m a (b + c) = m a b + m a c) ∧ ∀ a b, m a b = a * b := by
  constructor
  · intro a
    exact linked_of_steps {1} (Set.singleton_nonempty _) Int.addSubgroupClosure_one (m a)
      (by rintro _ rfl b; rw [step, one])
  · intro a
    refine int_induction_from 1 (by rw [one, mul_one]) fun n => ?_
    rw [step, mul_add, mul_one, add_left_inj]

/-- **A step of one is not enough for fractions**, which it does not reach. Rounding down passes every step of one and
is not linked. -/
theorem rat_step_not_enough : ∃ f : ℚ → ℚ, f 1 = 1 ∧ (∀ b, f (b + 1) = f b + 1) ∧ ¬ ∀ b c, f (b + c) = f b + f c := by
  refine ⟨fun x => ⌊x⌋, by simp, fun b => by simp, fun h => ?_⟩
  have := h (1 / 2) (1 / 2)
  norm_num at this

end Distinctions
