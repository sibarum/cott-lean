import Distinctions.Openings
import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Swapping `+` and `*`

What the swap does to the recipes. On grids it is in `Grids.lean`: `chain_six` and `crossed_flip`.
-/

namespace Distinctions

/-- **Ordinary arithmetic never survives the swap.** A ring in which some map exchanges `+` and `*` has only one
element. The reason is that `0` absorbs under `*` and nothing absorbs under `+`. -/
theorem ring_not_flippable {R : Type*} [Ring R] (φ : R → R) (hφ : Function.Injective φ)
    (mul : ∀ a b, φ (a * b) = φ a + φ b) : Subsingleton R := by
  have h : ∀ a, φ a = 0 := fun a => by
    have := mul a 0
    rw [mul_zero] at this
    exact right_eq_add.1 this
  exact ⟨fun a b => hφ ((h a).trans (h b).symm)⟩

/-- Logic does survive it: "not" exchanges "or" and "and". -/
theorem logic_flippable {B : Type*} [BooleanAlgebra B] :
    Function.Bijective (compl : B → B) ∧ (∀ a b : B, (a ⊔ b)ᶜ = aᶜ ⊓ bᶜ) ∧ ∀ a b : B, (a ⊓ b)ᶜ = aᶜ ⊔ bᶜ :=
  ⟨compl_bijective, fun _ _ => compl_sup, fun _ _ => compl_inf⟩

namespace Opening

/-- **Exchanging the two closings turns the quarter turn into the split numbers**, and they are different: in
one, two things that are not `0` multiply to `0`, and in the other they never do. -/
theorem quarter_flip_ne : IsEmpty (Opening ℤ 0 1 ≃+* Opening ℤ 1 0) := by
  refine ⟨fun e => ?_⟩
  have hz : e.symm (here 1 0) * e.symm (there 1 0) = 0 := by
    rw [← map_mul, separate.1, map_zero]
  have h₁ : e.symm (here 1 0) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ e.symm.injective]; decide
  have h₂ : e.symm (there 1 0) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ e.symm.injective]; decide
  generalize e.symm (here 1 0) = x at *
  generalize e.symm (there 1 0) = y at *
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  have hr := congrArg QuadraticAlgebra.re hz
  have hi := congrArg QuadraticAlgebra.im hz
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_zero,
    QuadraticAlgebra.im_zero] at hr hi
  have key : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = 0 := by
    linear_combination (a * c - b * d) * hr + (a * d + b * c) * hi
  rcases mul_eq_zero.1 key with k | k
  · exact h₁ (by ext <;> simp <;> nlinarith [sq_nonneg a, sq_nonneg b])
  · exact h₂ (by ext <;> simp <;> nlinarith [sq_nonneg c, sq_nonneg d])

end Opening

end Distinctions
