import Distinctions.Models
import Distinctions.Openings

/-!
# Recursive recipes: every node opens into its neighbours

The rule is the same at every node, so the recipe is one line however large the result. In a chain each node
opens into the one before and the one after. In a grid each node opens twice, into its neighbours along each
direction.
-/

namespace Distinctions

/-! ## Chains: one opening -/

section Chain

variable {G : Type*} [CommGroup G] {f : ℤ → G}

/-- Three steps along, everything is turned to its opposite. -/
@[to_additive chain_three_add /-- Three steps along, everything is turned to its opposite. -/]
theorem chain_three (h : ∀ n, f (n - 1) * f (n + 1) = f n) (n : ℤ) : f (n + 3) = (f n)⁻¹ := by
  have h₁ := h (n + 1)
  have h₂ := h (n + 2)
  rw [show n + 1 - 1 = n by ring, show n + 1 + 1 = n + 2 by ring] at h₁
  rw [show n + 2 - 1 = n + 1 by ring, show n + 2 + 1 = n + 3 by ring] at h₂
  rw [eq_inv_iff_mul_eq_one]
  have : f (n + 3) * f n * (f (n + 1) * f (n + 2)) = f (n + 1) * f (n + 2) := by
    calc _ = (f n * f (n + 2)) * (f (n + 1) * f (n + 3)) := by
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ = _ := by rw [h₁, h₂]
  exact mul_eq_right.1 this

/-- **A chain closes into a hexagon.** One proof serves both operations, so the flip changes nothing. -/
@[to_additive chain_six_add /-- **A chain closes into a hexagon**, read by `+`. -/]
theorem chain_six (h : ∀ n, f (n - 1) * f (n + 1) = f n) (n : ℤ) : f (n + 6) = f n := by
  rw [show n + 6 = n + 3 + 3 by ring, chain_three h, chain_three h, inv_inv]

end Chain

/-! ## Grids: the two openings read the same way -/

/-- **Waves.** If the pair in time and the pair in space close to the same thing, any shape moving left and any
shape moving right, combined, is a solution. -/
@[to_additive wave_add /-- **Waves**, read by `+`. -/]
theorem wave {G : Type*} [CommGroup G] (f g : ℤ → G) (t x : ℤ) :
    (f (x - (t - 1)) * g (x + (t - 1))) * (f (x - (t + 1)) * g (x + (t + 1))) =
      (f (x - 1 - t) * g (x - 1 + t)) * (f (x + 1 - t) * g (x + 1 + t)) := by
  rw [show x - (t - 1) = x + 1 - t by ring, show x + (t - 1) = x - 1 + t by ring,
    show x - (t + 1) = x - 1 - t by ring, show x + (t + 1) = x + 1 + t by ring]
  simp only [mul_comm, mul_left_comm, mul_assoc]

/-! ## Grids: the two openings read opposite ways

This is `{a, b} & {c, d} = x` at every node. -/

/-- Every node closes from its row by `o` and from its column by the other operation. -/
def Crossed {V : Type*} (A : Reading V) (o : Op) (u : ℤ → ℤ → V) : Prop :=
  ∀ i j, A.join o (u (i - 1) j) (u (i + 1) j) = u i j ∧ A.join o.other (u i (j - 1)) (u i (j + 1)) = u i j

/-- **Swapping `+` and `*` everywhere is the same as turning the grid on its side.** -/
theorem crossed_flip {V : Type*} (A : Reading V) (o : Op) (u : ℤ → ℤ → V) :
    Crossed A o.other u ↔ Crossed A o fun i j => u j i := by
  cases o <;> exact ⟨fun h i j => (h j i).symm, fun h i j => (h j i).symm⟩

/-- **A crossed grid holds only bits.** In any commutative ring every value on it is its own opposite. -/
theorem crossed_self_opposite {R : Type*} [CommRing R] {u : ℤ → ℤ → R} (h : Crossed (ring R) .split u)
    (i j : ℤ) : u i j + u i j = 0 := by
  have hn : ∀ j, u (i + 3) j = -u i j := fun j => chain_three_add (f := fun i => u i j) (fun n => (h n j).1) i
  have h₀ : u i (j - 1) * u i (j + 1) = u i j := (h i j).2
  have h₃ : u (i + 3) (j - 1) * u (i + 3) (j + 1) = u (i + 3) j := (h (i + 3) j).2
  rw [hn, hn, hn, neg_mul_neg, h₀] at h₃
  exact eq_neg_iff_add_eq_zero.1 h₃

/-- So with ordinary numbers there is nothing but the empty grid. -/
theorem crossed_int {u : ℤ → ℤ → ℤ} (h : Crossed (ring ℤ) .split u) (i j : ℤ) : u i j = 0 := by
  have := crossed_self_opposite h i j
  omega

/-- With bits there is one that is not empty: `0, 1, 1` along every row. -/
def bitGrid (i _j : ℤ) : ZMod 2 := if (i : ZMod 3) = 0 then 0 else 1

theorem bitGrid_crossed : Crossed (ring (ZMod 2)) .split bitGrid := by
  intro i j
  simp only [bitGrid, Int.cast_sub, Int.cast_add, Int.cast_one]
  generalize (i : ZMod 3) = k
  revert k
  decide

/-- The four-valued numbers: bits with a pair opened at sum `1`, product `1`. -/
abbrev FourValues := Opening (ZMod 2) 1 1

/-- The three that are not `0`, forward along even rows and backward along odd ones. -/
def turnGrid (i j : ℤ) : FourValues :=
  if (j : ZMod 2) = 0 then Opening.here 1 1 ^ (i : ZMod 3).val else Opening.here 1 1 ^ (-i : ZMod 3).val

/-- **With four values a crossed grid can avoid `0` altogether.** -/
theorem turnGrid_crossed : Crossed (ring FourValues) .split turnGrid ∧ ∀ i j, turnGrid i j ≠ 0 := by
  constructor
  · intro i j
    simp only [turnGrid, Int.cast_sub, Int.cast_add, Int.cast_one]
    generalize (i : ZMod 3) = k
    generalize (j : ZMod 2) = l
    revert k l
    decide
  · intro i j
    simp only [turnGrid]
    generalize (i : ZMod 3) = k
    generalize (j : ZMod 2) = l
    revert k l
    decide

end Distinctions
