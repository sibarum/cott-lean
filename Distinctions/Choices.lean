import Distinctions.Grids
import Mathlib.Tactic.FieldSimp

/-!
# Choosing once, or at every node

On a grid every node opens into its row and its column, read opposite ways. Which is which can be chosen once for
the whole grid (`Crossed`), or separately at each node (`Loose`). This file compares the two.
-/

namespace Distinctions

variable {V : Type*}

/-- At this node, the row closes by `o` and the column by the other operation. -/
def ReadsAt (A : Reading V) (o : Op) (u : ℤ → ℤ → V) (i j : ℤ) : Prop :=
  A.join o (u (i - 1) j) (u (i + 1) j) = u i j ∧ A.join o.other (u i (j - 1)) (u i (j + 1)) = u i j

/-- Every node is read one way or the other, and need not agree with its neighbours. -/
def Loose (A : Reading V) (u : ℤ → ℤ → V) : Prop := ∀ i j, ∃ o, ReadsAt A o u i j

theorem Crossed.loose {A : Reading V} {o : Op} {u : ℤ → ℤ → V} (h : Crossed A o u) : Loose A u :=
  fun i j => ⟨o, h i j⟩

/-! ## Chosen once -/

/-- **An anchor**: one node that cannot be read the other way settles the whole grid. -/
theorem Crossed.anchored {A : Reading V} {o o' : Op} {u : ℤ → ℤ → V} (h : Crossed A o' u) {i j : ℤ}
    (ha : ¬ ReadsAt A o.other u i j) : o' = o := by
  by_contra hne
  have : o' = o.other := by cases o <;> cases o' <;> simp_all [Op.other]
  exact ha (this ▸ h i j)

/-- **A grid that is not empty is its own anchor.** Where only `0` divides `0`, a grid that can be read
throughout in both ways is all `0`. -/
theorem crossed_one_way {R : Type*} [CommRing R] [IsDomain R] {u : ℤ → ℤ → R}
    (h : Crossed (ring R) .split u) (h' : Crossed (ring R) .polarize u) (i j : ℤ) : u i j = 0 := by
  have two := crossed_self_opposite h i j
  have a₁ : u i j + u (i + 2) j = u (i + 1) j := by
    have := (h (i + 1) j).1
    rwa [show i + 1 - 1 = i by ring, show i + 1 + 1 = i + 2 by ring] at this
  have m₁ : u i j * u (i + 2) j = u (i + 1) j := by
    have := (h' (i + 1) j).1
    rwa [show i + 1 - 1 = i by ring, show i + 1 + 1 = i + 2 by ring] at this
  have m₂ : u (i + 1) j * u (i + 3) j = u (i + 2) j := by
    have := (h' (i + 2) j).1
    rwa [show i + 2 - 1 = i + 1 by ring, show i + 2 + 1 = i + 3 by ring] at this
  have m₃ : u (i + 2) j * u (i + 4) j = u (i + 3) j := by
    have := (h' (i + 3) j).1
    rwa [show i + 3 - 1 = i + 2 by ring, show i + 3 + 1 = i + 4 by ring] at this
  have n₃ : u (i + 3) j = -u i j := chain_three_add (f := fun i => u i j) (fun n => (h n j).1) i
  have n₄ : u (i + 4) j = -u (i + 1) j := by
    have := chain_three_add (f := fun i => u i j) (fun n => (h n j).1) (i + 1)
    rwa [show i + 1 + 3 = i + 4 by ring] at this
  rw [n₃] at m₂ m₃
  rw [n₄] at m₃
  generalize u i j = x at *
  generalize u (i + 1) j = y at *
  generalize u (i + 2) j = z at *
  by_contra hx
  have h2 : (2 : R) = 0 := by
    refine (mul_eq_zero.1 (?_ : x * 2 = 0)).resolve_left hx
    linear_combination two
  have hz : (z - 1) * (z - 1) = 0 := by
    refine (mul_eq_zero.1 (?_ : x * ((z - 1) * (z - 1)) = 0)).resolve_left hx
    linear_combination z * m₁ - m₃ + (x - x * z) * h2
  have hz1 : z = 1 := sub_eq_zero.1 (mul_self_eq_zero.1 hz)
  subst hz1
  exact one_ne_zero (α := R) (by linear_combination a₁ - m₁)

/-! ## Chosen at every node -/

/-- Two equal columns side by side, and `0` everywhere else. -/
def strip {R : Type*} [Zero R] (c : ℤ → R) (i j : ℤ) : R := if i = 0 ∨ i = 1 then c j else 0

/-- **A strip stands alone in empty space**, for any column that closes by `*`. No limit to bits. -/
theorem strip_loose {R : Type*} [CommRing R] {c : ℤ → R} (hc : ∀ j, c (j - 1) * c (j + 1) = c j) :
    Loose (ring R) (strip c) := by
  intro i j
  by_cases h₀ : i = 0
  · subst h₀; exact ⟨.split, by simp [ReadsAt, ring, strip, Op.other, hc]⟩
  by_cases h₁ : i = 1
  · subst h₁; exact ⟨.split, by simp [ReadsAt, ring, strip, Op.other, hc]⟩
  refine ⟨.polarize, ?_, by simp [ring, strip, Op.other, h₀, h₁]⟩
  have : i - 1 ≠ 0 ∧ i - 1 ≠ 1 ∨ i + 1 ≠ 0 ∧ i + 1 ≠ 1 := by omega
  rcases this with ⟨p, q⟩ | ⟨p, q⟩ <;> simp only [ring, strip, h₀, h₁, p, q, or_self, if_false, mul_zero, zero_mul]

/-- **The strip is where the reading changes.** On it the row must close by `+`, and just outside by `*`. -/
theorem strip_forces {R : Type*} [CommRing R] {c : ℤ → R} {j : ℤ} (hj : c j ≠ 0) (o : Op) :
    (ReadsAt (ring R) o (strip c) 0 j → o = .split) ∧
      (ReadsAt (ring R) o (strip c) (-1) j → o = .polarize) := by
  cases o
  · exact ⟨fun _ => rfl, fun h => absurd h.1 (by simpa [ring, strip] using hj)⟩
  · exact ⟨fun h => absurd h.1 (by simpa [ring, strip] using hj.symm), fun _ => rfl⟩

/-- Whole numbers: a strip of ones. With one choice for the whole grid there was only `0` (`crossed_int`). -/
theorem ones_loose : Loose (ring ℤ) (strip fun _ => 1) := strip_loose fun _ => by ring

/-- `x, x, 1, 1/x, 1/x, 1`, and round again. -/
def sixCycle {F : Type*} [Field F] (x : F) (j : ℤ) : F :=
  let k : ZMod 6 := j
  if k = 0 ∨ k = 1 then x else if k = 3 ∨ k = 4 then x⁻¹ else 1

/-- **Every number but `0` appears on some loose grid.** -/
theorem loose_any {F : Type*} [Field F] {x : F} (hx : x ≠ 0) :
    ∃ u, Loose (ring F) u ∧ u 0 0 = x := by
  refine ⟨strip (sixCycle x), strip_loose fun j => ?_, by simp [strip, sixCycle]⟩
  simp only [sixCycle, Int.cast_sub, Int.cast_add, Int.cast_one]
  generalize (j : ZMod 6) = k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by revert k; decide
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (decide := true) [hx]

/-- **Nothing starts or stops.** From any value that is not `0`, others go on for ever, so no loose grid holds a
finite patch of them. -/
theorem loose_unending {R : Type*} [CommRing R] {u : ℤ → ℤ → R} (h : Loose (ring R) u) {i j : ℤ}
    (hu : u i j ≠ 0) (n : ℕ) : ∃ i' j', i' + j' = i + j + n ∧ u i' j' ≠ 0 := by
  induction n with
  | zero => exact ⟨i, j, by simp, hu⟩
  | succ n ih =>
    obtain ⟨a, b, hab, hn⟩ := ih
    obtain ⟨o, hr, hc⟩ := h a b
    cases o
    · have hc : u a (b - 1) * u a (b + 1) = u a b := hc
      exact ⟨a, b + 1, by push_cast; omega, fun e => hn (by rw [← hc, e, mul_zero])⟩
    · have hr : u (a - 1) b * u (a + 1) b = u a b := hr
      exact ⟨a + 1, b, by push_cast; omega, fun e => hn (by rw [← hr, e, mul_zero])⟩

end Distinctions
