import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Localization.Module
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Ticks.Planes

/-!
# Filling a lattice from one point

A lattice is a graph, and which places there are is the graph's to say. This is about the coordinates one character can give them. If it gives each step
the same change wherever it is taken, every place has the seed's coordinate and the sum of the steps to it. `spot` is that sum, for a grid with one aligned
step and `n` anti-aligned ones, in `k` planes.

* **What holds round one place holds round every place** (`holds_everywhere`), whatever coordinate the seed had. So a lattice whose first place and
  steps can be given coordinates can be filled with valid ones, in any number of dimensions.
* **Two places can have one coordinate** and be two places. None do exactly when what the anti-aligned steps turn is linearly independent
  (`told_apart_iff`); with fewer planes than those steps, some do (`some_alike`). It breaks no constraint.
* **Adding a plane only when one is needed gives one for each anti-aligned step up to three dimensions, and no further** (`frugal`): the first place and
  its steps fit in `k` planes when `n + 1 ≤ 2 ^ k`, and `n - 1` planes are already enough for that from `n = 3` on.
* **Along a line, differences are in proportion** (`spot_line`): `m` times as far reads as `m` times as much, exactly.
-/

namespace Ticks

/-- What is read at a corner, from what each anti-aligned step turns in each plane. Every step is one up. -/
def spot {n k : ℕ} (way : Fin n → Fin k → ℚ) (x : Option (Fin n) → ℤ) : ℤ × (Fin k → ℚ) :=
  (∑ a, x a, ∑ j, x (some j) • way j)

theorem spot_add {n k : ℕ} (way : Fin n → Fin k → ℚ) (x y : Option (Fin n) → ℤ) :
    spot way (x + y) = spot way x + spot way y := by
  simp only [spot, Pi.add_apply, add_smul, Finset.sum_add_distrib, Prod.mk_add_mk]

/-- **Along a line, differences are in proportion**, in the scalar and in every plane. -/
theorem spot_line {n k : ℕ} (way : Fin n → Fin k → ℚ) (m : ℤ) (x : Option (Fin n) → ℤ) :
    spot way (m • x) = m • spot way x := by
  simp only [spot, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.mul_sum, ← Finset.smul_sum, Prod.smul_mk]

/-- So two places on one line from the start differ by exactly as many of its unit as there are between them. -/
theorem spot_between {n k : ℕ} (way : Fin n → Fin k → ℚ) (m m' : ℤ) (x : Option (Fin n) → ℤ) :
    spot way (m • x) - spot way (m' • x) = (m - m') • spot way x := by
  rw [spot_line, spot_line, sub_smul]

/-- **Every place has a coordinate of its own exactly when the turns are independent.** -/
theorem told_apart_iff {n k : ℕ} (way : Fin n → Fin k → ℚ) :
    Function.Injective (spot way) ↔ LinearIndependent ℚ way := by
  rw [← LinearIndependent.iff_fractionRing (R := ℤ) (K := ℚ), Fintype.linearIndependent_iff]
  constructor
  · intro inj g hg j
    let x : Option (Fin n) → ℤ := fun a ↦ a.elim (-∑ j, g j) g
    have : spot way x = spot way 0 := Prod.ext (by simp [spot, x, Fintype.sum_option]) (by simpa [spot, x] using hg)
    exact congrFun (inj this) (some j)
  · intro ind x y h
    have turn : ∀ j, x (some j) = y (some j) := by
      intro j
      have := ind (fun j ↦ x (some j) - y (some j))
        (by simpa [spot, sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using congrArg Prod.snd h) j
      omega
    funext a
    cases a with
    | some j => exact turn j
    | none =>
      have := congrArg Prod.fst h
      simp only [spot, Fintype.sum_option] at this
      rw [Finset.sum_congr rfl fun j _ ↦ turn j] at this
      omega

/-- With fewer planes than anti-aligned steps, some two places have one coordinate. -/
theorem some_alike {n k : ℕ} (h : k < n) (way : Fin n → Fin k → ℚ) : ¬ Function.Injective (spot way) := by
  rw [told_apart_iff]
  intro ind
  have := ind.fintype_card_le_finrank
  simp at this
  omega

/-- Two sums that differ by the same amounts stand in the same relations. -/
theorem holds_of_same_difference {a b a' b' : Coordinate} (s : a'.scalar - b'.scalar = a.scalar - b.scalar)
    (t : ∀ k, a'.turns.at_ k - b'.turns.at_ k = a.turns.at_ k - b.turns.at_ k) (r : Rel) :
    r.Holds a' b' ↔ r.Holds a b := by
  have gap : ∀ k, a'.gap b' k = a.gap b k := fun k ↦ by simp only [Coordinate.gap, t k]
  have out : ∀ (u v : Coordinate) k, max u.turns.length v.turns.length ≤ k → u.gap v k = 0 := by
    intro u v k h
    have hu : u.turns.length ≤ k := (le_max_left _ _).trans h
    have hv : v.turns.length ≤ k := (le_max_right _ _).trans h
    simp [Coordinate.gap, Turns.at_, List.getD_eq_getElem?_getD, List.getElem?_eq_none hu, List.getElem?_eq_none hv]
  have all : ∀ (u v : Coordinate) (P : ℚ → Prop), P 0 →
      ((∀ k ∈ List.range (max u.turns.length v.turns.length), P (u.gap v k)) ↔ ∀ k, P (u.gap v k)) := by
    intro u v P h0
    refine ⟨fun h k ↦ ?_, fun h k _ ↦ h k⟩
    by_cases hk : k < max u.turns.length v.turns.length
    · exact h k (List.mem_range.mpr hk)
    · rw [out u v k (not_lt.mp hk)]; exact h0
  have some_ : ∀ (u v : Coordinate),
      ((∃ k ∈ List.range (max u.turns.length v.turns.length), u.gap v k = 1 / 2) ↔ ∃ k, u.gap v k = 1 / 2) := by
    intro u v
    refine ⟨fun ⟨k, _, h⟩ ↦ ⟨k, h⟩, fun ⟨k, h⟩ ↦ ⟨k, List.mem_range.mpr ?_, h⟩⟩
    by_contra hk
    rw [out u v k (not_lt.mp hk)] at h
    norm_num at h
  cases r with
  | lt => simp only [Rel.Holds]; omega
  | gt => simp only [Rel.Holds]; omega
  | eq => simp only [Rel.Holds]; omega
  | aligned =>
    simp only [Rel.Holds]
    rw [all a' b' (· < 1 / 2) (by norm_num), all a b (· < 1 / 2) (by norm_num)]; simp only [gap]
  | anti =>
    simp only [Rel.Holds]
    rw [all a' b' (· ≤ 1 / 2) (by norm_num), all a b (· ≤ 1 / 2) (by norm_num), some_, some_]; simp only [gap]

/-- **What holds round one place holds round every place.** `val` is any filling of any lattice `X` where a step changes the
coordinate by the same amount wherever it is taken; the seed is `val 0`, and may be anything. -/
theorem holds_everywhere {X : Type*} [AddGroup X] (val : X → Coordinate)
    (s : ∀ x d, (val (x + d)).scalar - (val x).scalar = (val d).scalar - (val 0).scalar)
    (t : ∀ x d k, (val (x + d)).turns.at_ k - (val x).turns.at_ k = (val d).turns.at_ k - (val 0).turns.at_ k)
    (r : Rel) (x d e : X) : r.Holds (val (x + d)) (val (x + e)) ↔ r.Holds (val d) (val e) :=
  holds_of_same_difference (by have := s x d; have := s x e; omega)
    (fun k ↦ by have := t x d k; have := t x e k; linarith) r

/-- **Adding planes only when needed gives one for each anti-aligned step up to three dimensions.** The first place and its `n` anti-aligned
steps, all apart, need all `n` planes when `n ≤ 2`; from `n = 3` they fit in fewer. -/
theorem frugal (n : ℕ) : (∃ k < n, Fits (fun p q : Fin (n + 1) ↦ p ≠ q) k) ↔ 3 ≤ n := by
  simp only [all_apart_iff]
  constructor
  · rintro ⟨k, hk, h⟩
    by_contra hn
    have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl | rfl
    · omega
    · interval_cases k; norm_num at h
    · interval_cases k <;> norm_num at h
  · intro hn
    refine ⟨n - 1, by omega, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    clear hn
    induction m with
    | zero => norm_num
    | succ m ih =>
      have e : m + 1 + 3 - 1 = (m + 3 - 1) + 1 := by omega
      rw [e, pow_succ]; omega

end Ticks
