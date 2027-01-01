import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Distinctions and alignment

Values that are named by how they differ, and not by a number typed in. See `docs/alignment.md`.

In ordinary numbers, where `a b = b a`:

* `one`: what `×` keeps and `+` does not is `1`.
* `zero_one`, `plus_minus`: "these two differ" is enough to give the pairs `{0, 1}` and `{1, -1}`.

In any larger system, where `u v + v u = 2 c` says that `u` and `v` are aligned by `c`:

* `kept`: every direction `u` gives `p = (1 + u)/2` with `p p = p`.
* `opposite`: the `p` of a direction and that of its opposite add to `1` and multiply to `0`.
* `passes`: `p q p = (1 + c)/2 p`, the polarizer rule.

This is known mathematics. `Distinctions/NullPair.lean` has the pairs that such a system is made from.
-/

namespace AlgebraicPhysics.Alignment

/-- `1` is what `×` leaves alone and `+` does not. -/
theorem one {p : ℂ} (keep : p * p = p) (differ : p + p ≠ p) : p = 1 := by
  have h : p * (p - 1) = 0 := by linear_combination keep
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (by rw [h]; simp) differ
  · linear_combination h

/-- No number: two things that differ, each unchanged by joining it to itself. -/
theorem zero_one {a b : ℂ} (ha : a * a = a) (hb : b * b = b) (ne : a ≠ b) :
    a * b = 0 ∧ a + b = 1 := by
  have h1 : a * (a - 1) = 0 := by linear_combination ha
  have h2 : b * (b - 1) = 0 := by linear_combination hb
  rcases mul_eq_zero.mp h1 with h | h <;> rcases mul_eq_zero.mp h2 with k | k
  · exact absurd (h.trans k.symm) ne
  · have : b = 1 := by linear_combination k
    subst h this; simp
  · have : a = 1 := by linear_combination h
    subst k this; simp
  · exact absurd (by linear_combination h - k) ne

/-- No number: two things that differ, with the same square, and that square unchanged by joining it to itself. -/
theorem plus_minus {a b e : ℂ} (ha : a * a = e) (hb : b * b = e) (he : e * e = e) (ne : a ≠ b) :
    a * b = -1 ∧ a + b = 0 := by
  have hs : a + b = 0 := by
    have : (a - b) * (a + b) = 0 := by linear_combination ha - hb
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ne)
  have e1 : e = 1 := by
    have : e * (e - 1) = 0 := by linear_combination he
    rcases mul_eq_zero.mp this with h | h
    · exfalso; subst h
      exact ne ((mul_self_eq_zero.mp ha).trans (mul_self_eq_zero.mp hb).symm)
    · linear_combination h
  exact ⟨by linear_combination a * hs - ha - e1, hs⟩

section Larger

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- A direction and its opposite are a pair like `{0, 1}`. -/
theorem opposite {u : A} (hu : u * u = 1) :
    (1/2 : ℝ) • (1 + u) + (1/2 : ℝ) • (1 - u) = 1 ∧ ((1/2 : ℝ) • (1 + u)) * ((1/2 : ℝ) • (1 - u)) = 0 := by
  constructor
  · module
  · rw [smul_mul_smul_comm]
    have : (1 + u) * (1 - u) = 0 := by
      have e : (1 + u) * (1 - u) = 1 - u * u := by noncomm_ring
      rw [e, hu, sub_self]
    rw [this, smul_zero]

/-- Every direction `u` (`u u = 1`) gives a solution of `p p = p`. -/
theorem kept {u : A} (hu : u * u = 1) :
    ((1/2 : ℝ) • (1 + u)) * ((1/2 : ℝ) • (1 + u)) = (1/2 : ℝ) • (1 + u) := by
  rw [smul_mul_smul_comm]
  have : (1 + u) * (1 + u) = (2 : ℝ) • (1 + u) := by
    rw [mul_add, add_mul, add_mul, hu, two_smul]; simp; abel
  rw [this, smul_smul]; norm_num

/-- Two directions with alignment `c`, that is `u v + v u = 2 c`. Passing `p`, then `q`, then `p`, leaves `(1 + c)/2` of `p`. -/
theorem passes {u v : A} {c : ℝ} (hu : u * u = 1) (al : u * v + v * u = (2 * c) • (1 : A)) :
    ((1/2 : ℝ) • (1 + u)) * ((1/2 : ℝ) • (1 + v)) * ((1/2 : ℝ) • (1 + u)) = ((1 + c) / 2) • ((1/2 : ℝ) • (1 + u)) := by
  have uvu : u * v * u = (2 * c) • u - v := by
    have h : u * v = (2 * c) • (1 : A) - v * u := eq_sub_of_add_eq al
    rw [h, sub_mul, smul_mul_assoc, one_mul, mul_assoc, hu, mul_one]
  have key : (1 + u) * (1 + v) * (1 + u) = (2 * (1 + c)) • (1 + u) := by
    have e : (1 + u) * (1 + v) * (1 + u) = 1 + u + u + u * u + v + (u * v + v * u) + u * v * u := by noncomm_ring
    rw [e, hu, al, uvu]; module
  rw [smul_mul_smul_comm, smul_mul_smul_comm, key, smul_smul, smul_smul]; congr 1; ring

end Larger

end AlgebraicPhysics.Alignment
