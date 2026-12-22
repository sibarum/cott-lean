import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Module.BigOperators
import Mathlib.NumberTheory.Modular
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.Module

/-!
# Two pairs that need not commute

The two sides of one pair always commute, since each is the sum less the other. Nothing says that two different
pairs do. So open two pairs, `{a, a'}` and `{b, b'}`, and let their product `a * b` be a side of a third pair,
whose other side is `b' * a'`. The product closing of the third is already fixed. Its sum closing `r` is the only
new choice, and it says how the first two are placed relative to each other.

The recipe is five values. With each `0` or `1` there are thirty-two, and all are listed.
-/

namespace Distinctions

/-- `a` closes to `s` and `p`, `b` to `t` and `q`, and `a * b` has sum closing `r`. -/
structure Coupled {A : Type*} [Ring A] (s p t q r : ℤ) (a b : A) : Prop where
  left : a * (s • 1 - a) = p • 1
  right : b * (t • 1 - b) = q • 1
  cross : a * b + (t • 1 - b) * (s • 1 - a) = r • 1

/-- What the difference between `a * b` and `b * a` squares to. -/
def twist (s p t q r : ℤ) : ℤ := s ^ 2 * q + t ^ 2 * p + r ^ 2 - s * t * r - 4 * p * q

namespace Coupled

variable {A : Type*} [Ring A] {s p t q r : ℤ} {a b : A}

theorem sq_left (h : Coupled s p t q r a b) : a * a = s • a - p • 1 := by
  have := h.left
  rw [mul_sub, mul_smul_comm, mul_one] at this
  rw [← this]; abel

theorem sq_right (h : Coupled s p t q r a b) : b * b = t • b - q • 1 := by
  have := h.right
  rw [mul_sub, mul_smul_comm, mul_one] at this
  rw [← this]; abel

/-- The other order, in terms of this one. -/
theorem reorder (h : Coupled s p t q r a b) :
    b * a = (r - s * t) • 1 + t • a + s • b - a * b := by
  have := h.cross
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at this
  rw [← sub_eq_zero] at this ⊢
  rw [← this]
  module

/-- **The order matters by a plain number.** The recipe fixes how far `a * b` is from `b * a`. -/
theorem twist_sq (h : Coupled s p t q r a b) :
    (a * b - b * a) * (a * b - b * a) = twist s p t q r • 1 := by
  have ha := h.sq_left
  have hb := h.sq_right
  have hr := h.reorder
  have hab : a * b * (a * b) = (r • (a * b)) - (p * q) • 1 := by
    have e : a * b * (a * b) = a * (b * a) * b := by noncomm_ring
    rw [e, hr]
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one]
    rw [show a * (a * b) * b = (a * a) * (b * b) by noncomm_ring, show a * b * b = a * (b * b) by noncomm_ring,
      ha, hb]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub]
    module
  have haab : a * (a * b) = s • (a * b) - p • b := by
    rw [← mul_assoc, ha]; simp only [sub_mul, smul_mul_assoc, one_mul]
  have habb : a * b * b = t • (a * b) - q • a := by
    rw [mul_assoc, hb]; simp only [mul_sub, mul_smul_comm, mul_one]
  have haba : a * b * a = (r - s * t) • a + t • (a * a) + s • (a * b) - a * (a * b) := by
    rw [mul_assoc, hr]; simp only [mul_add, mul_sub, mul_smul_comm, mul_one]
  have hbab : b * (a * b) = (r - s * t) • b + t • (a * b) + s • (b * b) - a * b * b := by
    rw [← mul_assoc, hr]; simp only [add_mul, sub_mul, smul_mul_assoc, one_mul]
  rw [hr]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [hab, haab, habb, haba, hbab, hr, haab, habb, ha, hb]
  simp only [twist]
  module

/-! ## The ones to know -/

/-- **Quaternions**: three quarter turns, `(0, 1)` each time. They anticommute. -/
theorem quaternion_anticommute (h : Coupled 0 1 0 1 0 a b) :
    a * a = -1 ∧ b * b = -1 ∧ a * b = -(b * a) := by
  refine ⟨by simpa using h.sq_left, by simpa using h.sq_right, ?_⟩
  have := h.reorder
  simp only [zero_smul, mul_zero, sub_zero, add_zero, zero_sub] at this
  rw [this, neg_neg]

theorem quaternion_exists : Coupled 0 1 0 1 0 (⟨0, 1, 0, 0⟩ : Quaternion ℤ) ⟨0, 0, 1, 0⟩ := by
  constructor <;> ext <;> simp

/-- **A fermion**: two null pairs whose product closes to `1`. Each squares to `0`, and `a b + b a = 1`. -/
theorem fermion_iff : Coupled 0 0 0 0 1 a b ↔ a * a = 0 ∧ b * b = 0 ∧ a * b + b * a = 1 := by
  constructor
  · intro h
    exact ⟨by simpa using h.sq_left, by simpa using h.sq_right, by simpa using h.cross⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by simpa using h₁, by simpa using h₂, by simpa using h₃⟩

/-- It lives on two states, empty and full. -/
theorem fermion_exists : Coupled 0 0 0 0 1 (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) !![0, 0; 1, 0] :=
  fermion_iff.2 (by decide)

open Matrix.SpecialLinearGroup ModularGroup in
/-- A quarter turn and a sixth of a turn whose product closes to `2`. -/
theorem modular_exists : Coupled 0 1 1 1 2 (S : Matrix (Fin 2) (Fin 2) ℤ)
    ((S⁻¹ * T⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
  constructor <;> decide

/-! ## All thirty-two -/

/-- What five values make, over the real numbers. -/
inductive Four
  /-- Quaternions: every direction turns. -/
  | quaternions
  /-- Two by two matrices. -/
  | matrices
  /-- The twist squares to `0`. -/
  | degenerate
  deriving DecidableEq, Repr

/-- By the signs of the first pair's `s² - 4p` and of the twist. -/
def Four.of (s p t q r : ℤ) : Four :=
  if twist s p t q r = 0 then .degenerate
  else if s ^ 2 - 4 * p < 0 ∧ twist s p t q r < 0 then .quaternions else .matrices

/-- Every recipe with values `0` and `1`, by its result. -/
def fours : List Four :=
  let b : List ℤ := [0, 1]
  b.flatMap fun s => b.flatMap fun p => b.flatMap fun t => b.flatMap fun q => b.map fun r => Four.of s p t q r

theorem fours_count : fours.length = 32 ∧ fours.count .quaternions = 8 ∧ fours.count .matrices = 15 ∧
    fours.count .degenerate = 9 := by decide

end Coupled

open Matrix.SpecialLinearGroup ModularGroup in
/-- **Those two turns generate every whole-number matrix of determinant one.** -/
theorem modular_generates :
    Subgroup.closure {S, S⁻¹ * T⁻¹} = (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) := by
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  have hS : S ∈ Subgroup.closure {S, S⁻¹ * T⁻¹} := Subgroup.subset_closure (by simp)
  have hU : S⁻¹ * T⁻¹ ∈ Subgroup.closure {S, S⁻¹ * T⁻¹} := Subgroup.subset_closure (by simp)
  rintro x (rfl | rfl)
  · exact hS
  · have := inv_mem (mul_mem hS hU)
    simpa using this

end Distinctions
