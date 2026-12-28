import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Why three directions

A direction is a distinction on a port, and two are perpendicular when swapping them flips the sign. A port holds a pair `(p, q)` of values from `K`,
so a step is a table of `2` by `2` over `K`.

**If the order of `×` does not matter, there are never four** (`no_fourth`). This uses only that `K` is a field with `2 ≠ 0`, not that it is the reals. Beside two
perpendicular directions `a, b`, whatever is perpendicular to both is a value times the turn `a b` (`only_the_turn`), and two such things are not perpendicular to
each other.

**There is a third exactly when some value squares to `−1`** (`third_iff`). So a port of ordinary numbers has two directions, and a port that also holds `i` has three.

**If the order of `×` matters, there can be more**: a port of quaternions has five (`five_with_quaternions`).

**A second port will do for `i`** (`two_ports`). On two ports of whole numbers, `a` and `b` on the first and a joint `e` are perpendicular, and `a b e` is, up to sign, the
quarter turn of the second port alone. It commutes with all three and squares to `−1`.

The algebra is standard: the directions are those of the line over `K` with `1/0` added, a circle, a sphere of dimension 2 and a sphere of dimension 4.
-/

namespace Distinctions.Directions

open Matrix

section
variable {K : Type*} [Field K]

/-- What commutes with a table that is not a plain value commutes with each other. -/
theorem commute_of_commute {X a b : Matrix (Fin 2) (Fin 2) K} (hX : ∀ z : K, X ≠ z • 1) (ha : X * a = a * X) (hb : X * b = b * X) :
    a * b = b * a := by
  have a00 := congrFun (congrFun ha 0) 0
  have a01 := congrFun (congrFun ha 0) 1
  have a10 := congrFun (congrFun ha 1) 0
  have b00 := congrFun (congrFun hb 0) 0
  have b01 := congrFun (congrFun hb 0) 1
  have b10 := congrFun (congrFun hb 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at a00 a01 a10 b00 b01 b10
  have key : a 0 1 * b 1 0 = b 0 1 * a 1 0 ∧ a 0 1 * (b 1 1 - b 0 0) = b 0 1 * (a 1 1 - a 0 0) ∧
      a 1 0 * (b 1 1 - b 0 0) = b 1 0 * (a 1 1 - a 0 0) := by
    by_cases h1 : X 0 1 = 0
    · by_cases h2 : X 1 0 = 0
      · have h3 : X 1 1 - X 0 0 ≠ 0 := by
          intro h
          refine hX (X 0 0) ?_
          ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2]
          linear_combination h
        rw [h1] at a01 b01; rw [h2] at a10 b10
        have p : a 0 1 = 0 := (mul_eq_zero.1 (show (X 1 1 - X 0 0) * a 0 1 = 0 by linear_combination -a01)).resolve_left h3
        have q : a 1 0 = 0 := (mul_eq_zero.1 (show (X 1 1 - X 0 0) * a 1 0 = 0 by linear_combination a10)).resolve_left h3
        have r : b 0 1 = 0 := (mul_eq_zero.1 (show (X 1 1 - X 0 0) * b 0 1 = 0 by linear_combination -b01)).resolve_left h3
        have s : b 1 0 = 0 := (mul_eq_zero.1 (show (X 1 1 - X 0 0) * b 1 0 = 0 by linear_combination b10)).resolve_left h3
        simp [p, q, r, s]
      · have k3 : a 1 0 * (b 1 1 - b 0 0) = b 1 0 * (a 1 1 - a 0 0) := mul_left_cancel₀ h2 (by linear_combination b 1 0 * a10 - a 1 0 * b10)
        refine ⟨mul_left_cancel₀ h2 ?_, mul_left_cancel₀ h2 ?_, k3⟩
        · linear_combination -b 1 0 * a00 + a 1 0 * b00
        · linear_combination X 0 1 * k3 - (b 1 1 - b 0 0) * a00 + (a 1 1 - a 0 0) * b00
    · have k2 : a 0 1 * (b 1 1 - b 0 0) = b 0 1 * (a 1 1 - a 0 0) := mul_left_cancel₀ h1 (by linear_combination a 0 1 * b01 - b 0 1 * a01)
      refine ⟨mul_left_cancel₀ h1 ?_, k2, mul_left_cancel₀ h1 ?_⟩
      · linear_combination a 0 1 * b00 - b 0 1 * a00
      · linear_combination X 1 0 * k2 + (b 1 1 - b 0 0) * a00 - (a 1 1 - a 0 0) * b00
  obtain ⟨k1, k2, k3⟩ := key
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · linear_combination k1
  · linear_combination k2
  · linear_combination -k3
  · linear_combination -k1

variable {a b e f : Matrix (Fin 2) (Fin 2) K}

/-- **What is perpendicular to two directions is a value times their turn.** -/
theorem only_the_turn (h2 : (2 : K) ≠ 0) (ha : a * a = 1) (hb : b * b = 1) (hab : b * a = -(a * b)) (hea : e * a = -(a * e))
    (heb : e * b = -(b * e)) : ∃ z : K, e = z • (a * b) := by
  have ca : (e * (a * b)) * a = a * (e * (a * b)) := by
    calc (e * (a * b)) * a = e * a * (b * a) := by noncomm_ring
      _ = a * (e * (a * b)) := by rw [hab, hea]; noncomm_ring
  have cb : (e * (a * b)) * b = b * (e * (a * b)) := by
    calc (e * (a * b)) * b = -(e * (b * a)) * b := by rw [hab]; noncomm_ring
      _ = -(e * b) * (a * b) := by noncomm_ring
      _ = b * (e * (a * b)) := by rw [heb]; noncomm_ring
  have plain : ∃ z : K, e * (a * b) = z • 1 := by
    by_contra hz
    push Not at hz
    have c := commute_of_commute hz ca cb
    rw [hab] at c
    have z : (2 : K) • (a * b) = 0 := by rw [two_smul]; nth_rw 2 [c]; simp
    have z' : a * b = 0 := (smul_eq_zero.1 z).resolve_left h2
    have : (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
      calc (1 : Matrix (Fin 2) (Fin 2) K) = a * (a * b) * b := by rw [← mul_assoc, ha, one_mul, hb]
        _ = 0 := by rw [z']; simp
    exact one_ne_zero this
  obtain ⟨z, hz⟩ := plain
  refine ⟨-z, ?_⟩
  have t : (a * b) * (a * b) = -1 := by
    calc (a * b) * (a * b) = a * (b * a) * b := by noncomm_ring
      _ = -((a * a) * (b * b)) := by rw [hab]; noncomm_ring
      _ = -1 := by rw [ha, hb]; noncomm_ring
  calc e = -(e * ((a * b) * (a * b))) := by rw [t]; noncomm_ring
    _ = -((e * (a * b)) * (a * b)) := by noncomm_ring
    _ = -z • (a * b) := by rw [hz]; simp

/-- **There are never four**, whatever values the port holds, as long as their order in `×` does not matter. -/
theorem no_fourth (h2 : (2 : K) ≠ 0) (ha : a * a = 1) (hb : b * b = 1) (he : e * e = 1) (hf : f * f = 1) (hab : b * a = -(a * b))
    (hea : e * a = -(a * e)) (heb : e * b = -(b * e)) (hfa : f * a = -(a * f)) (hfb : f * b = -(b * f)) : f * e ≠ -(e * f) := by
  obtain ⟨z, rfl⟩ := only_the_turn h2 ha hb hab hea heb
  obtain ⟨w, rfl⟩ := only_the_turn h2 ha hb hab hfa hfb
  intro h
  have c : (w • (a * b)) * (z • (a * b)) = (z • (a * b)) * (w • (a * b)) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
  rw [c] at h
  have t : (2 : K) • ((z • (a * b)) * (w • (a * b))) = 0 := by rw [two_smul]; nth_rw 2 [h]; simp
  have t' := (smul_eq_zero.1 t).resolve_left h2
  have : (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
    calc (1 : Matrix (Fin 2) (Fin 2) K) = (z • (a * b)) * ((z • (a * b)) * (w • (a * b))) * (w • (a * b)) := by
          rw [← mul_assoc, he, one_mul, hf]
      _ = 0 := by rw [t']; simp
  exact one_ne_zero this

/-- **There is a third exactly when some value squares to `−1`.** -/
theorem third_iff (h2 : (2 : K) ≠ 0) (ha : a * a = 1) (hb : b * b = 1) (hab : b * a = -(a * b)) :
    (∃ e : Matrix (Fin 2) (Fin 2) K, e * e = 1 ∧ e * a = -(a * e) ∧ e * b = -(b * e)) ↔ ∃ i : K, i * i = -1 := by
  have t : (a * b) * (a * b) = -1 := by
    calc (a * b) * (a * b) = a * (b * a) * b := by noncomm_ring
      _ = -((a * a) * (b * b)) := by rw [hab]; noncomm_ring
      _ = -1 := by rw [ha, hb]; noncomm_ring
  constructor
  · rintro ⟨e, he, hea, heb⟩
    obtain ⟨z, rfl⟩ := only_the_turn h2 ha hb hab hea heb
    refine ⟨z, ?_⟩
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, t] at he
    have := congrFun (congrFun he 0) 0
    simp at this
    linear_combination -this
  · rintro ⟨i, hi⟩
    refine ⟨i • (a * b), ?_, ?_, ?_⟩
    · simp only [smul_mul_assoc, mul_smul_comm, smul_smul, t, hi]; simp
    · rw [smul_mul_assoc, mul_smul_comm, ← smul_neg]; congr 1
      rw [mul_assoc, hab]; noncomm_ring
    · rw [smul_mul_assoc, mul_smul_comm, ← smul_neg]; congr 1
      calc a * b * b = a * (b * b) := by noncomm_ring
        _ = (b * b) * a := by rw [hb]; simp
        _ = -(b * (a * b)) := by rw [mul_assoc, hab]; noncomm_ring
end

/-- **On two ports of whole numbers there are three**, and their product is the quarter turn of the second port, which commutes with all three. -/
theorem two_ports :
    let a : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
    let b : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
    let e : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, 0]
    let i : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]
    a * a = 1 ∧ b * b = 1 ∧ e * e = 1 ∧ b * a = -(a * b) ∧ e * a = -(a * e) ∧ e * b = -(b * e) ∧
      (a * b * e = i ∨ a * b * e = -i) ∧ i * i = -1 ∧ i * a = a * i ∧ i * b = b * i ∧ i * e = e * i := by
  decide +kernel

/-- **When the order of values matters, a port can have five.** Three roots of `−1` that flip sign when swapped, as in the quaternions, are enough. -/
theorem five_with_quaternions {R : Type*} [Ring R] {i j k : R} (ii : i * i = -1) (jj : j * j = -1) (kk : k * k = -1)
    (ji : j * i = -(i * j)) (ki : k * i = -(i * k)) (kj : k * j = -(j * k)) :
    let d : Fin 5 → Matrix (Fin 2) (Fin 2) R := ![!![1, 0; 0, -1], !![0, 1; 1, 0], !![0, i; -i, 0], !![0, j; -j, 0], !![0, k; -k, 0]]
    ∀ m n, d m * d n = if m = n then 1 else -(d n * d m) := by
  intro d m n
  fin_cases m <;> fin_cases n <;>
  · ext r s; fin_cases r <;> fin_cases s <;> simp [d, Matrix.mul_apply, Fin.sum_univ_two, ii, jj, kk, ji, ki, kj]

end Distinctions.Directions
