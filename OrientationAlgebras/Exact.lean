import OrientationAlgebras.Twisted

/-!
# Which turns are exact, member by member

Every turn of a twisted pair has a rational cosine. A turn of finite order with a rational cosine has
`cos θ ∈ {1, 1/2, 0, −1/2, −1}` (Niven's theorem; established, not formalized here), so the only finite
turns any member can hold exactly are of order 1, 2, 3, 4 and 6. This file asks where each order sits, in
Hamilton's integers `(−1, −1)` and in the Eisenstein member `(−3, −1)`.

## The angle, unquotiented

* `turn_axis`: the vector part of `q` is the axis. The turn fixes it, up to the scale `N(q)`.
* `trace_eq`: the trace of the turn on `i, j, k` is `N + 2·c`, with `c = w² − V` and `V = N − w²` the norm of
  the vector part. A rotation by `θ`, scaled by `N`, has trace `N·(1 + 2 cos θ)`, so `cos θ = c / N`. The pair
  `(c, N)` is kept; nothing is divided.

The finite orders are then conditions on integers: a half turn is `c = −N`, a third `2c = −N`, a quarter
`c = 0` and a sixth `2c = N`.

## The comparison

About the coordinate axes:

| axis | Hamilton | Eisenstein |
|---|---|---|
| `i` | 2, 4 | 2, 3, 6 |
| `j` | 2, 4 | 2, 4 |
| `k` | 2, 4 | 2, 3, 6 |

* Hamilton: a quarter turn about each axis (`hamilton_quarter_i`, `_j`, `_k`), and no third or sixth about any
  (`hamilton_no_third_i`, …, `hamilton_no_sixth_k`). Its thirds and sixths sit on the diagonals:
  `1 + i + j + k` is a third and `3 + i + j + k` a sixth (`hamilton_diagonal`). That is the cube.
* Eisenstein: about `i` and `k`, a third (`1 + i`, `1 + k`) and a sixth (`3 + i`, `3 + k`), and no quarter
  (`eisenstein_no_quarter_i`, `_k`); about `j`, a quarter and no third or sixth (`eisenstein_j_like_hamilton`).
  That is a hexagonal frame with one square axis.

Each "no" reduces to `w² = 3t²`, which has no solution but `0` because `√3` is irrational (`sq_eq_three_mul_sq`).
-/

namespace OrientationAlgebras

namespace Quat

variable {a b : ℤ}

/-- The norm of the vector part. -/
def vn (q : Quat a b) : ℤ := -a * q.x ^ 2 - b * q.y ^ 2 + a * b * q.z ^ 2

/-- The vector part. -/
def vec (q : Quat a b) : Quat a b := ⟨0, q.x, q.y, q.z⟩

theorem nrm_eq (q : Quat a b) : nrm q = q.w ^ 2 + vn q := by
  simp only [nrm, vn]; ring

/-- **The axis**: the turn by `q` fixes its own vector part, up to the scale `N(q)`. -/
theorem turn_axis (q : Quat a b) : turn q (vec q) = smul (nrm q) (vec q) := by
  ext <;> simp only [turn, mul, star, vec, smul, nrm] <;> ring

/-- The trace of the turn on `i, j, k`. -/
def tr (q : Quat a b) : ℤ :=
  (turn q ⟨0, 1, 0, 0⟩).x + (turn q ⟨0, 0, 1, 0⟩).y + (turn q ⟨0, 0, 0, 1⟩).z

/-- `N·cos θ`, kept unquotiented. -/
def cosNum (q : Quat a b) : ℤ := q.w ^ 2 - vn q

/-- **The angle from the trace**: `tr = N + 2·(N cos θ)`. -/
theorem trace_eq (q : Quat a b) : tr q = nrm q + 2 * cosNum q := by
  simp only [tr, turn, mul, star, nrm, cosNum, vn]; ring

/-- A half turn: `cos θ = −1`. -/
abbrev IsHalf (q : Quat a b) : Prop := cosNum q = -nrm q
/-- A third of a turn: `cos θ = −1/2`. -/
abbrev IsThird (q : Quat a b) : Prop := 2 * cosNum q = -nrm q
/-- A quarter turn: `cos θ = 0`. -/
abbrev IsQuarter (q : Quat a b) : Prop := cosNum q = 0
/-- A sixth of a turn: `cos θ = 1/2`. -/
abbrev IsSixth (q : Quat a b) : Prop := 2 * cosNum q = nrm q

/-- Every pure vector is a half turn. -/
theorem isHalf_vec (q : Quat a b) : IsHalf (vec q) := by
  simp only [IsHalf, cosNum, nrm, vn, vec]; ring

end Quat

open Quat

/-- **`w² = 3t²` only at `t = 0`**: `√3` is irrational. -/
theorem sq_eq_three_mul_sq {w t : ℤ} (h : w ^ 2 = 3 * t ^ 2) : t = 0 := by
  by_contra ht
  have h3 : Irrational (Real.sqrt 3) := by
    simpa using Nat.Prime.irrational_sqrt (p := 3) (by norm_num)
  have htR : ((t : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast ht)
  have hq : ((|(w : ℝ)|) / |(t : ℝ)|) ^ 2 = 3 := by
    rw [div_pow, sq_abs, sq_abs, div_eq_iff htR]
    exact_mod_cast h
  apply h3
  refine ⟨|(w : ℚ)| / |(t : ℚ)|, ?_⟩
  push_cast
  rw [← hq, Real.sqrt_sq (by positivity)]

/-! ## Hamilton: quarters on the axes, thirds and sixths on the diagonals -/

theorem hamilton_quarter_i : IsQuarter (⟨1, 1, 0, 0⟩ : Hamilton) := by decide
theorem hamilton_quarter_j : IsQuarter (⟨1, 0, 1, 0⟩ : Hamilton) := by decide
theorem hamilton_quarter_k : IsQuarter (⟨1, 0, 0, 1⟩ : Hamilton) := by decide

/-- On a Hamilton axis `cosNum = w² − t²` and `N = w² + t²`. -/
private theorem hamilton_axis_third {w t : ℤ} (ht : t ≠ 0) (h : 2 * (w ^ 2 - t ^ 2) = -(w ^ 2 + t ^ 2)) :
    False := by
  have hw : w = 0 := sq_eq_three_mul_sq (w := t) (t := w) (by linarith)
  subst hw
  exact ht (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith))

private theorem hamilton_axis_sixth {w t : ℤ} (ht : t ≠ 0) (h : 2 * (w ^ 2 - t ^ 2) = w ^ 2 + t ^ 2) :
    False :=
  ht (sq_eq_three_mul_sq (w := w) (by linarith))

theorem hamilton_no_third_i {w t : ℤ} (ht : t ≠ 0) : ¬ IsThird (⟨w, t, 0, 0⟩ : Hamilton) := by
  intro h; simp only [IsThird, cosNum, vn, nrm] at h
  exact hamilton_axis_third (w := w) ht (by ring_nf at h ⊢; linarith)
theorem hamilton_no_third_j {w t : ℤ} (ht : t ≠ 0) : ¬ IsThird (⟨w, 0, t, 0⟩ : Hamilton) := by
  intro h; simp only [IsThird, cosNum, vn, nrm] at h
  exact hamilton_axis_third (w := w) ht (by ring_nf at h ⊢; linarith)
theorem hamilton_no_third_k {w t : ℤ} (ht : t ≠ 0) : ¬ IsThird (⟨w, 0, 0, t⟩ : Hamilton) := by
  intro h; simp only [IsThird, cosNum, vn, nrm] at h
  exact hamilton_axis_third (w := w) ht (by ring_nf at h ⊢; linarith)
theorem hamilton_no_sixth_i {w t : ℤ} (ht : t ≠ 0) : ¬ IsSixth (⟨w, t, 0, 0⟩ : Hamilton) := by
  intro h; simp only [IsSixth, cosNum, vn, nrm] at h
  exact hamilton_axis_sixth (w := w) ht (by ring_nf at h ⊢; linarith)
theorem hamilton_no_sixth_j {w t : ℤ} (ht : t ≠ 0) : ¬ IsSixth (⟨w, 0, t, 0⟩ : Hamilton) := by
  intro h; simp only [IsSixth, cosNum, vn, nrm] at h
  exact hamilton_axis_sixth (w := w) ht (by ring_nf at h ⊢; linarith)
theorem hamilton_no_sixth_k {w t : ℤ} (ht : t ≠ 0) : ¬ IsSixth (⟨w, 0, 0, t⟩ : Hamilton) := by
  intro h; simp only [IsSixth, cosNum, vn, nrm] at h
  exact hamilton_axis_sixth (w := w) ht (by ring_nf at h ⊢; linarith)

/-- **Hamilton's thirds and sixths are on the diagonal** `(1, 1, 1)`. -/
theorem hamilton_diagonal :
    IsThird (⟨1, 1, 1, 1⟩ : Hamilton) ∧ IsSixth (⟨3, 1, 1, 1⟩ : Hamilton) := by decide

/-! ## Eisenstein: thirds and sixths on `i` and `k`, a quarter on `j` -/

theorem eisenstein_third_i : IsThird (⟨1, 1, 0, 0⟩ : Eisenstein) := by decide
theorem eisenstein_sixth_i : IsSixth (⟨3, 1, 0, 0⟩ : Eisenstein) := by decide
theorem eisenstein_third_k : IsThird (⟨1, 0, 0, 1⟩ : Eisenstein) := by decide
theorem eisenstein_sixth_k : IsSixth (⟨3, 0, 0, 1⟩ : Eisenstein) := by decide

/-- On `i` and `k` of the Eisenstein member `cosNum = w² − 3t²` and `N = w² + 3t²`. -/
theorem eisenstein_no_quarter_i {w t : ℤ} (ht : t ≠ 0) : ¬ IsQuarter (⟨w, t, 0, 0⟩ : Eisenstein) := by
  intro h; simp only [IsQuarter, cosNum, vn] at h
  exact ht (sq_eq_three_mul_sq (w := w) (by ring_nf at h ⊢; linarith))
theorem eisenstein_no_quarter_k {w t : ℤ} (ht : t ≠ 0) : ¬ IsQuarter (⟨w, 0, 0, t⟩ : Eisenstein) := by
  intro h; simp only [IsQuarter, cosNum, vn] at h
  exact ht (sq_eq_three_mul_sq (w := w) (by ring_nf at h ⊢; linarith))

/-- **About `j` the Eisenstein member is Hamilton**: a quarter turn, and no third or sixth. -/
theorem eisenstein_j_like_hamilton {w t : ℤ} (ht : t ≠ 0) :
    IsQuarter (⟨1, 0, 1, 0⟩ : Eisenstein) ∧ ¬ IsThird (⟨w, 0, t, 0⟩ : Eisenstein) ∧
      ¬ IsSixth (⟨w, 0, t, 0⟩ : Eisenstein) := by
  refine ⟨by decide, fun h => ?_, fun h => ?_⟩
  · simp only [IsThird, cosNum, vn, nrm] at h
    exact hamilton_axis_third (w := w) ht (by ring_nf at h ⊢; linarith)
  · simp only [IsSixth, cosNum, vn, nrm] at h
    exact hamilton_axis_sixth (w := w) ht (by ring_nf at h ⊢; linarith)

end OrientationAlgebras
