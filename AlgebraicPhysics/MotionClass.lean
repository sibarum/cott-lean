import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Motion classes on points and on pairs

The algebraic physics engine document classifies motions twice. Its Section 3 reads a 2×2 matrix
as a Möbius map and sorts it by `t = trace²/det`. Its Section 4 sorts a unit `m` of the tessarine
algebra by what `m²` is, and calls every square root of `k` loxodromic. This file puts both on one
footing and finds that they disagree: every square root of `k` is a quarter turn on points.

## The invariant is itself a pair

`inv M = (trace², det)` is kept as an unquotiented pair of Gaussian integers. Scaling `M` by `c`
scales the pair by `c²` (`inv_smul`), and the class reads only what survives scaling the pair by any
nonzero `s` (`classify_smul`). So `t` is a point of the projective line, and the class is a function
of it. The degenerate cases stay apart, as the pair keeps them: `det = 0` with `trace ≠ 0` is
`nullCone` (`t = ∞`), and `trace = det = 0` is `hole` (`0/0`, the nilpotent shear generator).

With `w = trace² · conj(det)` and `n = |det|²`, so that `t = w / n`:

| class        | condition                       |
| ------------ | ------------------------------- |
| loxodromic   | `w` not real, or `w < 0`        |
| elliptic     | `0 ≤ w < 4n`                    |
| parabolic    | `w = 4n`                        |
| hyperbolic   | `w > 4n`                        |

`classify_real` checks this against `t` itself for real (integer) matrices, where the loxodromic
class is exactly `det < 0` with `trace ≠ 0`.

## The tessarines act on complex pairs along one axis

A tessarine is `u + v·j` with `u, v` Gaussian integers (`i` inside them, `j² = 1`, `k = i·j`). It
cannot act faithfully on real pairs: a commutative algebra acting faithfully on `ℝ²` has dimension at
most 2. It acts on complex pairs as `[u v; v u]` (`tessMat`, multiplicative: `tessMat_mul`). These
all commute, and all share the eigenvectors `(1, 1)` and `(1, −1)` (`tessMat_eigen`), with
eigenvalues `z₊ = u + v` and `z₋ = u − v`, the document's `e₊/e₋` split. So on points the whole
layer fixes `±1`: it is one axis, and the class on points reads only `z₊ / z₋`.

* `tessMat_i`: `i` is a scalar, the identity on points.
* `sqrt_j_multiple_quarterTurn`: if `x² = c·j` for any nonzero Gaussian `c` (this includes every
  square root of `k = i·j`, at any scale), then `trace² = 2·det`, so `t = 2`, a quarter turn, and
  `classify` says elliptic. The document's `m = (1 + k)/√2` and `m = (i + j)/√2` are both covered:
  the `√2` is a scale, which points never see.
* On pairs the same element is not a rotation: `1 + k` has `det = 2` and `(1 + k)⁴ = −4`, the pair
  `T(0, −4)` of four quarter turns in `FullTurn.lean`. The growth the document calls loxodromic is
  real, but it is all in the scale, which is exactly what the point quotient removes.
* `lox_witness`: the layer does contain loxodromic maps on points, e.g. `2 + i + k`, where
  `|z₊| ≠ |z₋|`. A mirror pair of spirals with equal stretch is not one of them.
-/

open Matrix

namespace AlgebraicPhysics.Motion

/-- The Gaussian `i`. -/
def gi : GaussianInt := ⟨0, 1⟩

/-! ## The invariant as a pair -/

/-- `(trace², det)` of a 2×2 matrix, kept as a pair. -/
def inv (M : Matrix (Fin 2) (Fin 2) GaussianInt) : GaussianInt × GaussianInt :=
  ((M 0 0 + M 1 1) ^ 2, M 0 0 * M 1 1 - M 0 1 * M 1 0)

theorem inv_snd (M : Matrix (Fin 2) (Fin 2) GaussianInt) : (inv M).2 = M.det := by
  rw [Matrix.det_fin_two]; rfl

theorem inv_fst (M : Matrix (Fin 2) (Fin 2) GaussianInt) : (inv M).1 = M.trace ^ 2 := by
  simp [inv, Matrix.trace, Fin.sum_univ_two]

/-- Scaling the matrix by `c` scales the pair by `c²`. -/
theorem inv_smul (c : GaussianInt) (M : Matrix (Fin 2) (Fin 2) GaussianInt) :
    inv (c • M) = (c ^ 2 * (inv M).1, c ^ 2 * (inv M).2) := by
  simp only [inv, Matrix.smul_apply, smul_eq_mul, Prod.mk.injEq]
  constructor <;> ring

/-! ## The class of a pair `(P, Q) = (trace², det)` -/

inductive PointClass
  | hole | nullCone | elliptic | parabolic | hyperbolic | loxodromic
  deriving DecidableEq, Repr

/-- `|z|²`. -/
def nrm (z : GaussianInt) : ℤ := z.re ^ 2 + z.im ^ 2

/-- `Re (P · conj Q)`. -/
def wre (P Q : GaussianInt) : ℤ := P.re * Q.re + P.im * Q.im

/-- `Im (P · conj Q)`. -/
def wim (P Q : GaussianInt) : ℤ := P.im * Q.re - P.re * Q.im

/-- The class read from integers that all scale by one positive factor. -/
def classifyCore (nP nQ w v : ℤ) : PointClass :=
  if nQ = 0 then (if nP = 0 then .hole else .nullCone)
  else if v ≠ 0 ∨ w < 0 then .loxodromic
  else if w < 4 * nQ then .elliptic
  else if w = 4 * nQ then .parabolic
  else .hyperbolic

def classify (P Q : GaussianInt) : PointClass := classifyCore (nrm P) (nrm Q) (wre P Q) (wim P Q)

theorem classifyCore_scale {N : ℤ} (hN : 0 < N) (nP nQ w v : ℤ) :
    classifyCore (N * nP) (N * nQ) (N * w) (N * v) = classifyCore nP nQ w v := by
  have h4 : 4 * (N * nQ) = N * (4 * nQ) := by ring
  simp only [classifyCore, h4, mul_eq_zero, hN.ne', false_or, ne_eq,
    mul_lt_mul_iff_right₀ hN, mul_right_inj' hN.ne']
  have hw : N * w < 0 ↔ w < 0 := by
    constructor
    · intro h; by_contra h'; push Not at h'; nlinarith
    · intro h; nlinarith
  simp only [hw]

theorem nrm_pos {s : GaussianInt} (hs : s ≠ 0) : 0 < nrm s := by
  have : s.re ≠ 0 ∨ s.im ≠ 0 := by
    by_contra h; push Not at h; exact hs (Zsqrtd.ext h.1 h.2)
  unfold nrm
  rcases this with h | h <;> positivity

/-- **The class is projective**: scaling the pair by any nonzero `s` leaves it. -/
theorem classify_smul {s : GaussianInt} (hs : s ≠ 0) (P Q : GaussianInt) :
    classify (s * P) (s * Q) = classify P Q := by
  have e1 : nrm (s * P) = nrm s * nrm P := by simp [nrm]; ring_nf
  have e2 : nrm (s * Q) = nrm s * nrm Q := by simp [nrm]; ring_nf
  have e3 : wre (s * P) (s * Q) = nrm s * wre P Q := by simp [nrm, wre]; ring_nf
  have e4 : wim (s * P) (s * Q) = nrm s * wim P Q := by simp [nrm, wim]; ring_nf
  rw [classify, e1, e2, e3, e4, classifyCore_scale (nrm_pos hs)]; rfl

/-- So the class of a matrix does not see its scale. -/
theorem classify_inv_smul {c : GaussianInt} (hc : c ≠ 0) (M : Matrix (Fin 2) (Fin 2) GaussianInt) :
    classify (inv (c • M)).1 (inv (c • M)).2 = classify (inv M).1 (inv M).2 := by
  rw [inv_smul]; exact classify_smul (pow_ne_zero 2 hc) _ _

/-! ## Real matrices: the class is the range of `t` -/

/-- For a real pair `(T, d)` with `d ≠ 0`, the class is read off `t = T/d` as in the document. -/
theorem classify_real (T d : ℤ) (hd : d ≠ 0) :
    (classify ⟨T, 0⟩ ⟨d, 0⟩ = .loxodromic ↔ (T : ℚ) / d < 0) ∧
    (classify ⟨T, 0⟩ ⟨d, 0⟩ = .elliptic ↔ 0 ≤ (T : ℚ) / d ∧ (T : ℚ) / d < 4) ∧
    (classify ⟨T, 0⟩ ⟨d, 0⟩ = .parabolic ↔ (T : ℚ) / d = 4) ∧
    (classify ⟨T, 0⟩ ⟨d, 0⟩ = .hyperbolic ↔ 4 < (T : ℚ) / d) := by
  have hd2 : (0 : ℚ) < (d : ℚ) ^ 2 := by positivity
  have ht : (T : ℚ) / d = ((T * d : ℤ) : ℚ) / ((d ^ 2 : ℤ) : ℚ) := by push_cast; field_simp
  have hd2' : (0 : ℚ) < ((d ^ 2 : ℤ) : ℚ) := by push_cast; exact hd2
  have lt0 : (T : ℚ) / d < 0 ↔ T * d < 0 := by
    rw [ht, div_lt_iff₀ hd2', zero_mul]; exact_mod_cast Iff.rfl
  have lt4 : (T : ℚ) / d < 4 ↔ T * d < 4 * d ^ 2 := by
    rw [ht, div_lt_iff₀ hd2']; exact_mod_cast Iff.rfl
  have eq4 : (T : ℚ) / d = 4 ↔ T * d = 4 * d ^ 2 := by
    rw [ht, div_eq_iff hd2'.ne']; exact_mod_cast Iff.rfl
  have ge0 : 0 ≤ (T : ℚ) / d ↔ ¬ T * d < 0 := by rw [← lt0, not_lt]
  have gt4 : 4 < (T : ℚ) / d ↔ ¬ T * d < 4 * d ^ 2 ∧ ¬ T * d = 4 * d ^ 2 := by
    rw [← lt4, ← eq4, not_lt, lt_iff_le_and_ne, ne_comm]
  have hc : classify ⟨T, 0⟩ ⟨d, 0⟩ = classifyCore (T ^ 2) (d ^ 2) (T * d) 0 := by
    simp [classify, nrm, wre, wim]
  have hb : 0 < d ^ 2 := by positivity
  rw [hc, lt0, lt4, eq4, ge0, gt4]
  generalize T * d = a at *
  generalize d ^ 2 = b at *
  unfold classifyCore
  split_ifs <;> simp <;> omega

/-! ## The motions of Section 3 -/

def fib : Matrix (Fin 2) (Fin 2) GaussianInt := !![1, 1; 1, 0]
def cat : Matrix (Fin 2) (Fin 2) GaussianInt := !![2, 1; 1, 1]
def shear : Matrix (Fin 2) (Fin 2) GaussianInt := !![1, 1; 0, 1]
def partner : Matrix (Fin 2) (Fin 2) GaussianInt := !![0, -1; 1, 0]
def mediantQuarter : Matrix (Fin 2) (Fin 2) GaussianInt := !![1, -1; 1, 1]
def nilShear : Matrix (Fin 2) (Fin 2) GaussianInt := !![0, 1; 0, 0]
def projector : Matrix (Fin 2) (Fin 2) GaussianInt := !![1, 0; 0, 0]

theorem section3_classes :
    classify (inv fib).1 (inv fib).2 = .loxodromic ∧
    classify (inv cat).1 (inv cat).2 = .hyperbolic ∧
    classify (inv shear).1 (inv shear).2 = .parabolic ∧
    classify (inv partner).1 (inv partner).2 = .elliptic ∧
    classify (inv mediantQuarter).1 (inv mediantQuarter).2 = .elliptic ∧
    classify (inv nilShear).1 (inv nilShear).2 = .hole ∧
    classify (inv projector).1 (inv projector).2 = .nullCone := by
  decide

/-! ## Tessarines -/

/-- A tessarine `u + v·j`: `u, v` Gaussian integers, `j² = 1`, `j` commuting with `i`. -/
@[ext]
structure Tess where
  u : GaussianInt
  v : GaussianInt
  deriving DecidableEq

namespace Tess

def mul (x y : Tess) : Tess := ⟨x.u * y.u + x.v * y.v, x.u * y.v + x.v * y.u⟩

def one : Tess := ⟨1, 0⟩
def i : Tess := ⟨gi, 0⟩
def j : Tess := ⟨0, 1⟩
/-- `k = i·j`. -/
def k : Tess := ⟨0, gi⟩

theorem k_eq : k = mul i j := by decide
theorem units_sq : mul i i = ⟨-1, 0⟩ ∧ mul j j = one ∧ mul k k = ⟨-1, 0⟩ := by decide

theorem mul_comm' (x y : Tess) : mul x y = mul y x := by
  ext <;> simp only [mul] <;> ring_nf

/-- The action on complex pairs. -/
def mat (x : Tess) : Matrix (Fin 2) (Fin 2) GaussianInt := !![x.u, x.v; x.v, x.u]

theorem mat_mul (x y : Tess) : mat (mul x y) = mat x * mat y := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [mat, mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf

/-- All of them commute: one family. -/
theorem mat_comm (x y : Tess) : mat x * mat y = mat y * mat x := by
  rw [← mat_mul, ← mat_mul, mul_comm']

/-- All of them share the eigenvectors `(1, 1)` and `(1, −1)`, so on points all fix `±1`. -/
theorem mat_eigen (x : Tess) :
    mat x *ᵥ ![1, 1] = (x.u + x.v) • ![1, 1] ∧ mat x *ᵥ ![1, -1] = (x.u - x.v) • ![1, -1] := by
  constructor <;> funext a <;> fin_cases a <;> simp [mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring_nf

/-- `i` is a scalar: on points it does nothing. -/
theorem mat_i : mat i = gi • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [mat, i]

theorem inv_mat (x : Tess) : inv (mat x) = (4 * x.u ^ 2, x.u ^ 2 - x.v ^ 2) := by
  simp only [inv, mat, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, Prod.mk.injEq]
  constructor <;> ring

/-- **Every square root of a nonzero multiple of `j` is a quarter turn on points**: `t = 2`. This
covers every square root of `k = i·j`, at every scale. -/
theorem sqrt_j_multiple_quarterTurn {x : Tess} {c : GaussianInt} (hc : c ≠ 0) (hx : mul x x = ⟨0, c⟩) :
    (inv (mat x)).1 = 2 * (inv (mat x)).2 ∧ (inv (mat x)).2 ≠ 0 ∧
      classify (inv (mat x)).1 (inv (mat x)).2 = .elliptic := by
  have h1 : x.u * x.u + x.v * x.v = 0 := congrArg Tess.u hx
  have h2 : x.u * x.v + x.v * x.u = c := congrArg Tess.v hx
  have hu : x.u ≠ 0 := by
    intro hu
    rw [hu, zero_mul, zero_add] at h1
    have hv : x.v = 0 := mul_self_eq_zero.mp h1
    apply hc; rw [← h2, hu, hv]; ring
  have hdet : x.u ^ 2 - x.v ^ 2 = 2 * x.u ^ 2 := by linear_combination (-1 : GaussianInt) * h1
  have hne : x.u ^ 2 - x.v ^ 2 ≠ 0 := by
    rw [hdet]; exact mul_ne_zero (by decide) (pow_ne_zero 2 hu)
  have ht : 4 * x.u ^ 2 = 2 * (x.u ^ 2 - x.v ^ 2) := by rw [hdet]; ring
  rw [inv_mat]
  refine ⟨ht, hne, ?_⟩
  simp only
  rw [ht]
  set Q := x.u ^ 2 - x.v ^ 2
  have hQ : 0 < nrm Q := nrm_pos hne
  have hw : wre (2 * Q) Q = 2 * nrm Q := by simp [wre, nrm]; ring
  have hv : wim (2 * Q) Q = 0 := by simp [wim]; ring
  simp only [classify, classifyCore, hw, hv, hQ.ne', if_false, ne_eq, not_true_eq_false, false_or]
  have h2P : nrm (2 * Q) ≠ 0 ∨ True := Or.inr trivial
  rw [if_neg (by omega), if_pos (by omega)]

/-- The document's four square roots of `k`, unnormalized: `±(1 + k)` and `±(i + j)` square to `2k`. -/
def m1 : Tess := ⟨1, gi⟩
def m2 : Tess := ⟨gi, 1⟩

theorem m_sq : mul m1 m1 = ⟨0, 2 * gi⟩ ∧ mul m2 m2 = ⟨0, 2 * gi⟩ := by decide

theorem m_points_elliptic :
    classify (inv (mat m1)).1 (inv (mat m1)).2 = .elliptic ∧
    classify (inv (mat m2)).1 (inv (mat m2)).2 = .elliptic :=
  ⟨(sqrt_j_multiple_quarterTurn (by decide) m_sq.1).2.2,
   (sqrt_j_multiple_quarterTurn (by decide) m_sq.2).2.2⟩

/-- On pairs, `1 + k` is not a rotation: its determinant is 2, and its fourth power is the scalar
`−4`, the residual of four quarter turns. -/
theorem m1_on_pairs : (mat m1).det = 2 ∧ mul (mul m1 m1) (mul m1 m1) = ⟨-4, 0⟩ := by
  rw [← inv_snd]; decide

/-- The layer does hold loxodromic maps on points: `2 + i + k`, where `|z₊| ≠ |z₋|`. -/
def lox : Tess := ⟨2 + gi, gi⟩

theorem lox_witness : classify (inv (mat lox)).1 (inv (mat lox)).2 = .loxodromic := by decide

end Tess

end AlgebraicPhysics.Motion
