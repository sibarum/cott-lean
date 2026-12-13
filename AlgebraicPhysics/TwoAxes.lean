import AlgebraicPhysics.Spinor

/-!
# Two axes, and the residual of a round trip

Stage 2 of the hypothesis document's "Space: the tessarine as a spinor (3+1)". In spinor coordinates
`(z₊, z₋)` a tessarine `x` acts as the diagonal matrix `diag(x₊, x₋)` (`tessDiag`, multiplicative:
`tessDiag_mul`, with the same class on points as `mat x`: `inv_tessDiag`). So the whole tessarine layer
is one axis, the one through `0` and `∞`, and a round trip on it leaves nothing: the commutator of two
tessarines is a scalar (`comm_tessDiag`), the identity on points.

Matrices that mix `z₊` and `z₋` give other axes. Here the second axis runs through `±1`: the rotation
`rotX = [1 i; i 1]` and the boost `boostX = [2 1; 1 2]` both fix `±1` (`rotX_axis`, `boostX_axis`).
Beside them, the tessarines `rotZ = 1 + k` and `boostZ = 2 + j` act about `0` and `∞`.

## Exact inverses

A step back is the adjugate `adj A = [d −b; −c a]`, which is `det A · A⁻¹` (`mul_adj`): the inverse up
to a scale, so the same map on points, and exact over the Gaussian integers. The round trip is
`comm A B = A · B · adj A · adj B`.

## What the round trips leave (`classify` of `t = trace²/det`)

| round trip                          | residual                     | `t`        | class      |
| ----------------------------------- | ---------------------------- | ---------- | ---------- |
| two tessarines (one axis)           | a scalar                     | `4`        | identity   |
| rotation about `0, ∞`, rotation about `±1` | `[2+2i −2−2i; 2−2i 2−2i]` | `1`  | elliptic   |
| boost along `0, ∞`, boost along `±1`       | `[3 12; −4 11]`            | `196/81` | elliptic |
| rotation about `0, ∞`, boost along `±1`    | `[8−2i −4+4i; −4−4i 8+2i]` | `64/9` | hyperbolic |

* **Two axes leave a residual, one axis leaves none.** This is the document's Section 7 claim that
  time, read as the phase residual of non-commuting steps, needs at least two distinct axes.
* **A loop of boosts leaves a rotation** (`boost_loop_rotation`): the Thomas–Wigner rotation, exactly.
  Its `t = 196/81` is `4 cos²(φ/2)`, so `cos(φ/2) = 7/9`.
* Two quarter turns about perpendicular axes leave a rotation with `t = 1`, a turn by `120°`
  (`rotation_loop`), and a rotation and a boost leave a boost (`rotation_boost_loop`).
-/

open Matrix

namespace AlgebraicPhysics.TwoAxes

open Motion Spinor

abbrev M2 := Matrix (Fin 2) (Fin 2) GaussianInt

/-! ## The tessarine layer is one axis -/

/-- A tessarine in spinor coordinates. -/
def tessDiag (x : Tess) : M2 := !![plus x, 0; 0, minus x]

theorem tessDiag_mul (x y : Tess) : tessDiag (Tess.mul x y) = tessDiag x * tessDiag y := by
  rw [tessDiag, tessDiag, tessDiag, Matrix.mul_fin_two, plus_mul, minus_mul]
  congr 1; simp

/-- The same class on points as `mat x`: the change to spinor coordinates is a change of basis. -/
theorem inv_tessDiag (x : Tess) : Motion.inv (tessDiag x) = Motion.inv (Tess.mat x) := by
  rw [Tess.inv_mat]
  simp only [Motion.inv, tessDiag, plus, minus, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one, Prod.mk.injEq]
  constructor <;> ring

/-! ## Exact inverses and round trips -/

/-- The adjugate: `det A · A⁻¹`. -/
def adj (A : M2) : M2 := !![A 1 1, -A 0 1; -A 1 0, A 0 0]

theorem mul_adj (A : M2) : A * adj A = (A 0 0 * A 1 1 - A 0 1 * A 1 0) • (1 : M2) := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [adj, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The round trip: `A`, then `B`, then back along `A`, then back along `B`. -/
def comm (A B : M2) : M2 := A * B * adj A * adj B

/-- **One axis leaves no residual**: the round trip of two tessarines is a scalar. -/
theorem comm_tessDiag (x y : Tess) :
    comm (tessDiag x) (tessDiag y) = (plus x * minus x * (plus y * minus y)) • (1 : M2) := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [comm, adj, tessDiag, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-! ## The second axis, through `±1` -/

def rotZ : M2 := tessDiag (kType 1 1)
def boostZ : M2 := tessDiag (jType 2 1)
def rotX : M2 := !![1, gi; gi, 1]
def boostX : M2 := !![2, 1; 1, 2]

theorem rotZ_eq : rotZ = !![1 + gi, 0; 0, 1 - gi] := by
  rw [rotZ, tessDiag]; congr 1

theorem boostZ_eq : boostZ = !![3, 0; 0, 1] := by
  rw [boostZ, tessDiag]; congr 1

/-- `rotX` fixes `1` and `−1`. -/
theorem rotX_axis : rotX *ᵥ ![1, 1] = (1 + gi) • ![1, 1] ∧ rotX *ᵥ ![1, -1] = (1 - gi) • ![1, -1] := by
  constructor <;> funext a <;> fin_cases a <;> simp [rotX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- `boostX` fixes `1` and `−1`. -/
theorem boostX_axis : boostX *ᵥ ![1, 1] = (3 : GaussianInt) • ![1, 1] ∧ boostX *ᵥ ![1, -1] = ![1, -1] := by
  constructor <;> funext a <;> fin_cases a <;> simp [boostX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    norm_num

theorem classes :
    classify (Motion.inv rotZ).1 (Motion.inv rotZ).2 = .elliptic ∧
      classify (Motion.inv rotX).1 (Motion.inv rotX).2 = .elliptic ∧
      classify (Motion.inv boostZ).1 (Motion.inv boostZ).2 = .hyperbolic ∧
      classify (Motion.inv boostX).1 (Motion.inv boostX).2 = .hyperbolic := by
  rw [rotZ_eq, boostZ_eq]; decide

/-! ## The round trips across two axes -/

theorem rotation_loop_eq : comm rotZ rotX = !![2 + 2 * gi, -2 - 2 * gi; 2 - 2 * gi, 2 - 2 * gi] := by
  rw [rotZ_eq]
  simp only [comm, adj, rotX, Matrix.mul_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one]
  congr 1

theorem boost_loop_eq : comm boostZ boostX = !![3, 12; -4, 11] := by
  rw [boostZ_eq]
  simp only [comm, adj, boostX, Matrix.mul_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one]
  congr 1

theorem rotation_boost_loop_eq : comm rotZ boostX = !![8 - 2 * gi, -4 + 4 * gi; -4 - 4 * gi, 8 + 2 * gi] := by
  rw [rotZ_eq]
  simp only [comm, adj, boostX, Matrix.mul_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one]
  congr 1

/-- Two quarter turns about perpendicular axes leave a rotation, `t = 16/16 = 1`, not the identity. -/
theorem rotation_loop :
    Motion.inv (comm rotZ rotX) = (16, 16) ∧ comm rotZ rotX 0 1 ≠ 0 ∧
      classify (Motion.inv (comm rotZ rotX)).1 (Motion.inv (comm rotZ rotX)).2 = .elliptic := by
  rw [rotation_loop_eq]; decide

/-- **A loop of boosts along two axes leaves a rotation**: the Thomas–Wigner rotation, `t = 196/81`. -/
theorem boost_loop_rotation :
    Motion.inv (comm boostZ boostX) = (196, 81) ∧ comm boostZ boostX 0 1 ≠ 0 ∧
      classify (Motion.inv (comm boostZ boostX)).1 (Motion.inv (comm boostZ boostX)).2 = .elliptic := by
  rw [boost_loop_eq]; decide

/-- A rotation and a boost on different axes leave a boost, `t = 256/36`. -/
theorem rotation_boost_loop :
    Motion.inv (comm rotZ boostX) = (256, 36) ∧
      classify (Motion.inv (comm rotZ boostX)).1 (Motion.inv (comm rotZ boostX)).2 = .hyperbolic := by
  rw [rotation_boost_loop_eq]; decide

end AlgebraicPhysics.TwoAxes
