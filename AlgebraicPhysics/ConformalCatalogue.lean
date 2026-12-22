import AlgebraicPhysics.ConformalOrder
import AlgebraicPhysics.Spacetime
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation

/-!
# The operations on tessarines + null pair (M0.2)

The catalogue of [the conformal note](docs/conformal.md), Phase 0, on the integer type `Cq` of
[`ConformalOrder.lean`](ConformalOrder.lean): `x = a + b j + u e₊ + v e₋`, Gaussian coefficients, `i` central.
Everything holds on all of `O`, and so on `R`.

## What is proved

* **The three involutions.** `grade`, `rev` and `cliff` are the restrictions of Cl(4,1)'s own grade involution,
  reversion and Clifford conjugation (`toCGA_grade`, `toCGA_rev`, `toCGA_cliff`, in Mathlib's Clifford algebra).
  `grade` keeps products, the other two reverse them (`grade_mul`, `rev_mul`, `cliff_mul`). On the tessarines they
  are `conjI`, `conjJ` and `conjIJ` (`grade_tess`, `rev_tess`, `cliff_tess`). On the null pair, `rev` keeps `n` and
  `n̄`, and the other two negate them and conjugate their coefficients (`grade_ofNull`, `rev_ofNull`,
  `cliff_ofNull`).
* **The adjugate** `adj` keeps `i` and negates `j`, `n`, `n̄`; it is the matrix adjugate (`mat_adj`), reverses
  products (`adj_mul`), and `x · adj x = adj x · x = det x` (`mul_adj`, `adj_mul_self`).
* **The determinant** is `a² − b² − u² + v²`, in null-pair coordinates `a² − b² + 4cd` (`det_ofNull`); it is the
  matrix determinant (`det_mat`) and multiplicative (`det_mul`).
* **The trace is even**, `2a` (`trace_mat`), so the motion class of `x` is read from `(4a², det x)` (`inv_mat`):
  `1 + n` is parabolic, `n` the hole, `1 + j` on the null cone (`null_classes`).
* **No idempotent but `0` and `1`** (`idempotent_iff`), in `O` and so in `R`; the Gaussian matrices have
  `diag(1, 0)` (`idempotent_M`), which is in neither (`idempotent_M_not_O`).
-/

namespace AlgebraicPhysics.ConformalOrder

open Conformal Motion

namespace Cq

/-! ## The operations -/

/-- The grade involution: `i ↦ −i`, `j ↦ j`, `e± ↦ −e±`. -/
def grade (x : Cq) : Cq := ⟨star x.a, star x.b, -star x.u, -star x.v⟩
/-- Reversion: `i ↦ i`, `j ↦ −j`, `e± ↦ e±`. -/
def rev (x : Cq) : Cq := ⟨x.a, -x.b, x.u, x.v⟩
/-- Clifford conjugation: `i ↦ −i`, `j ↦ −j`, `e± ↦ −e±`. -/
def cliff (x : Cq) : Cq := ⟨star x.a, -star x.b, -star x.u, -star x.v⟩
/-- The adjugate: `i ↦ i`, and `j`, `e₊`, `e₋` negated. -/
def adj (x : Cq) : Cq := ⟨x.a, -x.b, -x.u, -x.v⟩
/-- The determinant, `a² − b² − u² + v²`. -/
def det (x : Cq) : GaussianInt := x.a ^ 2 - x.b ^ 2 - x.u ^ 2 + x.v ^ 2
def zero : Cq := ⟨0, 0, 0, 0⟩
/-- A tessarine as an element. -/
def tess (x : Tess) : Cq := ⟨x.u, x.v, 0, 0⟩

/-! ## The involutions on products -/

theorem grade_mul (x y : Cq) : grade (mul x y) = mul (grade x) (grade y) := by
  apply Cq.ext <;> simp only [grade, mul, star_add, star_sub, star_mul'] <;> ring

theorem rev_mul (x y : Cq) : rev (mul x y) = mul (rev y) (rev x) := by
  apply Cq.ext <;> simp only [rev, mul] <;> ring

theorem cliff_eq (x : Cq) : cliff x = rev (grade x) := rfl

theorem cliff_mul (x y : Cq) : cliff (mul x y) = mul (cliff y) (cliff x) := by
  simp only [cliff_eq, grade_mul, rev_mul]

theorem adj_mul (x y : Cq) : adj (mul x y) = mul (adj y) (adj x) := by
  apply Cq.ext <;> simp only [adj, mul] <;> ring

theorem grade_grade (x : Cq) : grade (grade x) = x := by apply Cq.ext <;> simp [grade]
theorem rev_rev (x : Cq) : rev (rev x) = x := by apply Cq.ext <;> simp [rev]
theorem cliff_cliff (x : Cq) : cliff (cliff x) = x := by apply Cq.ext <;> simp [cliff]
theorem adj_adj (x : Cq) : adj (adj x) = x := by apply Cq.ext <;> simp [adj]

/-! ## On the tessarines: the three conjugations -/

theorem tess_mul (x y : Tess) : tess (Tess.mul x y) = mul (tess x) (tess y) := by
  apply Cq.ext <;> simp [tess, Tess.mul, mul]

theorem grade_tess (x : Tess) : grade (tess x) = tess (Spacetime.conjI x) := by
  apply Cq.ext <;> simp [grade, tess, Spacetime.conjI]
theorem rev_tess (x : Tess) : rev (tess x) = tess (Spacetime.conjJ x) := by
  apply Cq.ext <;> simp [rev, tess, Spacetime.conjJ]
theorem cliff_tess (x : Tess) : cliff (tess x) = tess (Spacetime.conjIJ x) := by
  apply Cq.ext <;> simp [cliff, tess, Spacetime.conjIJ, Spacetime.conjI, Spacetime.conjJ]
/-- On the tessarines the adjugate is reversion; they part on the null pair. -/
theorem adj_tess (x : Tess) : adj (tess x) = tess (Spacetime.conjJ x) := by
  apply Cq.ext <;> simp [adj, tess, Spacetime.conjJ]

/-! ## On the null pair -/

theorem grade_ofNull (a b c d : GaussianInt) :
    grade (ofNull a b c d) = ofNull (star a) (star b) (-star c) (-star d) := by
  apply Cq.ext <;> simp only [grade, ofNull, star_add, star_sub] <;> ring
theorem rev_ofNull (a b c d : GaussianInt) : rev (ofNull a b c d) = ofNull a (-b) c d := rfl
theorem cliff_ofNull (a b c d : GaussianInt) :
    cliff (ofNull a b c d) = ofNull (star a) (-star b) (-star c) (-star d) := by
  rw [cliff_eq, grade_ofNull, rev_ofNull]
theorem adj_ofNull (a b c d : GaussianInt) : adj (ofNull a b c d) = ofNull a (-b) (-c) (-d) := by
  apply Cq.ext <;> simp only [adj, ofNull] <;> ring

/-! ## Adjugate and determinant -/

theorem mul_adj (x : Cq) : mul x (adj x) = ⟨det x, 0, 0, 0⟩ := by
  apply Cq.ext <;> simp only [mul, adj, det] <;> ring
theorem adj_mul_self (x : Cq) : mul (adj x) x = ⟨det x, 0, 0, 0⟩ := by
  apply Cq.ext <;> simp only [mul, adj, det] <;> ring

theorem det_mul (x y : Cq) : det (mul x y) = det x * det y := by
  simp only [det, mul]; ring

/-- **The tessarine norm plus the null pair's product.** -/
theorem det_ofNull (a b c d : GaussianInt) : det (ofNull a b c d) = a ^ 2 - b ^ 2 + 4 * c * d := by
  simp only [det, ofNull]; ring

theorem det_mat (x : Cq) : (mat x).det = det x := by
  rw [Matrix.det_fin_two]; simp [mat, det]; ring

theorem mat_adj (x : Cq) : mat (adj x) = (mat x).adjugate := by
  rw [Matrix.adjugate_fin_two]
  refine Matrix.ext fun i k => ?_
  fin_cases i <;> fin_cases k <;> simp [mat, adj] <;> ring

/-! ## The trace and the motion class -/

/-- **Every trace is even.** -/
theorem trace_mat (x : Cq) : (mat x).trace = 2 * x.a := by
  rw [Matrix.trace_fin_two]; simp [mat]; ring

theorem inv_mat (x : Cq) : inv (mat x) = (4 * x.a ^ 2, det x) := by
  refine Prod.ext ?_ ?_
  · rw [inv_fst, trace_mat]; ring
  · rw [inv_snd, det_mat]

/-- `1 + n` is parabolic, `n` is the hole, `1 + j` is on the null cone. -/
theorem null_classes :
    classify (inv (mat (ofNull 1 0 1 0))).1 (inv (mat (ofNull 1 0 1 0))).2 = .parabolic ∧
    classify (inv (mat (ofNull 0 0 1 0))).1 (inv (mat (ofNull 0 0 1 0))).2 = .hole ∧
    classify (inv (mat (ofNull 1 1 0 0))).1 (inv (mat (ofNull 1 1 0 0))).2 = .nullCone := by
  simp only [inv_mat]; decide

/-! ## Idempotents -/

/-- No Gaussian integer is a half. -/
theorem two_mul_ne_one (z : GaussianInt) : 2 * z - 1 ≠ 0 := by
  intro h
  have := congrArg Zsqrtd.re h
  simp [Zsqrtd.re_mul] at this
  omega

/-- **The only idempotents are `0` and `1`**: a nontrivial one would have trace `1`, and every trace is even. -/
theorem idempotent_iff (x : Cq) : mul x x = x ↔ x = zero ∨ x = one := by
  constructor
  · intro h
    have ha := congrArg Cq.a h
    have hb := congrArg Cq.b h
    have hu := congrArg Cq.u h
    have hv := congrArg Cq.v h
    simp only [mul] at ha hb hu hv
    have b0 : x.b = 0 := (mul_eq_zero.1 (show (2 * x.a - 1) * x.b = 0 by linear_combination hb)).resolve_left
      (two_mul_ne_one _)
    have u0 : x.u = 0 := (mul_eq_zero.1 (show (2 * x.a - 1) * x.u = 0 by linear_combination hu)).resolve_left
      (two_mul_ne_one _)
    have v0 : x.v = 0 := (mul_eq_zero.1 (show (2 * x.a - 1) * x.v = 0 by linear_combination hv)).resolve_left
      (two_mul_ne_one _)
    rw [b0, u0, v0] at ha
    rcases mul_eq_zero.1 (show x.a * (x.a - 1) = 0 by linear_combination ha) with h0 | h1
    · exact Or.inl (Cq.ext h0 b0 u0 v0)
    · exact Or.inr (Cq.ext (sub_eq_zero.1 h1) b0 u0 v0)
  · rintro (rfl | rfl) <;> decide

end Cq

/-- The Gaussian matrices do have one. -/
theorem idempotent_M : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) GaussianInt) * !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
  refine Matrix.ext fun i k => ?_
  fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem idempotent_M_not_O : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) GaussianInt) ∉ O := by
  rintro ⟨⟨t, ht⟩, -⟩
  apply Cq.two_mul_ne_one t
  simp at ht
  linear_combination -ht

/-! ## They are Cl(4,1)'s own involutions -/

section Model

open CliffordAlgebra

theorem toCGA_grade (x : Cq) : toCGA model (Cq.grade x) = involute (toCGA model x) := by
  simp only [toCGA, Cq.grade, CGA.I5, CGA.E, model, gen, map_add, map_zsmul, map_mul, map_one, involute_ι,
    Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_neg, Zsqrtd.im_neg, neg_mul, mul_neg, neg_neg, smul_neg, neg_smul]

theorem toCGA_rev (x : Cq) : toCGA model (Cq.rev x) = reverse (toCGA model x) := by
  have h1 : reverse model.e1 = model.e1 := reverse_ι _
  have h2 : reverse model.e2 = model.e2 := reverse_ι _
  have h3 : reverse model.e3 = model.e3 := reverse_ι _
  have hp : reverse model.ep = model.ep := reverse_ι _
  have hm : reverse model.em = model.em := reverse_ι _
  simp only [toCGA, Cq.rev, CGA.I5, CGA.E, map_add, map_zsmul, reverse.map_mul, reverse.map_one, h1, h2, h3, hp, hm,
    Zsqrtd.re_neg, Zsqrtd.im_neg]
  cga_sort
  module

theorem toCGA_cliff (x : Cq) : toCGA model (Cq.cliff x) = reverse (involute (toCGA model x)) := by
  rw [Cq.cliff_eq, toCGA_rev, toCGA_grade]

end Model

end AlgebraicPhysics.ConformalOrder
