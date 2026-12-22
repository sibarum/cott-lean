import AlgebraicPhysics.Conformal

/-!
# The integer forms of tessarines + null pair (M0.1)

The 8-dimensional piece of [`Conformal.lean`](Conformal.lean), `1, j, e₊, e₋` over the Gaussian integers with the
central `i`, as its own type `Cq` (complex coquaternions with integer coordinates). The plan is in
[the conformal note](docs/conformal.md), Section 7 and Phase 0.

## What is proved

* **Into Cl(4,1).** `toCGA` sends `Cq` into any ring with Cl(4,1)'s relations, `i ↦ I₅`, `j ↦ e₊e₋`, `e₊ ↦ e₊`,
  `e₋ ↦ e₋`, and turns `Cq.mul` into the geometric product (`toCGA_mul`, `toCGA_add`, `toCGA_one`). So `Cq.mul` is
  the algebra's product, not a new one.
* **The matrix model.** `mat x = [a + b, u − v; u + v, a − b]` is additive, multiplicative and injective
  (`mat_add`, `mat_mul`, `mat_one`, `mat_injective`). Its image is exactly `O`: Gaussian matrices whose diagonal
  entries agree mod 2 and whose off-diagonal entries agree mod 2 (`range_mat`).
* **The null-pair coordinates.** `ofNull a b c d = a + b j + c n + d n̄` has matrix `[a + b, −2d; 2c, a − b]`
  (`mat_ofNull`); its values are exactly the `x` with `u + v` even (`range_ofNull`), they are closed under the
  product (`inR_mul`), and their matrices are exactly `R`: diagonal entries agree mod 2, off-diagonal entries
  even (`mat_inR_iff`, `range_mat_R`). `ofNull` matches `Conformal`'s `n`, `n̄` (`toCGA_ofNull`).
* **The nesting** `2M ⊂ R ⊂ O ⊂ M` (`two_mul_mem_R`, `R_subset_O`).
-/

namespace AlgebraicPhysics.ConformalOrder

open Conformal

/-- `a + b j + u e₊ + v e₋`, with `a, b, u, v` Gaussian integers and the Gaussian `i` central. -/
@[ext]
structure Cq where
  a : GaussianInt
  b : GaussianInt
  u : GaussianInt
  v : GaussianInt
  deriving DecidableEq

namespace Cq

/-- The product, from `j² = e₊² = 1`, `e₋² = −1`, `e₊e₋ = j = −e₋e₊`, `j e₊ = −e₋`, `e₊ j = e₋`,
`j e₋ = −e₊`, `e₋ j = e₊`. -/
def mul (x y : Cq) : Cq :=
  ⟨x.a * y.a + x.b * y.b + x.u * y.u - x.v * y.v,
   x.a * y.b + x.b * y.a + x.u * y.v - x.v * y.u,
   x.a * y.u + x.u * y.a - x.b * y.v + x.v * y.b,
   x.a * y.v + x.v * y.a - x.b * y.u + x.u * y.b⟩

def add (x y : Cq) : Cq := ⟨x.a + y.a, x.b + y.b, x.u + y.u, x.v + y.v⟩

def one : Cq := ⟨1, 0, 0, 0⟩

end Cq

/-! ## Into any ring with Cl(4,1)'s relations -/

section CGA

variable {A : Type*} [Ring A] (G : CGA A)

/-- `a + b j + u e₊ + v e₋` with each Gaussian coefficient `re + im·I₅`. -/
def toCGA (x : Cq) : A :=
  x.a.re • (1 : A) + x.a.im • G.I5 + x.b.re • G.E + x.b.im • (G.I5 * G.E) +
    x.u.re • G.ep + x.u.im • (G.I5 * G.ep) + x.v.re • G.em + x.v.im • (G.I5 * G.em)

theorem toCGA_one : toCGA G Cq.one = 1 := by simp [toCGA, Cq.one]

theorem toCGA_add (x y : Cq) : toCGA G (Cq.add x y) = toCGA G x + toCGA G y := by
  simp only [toCGA, Cq.add, Zsqrtd.re_add, Zsqrtd.im_add, add_smul]; abel

/-- **`Cq.mul` is the geometric product.** -/
theorem toCGA_mul (x y : Cq) : toCGA G (Cq.mul x y) = toCGA G x * toCGA G y := by
  simp only [toCGA, Cq.mul, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul,
    Zsqrtd.im_mul, CGA.I5, CGA.E]
  cga_sort
  module

end CGA

/-! ## The matrix model -/

/-- `[a + b, u − v; u + v, a − b]`: `j = diag(1, −1)`, `e₊ = [0 1; 1 0]`, `e₋ = [0 −1; 1 0]`. -/
def mat (x : Cq) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  !![x.a + x.b, x.u - x.v; x.u + x.v, x.a - x.b]

theorem mat_one : mat Cq.one = 1 := by
  refine Matrix.ext fun i k => ?_; fin_cases i <;> fin_cases k <;> simp [mat, Cq.one]

theorem mat_add (x y : Cq) : mat (Cq.add x y) = mat x + mat y := by
  refine Matrix.ext fun i k => ?_; fin_cases i <;> fin_cases k <;> simp [mat, Cq.add] <;> ring

theorem mat_mul (x y : Cq) : mat (Cq.mul x y) = mat x * mat y := by
  refine Matrix.ext fun i k => ?_; fin_cases i <;> fin_cases k <;> simp [mat, Cq.mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem two_cancel {z w : GaussianInt} (h : 2 * z = 2 * w) : z = w :=
  mul_left_cancel₀ two_ne_zero h

theorem mat_injective : Function.Injective mat := by
  intro x y h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp only [mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at h00 h01 h10 h11
  apply Cq.ext
  · exact two_cancel (by linear_combination h00 + h11)
  · exact two_cancel (by linear_combination h00 - h11)
  · exact two_cancel (by linear_combination h01 + h10)
  · exact two_cancel (by linear_combination h10 - h01)

/-- `O`: diagonal entries agree mod 2, off-diagonal entries agree mod 2. -/
def O : Set (Matrix (Fin 2) (Fin 2) GaussianInt) :=
  {M | 2 ∣ M 0 0 - M 1 1 ∧ 2 ∣ M 1 0 - M 0 1}

/-- `R`: diagonal entries agree mod 2, off-diagonal entries even. -/
def R : Set (Matrix (Fin 2) (Fin 2) GaussianInt) :=
  {M | 2 ∣ M 0 0 - M 1 1 ∧ 2 ∣ M 0 1 ∧ 2 ∣ M 1 0}

/-- **The image of the basis coordinates is `O`.** -/
theorem range_mat : Set.range mat = O := by
  ext M
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨x.b, ?_⟩, ⟨x.v, ?_⟩⟩ <;> simp [mat] <;> ring
  · rintro ⟨⟨t, ht⟩, ⟨w, hw⟩⟩
    refine ⟨⟨M 1 1 + t, t, M 0 1 + w, w⟩, ?_⟩
    refine Matrix.ext fun i k => ?_; fin_cases i <;> fin_cases k <;> simp [mat]
    · linear_combination -ht
    · linear_combination -hw

/-! ## The null-pair coordinates -/

/-- `a + b j + c n + d n̄`, with `n = e₋ + e₊` and `n̄ = e₋ − e₊`. -/
def ofNull (a b c d : GaussianInt) : Cq := ⟨a, b, c - d, c + d⟩

theorem toCGA_ofNull {A : Type*} [Ring A] (G : CGA A) (a b c d : GaussianInt) :
    toCGA G (ofNull a b c d) =
      toCGA G ⟨a, b, 0, 0⟩ + (c.re • G.n + c.im • (G.I5 * G.n)) + (d.re • G.nb + d.im • (G.I5 * G.nb)) := by
  simp only [toCGA, ofNull, CGA.n, CGA.nb, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_sub, Zsqrtd.im_sub,
    Zsqrtd.re_zero, Zsqrtd.im_zero, zero_smul, add_zero, mul_add, mul_sub, sub_smul, add_smul, smul_add, smul_sub]
  abel

theorem mat_ofNull (a b c d : GaussianInt) : mat (ofNull a b c d) = !![a + b, -2 * d; 2 * c, a - b] := by
  refine Matrix.ext fun i k => ?_; fin_cases i <;> fin_cases k <;> simp [mat, ofNull] <;> ring

/-- The null-pair values: `u + v` even. -/
def inR (x : Cq) : Prop := 2 ∣ x.u + x.v

theorem range_ofNull : {x | ∃ a b c d, ofNull a b c d = x} = {x | inR x} := by
  ext x
  constructor
  · rintro ⟨a, b, c, d, rfl⟩
    exact ⟨c, by simp [ofNull]; ring⟩
  · rintro ⟨c, hc⟩
    refine ⟨x.a, x.b, c, c - x.u, ?_⟩
    apply Cq.ext <;> simp [ofNull]
    linear_combination -hc

/-- **The null-pair values are closed under the product.** -/
theorem inR_mul {x y : Cq} (hx : inR x) (hy : inR y) : inR (Cq.mul x y) := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hy
  refine ⟨x.a * t + y.a * s - x.b * t + y.b * s, ?_⟩
  simp only [Cq.mul]
  linear_combination x.a * ht + y.a * hs - x.b * ht + y.b * hs

theorem mat_inR_iff (x : Cq) : mat x ∈ R ↔ inR x := by
  simp only [R, mat, inR, Set.mem_ofPred_eq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨-, -, h⟩; exact h
  · intro h
    refine ⟨⟨x.b, by ring⟩, ?_, h⟩
    obtain ⟨c, hc⟩ := h
    exact ⟨c - x.v, by linear_combination hc⟩

/-- **The null-pair values' matrices are exactly `R`.** -/
theorem range_mat_R : mat '' {x | inR x} = R := by
  ext M
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (mat_inR_iff x).2 hx
  · intro hM
    have hO : M ∈ O := ⟨hM.1, by
      obtain ⟨p, hp⟩ := hM.2.1; obtain ⟨q, hq⟩ := hM.2.2; exact ⟨q - p, by rw [hp, hq]; ring⟩⟩
    rw [← range_mat] at hO
    obtain ⟨x, rfl⟩ := hO
    exact ⟨x, (mat_inR_iff x).1 hM, rfl⟩

/-! ## The nesting `2M ⊂ R ⊂ O ⊂ M` -/

theorem R_subset_O : R ⊆ O := by
  rintro M ⟨h, ⟨p, hp⟩, ⟨q, hq⟩⟩
  exact ⟨h, ⟨q - p, by rw [hp, hq]; ring⟩⟩

theorem two_mul_mem_R (M : Matrix (Fin 2) (Fin 2) GaussianInt) : (2 : GaussianInt) • M ∈ R :=
  ⟨⟨M 0 0 - M 1 1, by simp; ring⟩, ⟨M 0 1, by simp⟩, ⟨M 1 0, by simp⟩⟩

end AlgebraicPhysics.ConformalOrder
