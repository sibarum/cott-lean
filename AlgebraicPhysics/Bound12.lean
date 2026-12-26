import AlgebraicPhysics.Index2D

/-!
# Absolute values in `ℤ[ζ₁₂]`, bounded in whole numbers

`bd z` is a natural number with `140·10⁶·|z| ≤ bd z` (`bd_spec`): `√3` is taken as `1.732051` with its error kept
(`lin3`), and the absolute value is bounded by the octagon around the circle (`oct`), at most 8.3 % too large.
-/

open Module ComplexConjugate

namespace AlgebraicPhysics.Gap4D

open Charge12 Lattice12 Index2D

/-! ## Absolute values in `ℤ[ζ₁₂]`, in whole numbers -/

/-- `70·|x + iy|` is at most this: the octagon around the circle. -/
def oct (x y : ℕ) : ℕ := bif Nat.ble x y then 70 * y + 29 * x else 70 * x + 29 * y

theorem oct_spec {x y : ℝ} {m n : ℕ} (hx : |x| ≤ m) (hy : |y| ≤ n) : 70 * Real.sqrt (x ^ 2 + y ^ 2) ≤ oct m n := by
  have hx2 : x ^ 2 ≤ (m : ℝ) ^ 2 := by rw [← sq_abs]; gcongr
  have hy2 : y ^ 2 ≤ (n : ℝ) ^ 2 := by rw [← sq_abs]; gcongr
  have main : ∀ a b : ℝ, 0 ≤ a → a ≤ b → 70 * Real.sqrt (a ^ 2 + b ^ 2) ≤ 70 * b + 29 * a := fun a b ha hab => by
    have : Real.sqrt (a ^ 2 + b ^ 2) ≤ b + 29 / 70 * a := by
      apply Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    linarith
  have mono : Real.sqrt (x ^ 2 + y ^ 2) ≤ Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
  unfold oct
  cases h : Nat.ble m n
  · have hnm : (n : ℝ) ≤ m := by
      have : ¬ m ≤ n := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; cases h
      exact_mod_cast (not_le.1 this).le
    have := main n m (by positivity) hnm
    rw [add_comm ((n : ℝ) ^ 2)] at this
    simp only [cond_false]; push_cast; linarith
  · have := main m n (by positivity) (by exact_mod_cast Nat.le_of_ble_eq_true h)
    simp only [cond_true]; push_cast; linarith

/-- `p + q√3`, scaled by `10⁶`, is at most this in absolute value. -/
def lin3 (p q : ℤ) : ℕ := (1000000 * p + 1732051 * q).natAbs + q.natAbs

theorem lin3_spec (p q : ℤ) : |1000000 * ((p : ℝ) + q * Real.sqrt 3)| ≤ lin3 p q := by
  have h1 : (1732050 : ℝ) ≤ 1000000 * Real.sqrt 3 := by
    have : (1.73205 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have h2 : 1000000 * Real.sqrt 3 ≤ (1732051 : ℝ) := by
    have : Real.sqrt 3 ≤ (1.732051 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  have e : 1000000 * ((p : ℝ) + q * Real.sqrt 3) =
      (1000000 * p + 1732051 * q) + q * (1000000 * Real.sqrt 3 - 1732051) := by ring
  have h3 : |(q : ℝ) * (1000000 * Real.sqrt 3 - 1732051)| ≤ |(q : ℝ)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [e, lin3]
  push_cast [Nat.cast_natAbs]
  exact (abs_add_le _ _).trans (by linarith)

/-- `140·10⁶·|z|` is at most this. -/
def bd (z : Z12) : ℕ := oct (lin3 (2 * z.a.re - z.b.re) (-z.b.im)) (lin3 (2 * z.a.im - z.b.im) z.b.re)

theorem bd_spec (z : Z12) : 140000000 * ‖emb z‖ ≤ bd z := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h := oct_spec (lin3_spec (2 * z.a.re - z.b.re) (-z.b.im)) (lin3_spec (2 * z.a.im - z.b.im) z.b.re)
  refine le_trans (le_of_eq ?_) h
  have hre : (emb z).re = (1 : ℝ) / 2 * ((2 * z.a.re - z.b.re : ℤ) + (-z.b.im : ℤ) * Real.sqrt 3) := by
    have := emb_re z; push_cast at this ⊢; linarith
  have him : (emb z).im = (1 : ℝ) / 2 * ((2 * z.a.im - z.b.im : ℤ) + (z.b.re : ℤ) * Real.sqrt 3) := by
    simp [emb_apply, ωc]; ring
  rw [Complex.norm_def, Complex.normSq_apply, hre, him]
  rw [show ∀ a b : ℝ, (1 / 2 * a) * (1 / 2 * a) + (1 / 2 * b) * (1 / 2 * b) =
    (1 / 2000000) ^ 2 * ((1000000 * a) ^ 2 + (1000000 * b) ^ 2) from fun a b => by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  ring


end AlgebraicPhysics.Gap4D
