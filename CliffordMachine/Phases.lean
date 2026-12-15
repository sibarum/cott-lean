import CliffordMachine.States

/-!
# Phases: CZ as an Ising coupling, and where T leaves the lattice

**CZ is the Ising coupling** run for a quarter turn: `CZ = exp(iπ/4 · (1 − Z_a − Z_b + Z_a Z_b))`
(`cz_ising`), for every `n`. The phase of a link is `π · b_a · b_b` with `b = (1 − cos θ)/2` (`link_phase`),
the same expression with `cos θ` in the place of `Z`.

**The quarter-turn lattice.** A Clifford gate sends a signed Pauli string to a signed Pauli string. That needs
no theorem of its own: it is the type of `Row.act`, and `decodeC_act` says the type is right. `T` has no such
rule. It sends `X` to `(X + Y)/√2` (`t_conj_x`), and no Pauli string with any phase `i^k` has that matrix
(`t_not_pauli`), because every entry of a Pauli matrix is a Gaussian integer and `1/√2` is not.
-/

namespace CliffordMachine

open Finset Matrix Complex

variable {n : ℕ}

/-! ## CZ as an Ising coupling -/

/-- `Z_a` is diagonal, `+1` on bit `0` and `−1` on bit `1`. -/
theorem zRow_mat (a : Fin n) :
    (zRow a 0).mat = Matrix.diagonal fun e : Fin n → ZMod 2 => if e a = 0 then (1 : ℂ) else -1 := by
  ext1 c b
  simp only [Row.mat, decodeC, decode, Matrix.map_apply, tensor_apply, zRow, Row.toPauli,
    map_zero, iu_zero, one_smul]
  by_cases h : c = b
  · subst h
    rw [Matrix.diagonal_apply_eq, prod_split1 a, Pi.single_eq_same, prod_eq_one, mul_one,
      (by decide : ∀ b : ZMod 2, σ (0, 1) b b = if b = 0 then 1 else -1) (c a)]
    · split_ifs <;> simp
    · intro j hj
      rw [Pi.single_eq_of_ne (ne_of_mem_erase hj)]
      exact (by decide : ∀ b : ZMod 2, σ 0 b b = 1) _
  · rw [Matrix.diagonal_apply_ne _ h]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    rw [prod_eq_zero (mem_univ j), map_zero]
    by_cases hi : j = a
    · subst hi; rw [Pi.single_eq_same]; 
      rw [(by decide : σ (0, 1) = Matrix.diagonal fun b => if b = 0 then 1 else -1)]
      exact Matrix.diagonal_apply_ne _ hj
    · rw [Pi.single_eq_of_ne hi]; 
      rw [show σ 0 = 1 from σ_I]
      exact Matrix.one_apply_ne hj

/-- **CZ as Ising coupling.** -/
theorem cz_ising (a b : Fin n) (h : a ≠ b) :
    (Gate.CZ a b h).matC = NormedSpace.exp ((I * (Real.pi / 4 : ℝ)) •
      (1 - (zRow a 0).mat - (zRow b 0).mat + (zRow a 0).mat * (zRow b 0).mat)) := by
  rw [zRow_mat, zRow_mat, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one, Matrix.diagonal_sub,
    Matrix.diagonal_sub, Matrix.diagonal_add, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  simp only [Gate.matC, Gate.mat, Gate.scale, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, inv_one, one_smul]
  rw [Matrix.diagonal_map (map_zero _)]
  congr 1
  funext e
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hbit : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hbit (e a) with ha | ha <;> rcases hbit (e b) with hb | hb <;> rw [ha, hb]
  · norm_num
  · norm_num
  · norm_num
  · have : I * ((Real.pi / 4 : ℝ) : ℂ) * (1 - -1 - -1 + -1 * -1) = Real.pi * I := by push_cast; ring
    simp only [one_ne_zero, if_false]
    rw [this, Complex.exp_pi_mul_I]
    rw [mul_one, show iu (dbl 1) = -1 from rfl, map_neg, map_one]

/-- A core's phase read as a bit. -/
noncomputable def bitOf (θ : ℝ) : ℝ := (1 - Real.cos θ) / 2

/-- The link kernel's phase is the Ising exponent with `cos θ` for `Z`. -/
theorem link_phase (θ φ : ℝ) : Real.pi * bitOf θ * bitOf φ =
    Real.pi / 4 * (1 - Real.cos θ - Real.cos φ + Real.cos θ * Real.cos φ) := by
  simp only [bitOf]; ring

/-! ## T -/

/-- The phase of `T`, an eighth turn. -/
noncomputable def eighth : ℂ := Complex.exp (Real.pi / 4 * I)

theorem eighth_eq : eighth = (Real.sqrt 2 / 2 : ℝ) + (Real.sqrt 2 / 2 : ℝ) * I := by
  rw [eighth, Complex.exp_mul_I, show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- `T` on qubit `a`: `diag(1, e^(iπ/4))`. -/
noncomputable def tMat (a : Fin n) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.diagonal fun e => if e a = 0 then 1 else eighth

/-- `Y_a`. -/
def yRow (a : Fin n) : Row n := ⟨Pi.single a (1, 1), 0⟩

/-- `T X T† = (X + Y)/√2`. -/
theorem t_conj_x (a : Fin n) :
    tMat a * (xRow a).mat * (tMat a)ᴴ = ((Real.sqrt 2 : ℂ))⁻¹ • ((xRow a).mat + (yRow a).mat) := by
  have hs : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  have hinv : (Real.sqrt 2 : ℂ)⁻¹ = Real.sqrt 2 / 2 := by field_simp; rw [sq, hs]
  ext1 c b
  rw [tMat, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.smul_apply, Matrix.add_apply, Row.mat, decodeC, decode, Matrix.map_apply, tensor_apply,
    xRow, yRow, Row.toPauli, map_zero, iu_zero, one_smul, smul_eq_mul]
  rw [prod_split1 a, prod_split1 a (fun j => σ ((Pi.single a (1, 1) : Bits n) j) (c j) (b j)),
    Pi.single_eq_same, Pi.single_eq_same]
  have hr : ∏ j ∈ univ.erase a, σ ((Pi.single a (1, 1) : Bits n) j) (c j) (b j)
      = ∏ j ∈ univ.erase a, σ ((Pi.single a (1, 0) : Bits n) j) (c j) (b j) := prod_congr rfl fun j hj => by
    rw [Pi.single_eq_of_ne (ne_of_mem_erase hj), Pi.single_eq_of_ne (ne_of_mem_erase hj)]
  rw [hr, map_mul, map_mul, σ_X, σ_Y, hinv]
  simp only [Matrix.of_apply, Pi.star_apply]
  have hbit : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hbit (c a) with hc | hc <;> rcases hbit (b a) with hb | hb <;> rw [hc, hb] <;>
    simp [eighth_eq, GaussianInt.toComplex_def'] <;> ring

/-- **T has no row rule**: `T X T†` is not a Pauli string with any phase `i^k`. -/
theorem t_not_pauli (a : Fin n) : ¬ ∃ P : Pauli n, decodeC P = tMat a * (xRow a).mat * (tMat a)ᴴ := by
  rintro ⟨P, hP⟩
  -- the entry from `|0…0⟩` to `|0…1…0⟩` is `e^(iπ/4)`
  have h := congrFun (congrFun hP (Pi.single a 1)) 0
  rw [tMat, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  have hx : (xRow a).mat (Pi.single a 1) (0 : Fin n → ZMod 2) = 1 := by
    simp only [Row.mat, decodeC, decode, Matrix.map_apply, tensor_apply, xRow, Row.toPauli,
      map_zero, iu_zero, one_smul]
    rw [prod_eq_one, map_one]
    intro j _
    by_cases hj : j = a
    · subst hj; rw [Pi.single_eq_same, Pi.single_eq_same]; exact (by decide : σ (1, 0) 1 0 = 1)
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]; exact (by decide : σ 0 0 0 = 1)
  rw [hx] at h
  simp only [Pi.single_eq_same, one_ne_zero, if_false, Pi.star_apply, Pi.zero_apply, if_true, star_one,
    mul_one, decodeC, Matrix.map_apply] at h
  -- its real part would be an integer with square `1/2`
  have hre := congrArg Complex.re h
  rw [eighth_eq, ← GaussianInt.intCast_re] at hre
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
    mul_zero, zero_mul, sub_zero, add_zero] at hre
  have h2 : ((2 * ((decode P (Pi.single a 1) 0).re * (decode P (Pi.single a 1) 0).re) : ℤ) : ℝ) = (1 : ℤ) := by
    push_cast
    rw [hre]
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    linarith
  have h3 := Int.cast_injective h2
  omega

end CliffordMachine
