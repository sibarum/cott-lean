import AlgebraicPhysics.Clifford

/-!
# Lorentz covariance of the gammas

`Clifford.lean` built `γ^μ` from tessarine operations and left one thing open: that a transformation of
spinors moves the gammas as Stage 3 moves events. Here it is proved, for every matrix `A` with Gaussian
entries.

## The inverse, kept exact

A spinor transformation is `S = A ⋆` (`dact A`, from `Dirac.lean`). Its inverse would need a division,
so its place is taken by `S̃ = adj A ⋆`, as in Stage 2: `S·S̃` multiplies every spinor by the tessarine
`det A` read as `a + c·k` (`dact_adj`), which is `S⁻¹` up to that scale.

## What is proved

* `slashM_event`: the Dirac operator is an event turned by `E`, `Σ p_μ Γ_μ = H(p)·E` with
  `H(p) = [p₀ + p₃, p₁ − i·p₂; p₁ + i·p₂, p₀ − p₃]`, Stage 3's event for `p`. So `p̸` reads the
  4-momentum as an event.
* `covariance`: for every `A` and every matrix `H`,
  `S ∘ (H·E)-gamma ∘ S̃ = (A·H·A†·E)-gamma`. The gamma of `H` is carried to the gamma of `A·H·A†`.
* `slash_covariant`: **`S·p̸·S̃ = q̸` whenever `A·H(p)·A† = H(q)`**, which is Stage 3's action of `A` on
  events. So the gammas transform as a 4-vector, `S γ^μ S⁻¹ = Λ^μ_ν γ^ν`, with `Λ` the Lorentz map of
  `A` carrying the scale `|det A|²`.
* `rotation_covariant`, `boost_covariant`: for the quarter turn `1 + k` and the boost `2 + j` of
  Stage 3, `p̸` goes to the slash of `2·(p₀, p₂, −p₁, p₃)` and of
  `(5p₀ + 4p₃, 3p₁, 3p₂, 4p₀ + 5p₃)`.
* `dirac_frame`: **the Dirac equation holds in every frame**. If `p̸ψ = mψ` and `A`, with an integer
  determinant `d`, carries the event of `p` to that of `q`, then `q̸(Sψ) = (d·m)(Sψ)`. The mass carries the
  scale `d`, as `q` does, so `q·q = (d·m)²`.
* `moving_particle`: the particle at rest `(1, −j)` boosted by `2 + j` solves the Dirac equation with
  energy 5, momentum 4 along `Z` and mass 3, all integers, since `5² − 4² = 3²`.
-/

open Matrix

namespace AlgebraicPhysics.Covariance

open Motion Spinor TwoAxes Spacetime Dirac Clifford

/-! ## Matrix facts -/

theorem conjM_mul (A B : M2) : conjM (A * B) = conjM A * conjM B := by
  refine Matrix.ext fun a b => ?_
  simp [conjM, Matrix.mul_apply, Fin.sum_univ_two, star_add, star_mul']

theorem conjM_conjM (A : M2) : conjM (conjM A) = A := by
  refine Matrix.ext fun a b => ?_
  simp [conjM]

theorem adj_adj (A : M2) : adj (adj A) = A := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [adj]

/-- `E·conj(adj A) = A†·E`. -/
theorem E_conj_adj (A : M2) : E * conjM (adj A) = Aᴴ * E := by
  rw [E_conj, adj_adj]

/-! ## The exact inverse -/

theorem dact_mul (A B : M2) (ψ : DSpinor) : dact A (dact B ψ) = dact (A * B) ψ := by
  apply halves_inj
  · rw [dact_left, dact_left, dact_left, mulVec_mulVec]
  · rw [dact_right, dact_right, dact_right, mulVec_mulVec, conjM_mul]

/-- `S·S̃` multiplies by the tessarine `det A`, read as `a + c·k`. -/
theorem dact_adj (A : M2) (ψ : DSpinor) :
    dact A (dact (adj A) ψ) = smul (ofK (A 0 0 * A 1 1 - A 0 1 * A 1 0)) ψ := by
  rw [dact_mul, mul_adj]
  apply halves_inj
  · rw [dact_left, smul_left, plus_ofK, smul_mulVec, one_mulVec]
  · rw [dact_right, smul_right, minus_ofK]
    funext a
    fin_cases a <;> simp [conjM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ## Covariance -/

/-- **The gamma of `H` is carried to the gamma of `A·H·A†`.** -/
theorem covariance (A H : M2) (ψ : DSpinor) :
    dact A (gammaM (H * E) (dact (adj A) ψ)) = gammaM (A * H * Aᴴ * E) ψ := by
  have key : A * (H * E) * conjM (adj A) = A * H * Aᴴ * E := by
    rw [Matrix.mul_assoc A, Matrix.mul_assoc H, E_conj_adj]; simp only [Matrix.mul_assoc]
  apply halves_inj
  · rw [dact_left, gammaM_left, dact_right, gammaM_left, mulVec_mulVec, mulVec_mulVec, ← key,
      Matrix.mul_assoc]
  · rw [dact_right, gammaM_right, dact_left, gammaM_right, mulVec_neg, mulVec_mulVec, mulVec_mulVec, ← key]
    simp only [conjM_mul, conjM_conjM, Matrix.mul_assoc]

/-- The Dirac operator reads the 4-momentum as an event: `Σ p_μ Γ_μ = H(p)·E`. -/
theorem slashM_event (p : Fin 4 → ℤ) : slashM p = event (p 0) (p 1) (p 2) (p 3) * E := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> apply Zsqrtd.ext <;>
    simp [slashM, event, E, Γ, gi, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- **`S·p̸·S̃ = q̸`** whenever `A` carries the event of `p` to the event of `q`. -/
theorem slash_covariant (A : M2) (p q : Fin 4 → ℤ)
    (h : A * event (p 0) (p 1) (p 2) (p 3) * Aᴴ = event (q 0) (q 1) (q 2) (q 3)) (ψ : DSpinor) :
    dact A (slash p (dact (adj A) ψ)) = slash q ψ := by
  rw [slash, slash, slashM_event, covariance, h, ← slashM_event]

/-- The quarter turn `1 + k` turns `p̸` into the slash of `2·(p₀, p₂, −p₁, p₃)`. -/
theorem rotation_covariant (p : Fin 4 → ℤ) (ψ : DSpinor) :
    dact rotZ (slash p (dact (adj rotZ) ψ)) = slash ![2 * p 0, 2 * p 2, -2 * p 1, 2 * p 3] ψ := by
  apply slash_covariant
  rw [rotZ_event]; simp

/-- The boost `2 + j` turns `p̸` into the slash of `(5p₀ + 4p₃, 3p₁, 3p₂, 4p₀ + 5p₃)`. -/
theorem boost_covariant (p : Fin 4 → ℤ) (ψ : DSpinor) :
    dact boostZ (slash p (dact (adj boostZ) ψ)) =
      slash ![5 * p 0 + 4 * p 3, 3 * p 1, 3 * p 2, 4 * p 0 + 5 * p 3] ψ := by
  apply slash_covariant
  rw [boostZ_event]; simp

/-! ## The Dirac equation in every frame -/

theorem adj_mul (A : M2) : adj A * A = (A 0 0 * A 1 1 - A 0 1 * A 1 0) • (1 : M2) := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [adj, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- An integer scalar matrix acts as that integer. -/
theorem dact_intScalar (d : ℤ) (ψ : DSpinor) : dact ((d : GaussianInt) • (1 : M2)) ψ = zsmul d ψ := by
  apply halves_inj
  · rw [dact_left, left_zsmul, smul_mulVec, one_mulVec]
  · rw [dact_right, right_zsmul]
    have : conjM ((d : GaussianInt) • (1 : M2)) = (d : GaussianInt) • (1 : M2) := by
      refine Matrix.ext fun a b => ?_
      fin_cases a <;> fin_cases b <;> simp [conjM]
    rw [this, smul_mulVec, one_mulVec]

theorem dact_zsmul (A : M2) (m : ℤ) (ψ : DSpinor) : dact A (zsmul m ψ) = zsmul m (dact A ψ) := by
  apply halves_inj
  · rw [dact_left, left_zsmul, left_zsmul, dact_left, mulVec_smul]
  · rw [dact_right, right_zsmul, right_zsmul, dact_right, mulVec_smul]

/-- **The Dirac equation holds in every frame.** If `p̸ψ = mψ`, and `A` carries the event of `p` to the
event of `q` with an integer determinant `d`, then `q̸(Sψ) = (d·m)(Sψ)`: the transformed spinor solves
the Dirac equation for the transformed momentum, with the mass carrying the scale `d`, as `q` does. -/
theorem dirac_frame (A : M2) (d : ℤ) (hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = d) (p q : Fin 4 → ℤ)
    (h : A * event (p 0) (p 1) (p 2) (p 3) * Aᴴ = event (q 0) (q 1) (q 2) (q 3)) (m : ℤ) (ψ : DSpinor)
    (hψ : slash p ψ = zsmul m ψ) : slash q (dact A ψ) = zsmul (d * m) (dact A ψ) := by
  rw [← slash_covariant A p q h (dact A ψ), dact_mul, adj_mul, hd, dact_intScalar, slash, gammaM_zsmul,
    ← slash, hψ, zsmul_zsmul, dact_zsmul]

/-- The particle at rest, as `p̸ψ = mψ` with `p = (1, 0, 0, 0)` and `m = 1`. -/
theorem rest_slash : slash ![1, 0, 0, 0] ![⟨1, 0⟩, ⟨0, -1⟩] = zsmul 1 ![⟨1, 0⟩, ⟨0, -1⟩] := by decide

theorem det_boostZ : boostZ 0 0 * boostZ 1 1 - boostZ 0 1 * boostZ 1 0 = ((3 : ℤ) : GaussianInt) := by
  rw [boostZ_eq]; decide

/-- **A moving particle in integers**: boosting the particle at rest by `2 + j` gives a spinor that solves
the Dirac equation with energy 5, momentum 4 along `Z` and mass 3, since `5² − 4² = 3²`. -/
theorem moving_particle :
    slash ![5, 0, 0, 4] (dact boostZ ![⟨1, 0⟩, ⟨0, -1⟩]) = zsmul 3 (dact boostZ ![⟨1, 0⟩, ⟨0, -1⟩]) := by
  have h := dirac_frame boostZ 3 det_boostZ ![1, 0, 0, 0] ![5, 0, 0, 4] (by rw [boostZ_event]; simp) 1
    ![⟨1, 0⟩, ⟨0, -1⟩] rest_slash
  simpa using h

end AlgebraicPhysics.Covariance
