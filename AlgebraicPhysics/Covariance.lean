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

end AlgebraicPhysics.Covariance
