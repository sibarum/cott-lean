import AlgebraicPhysics.Covariance

/-!
# The Dirac current is a 4-vector

The current of a Dirac spinor is `j^μ = ψ̄γ^μψ = ψ†γ⁰γ^μψ`. Here it is built from the gammas of
`Clifford.lean`, and shown to be an event that the spinor map moves by Stage 3's Lorentz map.

## The current as an event

For a tessarine spinor with halves `L` and `R`, the event

```
J(ψ) = L·L† + R*·R*†
```

is the sum of two of Stage 3's light rays: the left half's, and that of the conjugated right half, which
transforms by `A` because the right half transforms by `A*` (`Dirac.lean`).

* `current_gamma`: **`ψ̄γ^μψ = tr(σ̄^μ·J(ψ))`** for each `μ`, with `σ̄ = (1, −σ₁, −σ₂, −σ₃)` and `ψ†φ`
  read on the halves. So the four components of the current, defined by the gammas alone, are the
  coordinates of the event `J(ψ)`.
* `current_vector`: **`J(Sψ) = A·J(ψ)·A†`**. The current transforms as an event, so as a 4-vector,
  under the Lorentz map of `A`, with the scale `|det A|²`.
* `current_det`: `det J = |L₀R₁* − L₁R₀*|²`, so `j·j ≥ 0`: the current is never spacelike, as the sum
  of two light rays. It is a light ray when the halves are parallel.
* `rest_current`, `moving_current`: the particle at rest `(1, −j)` has `J = event(2, 0, 0, 0)`, pure
  density; boosted by `2 + j` it has `J = event(10, 0, 0, 8)`, twice the momentum `(5, 0, 0, 4)` of
  `Covariance.lean`'s moving particle. The current flows along `Z` at `4/5`, the particle's speed.
-/

open Matrix

namespace AlgebraicPhysics.Current

open Motion Spinor TwoAxes Spacetime Dirac Clifford Covariance

/-- The current as an event: `L·L† + R*·R*†`. -/
def J (ψ : DSpinor) : M2 := null (left ψ) + null (star (right ψ))

theorem star_right_dact (A : M2) (ψ : DSpinor) : star (right (dact A ψ)) = A *ᵥ star (right ψ) := by
  rw [dact_right]
  funext a
  fin_cases a <;> simp [conjM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']

/-- **The current transforms as an event.** -/
theorem current_vector (A : M2) (ψ : DSpinor) : J (dact A ψ) = A * J ψ * Aᴴ := by
  rw [J, J, dact_left, star_right_dact, null_mulVec, null_mulVec, Matrix.mul_add, Matrix.add_mul]

theorem current_hermitian (ψ : DSpinor) : (J ψ)ᴴ = J ψ := by
  rw [J, Matrix.conjTranspose_add, null_hermitian, null_hermitian]

/-- `det J = |L₀R₁* − L₁R₀*|²`: never spacelike. -/
theorem current_det (ψ : DSpinor) :
    (J ψ).det = star (left ψ 0 * star (right ψ 1) - left ψ 1 * star (right ψ 0)) *
      (left ψ 0 * star (right ψ 1) - left ψ 1 * star (right ψ 0)) := by
  rw [J, Matrix.det_fin_two]
  simp [null, star_sub, star_mul']
  ring

/-! ## The current from the gammas -/

/-- `φ†ψ`, read on the halves. -/
def dinner (φ ψ : DSpinor) : GaussianInt := star (left φ) ⬝ᵥ left ψ + star (right φ) ⬝ᵥ right ψ

/-- `σ̄ = (1, −σ₁, −σ₂, −σ₃)`. -/
def σbar : Fin 4 → M2 := ![1, !![0, -1; -1, 0], !![0, gi; -gi, 0], !![-1, 0; 0, 1]]

/-- **`ψ̄γ^μψ = tr(σ̄^μ·J(ψ))`**: the current defined by the gammas is the event `J(ψ)`. -/
theorem current_gamma (μ : Fin 4) (ψ : DSpinor) :
    dinner ψ (gamma 0 (gamma μ ψ)) = (σbar μ * J ψ).trace := by
  simp only [dinner, gamma, gammaM_left, gammaM_right]
  fin_cases μ <;> apply Zsqrtd.ext <;>
    simp [J, null, σbar, Γ, conjM, gi, Matrix.trace, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      star_neg] <;> ring

/-! ## The moving particle -/

/-- At rest the current is pure density. -/
theorem rest_current : J ![⟨1, 0⟩, ⟨0, -1⟩] = event 2 0 0 0 := by decide

/-- **Boosted, the current flows with the particle**: `event(10, 0, 0, 8) = 2·(5, 0, 0, 4)`. -/
theorem moving_current : J (dact boostZ ![⟨1, 0⟩, ⟨0, -1⟩]) = event 10 0 0 8 := by
  rw [current_vector, rest_current, boostZ_event]; norm_num

end AlgebraicPhysics.Current
