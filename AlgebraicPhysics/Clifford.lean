import AlgebraicPhysics.Dirac

/-!
# The Clifford relation from tessarine operations

The test that `Dirac.lean` left open: are there `γ⁰ … γ³` on the 8-integer tessarine spinor, built from
the algebra's own operations, with `γ^μ γ^ν + γ^ν γ^μ = 2η^{μν}` for `η = diag(1, −1, −1, −1)`?

## The construction

Every `γ^μ` is one composite of three operations from the earlier stages:

```
γ^μ ψ = j · (Γ_μ ⋆ conjJ ψ)
```

`conjJ` in every component is parity (it swaps the halves), `Γ_μ ⋆` is a matrix with entries `a + c·k`
acting as in `Dirac.lean`, and `j ·` is the chirality. On the halves `(L, R)` this is
`(L, R) ↦ (Γ_μ·R, −Γ_μ*·L)`. The matrices are `Γ_μ = σ^μ·E`, the Pauli matrices turned by
`E = [0, 1; −1, 0]`:

```
Γ₀ = [0, 1; −1, 0]   Γ₁ = [−1, 0; 0, 1]   Γ₂ = [i, 0; 0, i]   Γ₃ = [0, 1; 1, 0]
```

so `γ²` is the plain scalar `k` composed with parity, and the others have integer entries.

## What is proved

* `clifford`: **`γ^μ γ^ν + γ^ν γ^μ = 2η^{μν}`** for all sixteen pairs, on every spinor.
* `gamma5`: `i·γ⁰γ¹γ²γ³` is multiplication by `−j`: the chirality of `Dirac.lean` is the product of the
  four, as `γ⁵` is (the sign is the usual convention choice). `chiral_anticomm`: `j` anticommutes
  with every `γ^μ`.
* `slash_eq`, `slash_sq`: for an integer 4-momentum `p`, `p̸ = Σ p_μ γ^μ` is again of the form above,
  and `p̸ p̸ = p·p = p₀² − p₁² − p₂² − p₃²`: the Dirac operator squares to the Minkowski form.
* `mass_shell`: if `p̸ ψ = m ψ` for a nonzero spinor, then `p·p = m²`. The Dirac equation forces
  the mass shell.
* `rest_solution`: `(1, −j)` solves `γ⁰ψ = ψ`, a particle at rest with mass 1 in the integers.

Lorentz covariance, `S γ^μ S⁻¹ = Λ^μ_ν γ^ν`, is not formalized here.
-/

open Matrix

namespace AlgebraicPhysics.Clifford

open Motion Spinor TwoAxes Spacetime Dirac

/-! ## Spinor arithmetic -/

def dadd (ψ φ : DSpinor) : DSpinor := fun a => tadd (ψ a) (φ a)

def zsmul (n : ℤ) (ψ : DSpinor) : DSpinor :=
  fun a => ⟨(n : GaussianInt) * (ψ a).u, (n : GaussianInt) * (ψ a).v⟩

theorem left_dadd (ψ φ : DSpinor) : left (dadd ψ φ) = left ψ + left φ := by
  funext a; simp [left, dadd, plus_add]

theorem right_dadd (ψ φ : DSpinor) : right (dadd ψ φ) = right ψ + right φ := by
  funext a; simp [right, dadd, minus_add]

theorem left_zsmul (n : ℤ) (ψ : DSpinor) : left (zsmul n ψ) = (n : GaussianInt) • left ψ := by
  funext a; simp only [left, zsmul, plus, Pi.smul_apply, smul_eq_mul]; ring

theorem right_zsmul (n : ℤ) (ψ : DSpinor) : right (zsmul n ψ) = (n : GaussianInt) • right ψ := by
  funext a; simp only [right, zsmul, minus, Pi.smul_apply, smul_eq_mul]; ring

/-! ## The gammas -/

/-- `ψ ↦ j · (M ⋆ conjJ ψ)`. -/
def gammaM (M : M2) (ψ : DSpinor) : DSpinor := smul Tess.j (dact M (parity ψ))

theorem gammaM_halves (M : M2) (ψ : DSpinor) :
    left (gammaM M ψ) = M *ᵥ right ψ ∧ right (gammaM M ψ) = -(conjM M *ᵥ left ψ) := by
  obtain ⟨hl, hr⟩ := chirality (dact M (parity ψ))
  refine ⟨?_, ?_⟩
  · rw [gammaM, hl, dact_left, (parity_halves ψ).1]
  · rw [gammaM, hr, dact_right, (parity_halves ψ).2]

theorem gammaM_left (M : M2) (ψ : DSpinor) : left (gammaM M ψ) = M *ᵥ right ψ := (gammaM_halves M ψ).1

theorem gammaM_right (M : M2) (ψ : DSpinor) : right (gammaM M ψ) = -(conjM M *ᵥ left ψ) :=
  (gammaM_halves M ψ).2

theorem smul_left (x : Tess) (ψ : DSpinor) : left (smul x ψ) = plus x • left ψ := (smul_halves x ψ).1

theorem smul_right (x : Tess) (ψ : DSpinor) : right (smul x ψ) = minus x • right ψ := (smul_halves x ψ).2

/-- `Γ_μ = σ^μ·E`. -/
def Γ : Fin 4 → M2 := ![!![0, 1; -1, 0], !![-1, 0; 0, 1], !![gi, 0; 0, gi], !![0, 1; 1, 0]]

/-- `η = diag(1, −1, −1, −1)`. -/
def η (μ ν : Fin 4) : ℤ := if μ = ν then (if μ = 0 then 1 else -1) else 0

def gamma (μ : Fin 4) : DSpinor → DSpinor := gammaM (Γ μ)

theorem clifford_left (μ ν : Fin 4) :
    Γ μ * conjM (Γ ν) + Γ ν * conjM (Γ μ) = ((-2 * η μ ν : ℤ) : GaussianInt) • (1 : M2) := by
  revert μ ν; decide

theorem clifford_right (μ ν : Fin 4) :
    conjM (Γ μ) * Γ ν + conjM (Γ ν) * Γ μ = ((-2 * η μ ν : ℤ) : GaussianInt) • (1 : M2) := by
  revert μ ν; decide

/-- **The Clifford relation** `γ^μ γ^ν + γ^ν γ^μ = 2η^{μν}`. -/
theorem clifford (μ ν : Fin 4) (ψ : DSpinor) :
    dadd (gamma μ (gamma ν ψ)) (gamma ν (gamma μ ψ)) = zsmul (2 * η μ ν) ψ := by
  apply halves_inj
  · simp only [left_dadd, left_zsmul, gamma, gammaM_left, gammaM_right, mulVec_neg, mulVec_mulVec]
    rw [← neg_add, ← add_mulVec, clifford_left, smul_mulVec, one_mulVec, ← neg_smul]
    congr 1; push_cast; ring
  · simp only [right_dadd, right_zsmul, gamma, gammaM_left, gammaM_right, mulVec_mulVec]
    rw [← neg_add, ← add_mulVec, clifford_right, smul_mulVec, one_mulVec, ← neg_smul]
    congr 1; push_cast; ring

/-! ## γ⁵ -/

theorem gamma5_left :
    gi • (Γ 0 * (conjM (Γ 1) * (Γ 2 * conjM (Γ 3)))) = -1 := by decide

theorem gamma5_right :
    gi • (conjM (Γ 0) * (Γ 1 * (conjM (Γ 2) * Γ 3))) = 1 := by decide

/-- **`i·γ⁰γ¹γ²γ³ = −j`**. -/
theorem gamma5 (ψ : DSpinor) :
    smul Tess.i (gamma 0 (gamma 1 (gamma 2 (gamma 3 ψ)))) = smul ⟨0, -1⟩ ψ := by
  obtain ⟨-, hi, -, -⟩ := split_units
  simp only [Prod.mk.injEq] at hi
  apply halves_inj
  · simp only [smul_left, hi.1, gamma, gammaM_left, gammaM_right, mulVec_neg, neg_neg, mulVec_mulVec]
    rw [← smul_mulVec, gamma5_left, Matrix.neg_mulVec, one_mulVec]
    funext a; simp [plus]
  · simp only [smul_right, hi.2, gamma, gammaM_left, gammaM_right, mulVec_neg, neg_neg, mulVec_mulVec]
    rw [← smul_mulVec, gamma5_right]
    funext a; simp [minus]

/-- `j` anticommutes with every `γ^μ`. -/
theorem chiral_anticomm (μ : Fin 4) (ψ : DSpinor) :
    dadd (smul Tess.j (gamma μ ψ)) (gamma μ (smul Tess.j ψ)) = zsmul 0 ψ := by
  apply halves_inj
  · rw [left_dadd, (chirality _).1, gamma, gammaM_left, gammaM_left, (chirality _).2,
      left_zsmul, mulVec_neg]
    simp
  · rw [right_dadd, (chirality _).2, gamma, gammaM_right, gammaM_right, (chirality _).1,
      right_zsmul]
    simp

/-! ## The Dirac operator -/

/-- `Σ p_μ Γ_μ`. -/
def slashM (p : Fin 4 → ℤ) : M2 :=
  ((p 0 : GaussianInt) • Γ 0 + (p 1 : GaussianInt) • Γ 1) +
    ((p 2 : GaussianInt) • Γ 2 + (p 3 : GaussianInt) • Γ 3)

/-- `p̸`. -/
def slash (p : Fin 4 → ℤ) : DSpinor → DSpinor := gammaM (slashM p)

theorem conjM_slashM (p : Fin 4 → ℤ) :
    conjM (slashM p) = ((p 0 : GaussianInt) • conjM (Γ 0) + (p 1 : GaussianInt) • conjM (Γ 1)) +
      ((p 2 : GaussianInt) • conjM (Γ 2) + (p 3 : GaussianInt) • conjM (Γ 3)) := by
  refine Matrix.ext fun a b => ?_
  simp [slashM, conjM, star_add]

/-- `p̸ = Σ p_μ γ^μ`. -/
theorem slash_eq (p : Fin 4 → ℤ) (ψ : DSpinor) :
    slash p ψ = dadd (dadd (zsmul (p 0) (gamma 0 ψ)) (zsmul (p 1) (gamma 1 ψ)))
      (dadd (zsmul (p 2) (gamma 2 ψ)) (zsmul (p 3) (gamma 3 ψ))) := by
  apply halves_inj
  · simp only [left_dadd, left_zsmul, slash, gamma, gammaM_left, slashM, add_mulVec,
      smul_mulVec]
  · simp only [right_dadd, right_zsmul, slash, gamma, gammaM_right, conjM_slashM, add_mulVec,
      smul_mulVec, smul_neg, neg_add]

/-- The Minkowski square. -/
def msq (p : Fin 4 → ℤ) : ℤ := p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2

theorem slashM_conj (p : Fin 4 → ℤ) :
    slashM p * conjM (slashM p) = ((-msq p : ℤ) : GaussianInt) • (1 : M2) ∧
      conjM (slashM p) * slashM p = ((-msq p : ℤ) : GaussianInt) • (1 : M2) := by
  constructor <;> refine Matrix.ext fun a b => ?_ <;> fin_cases a <;> fin_cases b <;>
    apply Zsqrtd.ext <;>
    simp [slashM, conjM, msq, Γ, gi, Matrix.mul_apply, Fin.sum_univ_two, pow_two] <;> ring

/-- **The Dirac operator squares to the Minkowski form**: `p̸ p̸ = p·p`. -/
theorem slash_sq (p : Fin 4 → ℤ) (ψ : DSpinor) : slash p (slash p ψ) = zsmul (msq p) ψ := by
  obtain ⟨h1, h2⟩ := slashM_conj p
  apply halves_inj
  · rw [slash, gammaM_left, gammaM_right, left_zsmul, mulVec_neg, mulVec_mulVec, h1,
      smul_mulVec, one_mulVec, ← neg_smul]
    push_cast; ring_nf
  · rw [slash, gammaM_right, gammaM_left, right_zsmul, mulVec_mulVec, h2,
      smul_mulVec, one_mulVec, ← neg_smul]
    push_cast; ring_nf

theorem gammaM_zsmul (M : M2) (m : ℤ) (ψ : DSpinor) : gammaM M (zsmul m ψ) = zsmul m (gammaM M ψ) := by
  apply halves_inj
  · rw [gammaM_left, right_zsmul, left_zsmul, gammaM_left, mulVec_smul]
  · rw [gammaM_right, left_zsmul, right_zsmul, gammaM_right, mulVec_smul, smul_neg]

theorem zsmul_zsmul (m n : ℤ) (ψ : DSpinor) : zsmul m (zsmul n ψ) = zsmul (m * n) ψ := by
  funext a; ext <;> simp [zsmul, mul_assoc]

/-- **The Dirac equation forces the mass shell**: if `p̸ ψ = m ψ` for a spinor with a nonzero
component, then `p·p = m²`. -/
theorem mass_shell (p : Fin 4 → ℤ) (m : ℤ) (ψ : DSpinor) (a : Fin 2) (ha : ψ a ≠ ⟨0, 0⟩)
    (h : slash p ψ = zsmul m ψ) : msq p = m ^ 2 := by
  have e : zsmul (msq p) ψ = zsmul (m * m) ψ := by
    rw [← slash_sq, h, slash, gammaM_zsmul, ← slash, h, zsmul_zsmul]
  have ea := congrFun e a
  simp only [zsmul, Tess.mk.injEq] at ea
  have hc : ((msq p : ℤ) : GaussianInt) = ((m * m : ℤ) : GaussianInt) := by
    by_cases hu : (ψ a).u = 0
    · have hv : (ψ a).v ≠ 0 := fun hv => ha (Tess.ext hu hv)
      exact mul_right_cancel₀ hv ea.2
    · exact mul_right_cancel₀ hu ea.1
  have := Int.cast_injective (α := GaussianInt) hc
  rw [this]; ring

/-- **A particle at rest**: `(1, −j)` solves `γ⁰ψ = ψ`. -/
theorem rest_solution : gamma 0 ![⟨1, 0⟩, ⟨0, -1⟩] = ![⟨1, 0⟩, ⟨0, -1⟩] := by decide

end AlgebraicPhysics.Clifford
