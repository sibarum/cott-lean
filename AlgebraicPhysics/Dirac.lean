import AlgebraicPhysics.Spacetime

/-!
# The Dirac-like version: tessarine spinors

Stage 5 of the hypothesis document's "Space: the tessarine as a spinor (3+1)": its paragraph "Larger
version (hypothesis)". Each spinor component is a full tessarine, eight integers in all, and a
transformation is a 2×2 matrix whose entries are built from `1` and `k`.

## The halves

A tessarine spinor `ψ = (ψ₀, ψ₁)` splits, componentwise by Stage 1's `x ↦ (x₊, x₋)`, into two
Gaussian 2-spinors: the **left half** `(ψ₀₊, ψ₁₊)` and the **right half** `(ψ₀₋, ψ₁₋)`. The halves
determine `ψ` (`halves_inj`).

A Gaussian integer `z = a + c·i` enters a transformation as the tessarine `a + c·k` (`ofK`), whose
halves are `z` and `conj z`. So:

* `dact_left`, `dact_right`: **one matrix acts as `A` on the left half and as its conjugate `A*` on the
  right half**, as the document supposed.

## Weyl spinors

* `E_conj`: `E·A* = (adj A)ᴴ·E` with `E = [0, 1; −1, 0]`, and `adj A = det A·A⁻¹` (Stage 2). So the
  right half, turned by `E` (`weylR`), transforms by `(adj A)ᴴ`, the inverse adjoint up to the scale
  `conj(det A)`: a **right-handed Weyl spinor**, while the left half is a **left-handed** one
  (`weylR_dact`).
* `chirality`: multiplying by `j` fixes the left half and negates the right one, and it commutes with
  every transformation (`dact_chiral`): `j` is `γ⁵`. `1 + j` and `1 − j` each annihilate one half
  (`chiral_projectors`).
* `phases`: `i` multiplies both halves by `i`, the vector phase that the Dirac spinor's two halves share;
  `k = i·j` multiplies the left half by `i` and the right by `−i`, the axial phase.
* `parity_dact`: flipping `j` and `k` in every component (`conjJ`) swaps the halves and turns the action
  of `A` into that of `A*`: **parity exchanges the two chiralities**.

## Currents and the mass pairing

* `left_current`: the left half's `ψψ†` transforms as an event, `H ↦ A·H·A†` (Stage 3).
* `right_current`: the right-handed Weyl spinor's `ψψ†` transforms by `H ↦ (adj A)ᴴ·H·adj A`, and
  `adj_event`, `adj_transform`: the adjugate of an event is its mirror image
  `(T, X, Y, Z) ↦ (T, −X, −Y, −Z)`, carrying the one action to the other. The right-handed current is
  the parity image of a light ray, as for a Dirac spinor.
* `mass_pairing`: `weylR(ψ)† · left(ψ)`, the pairing of the two halves that a Dirac mass term uses, is
  multiplied by `det A` alone: invariant for `det A = 1`.
-/

open Matrix

namespace AlgebraicPhysics.Dirac

open Motion Spinor TwoAxes Spacetime

/-! ## The halves -/

/-- Tessarine addition. -/
def tadd (x y : Tess) : Tess := ⟨x.u + y.u, x.v + y.v⟩

theorem plus_add (x y : Tess) : plus (tadd x y) = plus x + plus y := by simp only [plus, tadd]; ring

theorem minus_add (x y : Tess) : minus (tadd x y) = minus x + minus y := by simp only [minus, tadd]; ring

/-- A Gaussian integer `a + c·i` as the tessarine `a + c·k`. -/
def ofK (z : GaussianInt) : Tess := kType z.re z.im

theorem plus_ofK (z : GaussianInt) : plus (ofK z) = z := by
  apply Zsqrtd.ext <;> simp [plus, ofK, kType]

theorem minus_ofK (z : GaussianInt) : minus (ofK z) = star z := by
  apply Zsqrtd.ext <;> simp [minus, ofK, kType]

/-- A spinor whose components are tessarines: eight integers. -/
abbrev DSpinor := Fin 2 → Tess

def left (ψ : DSpinor) : Fin 2 → GaussianInt := fun a => plus (ψ a)

def right (ψ : DSpinor) : Fin 2 → GaussianInt := fun a => minus (ψ a)

/-- The halves determine the spinor. -/
theorem halves_inj {ψ φ : DSpinor} (hl : left ψ = left φ) (hr : right ψ = right φ) : ψ = φ :=
  funext fun a => split_inj (congrFun hl a) (congrFun hr a)

/-- A matrix with Gaussian entries, read as entries `a + c·k`, acting on a tessarine spinor. -/
def dact (A : M2) (ψ : DSpinor) : DSpinor :=
  fun a => tadd (Tess.mul (ofK (A a 0)) (ψ 0)) (Tess.mul (ofK (A a 1)) (ψ 1))

/-- The conjugate matrix `A*`. -/
def conjM (A : M2) : M2 := A.map star

/-- **On the left half the matrix acts as `A`.** -/
theorem dact_left (A : M2) (ψ : DSpinor) : left (dact A ψ) = A *ᵥ left ψ := by
  funext a
  simp [left, dact, plus_add, plus_mul, plus_ofK, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **On the right half it acts as `A*`.** -/
theorem dact_right (A : M2) (ψ : DSpinor) : right (dact A ψ) = conjM A *ᵥ right ψ := by
  funext a
  simp [right, dact, conjM, minus_add, minus_mul, minus_ofK, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ## Weyl spinors -/

/-- `E = [0, 1; −1, 0]`. -/
def E : M2 := !![0, 1; -1, 0]

/-- `E·A* = (adj A)ᴴ·E`: the conjugate representation is the inverse adjoint, up to `conj(det A)`. -/
theorem E_conj (A : M2) : E * conjM A = (adj A)ᴴ * E := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [E, conjM, adj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

/-- The right-handed Weyl spinor: the right half turned by `E`. -/
def weylR (ψ : DSpinor) : Fin 2 → GaussianInt := E *ᵥ right ψ

/-- **The left half is left-handed and `weylR` right-handed.** -/
theorem weylR_dact (A : M2) (ψ : DSpinor) :
    left (dact A ψ) = A *ᵥ left ψ ∧ weylR (dact A ψ) = (adj A)ᴴ *ᵥ weylR ψ := by
  refine ⟨dact_left A ψ, ?_⟩
  rw [weylR, weylR, dact_right, Matrix.mulVec_mulVec, E_conj, ← Matrix.mulVec_mulVec]

/-- Multiplying every component by a tessarine. -/
def smul (x : Tess) (ψ : DSpinor) : DSpinor := fun a => Tess.mul x (ψ a)

theorem smul_halves (x : Tess) (ψ : DSpinor) :
    left (smul x ψ) = plus x • left ψ ∧ right (smul x ψ) = minus x • right ψ := by
  refine ⟨funext fun a => ?_, funext fun a => ?_⟩ <;>
    simp [left, right, smul, plus_mul, minus_mul]

/-- **`j` is `γ⁵`**: it fixes the left half and negates the right one. -/
theorem chirality (ψ : DSpinor) : left (smul Tess.j ψ) = left ψ ∧ right (smul Tess.j ψ) = -right ψ := by
  obtain ⟨hl, hr⟩ := smul_halves Tess.j ψ
  obtain ⟨-, -, hj, -⟩ := split_units
  simp only [Prod.mk.injEq] at hj
  rw [hl, hr, hj.1, hj.2, one_smul, neg_one_smul]; exact ⟨rfl, rfl⟩

/-- `1 + j` annihilates the right half and `1 − j` the left one. -/
theorem chiral_projectors (ψ : DSpinor) :
    right (smul ⟨1, 1⟩ ψ) = 0 ∧ left (smul ⟨1, -1⟩ ψ) = 0 := by
  refine ⟨funext fun a => ?_, funext fun a => ?_⟩ <;>
    (simp only [left, right, smul, plus, minus, Tess.mul, Pi.zero_apply]; ring)

/-- Every transformation commutes with the chirality. -/
theorem dact_chiral (A : M2) (ψ : DSpinor) : dact A (smul Tess.j ψ) = smul Tess.j (dact A ψ) := by
  apply halves_inj
  · rw [dact_left, (chirality _).1, (chirality _).1, dact_left]
  · rw [dact_right, (chirality _).2, (chirality _).2, dact_right, Matrix.mulVec_neg]

/-- **`i` is the vector phase, `k` the axial phase.** -/
theorem phases (ψ : DSpinor) :
    (left (smul Tess.i ψ) = gi • left ψ ∧ right (smul Tess.i ψ) = gi • right ψ) ∧
      (left (smul Tess.k ψ) = gi • left ψ ∧ right (smul Tess.k ψ) = -gi • right ψ) := by
  obtain ⟨-, hi, -, hk⟩ := split_units
  simp only [Prod.mk.injEq] at hi hk
  obtain ⟨li, ri⟩ := smul_halves Tess.i ψ
  obtain ⟨lk, rk⟩ := smul_halves Tess.k ψ
  rw [li, ri, lk, rk, hi.1, hi.2, hk.1, hk.2]
  exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- Parity: flip `j` and `k` in every component. -/
def parity (ψ : DSpinor) : DSpinor := fun a => conjJ (ψ a)

theorem parity_halves (ψ : DSpinor) : left (parity ψ) = right ψ ∧ right (parity ψ) = left ψ := by
  refine ⟨funext fun a => ?_, funext fun a => ?_⟩
  · exact congrArg Prod.fst (split_conj (ψ a)).2.1
  · exact congrArg Prod.snd (split_conj (ψ a)).2.1

/-- **Parity exchanges the chiralities**: it turns the action of `A` into that of `A*`. -/
theorem parity_dact (A : M2) (ψ : DSpinor) : parity (dact A ψ) = dact (conjM A) (parity ψ) := by
  apply halves_inj
  · rw [(parity_halves _).1, dact_right, dact_left, (parity_halves _).1]
  · rw [(parity_halves _).2, dact_left, dact_right, (parity_halves _).2]
    congr 1
    refine Matrix.ext fun a b => ?_
    simp [conjM]

/-! ## Currents and the mass pairing -/

/-- The left current transforms as an event. -/
theorem left_current (A : M2) (ψ : DSpinor) : null (left (dact A ψ)) = A * null (left ψ) * Aᴴ := by
  rw [dact_left, null_mulVec]

/-- The right-handed current transforms by `H ↦ (adj A)ᴴ·H·adj A`. -/
theorem right_current (A : M2) (ψ : DSpinor) :
    null (weylR (dact A ψ)) = (adj A)ᴴ * null (weylR ψ) * adj A := by
  rw [(weylR_dact A ψ).2, null_mulVec, Matrix.conjTranspose_conjTranspose]

/-- The adjugate of an event is its mirror image. -/
theorem adj_event (T X Y Z : ℤ) : adj (event T X Y Z) = event T (-X) (-Y) (-Z) := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [adj, event] <;> ring

/-- The adjugate carries the action on events to the action on the right-handed current. -/
theorem adj_transform (A H : M2) : adj (A * H * Aᴴ) = (adj A)ᴴ * adj H * adj A := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [adj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;> ring

/-- **The mass pairing** `weylR(ψ)† · left(ψ)` is multiplied by `det A` alone. -/
theorem mass_pairing (A : M2) (ψ : DSpinor) :
    star (weylR (dact A ψ)) ⬝ᵥ left (dact A ψ) = A.det * (star (weylR ψ) ⬝ᵥ left ψ) := by
  obtain ⟨hl, hr⟩ := weylR_dact A ψ
  rw [hl, hr, Matrix.det_fin_two]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, adj, Matrix.conjTranspose_apply, star_add,
    star_mul']
  ring

end AlgebraicPhysics.Dirac
