import AlgebraicPhysics.TwoAxes

/-!
# Spinors square to light rays

Stage 3 of the hypothesis document's "Space: the tessarine as a spinor (3+1)".

## Events

An event is a Hermitian 2×2 matrix. With doubled coordinates, so that everything stays integral,

`event T X Y Z = [T + Z, X − iY; X + iY, T − Z]`, with `det = T² − X² − Y² − Z²` (`det_event`),

the Minkowski form. A map `A` acts on events by `H ↦ A·H·A†`, which keeps them Hermitian
(`transform_hermitian`) and multiplies the determinant by `|det A|²` (`det_transform`): the Minkowski
form is kept up to the unquotiented scale, exactly when `|det A| = 1`.

## Light rays

A spinor `ψ` gives `null ψ = ψψ†`, Hermitian (`null_hermitian`) with determinant `0` (`null_det`): a
light ray. It transforms as an event when the spinor transforms as a spinor:
`null (A ψ) = A · null ψ · A†` (`null_mulVec`). In coordinates, `2·ψψ†` is the event `lightRay ψ`
(`two_null`), with `T = |ψ₀|² + |ψ₁|²`, `Z = |ψ₀|² − |ψ₁|²` and `X + iY = 2ψ₁·conj(ψ₀)`, and
`T² = X² + Y² + Z²` (`lightRay_null`).

For a real spinor `(q, p)` this is `(T, X, Y, Z) = (q² + p², 2pq, 0, q² − p²)` (`real_lightRay`): the
2D squaring map `(p, q) ↦ (2pq, q² − p²)` of Section 2, with `T` its Pythagorean hypotenuse. Spinors
square to light rays, and the 2D case is the slice `Y = 0`.

## `ψψ†` in tessarine terms

A tessarine `x` is the spinor `(x₊, x₋)`. Of its three conjugations, `conjI` (flip `i` and `k`, fix `j`)
conjugates both components, `conjJ` (flip `j` and `k`, fix `i`) swaps them, and `conjIJ` (flip `i` and
`j`, fix `k`) does both (`split_conj`). All three are multiplicative. Then (`null_tess`)

* the diagonal of `ψψ†` is `x · conjI x`, whose components are `|x₊|²` and `|x₋|²`;
* the off-diagonal is `x · conjIJ x`, whose components are `x₊·conj(x₋)` and `x₋·conj(x₊)`.

So `†` on a spinor is `conjI`, and the light ray needs `conjIJ` as well, because the off-diagonal pairs
the two components and tessarine multiplication alone never mixes them.

## The first axis on events

* `rotZ = 1 + k` turns events by a quarter turn about the `Z` axis, scaled by `|det| = 2`:
  `(T, X, Y, Z) ↦ 2·(T, Y, −X, Z)` (`rotZ_event`). The spinor multiplier is `i`, a quarter turn of the
  sphere of directions, and the half-angle of `1 + i` is doubled to `90°`.
* `boostZ = 2 + j` boosts events along `Z`, scaled by `|det| = 3`:
  `(T, X, Y, Z) ↦ (5T + 4Z, 3X, 3Y, 4T + 5Z)` (`boostZ_event`). Divided by 3, this is the integer
  Lorentz boost with `γ = 5/3`, `γv = 4/3`, Doppler factor 3; `5² − 4² = 3²`.
-/

open Matrix

namespace AlgebraicPhysics.Spacetime

open Motion Spinor TwoAxes

/-! ## Events -/

/-- An event in doubled coordinates: `[T + Z, X − iY; X + iY, T − Z]`. -/
def event (T X Y Z : ℤ) : M2 :=
  !![(T + Z : GaussianInt), X - gi * Y; X + gi * Y, (T - Z : GaussianInt)]

theorem gi_sq : gi * gi = -1 := by decide

theorem star_gi : star gi = -gi := by decide

theorem det_event (T X Y Z : ℤ) : (event T X Y Z).det = ((T ^ 2 - X ^ 2 - Y ^ 2 - Z ^ 2 : ℤ) : GaussianInt) := by
  rw [Matrix.det_fin_two]
  simp only [event, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  push_cast
  linear_combination (↑Y * ↑Y : GaussianInt) * gi_sq

theorem event_hermitian (T X Y Z : ℤ) : (event T X Y Z)ᴴ = event T X Y Z := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [event, Matrix.conjTranspose_apply, star_gi, sub_eq_add_neg]

/-- Events stay Hermitian. -/
theorem transform_hermitian (A H : M2) (hH : Hᴴ = H) : (A * H * Aᴴ)ᴴ = A * H * Aᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH,
    Matrix.mul_assoc]

/-- **The Minkowski form is multiplied by `|det A|²`.** -/
theorem det_transform (A H : M2) : (A * H * Aᴴ).det = A.det * star A.det * H.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]; ring

/-! ## Light rays -/

/-- `ψψ†`. -/
def null (ψ : Fin 2 → GaussianInt) : M2 :=
  !![ψ 0 * star (ψ 0), ψ 0 * star (ψ 1); ψ 1 * star (ψ 0), ψ 1 * star (ψ 1)]

theorem null_hermitian (ψ : Fin 2 → GaussianInt) : (null ψ)ᴴ = null ψ := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [null, Matrix.conjTranspose_apply, mul_comm]

theorem null_det (ψ : Fin 2 → GaussianInt) : (null ψ).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [null, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  ring

/-- **A spinor's light ray transforms as an event.** -/
theorem null_mulVec (A : M2) (ψ : Fin 2 → GaussianInt) : null (A *ᵥ ψ) = A * null ψ * Aᴴ := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [null, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply, star_add, star_mul'] <;> ring

/-- The coordinates of `2·ψψ†`. -/
def lightRay (ψ : Fin 2 → GaussianInt) : ℤ × ℤ × ℤ × ℤ :=
  (nrm (ψ 0) + nrm (ψ 1), 2 * wre (ψ 1) (ψ 0), 2 * wim (ψ 1) (ψ 0), nrm (ψ 0) - nrm (ψ 1))

theorem two_null (ψ : Fin 2 → GaussianInt) :
    (2 : GaussianInt) • null ψ =
      event (lightRay ψ).1 (lightRay ψ).2.1 (lightRay ψ).2.2.1 (lightRay ψ).2.2.2 := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    refine Zsqrtd.ext ?_ ?_ <;>
    simp [null, event, lightRay, nrm, wre, wim, gi, pow_two] <;> ring

/-- **Spinors square to light rays**: `T² = X² + Y² + Z²`. -/
theorem lightRay_null (ψ : Fin 2 → GaussianInt) :
    (lightRay ψ).1 ^ 2 = (lightRay ψ).2.1 ^ 2 + (lightRay ψ).2.2.1 ^ 2 + (lightRay ψ).2.2.2 ^ 2 := by
  have h := wre_wim_sq (ψ 1) (ψ 0)
  simp only [lightRay]
  linear_combination -4 * h

/-- **The 2D squaring map is the real slice**: `(q, p) ↦ (q² + p², 2pq, 0, q² − p²)`. -/
theorem real_lightRay (q p : ℤ) :
    lightRay ![⟨q, 0⟩, ⟨p, 0⟩] = (q ^ 2 + p ^ 2, 2 * (p * q), 0, q ^ 2 - p ^ 2) := by
  simp [lightRay, nrm, wre, wim]

/-! ## `ψψ†` in tessarine terms -/

/-- Flip `i` and `k`, fix `j`. -/
def conjI (x : Tess) : Tess := ⟨star x.u, star x.v⟩

/-- Flip `j` and `k`, fix `i`. -/
def conjJ (x : Tess) : Tess := ⟨x.u, -x.v⟩

/-- Flip `i` and `j`, fix `k`. -/
def conjIJ (x : Tess) : Tess := conjI (conjJ x)

theorem conj_units :
    conjI Tess.i = ⟨-gi, 0⟩ ∧ conjI Tess.j = Tess.j ∧ conjI Tess.k = ⟨0, -gi⟩ ∧
      conjJ Tess.i = Tess.i ∧ conjJ Tess.j = ⟨0, -1⟩ ∧ conjJ Tess.k = ⟨0, -gi⟩ ∧
      conjIJ Tess.i = ⟨-gi, 0⟩ ∧ conjIJ Tess.j = ⟨0, -1⟩ ∧ conjIJ Tess.k = Tess.k := by
  decide

theorem conjI_mul (x y : Tess) : conjI (Tess.mul x y) = Tess.mul (conjI x) (conjI y) := by
  ext <;> simp [conjI, Tess.mul, star_add, star_mul', mul_comm]

theorem conjJ_mul (x y : Tess) : conjJ (Tess.mul x y) = Tess.mul (conjJ x) (conjJ y) := by
  ext <;> simp only [conjJ, Tess.mul] <;> ring_nf

theorem conjIJ_mul (x y : Tess) : conjIJ (Tess.mul x y) = Tess.mul (conjIJ x) (conjIJ y) := by
  rw [conjIJ, conjJ_mul, conjI_mul]; rfl

/-- `conjI` conjugates both spinor components, `conjJ` swaps them, `conjIJ` does both. -/
theorem split_conj (x : Tess) :
    (plus (conjI x), minus (conjI x)) = (star (plus x), star (minus x)) ∧
      (plus (conjJ x), minus (conjJ x)) = (minus x, plus x) ∧
      (plus (conjIJ x), minus (conjIJ x)) = (star (minus x), star (plus x)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [plus, minus, conjI, conjJ, conjIJ, star_add, sub_eq_add_neg]

/-- **`ψψ†` of a tessarine's spinor, from tessarine products**: the diagonal is `x · conjI x`, the
off-diagonal `x · conjIJ x`. -/
theorem null_tess (x : Tess) :
    null ![plus x, minus x] =
      !![plus (Tess.mul x (conjI x)), plus (Tess.mul x (conjIJ x));
        minus (Tess.mul x (conjIJ x)), minus (Tess.mul x (conjI x))] := by
  have h := split_conj x
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [null, plus_mul, minus_mul, (Prod.mk.inj h.1).1, (Prod.mk.inj h.1).2,
      (Prod.mk.inj h.2.2).1, (Prod.mk.inj h.2.2).2]

/-! ## The first axis on events -/

/-- `1 + k`: a quarter turn about `Z`, scaled by 2. -/
theorem rotZ_event (T X Y Z : ℤ) :
    rotZ * event T X Y Z * rotZᴴ = event (2 * T) (2 * Y) (-2 * X) (2 * Z) := by
  rw [rotZ_eq]
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    refine Zsqrtd.ext ?_ ?_ <;>
    simp [event, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, gi] <;> ring

/-- `2 + j`: a boost along `Z`, `(T, Z) ↦ (5T + 4Z, 4T + 5Z)`, scaled by 3. -/
theorem boostZ_event (T X Y Z : ℤ) :
    boostZ * event T X Y Z * boostZᴴ = event (5 * T + 4 * Z) (3 * X) (3 * Y) (4 * T + 5 * Z) := by
  rw [boostZ_eq]
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    refine Zsqrtd.ext ?_ ?_ <;>
    simp [event, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, gi] <;> ring

end AlgebraicPhysics.Spacetime
