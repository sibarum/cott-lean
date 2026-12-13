import AlgebraicPhysics.Doublers

/-!
# Ginsparg–Wilson

`Doublers.lean` ends with a choice. The naive operator keeps the axial charge and has 16 species. The Wilson term
removes 15 of them, and its scalar mass breaks the axial charge. The way out is the Ginsparg–Wilson relation:

```
γ⁵ D + D γ⁵ = D γ⁵ D
```

An operator that satisfies it has an exact, slightly deformed chiral symmetry (Lüscher's), and can still be free of
doublers. The overlap operator `D = 1 + γ⁵·sign(H)`, with `H = γ⁵ D_W` built from the Wilson operator at mass `−1`,
satisfies it. The sign function needs a square root, `sign(H) = H/√(H²)`, which is the one step that is not exact in
general.

## What is proved

* `gw`, `luscher`: **the relation is a ring identity**. In any ring, if `g² = 1` and `ε² = 1`, then `D = 1 + g·ε`
  satisfies `g D + D g = D g D`. Lüscher's chirality `ĝ = g(1 − D)` is `−ε`, squares to `1`, and
  `g D + D ĝ = 0`: the action `ψ̄ D ψ` is invariant under `ψ ↦ ĝψ`, `ψ̄ ↦ ψ̄ g`. `gw_scaled` is the same with
  `ε² = c²` for a central `c`, so that `c·D = c + g·ε` stays integral.
* `halves4_gamma`, `halves4_j`: the 4×4 matrices `gm μ` and `g5` are the gammas and `γ⁵ = j` of `Clifford.lean`, on
  the halves `(L, R)`. `gE` are their Euclidean form, `γ⁰` and `i·γᵏ`, with `{γ_E^μ, γ_E^ν} = 2δ^{μν}`
  (`euclid_sq`, `euclid_anti`).
* `wilson_sq`: **the free Wilson operator squares to a scalar**. In momentum space,
  `D_W = w + i Σ_μ s_μ γ_E^μ`, with `s_μ = sin p_μ` and `w = Σ_μ (1 − cos p_μ) − m`, scaled to integers by a common
  denominator. Then `H = γ⁵ D_W` has `H² = (Σ s² + w²)·1`. So `sign(H)` is exact whenever `Σ s² + w²` is a perfect
  square `r²`, and `r·D_ov = r + D_W` (`overlap_gw`).
* `wilson_breaks`: `D_W` alone has `γ⁵ D_W + D_W γ⁵ = 2w·γ⁵`, chirality broken by exactly the Wilson mass.
* `overlap_doublers`: **at the 16 corners**, `s = 0` and `w = 2k − 1` for `k` momenta at `π`. The overlap is exactly
  `0` at `k = 0`, a massless fermion, and exactly `2` at every doubler: the doublers are lifted, and the relation
  holds.
* `overlap_axis`: **at every Pythagorean momentum along an axis**, `sin = S/R` and `cos = C/R` with `S² + C² = R²`,
  the square root is exact, `r = R`, since `S² + C² = R²` is the condition itself. `overlap_345` is `(4, 3, 5)`.

Not here: the overlap in a gauge field, where `H²` is no longer a scalar and its square root is exact only in
special backgrounds; the index theorem; the continuum limit.
-/

open Matrix

namespace AlgebraicPhysics.GinspargWilson

open Motion Spinor Dirac Clifford Gauge Doublers

/-! ## The relation as a ring identity -/

/-- **Ginsparg–Wilson, scaled**: if `g² = 1`, `c` is central and `ε² = c²`, then `A = c + g·ε` satisfies
`c·(g A + A g) = A g A`. With `c = 1` this is `g D + D g = D g D` for `D = 1 + g·ε`. -/
theorem gw_scaled {R : Type*} [Ring R] (g ε c : R) (hg : g * g = 1) (hc : ∀ x, c * x = x * c)
    (hε : ε * ε = c * c) : c * (g * (c + g * ε) + (c + g * ε) * g) = (c + g * ε) * g * (c + g * ε) := by
  have e1 : g * (ε * (g * c)) = c * (g * (ε * g)) := by
    rw [hc (g * (ε * g)), mul_assoc, mul_assoc]
  have e2 : g * (ε * (g * (g * ε))) = c * (c * g) := by
    rw [← mul_assoc g g ε, hg, one_mul, hε, ← mul_assoc, ← hc g, mul_assoc, ← hc g]
  simp only [add_mul, mul_add, mul_assoc, e1, e2]
  rw [← hc g]; abel

theorem gw {R : Type*} [Ring R] (g ε : R) (hg : g * g = 1) (hε : ε * ε = 1) :
    g * (1 + g * ε) + (1 + g * ε) * g = (1 + g * ε) * g * (1 + g * ε) := by
  have := gw_scaled g ε 1 hg (fun x => by rw [one_mul, mul_one]) (by rw [hε, one_mul])
  rwa [one_mul] at this

/-- **Lüscher's exact chiral symmetry.** With `D = 1 + g·ε`, the chirality `ĝ = g(1 − D)` is `−ε`, an involution,
and `g D + D ĝ = 0`. -/
theorem luscher {R : Type*} [Ring R] (g ε : R) (hg : g * g = 1) (hε : ε * ε = 1) :
    g * (1 - (1 + g * ε)) = -ε ∧ (-ε) * (-ε) = 1 ∧ g * (1 + g * ε) + (1 + g * ε) * (-ε) = 0 := by
  refine ⟨?_, by rw [neg_mul_neg, hε], ?_⟩
  · rw [sub_add_cancel_left, mul_neg, ← mul_assoc, hg, one_mul]
  · have h3 : g * ε * ε = g := by rw [mul_assoc, hε, mul_one]
    simp only [mul_add, add_mul, mul_one, one_mul, mul_neg, ← mul_assoc, hg, h3]
    abel

/-! ## The gammas as 4×4 matrices on `(L, R)` -/

abbrev M4 := Matrix (Fin 4) (Fin 4) GaussianInt

/-- `γ^μ` of `Clifford.lean` on the halves: `L ↦ Γ_μ R`, `R ↦ −Γ_μ* L`. -/
def gm (μ : Fin 4) : M4 :=
  !![0, 0, Γ μ 0 0, Γ μ 0 1;
     0, 0, Γ μ 1 0, Γ μ 1 1;
     -star (Γ μ 0 0), -star (Γ μ 0 1), 0, 0;
     -star (Γ μ 1 0), -star (Γ μ 1 1), 0, 0]

/-- `γ⁵ = j`: `1` on the left half, `−1` on the right. -/
def g5 : M4 := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

/-- A tessarine spinor's halves, as four Gaussian components. -/
def halves4 (ψ : DSpinor) : Fin 4 → GaussianInt := ![left ψ 0, left ψ 1, right ψ 0, right ψ 1]

/-- `gm μ` is the gamma of `Clifford.lean`. -/
theorem halves4_gamma (μ : Fin 4) (ψ : DSpinor) : halves4 (gamma μ ψ) = gm μ *ᵥ halves4 ψ := by
  have hl := gammaM_left (Γ μ) ψ
  have hr := gammaM_right (Γ μ) ψ
  rw [← gamma] at hl hr
  funext i
  fin_cases i <;>
    simp [halves4, hl, hr, gm, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, conjM] <;> ring

/-- `g5` is the tessarine `j`. -/
theorem halves4_j (ψ : DSpinor) : halves4 (smul Tess.j ψ) = g5 *ᵥ halves4 ψ := by
  funext i
  fin_cases i <;> simp [halves4, (chirality ψ).1, (chirality ψ).2, g5, mulVec, dotProduct, Fin.sum_univ_four]

/-- The Euclidean gammas: `γ⁰` and `i·γᵏ`. -/
def gE (μ : Fin 4) : M4 := if μ = 0 then gm 0 else gi • gm μ

theorem euclid_sq : ∀ μ, gE μ * gE μ = 1 := by decide

theorem euclid_anti : ∀ μ ν, μ ≠ ν → gE ν * gE μ = -(gE μ * gE ν) := by decide

theorem g5_sq : g5 * g5 = 1 := by decide

theorem g5_gE : ∀ μ, g5 * gE μ = -(gE μ * g5) := by decide

theorem gi_sq : gi * gi = -1 := by decide

/-! ## The free Wilson operator in momentum space -/

/-- `K = i Σ_μ s_μ γ_E^μ`. -/
def K (s : Fin 4 → ℤ) : M4 := ∑ μ, (gi * s μ) • gE μ

/-- `D_W = w + i Σ_μ s_μ γ_E^μ`. -/
def DW (s : Fin 4 → ℤ) (w : ℤ) : M4 := (w : GaussianInt) • 1 + K s

theorem K_sq (s : Fin 4 → ℤ) : K s * K s = -((∑ μ, s μ ^ 2 : ℤ) : GaussianInt) • 1 := by
  have a : ∀ μ ν, μ ≠ ν → gE ν * gE μ = -(gE μ * gE ν) := euclid_anti
  simp only [K, Fin.sum_univ_four, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, euclid_sq,
    a 0 1 (by decide), a 0 2 (by decide), a 0 3 (by decide), a 1 2 (by decide), a 1 3 (by decide),
    a 2 3 (by decide), smul_neg]
  have h : ∀ a b : ℤ, gi * a * (gi * b) = -((a * b : ℤ) : GaussianInt) := fun a b => by
    push_cast; linear_combination ((a : GaussianInt) * b) * gi_sq
  simp only [smul_add, smul_neg, smul_smul, h]
  push_cast
  module

theorem g5_K (s : Fin 4 → ℤ) : g5 * K s = -(K s * g5) := by
  simp only [K, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, g5_gE, smul_neg,
    Finset.sum_neg_distrib]

/-- **`D_W` alone breaks chirality by exactly the Wilson mass**: `γ⁵ D_W + D_W γ⁵ = 2w·γ⁵`. -/
theorem wilson_breaks (s : Fin 4 → ℤ) (w : ℤ) :
    g5 * DW s w + DW s w * g5 = ((2 * w : ℤ) : GaussianInt) • g5 := by
  simp only [DW, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, g5_K]
  push_cast; module

/-- **The free Wilson operator squares to a scalar**: `(γ⁵ D_W)² = (Σ s² + w²)·1`. -/
theorem wilson_sq (s : Fin 4 → ℤ) (w : ℤ) :
    g5 * DW s w * (g5 * DW s w) = ((∑ μ, s μ ^ 2 + w ^ 2 : ℤ) : GaussianInt) • 1 := by
  have hmid : g5 * DW s w * g5 = (w : GaussianInt) • 1 - K s := by
    simp only [DW, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, g5_sq, g5_K, neg_mul,
      mul_assoc, g5_sq, mul_one]
    abel
  rw [← mul_assoc, hmid]
  simp only [DW, sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    K_sq]
  push_cast; module

/-! ## The overlap, where its square root is exact -/

theorem central (r : ℤ) (x : M4) : ((r : GaussianInt) • (1 : M4)) * x = x * ((r : GaussianInt) • 1) := by
  rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-- **The overlap satisfies Ginsparg–Wilson exactly** wherever `Σ s² + w² = r²`. Then `sign(H) = H/r`, and with
`A = r·D_ov = r + D_W`, `r·(γ⁵ A + A γ⁵) = A γ⁵ A`. -/
theorem overlap_gw (s : Fin 4 → ℤ) (w r : ℤ) (h : ∑ μ, s μ ^ 2 + w ^ 2 = r ^ 2) :
    let A : M4 := (r : GaussianInt) • 1 + DW s w
    ((r : GaussianInt) • (1 : M4)) * (g5 * A + A * g5) = A * g5 * A := by
  intro A
  have hA : A = (r : GaussianInt) • 1 + g5 * (g5 * DW s w) := by rw [← mul_assoc, g5_sq, one_mul]
  have hε : g5 * DW s w * (g5 * DW s w) = ((r : GaussianInt) • (1 : M4)) * ((r : GaussianInt) • 1) := by
    rw [wilson_sq, h, smul_mul_smul_comm, one_mul]; push_cast; ring_nf
  rw [hA]
  exact gw_scaled g5 (g5 * DW s w) _ g5_sq (central r) hε

theorem K_zero : K 0 = 0 := by simp [K]

/-- **At the 16 corners the overlap is exact, massless at `p = 0`, and lifts every doubler to `2`.** At a corner
with `k` momenta at `π`, `s = 0` and `w = 2k − 1`, so `r = |2k − 1|`, and `r·D_ov = r + w` is `0` for `k = 0` and
`2r` otherwise. -/
theorem overlap_doublers (n : Fin 4 → Bool) :
    let w := 2 * count n - 1
    (∑ μ, (0 : Fin 4 → ℤ) μ ^ 2 + w ^ 2 = |w| ^ 2) ∧
      ((|w| : ℤ) : GaussianInt) • (1 : M4) + DW 0 w =
        ((if count n = 0 then 0 else 2 * |w| : ℤ) : GaussianInt) • 1 := by
  intro w
  have hc : 0 ≤ count n := Finset.sum_nonneg fun ν _ => by split_ifs <;> norm_num
  refine ⟨by simp [sq_abs], ?_⟩
  rw [DW, K_zero, add_zero, ← add_smul]
  congr 1
  push_cast [← Int.cast_add]
  split_ifs with h0
  · simp only [w, h0]; norm_num
  · have : 0 < w := by simp only [w]; omega
    rw [abs_of_pos this]; push_cast; ring

/-- **At every Pythagorean momentum along an axis the overlap is exact**: `sin = S/R`, `cos = C/R`, mass `1`,
scaled by `R`, give `s = S`, `w = −C` and `r = R`. -/
theorem overlap_axis (μ : Fin 4) (S C R : ℤ) (h : S ^ 2 + C ^ 2 = R ^ 2) :
    ∑ ν, (Pi.single μ S : Fin 4 → ℤ) ν ^ 2 + (-C) ^ 2 = R ^ 2 := by
  rw [← h]
  simp [Pi.single_apply, sq]

/-- The momentum with `sin = 4/5`, `cos = 3/5`: Ginsparg–Wilson holds exactly. -/
theorem overlap_345 :
    let A : M4 := ((5 : ℤ) : GaussianInt) • 1 + DW (Pi.single 0 4) (-3)
    (((5 : ℤ) : GaussianInt) • (1 : M4)) * (g5 * A + A * g5) = A * g5 * A :=
  overlap_gw _ _ _ (overlap_axis 0 4 3 5 (by norm_num))

end AlgebraicPhysics.GinspargWilson
