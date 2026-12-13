import AlgebraicPhysics.Anomaly
import AlgebraicPhysics.Axial12

/-!
# Why the charge is vector-like: mass

`Anomaly.lean` derives `3(B − L)` from anomaly cancellation once the charge acts the same on both halves of every
Dirac fermion. This file asks where that condition comes from in the pairs.

A tessarine `x = u + v·j` acts on a spinor's halves as `plus x = u + v` on the left and `minus x = u − v` on the
right (`Spinor.lean`). It acts the same on both exactly when `v = 0`, when `x` is Gaussian: the vector phase `i` of
`Gauge.lean`, and not the axial `k`.

## What is proved

* `gammaM_smul`: **the gammas conjugate a tessarine by `conjJ`**, `γ(x·ψ) = conjJ(x)·γψ`, for every gamma and every
  `p̸`. A Gaussian `x` passes through; the `j`-part changes sign. This is `Axial12.lean`'s `σ` on the spinors of
  `Dirac.lean`.
* `massless_symmetry`: every tessarine maps solutions of the massless equation `p̸ψ = 0` to solutions. Without mass,
  the vector and the axial phase are both symmetries.
* `massive_symmetry_iff`: **with mass, only the Gaussian ones do**. A tessarine `x` maps every solution of
  `p̸ψ = mψ` to a solution with the same `p` and `m` exactly when `x.v = 0`. The particle at rest decides it: `k`
  sends it to a solution of mass `−1`.
* `omega_vector`: **triality's phase is vector-like in any case**. On spinors over `ℤ[ζ₁₂]`, the vector action
  (`Lattice12.esmul`) and the axial one (`Axial12.asmul`) agree on `ω`, because `σ(ω) = ω`. Only the Gaussian part of a
  phase can tell the halves apart, so the color part of a charge never can.
* `higgs_neutral_iff`: on the anomaly-free lattice, a charge is vector-like exactly when the Higgs is neutral under it,
  and then it is a multiple of `3(B − L)`. Conserved by the fermion masses and conserved by the Higgs are the same
  condition.

## The chain

Anomaly cancellation leaves the lattice of `6Y` and `T` (`Anomaly.lattice_iff`). A charge that is a symmetry of
massive fermions acts by a Gaussian tessarine on every Dirac pair (`massive_symmetry_iff`), so the same on both halves.
On the lattice that leaves the multiples of `3(B − L)` (`Anomaly.vector_bl`). Its sign is fermion parity and its
value mod 3 is triality, because there are 3 colors (`Anomaly.colors`), and its unit is `ζ^(3(B − L))` in `Z12`
(`Charge12.lean`).

**What is input, not result.** The matter content, anomaly cancellation, and that the charge is an exact symmetry of
massive fermions: conserved however the fermions get their mass. Hypercharge is not; it is broken when the Higgs
gives the masses, and that is the condition's physical content.
-/

open Matrix

namespace AlgebraicPhysics.VectorLike

open Motion Spinor Spacetime Dirac Clifford Gauge Charge12 Lattice12 Axial12

/-! ## Tessarines through the gammas -/

theorem plus_conjJ (x : Tess) : plus (conjJ x) = minus x := by simp [plus, minus, conjJ, sub_eq_add_neg]

theorem minus_conjJ (x : Tess) : minus (conjJ x) = plus x := by simp [plus, minus, conjJ]

/-- **The gammas conjugate a tessarine by `conjJ`.** -/
theorem gammaM_smul (M : TwoAxes.M2) (x : Tess) (ψ : DSpinor) :
    gammaM M (Dirac.smul x ψ) = Dirac.smul (conjJ x) (gammaM M ψ) := by
  apply halves_inj
  · rw [gammaM_left, smul_right, smul_left, gammaM_left, mulVec_smul, plus_conjJ]
  · rw [gammaM_right, smul_left, smul_right, gammaM_right, mulVec_smul, smul_neg, minus_conjJ]

theorem dsmul_zsmul (x : Tess) (m : ℤ) (ψ : DSpinor) : Dirac.smul x (zsmul m ψ) = zsmul m (Dirac.smul x ψ) := by
  apply halves_inj
  · rw [smul_left, left_zsmul, left_zsmul, smul_left, smul_comm]
  · rw [smul_right, right_zsmul, right_zsmul, smul_right, smul_comm]

/-- Without mass, every tessarine is a symmetry. -/
theorem massless_symmetry (x : Tess) (p : Fin 4 → ℤ) (ψ : DSpinor) (h : slash p ψ = zsmul 0 ψ) :
    slash p (Dirac.smul x ψ) = zsmul 0 (Dirac.smul x ψ) := by
  rw [slash, gammaM_smul, ← slash, h, dsmul_zsmul]
  apply halves_inj <;> simp [left_zsmul, right_zsmul]

/-- The particle at rest, `(1, −j)`, with `p = (1, 0, 0, 0)` and mass `1`. -/
def rest : DSpinor := ![⟨1, 0⟩, ⟨0, -1⟩]

theorem rest_solves : slash ![1, 0, 0, 0] rest = zsmul 1 rest := by decide

/-- **With mass, only the Gaussian tessarines are symmetries**: `x` keeps every solution of `p̸ψ = mψ` a solution exactly
when it has no `j`-part. -/
theorem massive_symmetry_iff (x : Tess) :
    (∀ (p : Fin 4 → ℤ) (m : ℤ) (ψ : DSpinor), slash p ψ = zsmul m ψ → slash p (Dirac.smul x ψ) = zsmul m (Dirac.smul x ψ)) ↔
      x.v = 0 := by
  constructor
  · intro h
    have h1 := h _ _ _ rest_solves
    rw [slash, gammaM_smul, ← slash, rest_solves, dsmul_zsmul] at h1
    have h2 := congrArg (fun φ => left φ 0) h1
    simp only [left_zsmul, smul_left, Pi.smul_apply, smul_eq_mul, plus_conjJ] at h2
    have h3 : left rest 0 = 1 := by decide
    rw [h3] at h2
    simp only [mul_one, Int.cast_one, one_mul, plus, minus] at h2
    have : (2 : GaussianInt) * x.v = 0 := by linear_combination -h2
    rcases mul_eq_zero.1 this with h4 | h4
    · exact absurd h4 (by decide)
    · exact h4
  · intro hv p m ψ hψ
    have hx : conjJ x = x := by cases x; simp_all [conjJ]
    rw [slash, gammaM_smul, hx, ← slash, hψ, dsmul_zsmul]

/-- The axial `k` turns the particle at rest into a solution of mass `−1`. -/
theorem k_flips_mass : slash ![1, 0, 0, 0] (Dirac.smul Tess.k rest) = zsmul (-1) (Dirac.smul Tess.k rest) := by decide

/-- On the halves, a tessarine acts by `plus x` on the left and `minus x` on the right: the same exactly when
`x.v = 0`. -/
theorem same_on_halves (x : Tess) : plus x = minus x ↔ x.v = 0 := by
  simp only [plus, minus]
  constructor
  · intro h
    have : (2 : GaussianInt) * x.v = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h4 | h4
    · exact absurd h4 (by decide)
    · exact h4
  · intro h; rw [h]; ring

/-! ## Triality is vector-like -/

/-- **`ω` acts the same way vector-like and axially**: on spinors over `ℤ[ζ₁₂]`, only the Gaussian part of a phase
can tell the halves apart. -/
theorem omega_vector (ψ : ES) : asmul (ofT T.«ω») ψ = esmul (ofT T.«ω») ψ := by
  ext1 <;> apply Axial12.dspinor_ext <;> intro a <;>
    simp [asmul, esmul, ofT, T.«ω», left_dadd, right_dadd, left_ax, right_ax, left_cs, right_cs]

/-! ## Vector-like is Higgs-neutral -/

open Anomaly in
/-- **On the anomaly-free lattice, vector-like, Higgs-neutral and a multiple of `3(B − L)` are one condition.** The
Higgs's charge is `z(u_R) − z(Q_L)`, read from the up-quark Yukawa coupling. -/
theorem higgs_neutral_iff (a b : ℤ) :
    let z := comb a b
    (z.u - z.Q = 0 ↔ (z.u = z.Q ∧ z.d = z.Q ∧ z.e = z.L ∧ z.n = z.L)) ∧
      (z.u - z.Q = 0 ↔ ∃ q : ℤ, z = comb q (3 * q)) := by
  simp only [comb]
  refine ⟨⟨fun h => ⟨by omega, by omega, by omega, by omega⟩, fun h => by omega⟩, ⟨fun h => ⟨a, ?_⟩, ?_⟩⟩
  · ext <;> simp only <;> omega
  · rintro ⟨q, hq⟩
    have h1 := congrArg Ch.Q hq; have h2 := congrArg Ch.u hq
    simp only at h1 h2; omega

end AlgebraicPhysics.VectorLike
