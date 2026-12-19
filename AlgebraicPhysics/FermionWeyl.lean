import AlgebraicPhysics.WeylWalk

/-!
# Rung 1 of the baseline, third part: many fermions on the 3 + 1D walk

The 3 + 1D walk of `WeylWalk.lean` is a product of one-axis steps `A_j`. To run it on qubits, one qubit per fermion
mode (site `r`, spin `a`), each axis is factored into gates: a change into `σ_j`'s eigenbasis on the two spin modes of
every site, a permutation of modes, and the change back.

## What is proved

* `ax_factor_x`, `ax_factor_y`, `ax_factor_z`: **each axis is a basis change, a shift and the change back.** With
  `V_x = [1, 1; 1, −1]` and `V_y = [1, −i; 1, i]`, `A_j ψ(r) = V_j† · (the first component of V_j ψ(r + e_j), the second
  of V_j ψ(r − e_j))`. Along `z` there is no basis change: `A_z ψ(r) = 2·(ψ(r + e_z)₀, ψ(r − e_z)₁)`.
* `fock_conj_ZI`, `fock_magic`: for any one-particle matrix `C` over ℤ[i], if `C·Z·C†` has a nonzero off-diagonal
  entry, the two-qubit gate `fock C` takes `Z ⊗ 1` to no multiple of a Pauli string. This generalizes
  `FermionWalk.fock_not_clifford` from the mass coin to every two-mode gate.
* `vX_magic`, `vY_magic`: **the basis changes into `σ_x`'s and `σ_y`'s eigenbases are magic on qubits.** They are
  fermionic beam splitters. The `z` axis needs none: it is a permutation of modes, run by fermionic swaps, which are
  Clifford (`FermionWalk.fswap_eq`).

So on qubits the massless 3 + 1D walk is magic for this factoring, though its one-particle walk has scale `64`, a power
of 2. That the walk is magic for every factoring, in any encoding where Majorana operators are Pauli strings, is
derived in `docs/baseline.md`, not proved here. `tools/FermionWeylBench.java` runs the circuit exactly.
-/

open Matrix

namespace AlgebraicPhysics.FermionWeyl

open DiracWalk FermionWalk WeylWalk

/-- The change into `σ_x`'s eigenbasis, scale 2. -/
def vX : TwoAxes.M2 := !![1, 1; 1, -1]

/-- The change into `σ_y`'s eigenbasis, scale 2. -/
def vY : TwoAxes.M2 := !![1, -gi; 1, gi]

theorem vX_unitary : vX * vXᴴ = (2 : GaussianInt) • 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> decide

theorem vY_unitary : vY * vYᴴ = (2 : GaussianInt) • 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> decide

/-- **The `x` axis is a basis change, a shift and the change back.** -/
theorem ax_factor_x {N : ℕ} (ψ : Site N → Fin 2 → GaussianInt) (r : Site N) :
    ax gi 0 ψ r = vXᴴ *ᵥ ![(vX *ᵥ ψ (r + e 0)) 0, (vX *ᵥ ψ (r - e 0)) 1] := by
  funext a
  fin_cases a <;> refine Zsqrtd.ext ?_ ?_ <;>
    simp [ax, sig, gi, vX, mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;> ring

/-- **The `y` axis is a basis change, a shift and the change back.** -/
theorem ax_factor_y {N : ℕ} (ψ : Site N → Fin 2 → GaussianInt) (r : Site N) :
    ax gi 1 ψ r = vYᴴ *ᵥ ![(vY *ᵥ ψ (r + e 1)) 0, (vY *ᵥ ψ (r - e 1)) 1] := by
  funext a
  fin_cases a <;> refine Zsqrtd.ext ?_ ?_ <;>
    simp [ax, sig, gi, vY, mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;> ring

/-- **The `z` axis is a shift alone**, at scale 2 per particle. -/
theorem ax_factor_z {N : ℕ} (ψ : Site N → Fin 2 → GaussianInt) (r : Site N) :
    ax gi 2 ψ r = (2 : GaussianInt) • ![ψ (r + e 2) 0, ψ (r - e 2) 1] := by
  funext a
  fin_cases a <;> refine Zsqrtd.ext ?_ ?_ <;>
    simp [ax, sig, gi, mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]

/-- The two-qubit gate's image of `Z ⊗ 1` at `(00, 00)` and at `(10, 01)`, for any one-particle matrix. -/
theorem fock_conj_ZI (C : TwoAxes.M2) :
    (fock C * pstr 3 0 * (fock C)ᴴ) (0, 0) (0, 0) = 1 ∧
      (fock C * pstr 3 0 * (fock C)ᴴ) (1, 0) (0, 1) = -(C * Particles.pauliZ * Cᴴ) 0 1 := by
  constructor <;>
    simp [fock, fockTable, pstr, pauli, Particles.pauliZ, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]

/-- **A two-mode gate that turns `Z` off the diagonal is magic on qubits.** -/
theorem fock_magic (C : TwoAxes.M2) (h : (C * Particles.pauliZ * Cᴴ) 0 1 ≠ 0) (c : GaussianInt) (a b : Fin 4) :
    fock C * pstr 3 0 * (fock C)ᴴ ≠ c • pstr a b := by
  intro hc
  obtain ⟨h00, h01⟩ := fock_conj_ZI C
  rcases pauli_pattern a b with hp | hp
  · have := congrFun (congrFun hc (0, 0)) (0, 0)
    rw [h00, Matrix.smul_apply, hp, smul_zero] at this
    exact one_ne_zero this
  · have := congrFun (congrFun hc (1, 0)) (0, 1)
    rw [h01, Matrix.smul_apply, hp, smul_zero, neg_eq_zero] at this
    exact h this

/-- **The change into `σ_x`'s eigenbasis is magic on qubits.** -/
theorem vX_magic (c : GaussianInt) (a b : Fin 4) : fock vX * pstr 3 0 * (fock vX)ᴴ ≠ c • pstr a b :=
  fock_magic vX (by decide) c a b

/-- **The change into `σ_y`'s eigenbasis is magic on qubits.** -/
theorem vY_magic (c : GaussianInt) (a b : Fin 4) : fock vY * pstr 3 0 * (fock vY)ᴴ ≠ c • pstr a b :=
  fock_magic vY (by decide) c a b

end AlgebraicPhysics.FermionWeyl
