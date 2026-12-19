import AlgebraicPhysics.Lattice12

/-!
# A Weyl walk with its sites in ℤ[ζ₁₂]

Question 0 of `docs/units-and-readings.md` asks what indexes the sites. The 2026-12-17 picture runs the automaton
on the rank-4 lattice `ℤ[ζ₁₂]` itself, physical space being its view through `ζ` (`Perp12.lean`, `Window12.lean`).
This file writes a walk there, with positions and amplitudes in the same ring.

**The hop.** A hop along a unit `d` sends a two-component amplitude's `d`-axis halves to `x + d` and `x − d`. The
projectors onto those halves are, at scale 2, `proj d = [1, d̄; d, 1]` and `proj (−d)` (`proj_sq`, `proj_orth`,
`proj_add`, `proj_herm`): **the spin axis of a hop is the hop's own direction, read as a phase.** The hop is local
(it reads `x ± d` only) and is twice a unitary: the reverse hop undoes it at scale 4 (`hop_inv`). Every `ζʲ` is a unit
(`Lattice12.zetaPow_unit`), so the six hops along `1, ζ, …, ζ⁵` qualify.

**Which view it moves in.** A tick is the six hops and then the six in reverse (palindromic, so its generator is odd
in the momentum). On a plane wave its generator's linear term pairs each hop's phase, read through a view
`σₘ : ζ ↦ ζᵐ`, with the hop's spin axis, read through `ζ` itself. That sum is `firstOrder m` (`firstOrder_views`):
in view 1 the six hops add to `3k`, a Weyl particle of speed 3 per half-tick; view 11 is the same plane mirrored; in
views 5 and 7, the perpendicular space, they cancel. **The walk moves in the view its amplitudes are read in, and at
first order not at all in the other.** The higher orders, the doublers and the ordering are numerical
(`tools/Z12WalkBench.java`).
-/

open Matrix

namespace AlgebraicPhysics.Z12Walk

open Charge12 Lattice12

/-- **The projector onto a hop's forward half**, at scale 2: `[1, d̄; d, 1]`. -/
def proj (d : Z12) : Matrix (Fin 2) (Fin 2) Z12 := !![1, star d; d, 1]

variable {d : Z12}

theorem proj_sq (h : star d * d = 1) : proj d * proj d = 2 • proj d := by
  have h' : d * star d = 1 := by rw [mul_comm]; exact h
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [proj, Matrix.mul_apply, Fin.sum_univ_two, h, h'] <;> ring

theorem proj_orth (h : star d * d = 1) : proj d * proj (-d) = 0 := by
  have h' : d * star d = 1 := by rw [mul_comm]; exact h
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [proj, Matrix.mul_apply, Fin.sum_univ_two, h, h', star_neg]

theorem proj_orth' (h : star d * d = 1) : proj (-d) * proj d = 0 := by
  have h' : d * star d = 1 := by rw [mul_comm]; exact h
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [proj, Matrix.mul_apply, Fin.sum_univ_two, h, h', star_neg]

theorem proj_add : proj d + proj (-d) = Matrix.diagonal fun _ => 2 := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [proj, star_neg] <;> rfl

theorem proj_herm : (proj d)ᴴ = proj d := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [proj, Matrix.conjTranspose_apply]

/-- A field of two-component amplitudes on the sites `ℤ[ζ₁₂]`. -/
abbrev Field := Z12 → Fin 2 → Z12

/-- **The hop along `d`**: the forward half from `x − d`, the backward half from `x + d`. -/
def hop (d : Z12) (ψ : Field) (x : Z12) : Fin 2 → Z12 := proj d *ᵥ ψ (x - d) + proj (-d) *ᵥ ψ (x + d)

/-- The reverse hop. -/
def unhop (d : Z12) (ψ : Field) (x : Z12) : Fin 2 → Z12 := proj d *ᵥ ψ (x + d) + proj (-d) *ᵥ ψ (x - d)

/-- **The hop is twice a unitary**: the reverse hop undoes it at scale 4. -/
theorem hop_inv (h : star d * d = 1) (ψ : Field) (x : Z12) : unhop d (hop d ψ) x = (4 : Z12) • ψ x := by
  simp only [unhop, hop, add_sub_cancel_right, sub_add_cancel, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    proj_sq h, proj_orth h, proj_orth' h, proj_sq (d := -d) (by rw [star_neg, neg_mul_neg]; exact h),
    Matrix.zero_mulVec, add_zero, zero_add]
  rw [← Matrix.add_mulVec, ← smul_add, proj_add]
  funext a
  have e : ((2 : ℕ) • Matrix.diagonal fun _ : Fin 2 => (2 : Z12)) = Matrix.diagonal fun _ => 4 := by
    rw [← Matrix.diagonal_smul]; congr 1
  rw [e, Matrix.mulVec_diagonal]
  rfl

/-- The six hop directions `1, ζ, …, ζ⁵` are units. -/
theorem zeta_hops_unit (j : ℤ) : star (zetaPow j) * zetaPow j = 1 := zetaPow_unit j

/-- **The first-order sums of a tick in the view `σₘ`**: the coefficients of `k̄` and `k` in the off-diagonal entry
of the linear term, `½·Σⱼ ζʲ·(k̄·ζ^{mj} + k·ζ^{−mj})`, summed over the six hops (twice the half, up to the scale). -/
def firstOrder (m : ℕ) : Z12 × Z12 :=
  (((List.range 6).map fun j => zpow zeta ((m + 1) * j)).sum,
    ((List.range 6).map fun j => zpow zeta ((13 - m) * j)).sum)

/-- **The walk moves in view 1, its mirror 11, and not at first order in the perpendicular views 5 and 7.** -/
theorem firstOrder_views :
    firstOrder 1 = (0, 6) ∧ firstOrder 11 = (6, 0) ∧ firstOrder 5 = (0, 0) ∧ firstOrder 7 = (0, 0) := by
  decide

end AlgebraicPhysics.Z12Walk
