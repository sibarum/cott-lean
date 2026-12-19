import AlgebraicPhysics.Particles

/-!
# Rung 0 of the baseline: the Dirac walk in 1 + 1 dimensions

The first rung of [the baseline](docs/baseline.md): the free Dirac quantum cellular automaton on a ring of `N` sites
(established: Bialynicki-Birula 1994; Meyer 1996; Bisio, D'Ariano and Tosini 2015). A field has two components at each
site, a left-mover (`0`) and a right-mover (`1`). One tick applies the coin `[a, b; b, a]` at every site and then moves
the left-mover one site left and the right-mover one site right. The mass coin is `a = n`, `b = i·m` over ℤ[i], a
scaled unitary of scale `s = n² + m²`, the scale deferred as everywhere else. Read as an angle, `cos μ = n/√s`.

The step is built only from what [the reframe](docs/units-and-readings.md) allows: a lattice translation and one
scaled unitary per site. Nothing about motion is added by hand; the checks below are what it must give.

## What is proved

* `step_local`, `light_cone`: **nothing outruns light.** After `t` ticks the value at `x` depends only on the field at
  distance at most `t`, for any coin over any commutative ring.
* `massless`: **the massless walk moves at exactly one site per tick.** With the coin `1`, after `t` ticks the
  left-mover at `x` is the one that was at `x + t`, the right-mover the one at `x − t`.
* `total_step`: **probability is kept, with the scale deferred.** Over ℤ[i], one tick multiplies the total
  `Σ |ψ|²` by exactly `n² + m²` (`massCoin_unitary`, `coin_norm`). Born's rule divides by `sᵗ` at the end.
* `plane_wave`, `transfer_char`, `dispersion`: **the dispersion relation.** A plane wave, any `f` with
  `f(x + 1) = z·f(x)` and `f(x − 1) = w·f(x)`, stays one, carried by `T(z) = diag(z, w)·C`. When `z·w = 1`,
  `T² = a(z + w)·T − (a² − b²)`, so every eigenvalue `λ` satisfies `λ² − a(z + w)λ + (a² − b²) = 0`. For the mass
  coin `a² − b² = n² + m² = s`; with `z = e^{ik}` and `λ = √s·e^{iω}` that reads `cos ω = (n/√s)·cos k`, the
  established Dirac-walk dispersion, which near `k = 0` is `ω² ≈ k² + μ²`.
* `staggered`: **the doubler is a sign in time.** A field times a sign that alternates from site to site evolves as
  the field itself times `−1` each tick: the mode at `k = π` is the mode at `k = 0` with `λ ↦ −λ`.
* `massCoin_conj_X`, `massCoin_conj_Z`, `massCoin_clifford`: **which masses are Clifford, as a one-particle coin.**
  The coin commutes with `X`, and takes `Z` to `(n² − m²)·Z + 2nm·Y`. That is a multiple of one Pauli exactly when
  `n·m = 0` or `n² = m²`: the angles `μ ∈ {0, π/4, π/2}` up to sign. Every other rational mass is magic.

Not here: many particles. In second quantization the same coin acts on the two modes of a site as
`exp(iμ(XX + YY)/2)`, which is Clifford only at `μ ∈ {0, π/2}` (established: `μ = π/4` is `√iSWAP`), and a free
fermion circuit is classically cheap at any angle (matchgates). Both are rung 1's business.
-/

open Matrix

namespace AlgebraicPhysics.DiracWalk

/-! ## The step, over any commutative ring -/

section Ring

variable {R : Type*} [CommRing R] {N : ℕ}

/-- The coin `[a, b; b, a]`. -/
def coin (a b : R) : Matrix (Fin 2) (Fin 2) R := !![a, b; b, a]

/-- One tick: the coin at every site, then the left-mover (`0`) one site left and the right-mover (`1`) one site
right. -/
def step (a b : R) (ψ : ZMod N → Fin 2 → R) : ZMod N → Fin 2 → R :=
  fun x => ![(coin a b *ᵥ ψ (x + 1)) 0, (coin a b *ᵥ ψ (x - 1)) 1]

/-- One tick at `x` reads only `x + 1` and `x − 1`. -/
theorem step_local (a b : R) (ψ φ : ZMod N → Fin 2 → R) (x : ZMod N)
    (h1 : ψ (x + 1) = φ (x + 1)) (h2 : ψ (x - 1) = φ (x - 1)) : step a b ψ x = step a b φ x := by
  simp only [step, h1, h2]

/-- **The light cone**: after `t` ticks the value at `x` depends only on the field within `t` sites of `x`. -/
theorem light_cone (a b : R) (t : ℕ) : ∀ (ψ φ : ZMod N → Fin 2 → R) (x : ZMod N),
    (∀ j : ℤ, |j| ≤ t → ψ (x + j) = φ (x + j)) → (step a b)^[t] ψ x = (step a b)^[t] φ x := by
  induction t with
  | zero =>
    intro ψ φ x h
    simpa using h 0 (by simp)
  | succ t ih =>
    intro ψ φ x h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply step_local
    · apply ih
      intro j hj
      have h' := h (j + 1) (by rw [abs_le] at hj ⊢; push_cast; constructor <;> linarith [hj.1, hj.2])
      rwa [show x + ((j + 1 : ℤ) : ZMod N) = x + 1 + j by push_cast; ring] at h'
    · apply ih
      intro j hj
      have h' := h (j - 1) (by rw [abs_le] at hj ⊢; push_cast; constructor <;> linarith [hj.1, hj.2])
      rwa [show x + ((j - 1 : ℤ) : ZMod N) = x - 1 + j by push_cast; ring] at h'

/-- **The massless walk moves at one site per tick**, exactly. -/
theorem massless (t : ℕ) (ψ : ZMod N → Fin 2 → R) (x : ZMod N) :
    (step (1 : R) 0)^[t] ψ x = ![ψ (x + t) 0, ψ (x - t) 1] := by
  induction t generalizing x with
  | zero =>
    funext i; fin_cases i <;> simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    funext i
    fin_cases i
    · simp only [step, coin, ih, mulVec, dotProduct, Fin.sum_univ_two]
      simp only [Fin.zero_eta, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
        one_mul, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
      congr 1; ring
    · simp only [step, coin, ih, mulVec, dotProduct, Fin.sum_univ_two]
      simp only [Fin.mk_one, Fin.isValue, of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero,
        zero_mul, one_mul, zero_add, Nat.cast_add, Nat.cast_one]
      congr 1; ring

/-- The transfer matrix at a momentum: `diag(z, w)·C`, with `w` playing `z⁻¹`. -/
def transfer (a b z w : R) : Matrix (Fin 2) (Fin 2) R := !![z * a, z * b; w * b, w * a]

/-- **Plane waves stay plane waves**, carried by the transfer matrix. -/
theorem plane_wave (a b z w : R) (f : ZMod N → R) (hz : ∀ x, f (x + 1) = z * f x)
    (hw : ∀ x, f (x - 1) = w * f x) (v : Fin 2 → R) :
    step a b (fun x => f x • v) = fun x => f x • (transfer a b z w *ᵥ v) := by
  funext x i
  fin_cases i <;>
    simp [step, coin, transfer, mulVec, dotProduct, Fin.sum_univ_two, hz, hw] <;> ring

/-- **Cayley–Hamilton for the transfer matrix**: trace `a(z + w)`, determinant `a² − b²`. -/
theorem transfer_char (a b z w : R) (hzw : z * w = 1) :
    transfer a b z w * transfer a b z w = (a * (z + w)) • transfer a b z w - (a ^ 2 - b ^ 2) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transfer, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination (b ^ 2 - a ^ 2) * hzw | ring

/-- **The dispersion relation**: every eigenvalue `λ` of the transfer matrix has
`λ² − a(z + w)λ + (a² − b²) = 0`. -/
theorem dispersion [IsDomain R] (a b z w l : R) (hzw : z * w = 1) (v : Fin 2 → R) (hv : v ≠ 0)
    (h : transfer a b z w *ᵥ v = l • v) : l ^ 2 - a * (z + w) * l + (a ^ 2 - b ^ 2) = 0 := by
  have h2 : (transfer a b z w * transfer a b z w) *ᵥ v = (l ^ 2) • v := by
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, h, smul_smul, sq]
  rw [transfer_char a b z w hzw, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, h,
    Matrix.one_mulVec] at h2
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv (funext hc)
  have h3 := congrFun h2 k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h3
  have h4 : (l ^ 2 - a * (z + w) * l + (a ^ 2 - b ^ 2)) * v k = 0 := by linear_combination -h3
  exact (mul_eq_zero.mp h4).resolve_right hk

/-- **The doubler is a sign in time**: a field times an alternating sign evolves as the field times `−1` per tick. -/
theorem staggered (a b : R) (σ : ZMod N → R) (hp : ∀ x, σ (x + 1) = -σ x) (hm : ∀ x, σ (x - 1) = -σ x)
    (ψ : ZMod N → Fin 2 → R) :
    step a b (fun x => σ x • ψ x) = fun x => -(σ x • step a b ψ x) := by
  funext x i
  fin_cases i <;>
    simp [step, coin, mulVec, dotProduct, Fin.sum_univ_two, hp, hm] <;> ring

end Ring

/-! ## The mass coin over ℤ[i] -/

/-- The mass coin `[n, i·m; i·m, n]`. -/
def massCoin (n m : ℤ) : TwoAxes.M2 := coin (n : GaussianInt) ⟨0, m⟩

/-- **The mass coin is a scaled unitary**, of scale `n² + m²`. -/
theorem massCoin_unitary (n m : ℤ) :
    massCoin n m * (massCoin n m)ᴴ = ((n ^ 2 + m ^ 2 : ℤ) : GaussianInt) • 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> refine Zsqrtd.ext ?_ ?_ <;>
    simp [massCoin, coin, Matrix.mul_apply, Fin.sum_univ_two, sq] <;> ring

/-- `|v₀|² + |v₁|²`. -/
def normSq (v : Fin 2 → GaussianInt) : ℤ := (v 0).norm + (v 1).norm

/-- The coin multiplies `|v|²` by its scale. -/
theorem coin_norm (n m : ℤ) (v : Fin 2 → GaussianInt) :
    normSq (massCoin n m *ᵥ v) = (n ^ 2 + m ^ 2) * normSq v := by
  simp only [normSq, massCoin, coin, mulVec, dotProduct, Fin.sum_univ_two, Zsqrtd.norm_def]
  simp
  ring

/-- `Σ_x |ψ(x)|²`. -/
def total {N : ℕ} [NeZero N] (ψ : ZMod N → Fin 2 → GaussianInt) : ℤ := ∑ x, normSq (ψ x)

/-- **One tick multiplies the total by the scale**, exactly: probability is kept, with `s` deferred. -/
theorem total_step {N : ℕ} [NeZero N] (n m : ℤ) (ψ : ZMod N → Fin 2 → GaussianInt) :
    total (step (n : GaussianInt) ⟨0, m⟩ ψ) = (n ^ 2 + m ^ 2) * total ψ := by
  have e0 : ∑ x : ZMod N, ((massCoin n m *ᵥ ψ (x + 1)) 0).norm = ∑ x, ((massCoin n m *ᵥ ψ x) 0).norm :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun y => ((massCoin n m *ᵥ ψ y) 0).norm)
  have e1 : ∑ x : ZMod N, ((massCoin n m *ᵥ ψ (x - 1)) 1).norm = ∑ x, ((massCoin n m *ᵥ ψ x) 1).norm :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun y => ((massCoin n m *ᵥ ψ y) 1).norm)
  simp only [total, normSq, step, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  change ∑ x : ZMod N, (((massCoin n m *ᵥ ψ (x + 1)) 0).norm + ((massCoin n m *ᵥ ψ (x - 1)) 1).norm) = _
  rw [Finset.sum_add_distrib, e0, e1, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => coin_norm n m (ψ x)

/-! ## Which masses are Clifford -/

open Particles in
/-- The coin commutes with `X`. -/
theorem massCoin_conj_X (n m : ℤ) :
    massCoin n m * pauliX * (massCoin n m)ᴴ = ((n ^ 2 + m ^ 2 : ℤ) : GaussianInt) • pauliX := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> refine Zsqrtd.ext ?_ ?_ <;>
    simp [massCoin, coin, pauliX, Matrix.mul_apply, Fin.sum_univ_two, sq] <;> ring

open Particles in
/-- The coin takes `Z` to `(n² − m²)·Z + 2nm·Y`. -/
theorem massCoin_conj_Z (n m : ℤ) :
    massCoin n m * pauliZ * (massCoin n m)ᴴ =
      !![((n ^ 2 - m ^ 2 : ℤ) : GaussianInt), ⟨0, -2 * n * m⟩; ⟨0, 2 * n * m⟩, ((m ^ 2 - n ^ 2 : ℤ) : GaussianInt)] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> refine Zsqrtd.ext ?_ ?_ <;>
    simp [massCoin, coin, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, sq] <;> ring

open Particles in
/-- **The Clifford masses**: the coin takes `Z` to a multiple of one Pauli exactly when `n·m = 0` or `n² = m²`. -/
theorem massCoin_clifford (n m : ℤ) :
    (∃ c : GaussianInt, ∃ P ∈ [1, pauliX, pauliY, pauliZ], massCoin n m * pauliZ * (massCoin n m)ᴴ = c • P) ↔
      n * m = 0 ∨ n ^ 2 = m ^ 2 := by
  rw [massCoin_conj_Z]
  constructor
  · rintro ⟨c, P, hP, h⟩
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · left
      simp [Zsqrtd.ext_iff] at h01
      rcases h01 with h | h <;> simp [h]
    · right
      simp [pauliX, Zsqrtd.ext_iff, sq] at h00
      linear_combination h00
    · right
      simp [pauliY, Zsqrtd.ext_iff, sq] at h00
      linear_combination h00
    · left
      simp [pauliZ, Zsqrtd.ext_iff] at h01
      rcases h01 with h | h <;> simp [h]
  · rintro (h | h)
    · refine ⟨((n ^ 2 - m ^ 2 : ℤ) : GaussianInt), pauliZ, by simp, ?_⟩
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> refine Zsqrtd.ext ?_ ?_ <;> simp [pauliZ, sq] <;>
        exact mul_eq_zero.mp h
    · refine ⟨((2 * n * m : ℤ) : GaussianInt), pauliY, by simp, ?_⟩
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> refine Zsqrtd.ext ?_ ?_ <;> simp [pauliY, sq] <;>
        first | linear_combination h | linear_combination -h

end AlgebraicPhysics.DiracWalk
