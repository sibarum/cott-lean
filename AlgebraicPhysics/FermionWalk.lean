import AlgebraicPhysics.DiracWalk

/-!
# Rung 1 of the baseline, first part: many fermions on the 1 + 1D Dirac walk

The second rung of [the baseline](docs/baseline.md) starts by putting many particles on rung 0's walk
(`DiracWalk.lean`). Two pieces are needed: the walk's coin as a gate on qubits, and the walk of more than one
particle.

**The coin on qubits.** A site has two fermion modes, so two qubits (Jordan–Wigner on adjacent modes needs no
string). A one-particle matrix `C` acts on them as `fock C`: `1` on the empty site, `C` on one particle, `det C` on
two, since `(C c₀†)(C c₁†) = det C · c₀† c₁†` for anticommuting `c†` (established: the exterior power).

**Two particles.** A two-fermion field is an antisymmetric `Ψ(x, a; y, b)`, and the walk acts on each slot.

## What is proved

* `fock_one`, `fock_mul`: the second quantization is a homomorphism, `fock (C·D) = fock C · fock D`.
* `fock_conserves`: **particle number is kept**: `fock C` has no entry between different numbers of particles.
* `fock_matchgate`: **every coin is a matchgate**: the even block `{00, 11}` and the odd block `{10, 01}` have the
  same determinant, `det C`, which is Jozsa and Miyake's condition (established: matchgates are classically
  simulable, Valiant 2002; Terhal and DiVincenzo 2002; Jozsa and Miyake 2008). Free evolution is matchgate at every
  mass.
* `fock_massCoin_scale`: **the scale is per particle**: `fock W·(fock W)† = diag(1, s, s, s²)`. Particle number is
  kept, so deferring `s` per sector is exact.
* `fswap_eq`: **the fermionic swap is the second quantization of the one-particle swap**: `fock X = fSWAP`.
* `iswap_eq`: at `(n, m) = (0, 1)`, the coin is `iSWAP`.
* `pauli_pattern`, `fock_not_clifford`: **a massive coin is magic on qubits**: whenever `n·m ≠ 0`, `fock W` takes
  `Z ⊗ 1` to no multiple of a Pauli string. Rung 0 found the one-particle coin Clifford also at `n² = m²`
  (`DiracWalk.massCoin_clifford`); on qubits that angle, `√iSWAP`, is magic too. The Clifford masses on qubits are
  `μ = 0` and `μ = π/2` (`iSWAP`) only.
* `step_apply`, `step2_apply`: one tick on a field, and on a two-fermion field, as sums over coin entries.
* `step2_antisymm`: **antisymmetry is kept**, so a two-fermion field stays one.
* `step2_wedge`: **Slater determinants stay Slater determinants**: two particles `u ∧ v` go to `step u ∧ step v`.
  The walk of two free fermions is the walk of each.
* `total2_step2`: **the two-particle sector's scale is `s²`**: one tick multiplies its total by exactly
  `(n² + m²)²`.

Not here: that the qubit circuit's sectors are these fields; `tools/FermionWalkBench.java` checks that in exact
integers. Interactions, which leave the matchgate class, are rung 1's last step.
-/

open Matrix

namespace AlgebraicPhysics.FermionWalk

open DiracWalk

/-! ## The coin on two qubits -/

section Fock

variable {R : Type*} [CommRing R]

/-- Two modes as two qubits: `(b₀, b₁)`, the occupations of mode 0 and mode 1. -/
abbrev Two := Fin 2 × Fin 2

/-- The table of `fock C`: row `(a, b)`, column `(c, d)`. -/
def fockTable (C : Matrix (Fin 2) (Fin 2) R) : Fin 2 → Fin 2 → Fin 2 → Fin 2 → R :=
  ![![![![1, 0], ![0, 0]], ![![0, C 1 1], ![C 1 0, 0]]],
    ![![![0, C 0 1], ![C 0 0, 0]], ![![0, 0], ![0, C.det]]]]

/-- **The second quantization of a one-particle matrix on two modes**: `1` on none, `C` on one, `det C` on two. -/
def fock (C : Matrix (Fin 2) (Fin 2) R) : Matrix Two Two R := fun p q => fockTable C p.1 p.2 q.1 q.2

theorem fock_one : fock (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [fock, fockTable]

/-- **Second quantization is a homomorphism.** -/
theorem fock_mul (C D : Matrix (Fin 2) (Fin 2) R) : fock (C * D) = fock C * fock D := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [fock, fockTable, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, det_fin_two] <;> ring

/-- **Particle number is kept.** -/
theorem fock_conserves (C : Matrix (Fin 2) (Fin 2) R) (p q : Two)
    (h : p.1.val + p.2.val ≠ q.1.val + q.2.val) : fock C p q = 0 := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [fock, fockTable]

/-- **Every coin is a matchgate**: the even and odd blocks have the same determinant. -/
theorem fock_matchgate (C : Matrix (Fin 2) (Fin 2) R) :
    fock C (0, 0) (0, 0) * fock C (1, 1) (1, 1) - fock C (0, 0) (1, 1) * fock C (1, 1) (0, 0) =
      fock C (1, 0) (1, 0) * fock C (0, 1) (0, 1) - fock C (1, 0) (0, 1) * fock C (0, 1) (1, 0) := by
  simp [fock, fockTable, det_fin_two]

end Fock

/-! ## Over ℤ[i]: scale, swaps and magic -/

/-- **The scale is per particle**: `1` on none, `s` on one, `s²` on two. -/
theorem fock_massCoin_scale (n m : ℤ) :
    fock (massCoin n m) * (fock (massCoin n m))ᴴ =
      Matrix.diagonal fun p : Two => ((n ^ 2 + m ^ 2 : ℤ) : GaussianInt) ^ (p.1.val + p.2.val) := by
  refine Matrix.ext fun p q => ?_
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> refine Zsqrtd.ext ?_ ?_ <;>
    simp [fock, fockTable, massCoin, coin, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, det_fin_two,
      Matrix.diagonal, sq] <;> ring

/-- The fermionic swap: swap the two qubits, with `−1` when both are occupied. -/
def fswap : Matrix Two Two GaussianInt := fun p q => if p = q.swap then (if p = (1, 1) then -1 else 1) else 0

/-- **The fermionic swap is the second quantization of the one-particle swap.** -/
theorem fswap_eq : fock Particles.pauliX = fswap := by
  refine Matrix.ext fun p q => ?_
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

/-- `iSWAP`: swap the two qubits, with `i` when exactly one is occupied. -/
def iswap : Matrix Two Two GaussianInt :=
  fun p q => if p = q.swap then (if p.1 = p.2 then 1 else ⟨0, 1⟩) else 0

/-- **At `μ = π/2` the coin is `iSWAP`.** -/
theorem iswap_eq : fock (massCoin 0 1) = iswap := by
  refine Matrix.ext fun p q => ?_
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

/-- The one-qubit Paulis, `1, X, Y, Z`. -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) GaussianInt :=
  ![1, Particles.pauliX, Particles.pauliY, Particles.pauliZ]

/-- The Pauli string `σ_a ⊗ σ_b`. -/
def pstr (a b : Fin 4) : Matrix Two Two GaussianInt := kroneckerMap (· * ·) (pauli a) (pauli b)

/-- Every Pauli string vanishes at `(00, 00)` or at `(10, 01)`: a diagonal one at the second, any other at the
first. -/
theorem pauli_pattern (a b : Fin 4) : pstr a b (0, 0) (0, 0) = 0 ∨ pstr a b (1, 0) (0, 1) = 0 := by
  fin_cases a <;> fin_cases b <;> decide

/-- The coin's image of `Z ⊗ 1` at `(00, 00)` and at `(10, 01)`. -/
theorem fock_conj_entries (n m : ℤ) :
    (fock (massCoin n m) * pstr 3 0 * (fock (massCoin n m))ᴴ) (0, 0) (0, 0) = 1 ∧
      (fock (massCoin n m) * pstr 3 0 * (fock (massCoin n m))ᴴ) (1, 0) (0, 1) = ⟨0, 2 * n * m⟩ := by
  constructor <;> refine Zsqrtd.ext ?_ ?_ <;>
    simp [fock, fockTable, massCoin, coin, pstr, pauli, Particles.pauliZ, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, det_fin_two]
  ring

/-- **A massive coin is magic on qubits**: if `n·m ≠ 0`, `fock W` takes `Z ⊗ 1` to no multiple of a Pauli
string. -/
theorem fock_not_clifford (n m : ℤ) (h : n * m ≠ 0) (c : GaussianInt) (a b : Fin 4) :
    fock (massCoin n m) * pstr 3 0 * (fock (massCoin n m))ᴴ ≠ c • pstr a b := by
  intro hc
  obtain ⟨h00, h01⟩ := fock_conj_entries n m
  rcases pauli_pattern a b with hp | hp
  · have := congrFun (congrFun hc (0, 0)) (0, 0)
    rw [h00, Matrix.smul_apply, hp, smul_zero] at this
    exact one_ne_zero this
  · have := congrFun (congrFun hc (1, 0)) (0, 1)
    rw [h01, Matrix.smul_apply, hp, smul_zero] at this
    have him := congrArg Zsqrtd.im this
    simp at him
    rcases him with h' | h' <;> simp [h'] at h

/-! ## Two fermions on the walk -/

section Two

variable {R : Type*} [CommRing R] {N : ℕ}

/-- Where component `i` comes from: the left-mover from `x + 1`, the right-mover from `x − 1`. -/
def sh (i : Fin 2) : ZMod N := ![1, -1] i

/-- One tick, as a sum over the coin's entries. -/
theorem step_apply (a b : R) (f : ZMod N → Fin 2 → R) (x : ZMod N) (i : Fin 2) :
    step a b f x i = ∑ j, coin a b i j * f (x + sh i) j := by
  fin_cases i <;> simp [step, sh, mulVec, dotProduct, sub_eq_add_neg]

/-- One tick on a two-fermion field: the walk in each slot. -/
def step2 (a b : R) (Ψ : ZMod N → Fin 2 → ZMod N → Fin 2 → R) : ZMod N → Fin 2 → ZMod N → Fin 2 → R :=
  fun x i y j => step a b (fun x' i' => step a b (Ψ x' i') y j) x i

theorem step2_apply (a b : R) (Ψ : ZMod N → Fin 2 → ZMod N → Fin 2 → R) (x : ZMod N) (i : Fin 2) (y : ZMod N)
    (j : Fin 2) :
    step2 a b Ψ x i y j = ∑ i', ∑ j', coin a b i i' * coin a b j j' * Ψ (x + sh i) i' (y + sh j) j' := by
  simp only [step2, step_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
  ring

/-- **Antisymmetry is kept**: a two-fermion field stays one. -/
theorem step2_antisymm (a b : R) (Ψ : ZMod N → Fin 2 → ZMod N → Fin 2 → R)
    (hΨ : ∀ x i y j, Ψ x i y j = -Ψ y j x i) (x : ZMod N) (i : Fin 2) (y : ZMod N) (j : Fin 2) :
    step2 a b Ψ x i y j = -step2 a b Ψ y j x i := by
  rw [step2_apply, step2_apply, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [hΨ (x + sh i) i' (y + sh j) j']
  ring

/-- Two particles `u ∧ v`. -/
def wedge (u v : ZMod N → Fin 2 → R) : ZMod N → Fin 2 → ZMod N → Fin 2 → R :=
  fun x i y j => u x i * v y j - v x i * u y j

/-- **Slater determinants stay Slater determinants**: the walk of two free fermions is the walk of each. -/
theorem step2_wedge (a b : R) (u v : ZMod N → Fin 2 → R) :
    step2 a b (wedge u v) = wedge (step a b u) (step a b v) := by
  funext x i y j
  simp only [step2_apply, step_apply, wedge, Fin.sum_univ_two]
  ring

end Two

/-! ## The two-particle sector's scale -/

/-- `Σ |Ψ|²` over both slots. -/
def total2 {N : ℕ} [NeZero N] (Ψ : ZMod N → Fin 2 → ZMod N → Fin 2 → GaussianInt) : ℤ :=
  ∑ x, ∑ i, total (Ψ x i)

theorem total_eq {N : ℕ} [NeZero N] (f : ZMod N → Fin 2 → GaussianInt) : total f = ∑ y, ∑ j, (f y j).norm := by
  simp [total, normSq, Fin.sum_univ_two]

/-- The two slots of `total2` can be summed in either order. -/
theorem total2_swap {N : ℕ} [NeZero N] (Ψ : ZMod N → Fin 2 → ZMod N → Fin 2 → GaussianInt) :
    total2 Ψ = ∑ y, ∑ j, total (fun x i => Ψ x i y j) := by
  simp only [total2, total_eq]
  calc ∑ x, ∑ i, ∑ y, ∑ j, (Ψ x i y j).norm
      = ∑ x, ∑ y, ∑ i, ∑ j, (Ψ x i y j).norm := Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ j, ∑ i, (Ψ x i y j).norm :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ y, ∑ x, ∑ j, ∑ i, (Ψ x i y j).norm := Finset.sum_comm
    _ = ∑ y, ∑ j, ∑ x, ∑ i, (Ψ x i y j).norm := Finset.sum_congr rfl fun y _ => Finset.sum_comm

/-- **One tick multiplies the two-particle total by `s²`**, exactly. -/
theorem total2_step2 {N : ℕ} [NeZero N] (n m : ℤ) (Ψ : ZMod N → Fin 2 → ZMod N → Fin 2 → GaussianInt) :
    total2 (step2 (n : GaussianInt) ⟨0, m⟩ Ψ) = (n ^ 2 + m ^ 2) ^ 2 * total2 Ψ := by
  -- the second slot
  have h2 : total2 (fun x i => step (n : GaussianInt) ⟨0, m⟩ (Ψ x i)) = (n ^ 2 + m ^ 2) * total2 Ψ := by
    simp only [total2, total_step, Finset.mul_sum]
  -- the first slot
  have h1 : ∀ Φ : ZMod N → Fin 2 → ZMod N → Fin 2 → GaussianInt,
      total2 (fun x i y j => step (n : GaussianInt) ⟨0, m⟩ (fun x' i' => Φ x' i' y j) x i) =
        (n ^ 2 + m ^ 2) * total2 Φ := by
    intro Φ
    rw [total2_swap, total2_swap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => total_step n m _
  have : step2 (n : GaussianInt) ⟨0, m⟩ Ψ =
      fun x i y j => step (n : GaussianInt) ⟨0, m⟩
        (fun x' i' => (fun x i => step (n : GaussianInt) ⟨0, m⟩ (Ψ x i)) x' i' y j) x i := rfl
  rw [this, h1, h2]
  ring

end AlgebraicPhysics.FermionWalk
