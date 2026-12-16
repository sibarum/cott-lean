import CliffordMachine.Hilbert
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Spectra of Hamiltonians

A Hamiltonian is a list of Pauli strings with real coefficients (`Ham`), and its gates are the row rules of the tableau,
term by term. What the Clifford machine can do for its eigenvalues, and what is proved here:

* **A gate keeps the spectrum** (`Ham.charpoly_act`). It relabels the strings, so it never diagonalizes by itself.
* **Tapering** (`Ham.charpoly_taper`): when no term flips qubit `a`, the characteristic polynomial is the product of
  those of two Hamiltonians with one qubit less, one for each bit of `a`. Gates bring a symmetry to that form.
* **An error bar** (`exists_eigenvalue_near`): for any state and any number `E`, some eigenvalue is within
  `‖H ψ − E ψ‖ / ‖ψ‖` of `E`. For `|0…0⟩` both numbers are read off the first column (`Ham.ket0_error_bar`), which is a
  sum over the terms (`Row.mat_col_zero`). It does not say *which* eigenvalue is near.

Everything is about the characteristic polynomial, so multiplicities are counted.
-/

namespace CliffordMachine

open Finset Matrix Polynomial

variable {n : ℕ}

/-- A Hamiltonian: real coefficients on signed Pauli strings. -/
abbrev Ham (n : ℕ) := List (ℝ × Row n)

namespace Ham

/-- The matrix of a Hamiltonian. -/
noncomputable def mat (H : Ham n) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  (H.map fun t => (t.1 : ℂ) • t.2.mat).sum

/-- A gate acts on every term by its row rule. The coefficients do not move. -/
def act (H : Ham n) (G : Gate n) : Ham n := H.map fun t => (t.1, t.2.act G)

@[simp] theorem mat_nil : mat ([] : Ham n) = 0 := rfl
@[simp] theorem mat_cons (t : ℝ × Row n) (H : Ham n) : mat (t :: H) = (t.1 : ℂ) • t.2.mat + mat H := by
  simp [mat]

/-- Real coefficients make the matrix Hermitian. -/
theorem mat_hermitian (H : Ham n) : H.mat.IsHermitian := by
  induction H with
  | nil => exact Matrix.isHermitian_zero
  | cons t H ih =>
    rw [mat_cons]
    refine Matrix.IsHermitian.add ?_ ih
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Row.mat_hermitian]
    simp

/-- On matrices a gate is conjugation by its unitary. -/
theorem mat_act (H : Ham n) (G : Gate n) : (H.act G).mat = G.matC * H.mat * G.matCᴴ := by
  induction H with
  | nil => simp [act]
  | cons t H ih =>
    change mat ((t.1, t.2.act G) :: act H G) = _
    rw [mat_cons, mat_cons, ih, Row.mat, Row.toPauli_act, decodeC_act, Row.mat, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]

/-- **A gate keeps the spectrum**, multiplicities included. -/
theorem charpoly_act (H : Ham n) (G : Gate n) : (H.act G).mat.charpoly = H.mat.charpoly := by
  have hu := matC_unitary G
  rw [mat_act, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.1 hu, Matrix.one_mul]

end Ham

/-! ## Tapering -/

/-- Remove qubit `a`, fixed at bit `s`: its `Z` becomes the sign `(−1)^s`. -/
def Row.taper (a : Fin (n + 1)) (s : ZMod 2) (P : Row (n + 1)) : Row n :=
  ⟨fun j => P.p (a.succAbove j), P.r + (P.p a).2 * s⟩

/-- A string that does not flip qubit `a` is block diagonal in its bit. -/
theorem Row.mat_insertNth (a : Fin (n + 1)) (P : Row (n + 1)) (hx : P.x a = 0) (s t : ZMod 2)
    (c b : Fin n → ZMod 2) :
    P.mat (a.insertNth s c) (a.insertNth t b) = if s = t then (P.taper a s).mat c b else 0 := by
  have hσ : σ (P.p a) s t = if s = t then iu (dbl ((P.p a).2 * s)) else 0 := by
    have h : P.p a = (0, (P.p a).2) := Prod.ext hx rfl
    rw [h]
    by_cases e : s = t
    · rw [if_pos e, e]; exact (by decide : ∀ z t : ZMod 2, σ (0, z) t t = iu (dbl (z * t))) _ _
    · rw [if_neg e]; exact if_neg fun h => e (by simpa using h)
  simp only [Row.mat, decodeC, decode, Row.toPauli, Matrix.map_apply, Matrix.smul_apply, tensor_apply,
    Fin.prod_univ_succAbove _ a, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hσ, Row.taper]
  split_ifs
  · rw [map_add, iu_add, smul_eq_mul, smul_eq_mul, mul_assoc]
  · simp

namespace Ham

/-- No term flips qubit `a`, that is, every term commutes with `Z_a`. -/
def Frozen (a : Fin n) (H : Ham n) : Prop := ∀ t ∈ H, t.2.x a = 0

/-- Remove qubit `a` from every term, fixed at bit `s`. -/
def taper (a : Fin (n + 1)) (s : ZMod 2) (H : Ham (n + 1)) : Ham n := H.map fun t => (t.1, t.2.taper a s)

/-- The matrix is block diagonal in the bit of qubit `a`, and its blocks are the tapered Hamiltonians. -/
theorem mat_insertNth (a : Fin (n + 1)) (H : Ham (n + 1)) (h : Frozen a H) (s t : ZMod 2)
    (c b : Fin n → ZMod 2) :
    H.mat (a.insertNth s c) (a.insertNth t b) = if s = t then (H.taper a s).mat c b else 0 := by
  induction H with
  | nil => simp [taper]
  | cons u H ih =>
    change _ = if s = t then mat ((u.1, u.2.taper a s) :: taper a s H) c b else 0
    rw [mat_cons, mat_cons, Matrix.add_apply, Matrix.add_apply, ih fun v hv => h v (by simp [hv]),
      Matrix.smul_apply, Matrix.smul_apply, Row.mat_insertNth a _ (h u (by simp))]
    split_ifs <;> simp

theorem charmatrix_blockDiagonal {m o R : Type*} [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o]
    [CommRing R] (M : o → Matrix m m R) :
    charmatrix (blockDiagonal M) = blockDiagonal fun k => charmatrix (M k) := by
  ext ⟨i, k⟩ ⟨j, l⟩ : 2
  simp only [charmatrix_apply, blockDiagonal_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases hk : k = l <;> by_cases hi : i = j <;> simp [hk, hi]

/-- **Tapering keeps the spectrum**, multiplicities included: it is that of the two smaller Hamiltonians together. -/
theorem charpoly_taper (a : Fin (n + 1)) (H : Ham (n + 1)) (h : Frozen a H) :
    H.mat.charpoly = ∏ s, (H.taper a s).mat.charpoly := by
  let e : (Fin n → ZMod 2) × ZMod 2 ≃ (Fin (n + 1) → ZMod 2) :=
    (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => ZMod 2) a)
  have hb : Matrix.reindex e.symm e.symm H.mat = blockDiagonal fun s => (H.taper a s).mat := by
    ext ⟨c, s⟩ ⟨b, t⟩ : 2
    rw [blockDiagonal_apply]
    exact mat_insertNth a H h s t c b
  rw [← Matrix.charpoly_reindex e.symm, hb, Matrix.charpoly, charmatrix_blockDiagonal, det_blockDiagonal]
  rfl

end Ham

/-! ## The error bar -/

/-- A unitary keeps the length. -/
theorem len2_unitary (U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) (h : Uᴴ * U = 1) (v : State n) :
    len2 (U *ᵥ v) = len2 v := by
  apply Complex.ofReal_injective
  rw [len2_eq, len2_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h,
    Matrix.one_mulVec]

/-- **The residual bound**: if `‖A ψ − E ψ‖ ≤ r ‖ψ‖`, some eigenvalue of the Hermitian `A` is within `r` of `E`. -/
theorem exists_eigenvalue_near {A : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ} (hA : A.IsHermitian)
    (ψ : State n) (hψ : ψ ≠ 0) (E r : ℝ) (hr : 0 ≤ r)
    (h : len2 (A *ᵥ ψ - (E : ℂ) • ψ) ≤ r ^ 2 * len2 ψ) : ∃ i, |hA.eigenvalues i - E| ≤ r := by
  by_contra hc
  push Not at hc
  let U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ := hA.eigenvectorUnitary
  have h1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have h2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  set φ := Uᴴ *ᵥ ψ with hφ
  have hψφ : U *ᵥ φ = ψ := by rw [hφ, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  have hs : A * U = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    conv_lhs => rw [this]
    change U * _ * Uᴴ * U = _
    rw [Matrix.mul_assoc, h1, Matrix.mul_one]; rfl
  have hd : A *ᵥ ψ - (E : ℂ) • ψ = U *ᵥ fun i => ((hA.eigenvalues i - E : ℝ) : ℂ) * φ i := by
    have : (fun i => ((hA.eigenvalues i - E : ℝ) : ℂ) * φ i)
        = diagonal (fun i => (hA.eigenvalues i : ℂ)) *ᵥ φ - (E : ℂ) • φ := by
      funext i; simp [Matrix.mulVec_diagonal, sub_mul]
    rw [this, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hs, ← Matrix.mulVec_mulVec, hψφ]
  rw [hd, len2_unitary U h1, ← hψφ, len2_unitary U h1, len2, len2, mul_sum] at h
  have hne : ∃ i, φ i ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hψ (by rw [← hψφ, show φ = 0 from funext h0, Matrix.mulVec_zero])
  obtain ⟨i, hi⟩ := hne
  refine absurd h (not_le.2 (sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, ?_⟩)) <;>
    rw [Complex.normSq_mul, Complex.normSq_ofReal, ← sq, ← sq_abs (_ - E)]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr (hc j).le 2) (Complex.normSq_nonneg _)
  · exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hc i) hr two_ne_zero) (Complex.normSq_pos.2 hi)

/-- A row's matrix on `|0…0⟩`: it goes to the bit string of its `x` bits, with a factor `i` for every `Y`. -/
theorem Row.mat_col_zero (P : Row n) (c : Fin n → ZMod 2) :
    P.mat c 0 = if c = (fun j => (P.p j).1) then cx (iu (dbl P.r + ∑ j, if P.p j = (1, 1) then 1 else 0)) else 0 := by
  simp only [Row.mat, decodeC, decode, Row.toPauli, Matrix.map_apply, Matrix.smul_apply, tensor_apply, smul_eq_mul]
  split_ifs with h
  · rw [iu_add, iu_sum, h]
    congr 2
    exact prod_congr rfl fun j _ =>
      (by decide : ∀ u : Pauli1, σ u u.1 0 = iu (if u = (1, 1) then 1 else 0)) (P.p j)
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    rw [prod_eq_zero (mem_univ j), mul_zero, map_zero]
    exact (by decide : ∀ (u : Pauli1) (c : ZMod 2), c ≠ u.1 → σ u c 0 = 0) _ _ hj

/-- **The error bar of `|0…0⟩`**: some eigenvalue is within the length of the rest of the first column of its energy
`⟨0…0|H|0…0⟩`. With `Ham.charpoly_act` the same holds for every stabilizer state, after the gates that bring it to `|0…0⟩`. -/
theorem Ham.ket0_error_bar (H : Ham n) :
    ∃ i, |H.mat_hermitian.eigenvalues i - (H.mat 0 0).re|
      ≤ Real.sqrt (∑ c ∈ univ.erase 0, Complex.normSq (H.mat c 0)) := by
  have hs : 0 ≤ ∑ c ∈ univ.erase (0 : Fin n → ZMod 2), Complex.normSq (H.mat c 0) :=
    sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hE : ((H.mat 0 0).re : ℂ) = H.mat 0 0 := by
    apply Complex.conj_eq_iff_re.1
    exact congrFun (congrFun H.mat_hermitian 0) 0
  refine exists_eigenvalue_near H.mat_hermitian ket0 (fun h => one_ne_zero (α := ℂ) ?_) _ _ (Real.sqrt_nonneg _) ?_
  · simpa [ket0] using congrFun h 0
  · rw [Real.sq_sqrt hs, hE]
    have h1 : len2 (ket0 : State n) = 1 := by
      rw [len2, sum_eq_single 0] <;> simp +contextual [ket0]
    rw [h1, mul_one, len2, ← add_sum_erase _ _ (mem_univ 0)]
    refine le_of_eq ?_
    rw [ket0, Matrix.mulVec_single_one]
    simp only [Pi.sub_apply, Pi.smul_apply, Matrix.col_apply, Pi.single_eq_same, smul_eq_mul, mul_one, sub_self,
      map_zero, zero_add]
    exact sum_congr rfl fun c hc => by rw [Pi.single_eq_of_ne (ne_of_mem_erase hc), mul_zero, sub_zero]

end CliffordMachine
