import CliffordMachine.Tableau
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The rules are the matrices

The bit rules of `Gates.lean` and `Tableau.lean` are checked against actual matrices, for every number of
qubits. Columns and rows are indexed by bit strings `Fin n → ZMod 2`.

The check is done in the Gaussian integers, where it is exact and finite: a Pauli string is a matrix over
`ℤ[i]` (`decode`), and so is every gate once `H` is left unnormalized, `[[1, 1], [1, −1]]`. There the statement
is `U · P = P' · U` (`mat_decode`). The factor `1/√2` enters only in the passage to `ℂ`, where it makes `U`
unitary and gives `P' = U P U†` (`decodeC_act`).
-/

namespace CliffordMachine

open Finset Matrix Sum

variable {n : ℕ}

/-! ## Phases and one qubit -/

/-- `i^k`. -/
def iu (k : ZMod 4) : GaussianInt := if k = 0 then 1 else if k = 1 then ⟨0, 1⟩ else if k = 2 then -1 else ⟨0, -1⟩

theorem iu_add : ∀ k l, iu (k + l) = iu k * iu l := by decide
@[simp] theorem iu_zero : iu 0 = 1 := rfl

theorem iu_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) : iu (∑ i ∈ s, f i) = ∏ i ∈ s, iu (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, iu_add, ih]

/-- The matrix of a single-qubit Pauli. -/
def σ (u : Pauli1) : Matrix (ZMod 2) (ZMod 2) GaussianInt := Matrix.of fun c b =>
  if c = b + u.1 then iu (dbl (u.2 * b) + if u = (1, 1) then 1 else 0) else 0

theorem σ_I : σ (0, 0) = 1 := by decide
theorem σ_X : σ (1, 0) = Matrix.of fun c b => if c = b then 0 else 1 := by decide
theorem σ_Z : σ (0, 1) = Matrix.of fun c b => if c = b then (if b = 0 then 1 else -1) else 0 := by decide
theorem σ_Y : σ (1, 1) = Matrix.of fun c b => if c = b then 0 else if b = 0 then ⟨0, 1⟩ else ⟨0, -1⟩ := by decide

/-- **g is correct**: the product of two Pauli matrices is `i^g` times the one with XORed bits. -/
theorem σ_mul : ∀ u v, σ u * σ v = iu (g u v) • σ (u + v) := by decide

/-! ## Strings -/

/-- The Kronecker product of one matrix per qubit. -/
def tensor {R : Type*} [CommRing R] (f : Fin n → Matrix (ZMod 2) (ZMod 2) R) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) R := Matrix.of fun c b => ∏ j, f j (c j) (b j)

theorem tensor_apply {R : Type*} [CommRing R] (f : Fin n → Matrix (ZMod 2) (ZMod 2) R) (c b : Fin n → ZMod 2) :
    tensor f c b = ∏ j, f j (c j) (b j) := rfl

theorem tensor_mul {R : Type*} [CommRing R] (f h : Fin n → Matrix (ZMod 2) (ZMod 2) R) :
    tensor f * tensor h = tensor fun j => f j * h j := by
  ext1 c b
  simp only [Matrix.mul_apply, tensor_apply, ← prod_mul_distrib]
  rw [prod_univ_sum, Fintype.piFinset_univ]

theorem tensor_one {R : Type*} [CommRing R] : tensor (fun _ : Fin n => (1 : Matrix _ _ R)) = 1 := by
  ext1 c b
  by_cases h : c = b
  · subst h; simp [tensor_apply]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    rw [Matrix.one_apply_ne h, tensor_apply]
    exact prod_eq_zero (mem_univ j) (Matrix.one_apply_ne hj)

/-- The matrix of `i^k · P`. -/
def decode (P : Pauli n) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) GaussianInt :=
  iu P.k • tensor fun j => σ (P.p j)

/-- The product of the Pauli group is the product of matrices. -/
theorem decode_mul (P Q : Pauli n) : decode (P * Q) = decode P * decode Q := by
  simp only [decode, Matrix.smul_mul, Matrix.mul_smul, tensor_mul, smul_smul, σ_mul]
  ext1 c b
  simp only [Matrix.smul_apply, tensor_apply, smul_eq_mul, prod_mul_distrib, Pauli.mul_k, Pauli.mul_p, iu_add,
    gSum, iu_sum, Pi.add_apply]
  ring

theorem decode_one : decode (1 : Pauli n) = 1 := by
  have : (fun j => σ ((1 : Pauli n).p j)) = fun _ => 1 := funext fun _ => σ_I
  rw [decode, this, tensor_one]; simp

/-! ## The gates as matrices over `ℤ[i]` -/

/-- `H` without its `1/√2`: the entry is `(−1)^(cb)`. -/
def hMat : Matrix (ZMod 2) (ZMod 2) GaussianInt := Matrix.of fun c b => iu (dbl (c * b))

/-- `diag(1, i)`. -/
def sMat : Matrix (ZMod 2) (ZMod 2) GaussianInt := Matrix.of fun c b =>
  if c = b then (if b = 0 then 1 else ⟨0, 1⟩) else 0

/-- A matrix on qubit `a`. -/
def on1 {R : Type*} [CommRing R] (a : Fin n) (m : Matrix (ZMod 2) (ZMod 2) R) :=
  tensor fun j => if j = a then m else 1

/-- The basis state `CNOT` sends `e` to. -/
def flip (a b : Fin n) (e : Fin n → ZMod 2) : Fin n → ZMod 2 := fun j => e j + if j = b then e a else 0

theorem flip_flip {a b : Fin n} (h : a ≠ b) (e : Fin n → ZMod 2) : flip a b (flip a b e) = e := by
  funext j
  by_cases hj : j = b
  · simp only [flip, hj, if_true, if_neg h, add_zero, add_assoc, two_smul_bit]
  · simp [flip, hj]

/-- The matrix of a gate. -/
def Gate.mat : Gate n → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) GaussianInt
  | H a => on1 a hMat
  | S a => on1 a sMat
  | X a => on1 a (σ (1, 0))
  | Y a => on1 a (σ (1, 1))
  | Z a => on1 a (σ (0, 1))
  | CZ a b _ => Matrix.diagonal fun e => iu (dbl (e a * e b))
  | CNOT a b _ => Matrix.of fun c e => if c = flip a b e then 1 else 0

theorem prod_split1 {M : Type*} [CommMonoid M] (a : Fin n) (F : Fin n → M) :
    ∏ j, F j = F a * ∏ j ∈ univ.erase a, F j := (mul_prod_erase _ _ (mem_univ a)).symm

theorem prod_split2 {M : Type*} [CommMonoid M] {a b : Fin n} (h : a ≠ b) (F : Fin n → M) :
    ∏ j, F j = F a * (F b * ∏ j ∈ (univ.erase a).erase b, F j) := by
  rw [prod_split1 a, mul_prod_erase _ _ (mem_erase.2 ⟨h.symm, mem_univ b⟩)]

theorem agree1 (a : Fin n) (f : Pauli1 → Pauli1) (s : Pauli1 → ZMod 2) (m : Matrix (ZMod 2) (ZMod 2) GaussianInt)
    (hm : ∀ u, m * σ u = iu (dbl (s u)) • (σ (f u) * m)) (P : Pauli n) :
    on1 a m * decode P = decode ⟨P.k + dbl (s (P.p a)), at1 a f P.p⟩ * on1 a m := by
  simp only [decode, on1, Matrix.smul_mul, Matrix.mul_smul, tensor_mul, iu_add, mul_smul]
  congr 1
  ext1 c b
  simp only [Matrix.smul_apply, tensor_apply, smul_eq_mul]
  rw [prod_split1 a, prod_split1 a (fun j => (σ (at1 a f P.p j) * (if j = a then m else 1 : Matrix (ZMod 2) (ZMod 2) GaussianInt))
    (c j) (b j)), ← mul_assoc]
  congr 1
  · simpa [at1] using congrFun (congrFun (hm (P.p a)) (c a)) (b a)
  · exact prod_congr rfl fun j hj => by simp [at1, ne_of_mem_erase hj]

theorem at1_id (a : Fin n) (u : Bits n) : at1 a id u = u := by funext j; simp [at1]

set_option maxRecDepth 8000 in
theorem cz_agree : ∀ u v : Pauli1, ∀ c d e f : ZMod 2,
    iu (dbl (c * d)) * (σ u c e * σ v d f) =
      iu (dbl (u.1 * v.1 * (u.2 + v.2))) * (σ (u.1, u.2 + v.1) c e * σ (v.1, v.2 + u.1) d f)
        * iu (dbl (e * f)) := by decide

set_option maxRecDepth 8000 in
theorem cnot_agree : ∀ u v : Pauli1, ∀ c d e f : ZMod 2,
    σ u c e * σ v (d + c) f =
      iu (dbl (u.1 * v.2 * (v.1 + u.2 + 1))) * (σ (u.1, u.2 + v.2) c e * σ (v.1 + u.1, v.2) d (f + e)) := by
  decide

theorem cnot_mul {a b : Fin n} (h : a ≠ b) (M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) GaussianInt)
    (c e : Fin n → ZMod 2) : ((Gate.CNOT a b h).mat * M) c e = M (flip a b c) e := by
  rw [Matrix.mul_apply, sum_eq_single (flip a b c)]
  · simp [Gate.mat, Matrix.of_apply, flip_flip h]
  · intro d _ hd
    have : c ≠ flip a b d := fun hc => hd (by rw [hc, flip_flip h])
    simp [Gate.mat, Matrix.of_apply, this]
  · simp

theorem mul_cnot {a b : Fin n} (h : a ≠ b) (M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) GaussianInt)
    (c e : Fin n → ZMod 2) : (M * (Gate.CNOT a b h).mat) c e = M c (flip a b e) := by
  simp [Matrix.mul_apply, Gate.mat, Matrix.of_apply]

/-- **The rules are the matrices**, over `ℤ[i]` and for every `n`: `U · P = (G P) · U`. -/
theorem mat_decode (G : Gate n) (P : Pauli n) : G.mat * decode P = decode (P.act G) * G.mat := by
  cases G with
  | H a => exact agree1 a hBit (fun p => p.1 * p.2) hMat (by decide) P
  | S a => exact agree1 a sBit (fun p => p.1 * p.2) sMat (by decide) P
  | X a =>
    have := agree1 a id (fun p => p.2) (σ (1, 0)) (by decide) P
    rwa [at1_id] at this
  | Y a =>
    have := agree1 a id (fun p => p.1 + p.2) (σ (1, 1)) (by decide) P
    rwa [at1_id] at this
  | Z a =>
    have := agree1 a id (fun p => p.1) (σ (0, 1)) (by decide) P
    rwa [at1_id] at this
  | CZ a b h =>
    ext1 c e
    rw [Gate.mat, Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [decode, Matrix.smul_apply, tensor_apply, smul_eq_mul, Pauli.act, iu_add]
    rw [prod_split2 h, prod_split2 h (fun j => σ (Gate.bits _ P.p j) (c j) (e j))]
    have hr : ∏ j ∈ (univ.erase a).erase b, σ ((Gate.CZ a b h).bits P.p j) (c j) (e j)
        = ∏ j ∈ (univ.erase a).erase b, σ (P.p j) (c j) (e j) := prod_congr rfl fun j hj => by
      have hb := ne_of_mem_erase hj
      have ha := ne_of_mem_erase (mem_of_mem_erase hj)
      simp only [Gate.bits, czBits, if_neg ha, if_neg hb, add_zero]
    rw [hr]
    simp only [Gate.bits, Gate.sgn, czBits, czSgn, if_true, if_neg h, if_neg h.symm, add_zero]
    linear_combination (iu P.k * ∏ j ∈ (univ.erase a).erase b, σ (P.p j) (c j) (e j)) *
      cz_agree (P.p a) (P.p b) (c a) (c b) (e a) (e b)
  | CNOT a b h =>
    ext1 c e
    rw [cnot_mul, mul_cnot]
    simp only [decode, Matrix.smul_apply, tensor_apply, smul_eq_mul, Pauli.act, iu_add]
    rw [prod_split2 h, prod_split2 h (fun j => σ (Gate.bits _ P.p j) (c j) (flip a b e j))]
    have hr : ∏ j ∈ (univ.erase a).erase b, σ ((Gate.CNOT a b h).bits P.p j) (c j) (flip a b e j)
        = ∏ j ∈ (univ.erase a).erase b, σ (P.p j) (flip a b c j) (e j) := prod_congr rfl fun j hj => by
      have hb := ne_of_mem_erase hj
      have ha := ne_of_mem_erase (mem_of_mem_erase hj)
      simp only [Gate.bits, cnotBits, flip, if_neg ha, if_neg hb, add_zero]
    rw [hr]
    simp only [Gate.bits, Gate.sgn, cnotBits, cnotSgn, flip, if_true, if_neg h, if_neg h.symm, add_zero]
    linear_combination (iu P.k * ∏ j ∈ (univ.erase a).erase b, σ (P.p j) (c j + if j = b then c a else 0) (e j)) *
      cnot_agree (P.p a) (P.p b) (c a) (c b) (e a) (e b)

/-! ## CZ from CNOT -/

/-- A one-qubit matrix acts on the rows that differ at its qubit only. -/
theorem on1_mul {R : Type*} [CommRing R] (a : Fin n) (m : Matrix (ZMod 2) (ZMod 2) R)
    (M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) R) (c e : Fin n → ZMod 2) :
    (on1 a m * M) c e = ∑ x, m (c a) x * M (Function.update c a x) e := by
  rw [Matrix.mul_apply]
  symm
  refine sum_of_injOn (Function.update c a) (Function.update_injective c a).injOn (by simp) ?_ ?_
  · intro d _ hd
    obtain ⟨j, hj, hne⟩ : ∃ j, j ≠ a ∧ c j ≠ d j := by
      by_contra hcon
      push Not at hcon
      exact hd ⟨d a, by simp, funext fun j => by
        by_cases hj : j = a
        · subst hj; simp
        · simp [hj, hcon j hj]⟩
    rw [on1, tensor_apply, prod_eq_zero (mem_univ j) (by simp [hj, hne]), zero_mul]
  · intro x _
    rw [on1, tensor_apply, prod_split1 a, prod_eq_one fun j hj => by
      rw [if_neg (ne_of_mem_erase hj), Function.update_of_ne (ne_of_mem_erase hj), Matrix.one_apply_eq]]
    simp

/-- `CZ` from `CNOT` over `ℤ[i]`: the two unnormalized `H` leave a factor `2`. -/
theorem hMat_cnot_hMat (a b : Fin n) (h : a ≠ b) :
    (Gate.H b).mat * (Gate.CNOT a b h).mat * (Gate.H b).mat = (2 : GaussianInt) • (Gate.CZ a b h).mat := by
  ext1 c e
  rw [Matrix.mul_assoc, show (Gate.H b).mat = on1 b hMat from rfl, on1_mul]
  simp only [cnot_mul]
  have hx : ∀ x, on1 b hMat (flip a b (Function.update c b x)) e =
      hMat (x + c a) (e b) * ∏ j ∈ univ.erase b, (1 : Matrix (ZMod 2) (ZMod 2) GaussianInt) (c j) (e j) := by
    intro x
    rw [on1, tensor_apply, prod_split1 b]
    congr 1
    · simp [flip, h]
    · exact prod_congr rfl fun j hj => by
        have hb := ne_of_mem_erase hj
        rw [if_neg hb, show flip a b (Function.update c b x) j = c j by simp [flip, hb]]
  have hz : (Gate.CZ a b h).mat c e = iu (dbl (c a * c b)) *
      ((1 : Matrix (ZMod 2) (ZMod 2) GaussianInt) (c b) (e b) *
        ∏ j ∈ univ.erase b, (1 : Matrix (ZMod 2) (ZMod 2) GaussianInt) (c j) (e j)) := by
    rw [← prod_split1 b (fun j => (1 : Matrix (ZMod 2) (ZMod 2) GaussianInt) (c j) (e j)),
      ← tensor_apply (fun _ => 1), tensor_one]
    simp [Gate.mat, Matrix.diagonal_apply, Matrix.one_apply]
  have key : ∀ p q r : ZMod 2, ∑ x, hMat q x * hMat (x + p) r =
      2 * (iu (dbl (p * q)) * (1 : Matrix (ZMod 2) (ZMod 2) GaussianInt) q r) := by decide
  simp only [hx, ← mul_assoc, ← sum_mul]
  rw [key, Matrix.smul_apply, hz, smul_eq_mul]
  ring

/-! ## Over `ℂ` -/

/-- The squared scale of the integer matrix: `2` for `H`, `1` for the rest. -/
def Gate.scale : Gate n → ℕ
  | H _ => 2
  | _ => 1

theorem on1_unitary (a : Fin n) (m : Matrix (ZMod 2) (ZMod 2) GaussianInt) (s : ℕ)
    (h : m * mᴴ = (s : GaussianInt) • 1) : on1 a m * (on1 a m)ᴴ = (s : GaussianInt) • 1 := by
  have ht : (on1 a m)ᴴ = on1 a mᴴ := by
    ext1 c b
    simp only [on1, tensor_apply, Matrix.conjTranspose_apply, star_prod]
    exact prod_congr rfl fun j _ => by
      by_cases hj : j = a
      · simp [hj]
      · simp [hj, Matrix.one_apply, eq_comm, apply_ite star]
  rw [ht, on1, on1, tensor_mul, ← tensor_one]
  ext1 c b
  simp only [tensor_apply, Matrix.smul_apply, smul_eq_mul]
  rw [prod_split1 a, prod_split1 a (fun j => (1 : Matrix _ _ GaussianInt) (c j) (b j)), ← mul_assoc]
  congr 1
  · simp [h]
  · exact prod_congr rfl fun j hj => by simp [ne_of_mem_erase hj]

theorem mat_unitary (G : Gate n) : G.mat * G.matᴴ = (G.scale : GaussianInt) • 1 := by
  cases G with
  | H a => exact on1_unitary a _ 2 (by decide)
  | S a => exact on1_unitary a _ 1 (by decide)
  | X a => exact on1_unitary a _ 1 (by decide)
  | Y a => exact on1_unitary a _ 1 (by decide)
  | Z a => exact on1_unitary a _ 1 (by decide)
  | CZ a b h =>
    rw [Gate.mat, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    have : (fun e : Fin n → ZMod 2 => iu (dbl (e a * e b)) * star (fun e : Fin n → ZMod 2 =>
        iu (dbl (e a * e b))) e) = fun _ => 1 :=
      funext fun e => (by decide : ∀ p q, iu (dbl (p * q)) * star (iu (dbl (p * q))) = 1) (e a) (e b)
    rw [this]; simp [Gate.scale]
  | CNOT a b h =>
    ext1 c e
    rw [cnot_mul]
    have : (e = flip a b (flip a b c)) ↔ c = e := by rw [flip_flip h, eq_comm]
    simp only [Gate.mat, Matrix.of_apply, Matrix.conjTranspose_apply, this, Gate.scale, apply_ite star]
    simp [Matrix.one_apply]

/-- Gaussian integers as complex numbers. -/
abbrev cx : GaussianInt →+* ℂ := GaussianInt.toComplex

/-- The matrix of a Pauli over `ℂ`. -/
noncomputable def decodeC (P : Pauli n) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ := (decode P).map cx

/-- The gate's unitary: `1/√2` for `H`, and the integer matrix for the rest. -/
noncomputable def Gate.matC (G : Gate n) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  ((Real.sqrt G.scale : ℂ))⁻¹ • G.mat.map cx

theorem decodeC_mul (P Q : Pauli n) : decodeC (P * Q) = decodeC P * decodeC Q := by
  rw [decodeC, decode_mul, Matrix.map_mul]; rfl

theorem decodeC_one : decodeC (1 : Pauli n) = 1 := by
  rw [decodeC, decode_one]; exact Matrix.map_one _ (map_zero _) (map_one _)

theorem map_cx_conjTranspose {m : Type*} (M : Matrix m m GaussianInt) : Mᴴ.map cx = (M.map cx)ᴴ := by
  ext1 c b
  simp only [Matrix.map_apply, Matrix.conjTranspose_apply]
  exact GaussianInt.toComplex_star _

theorem matC_unitary (G : Gate n) : G.matC * G.matCᴴ = 1 := by
  have h := congrArg (fun M => M.map cx) (mat_unitary G)
  simp only [Matrix.map_mul, map_cx_conjTranspose] at h
  have hs : (0 : ℝ) < G.scale := by cases G <;> norm_num [Gate.scale]
  rw [Gate.matC, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [h]
  ext1 c b
  have hq : (Real.sqrt G.scale : ℂ) * Real.sqrt G.scale = G.scale := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs.le]; simp
  have hne : (Real.sqrt G.scale : ℂ) ≠ 0 := by simpa using (Real.sqrt_pos.2 hs).ne'
  by_cases hcb : c = b
  · subst hcb
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, map_natCast,
      star_inv₀, Complex.star_def, Complex.conj_ofReal]
    field_simp
    rw [sq, hq]
  · simp [Matrix.one_apply_ne hcb]

/-- **Matrix agreement**: the row rule of a gate is conjugation by its unitary, for every `n`. -/
theorem decodeC_act (G : Gate n) (P : Pauli n) : decodeC (P.act G) = G.matC * decodeC P * G.matCᴴ := by
  have h := congrArg (fun M => M.map cx) (mat_decode G P)
  simp only [Matrix.map_mul] at h
  have h' : G.matC * decodeC P = decodeC (P.act G) * G.matC := by
    rw [Gate.matC, Matrix.smul_mul, Matrix.mul_smul]; exact congrArg _ h
  rw [h', Matrix.mul_assoc, matC_unitary, Matrix.mul_one]

/-- **`CZ` is `CNOT` between two `H` on the target**, as unitaries, for every `n`. -/
theorem matC_H_CNOT_H (a b : Fin n) (h : a ≠ b) :
    (Gate.H b).matC * (Gate.CNOT a b h).matC * (Gate.H b).matC = (Gate.CZ a b h).matC := by
  have hm := congrArg (fun M => M.map cx) (hMat_cnot_hMat a b h)
  simp only [Matrix.map_mul] at hm
  have hs : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  have h2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * 2 = 1 := by
    rw [← mul_inv, hs]; norm_num
  simp only [Gate.matC, Gate.scale, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, inv_one, one_smul,
    Nat.cast_ofNat, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hm]
  ext1 c e
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_ofNat]
  rw [← mul_assoc, h2, one_mul]

end CliffordMachine
