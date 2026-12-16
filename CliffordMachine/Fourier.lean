import CliffordMachine.Phases
import CliffordMachine.Hilbert
import CliffordMachine.Cost

/-!
# The Fourier transform inside the Clifford machine

Over the group `(ZMod 2)^n` the Fourier transform is the Walsh--Hadamard transform, `H` on every qubit. It
is already in the gate set, so it asks for no machinery of its own:

* **the layer is the transform** (`hLayer_matC`): the product of the `n` unitaries `H a` is `fourierMat n`,
  the matrix `(-1)^(c·b) / √2^n`;
* **on the tableau it is a swap** (`act_hLayer`, `fourier_row`): the layer sends a row to `hAllRow`, which
  exchanges the `x` and `z` columns and XORs the `Y` count into the sign. In the packed layout that is a
  relabeling of the column words, not a kernel;
* **the transform of a stabilizer state is a stabilizer state** (`Tracks.fourier`, `Valid.fourier`), whose
  tableau is the old one swapped;
* **the modes are read off the tableau** (`Tracks.fourier_support`): a stabilizer with no `z` bits kills
  every Fourier amplitude off the hyperplane its `x` column names. No state vector is needed to say where
  the weight is;
* **the two bases are complementary** (`fourier_abs`, `fourier_normSq`): every entry has the same modulus
  `2^(−n/2)`, so the `Z` and `X` bases are mutually unbiased and a state sharp in one is flat in the other.
  Lengths are kept (`len2_fourier`), which is Parseval here;
* **it costs `2n` bit operations a row** (`hAllProg_cost`), all of it one parity: the swap of the `x` and
  `z` columns is rewiring, which this model charges nothing for. On the tableau that is `4n²` operations
  and `2n` deep with one processor per row (`hAllProg_tableau_cost`, `hAllProg_depth`).

The other Fourier transform, over `ZMod (2^n)`, is not here and cannot be. `QFT` over `ZMod 2` is `H`;
over `ZMod 4` it already falls off the quarter-turn lattice (`qft4_not_clifford`), by the same kind of
argument as `t_not_pauli`: conjugating `Z` by it gives a matrix with eight nonzero entries, and a two-qubit
Pauli string has four. The statement is in the form `U · P = Q · U` that `mat_decode` gives a Clifford gate.
-/

namespace CliffordMachine

open Finset Matrix Sum

variable {n : ℕ}

/-! ## Tensor products of one matrix per qubit -/

/-- A scalar on every factor comes out as their product. -/
theorem tensor_smul {R : Type*} [CommRing R] (c : Fin n → R)
    (f : Fin n → Matrix (ZMod 2) (ZMod 2) R) :
    tensor (fun j => c j • f j) = (∏ j, c j) • tensor f := by
  ext1 b e
  simp only [tensor_apply, Matrix.smul_apply, smul_eq_mul, ← prod_mul_distrib]

theorem tensor_conjTranspose {R : Type*} [CommRing R] [StarRing R]
    (f : Fin n → Matrix (ZMod 2) (ZMod 2) R) : (tensor f)ᴴ = tensor fun j => (f j)ᴴ := by
  ext1 c b
  simp only [tensor_apply, Matrix.conjTranspose_apply, star_prod]

/-! ## The Walsh--Hadamard matrix -/

/-- `H` on every qubit, without its `1/√2` per qubit: the entry is `(−1)^(c·b)`. -/
def hAll (n : ℕ) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) GaussianInt :=
  tensor fun _ : Fin n => hMat

theorem hAll_apply (c b : Fin n → ZMod 2) : hAll n c b = iu (dbl (∑ j, c j * b j)) := by
  rw [hAll, tensor_apply, map_sum, iu_sum]
  rfl

theorem hAll_unitary : hAll n * (hAll n)ᴴ = ((2 : GaussianInt) ^ n) • 1 := by
  have h : (fun _ : Fin n => hMat * hMatᴴ)
      = fun _ : Fin n => (2 : GaussianInt) • (1 : Matrix (ZMod 2) (ZMod 2) GaussianInt) :=
    funext fun _ => by decide
  rw [hAll, tensor_conjTranspose, tensor_mul, h, tensor_smul, tensor_one, prod_const, card_univ,
    Fintype.card_fin]

/-! ## What it does to a Pauli -/

/-- The `H` layer on a Pauli: swap `x` and `z` on every qubit, with a sign for every `Y`. -/
def hPauli (P : Pauli n) : Pauli n :=
  ⟨P.k + dbl (∑ j, (P.p j).1 * (P.p j).2), fun j => hBit (P.p j)⟩

/-- **The rule is the matrix**, over `ℤ[i]` and for every `n`: `W · P = (hPauli P) · W`. -/
theorem hAll_decode (P : Pauli n) : hAll n * decode P = decode (hPauli P) * hAll n := by
  have hm : ∀ u : Pauli1, hMat * σ u = iu (dbl (u.1 * u.2)) • (σ (hBit u) * hMat) := by decide
  have hs : ∏ j, iu (dbl ((P.p j).1 * (P.p j).2)) = iu (dbl (∑ j, (P.p j).1 * (P.p j).2)) := by
    rw [map_sum, iu_sum]
  simp only [hAll, decode, hPauli, Matrix.mul_smul, Matrix.smul_mul, tensor_mul, hm]
  rw [tensor_smul, hs, smul_smul, iu_add]

/-! ## Over `ℂ` -/

/-- **The Fourier transform over `(ZMod 2)^n`**: the entry is `(−1)^(c·b) / √2^n`. -/
noncomputable def fourierMat (n : ℕ) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  ((Real.sqrt 2 ^ n : ℝ) : ℂ)⁻¹ • (hAll n).map cx

theorem sqrt_two_pow_pos : (0 : ℝ) < Real.sqrt 2 ^ n := pow_pos (Real.sqrt_pos.2 (by norm_num)) n

theorem sqrt_two_pow_sq : ((Real.sqrt 2 ^ n : ℝ) : ℂ) * ((Real.sqrt 2 ^ n : ℝ) : ℂ)
    = ((2 : ℂ) ^ n) := by
  rw [← Complex.ofReal_mul, ← mul_pow, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

theorem fourierMat_unitary : fourierMat n * (fourierMat n)ᴴ = 1 := by
  have h := congrArg (fun M => M.map cx) (hAll_unitary (n := n))
  simp only [Matrix.map_mul, map_cx_conjTranspose] at h
  have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
  rw [fourierMat, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]
  ext1 c b
  have hm : (((2 : GaussianInt) ^ n) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) GaussianInt)).map
      cx c b = ((2 : ℂ) ^ n) * (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) c b := by
    by_cases hcb : c = b
    · subst hcb
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        map_pow, map_ofNat]
    · simp [Matrix.one_apply_ne hcb]
  simp only [Matrix.smul_apply, hm, smul_eq_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv, sqrt_two_pow_sq, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

/-- **The Fourier transform conjugates a Pauli to a Pauli**, in the form a row rule takes. -/
theorem fourier_mat (P : Pauli n) : fourierMat n * decodeC P = decodeC (hPauli P) * fourierMat n := by
  have h := congrArg (fun M => M.map cx) (hAll_decode P)
  simp only [Matrix.map_mul] at h
  rw [fourierMat, Matrix.smul_mul, Matrix.mul_smul, decodeC, decodeC]
  exact congrArg _ h

/-! ## What it does to a row -/

/-- The `H` layer on a row: swap the `x` and `z` columns, and XOR the `Y` count into the sign. -/
def hAllRow (P : Row n) : Row n := ⟨fun j => hBit (P.p j), P.r + ∑ j, (P.p j).1 * (P.p j).2⟩

theorem hAllRow_toPauli (P : Row n) : (hAllRow P).toPauli = hPauli P.toPauli := by
  ext1
  · exact map_add dbl _ _
  · rfl

theorem fourier_row (P : Row n) : fourierMat n * P.mat = (hAllRow P).mat * fourierMat n := by
  rw [Row.mat, Row.mat, hAllRow_toPauli]
  exact fourier_mat _

/-- The conjugation form, using that `fourierMat` is unitary. -/
theorem fourier_conj (P : Row n) :
    fourierMat n * P.mat * (fourierMat n)ᴴ = (hAllRow P).mat := by
  rw [fourier_row, Matrix.mul_assoc, fourierMat_unitary, Matrix.mul_one]

/-- Swapping `x` and `z` on both strings keeps which of them commute. -/
theorem symp_hBit (u v : Bits n) : symp (fun j => hBit (u j)) (fun j => hBit (v j)) = symp u v :=
  sum_congr rfl fun j _ => (by decide : ∀ u v : Pauli1, symp1 (hBit u) (hBit v) = symp1 u v) _ _

/-- The swapped tableau is a tableau. -/
theorem Valid.fourier {T : Tableau n} (h : Valid T) : Valid (fun i => hAllRow (T i)) where
  stab i j := (symp_hBit _ _).trans (h.stab i j)
  destab i j := (symp_hBit _ _).trans (h.destab i j)
  pair i j := (symp_hBit _ _).trans (h.pair i j)

/-- **The Fourier transform of a stabilizer state is a stabilizer state**, and its tableau is the old one
with the `x` and `z` columns swapped. -/
theorem Tracks.fourier {T : Tableau n} {ψ : State n} (h : Tracks T ψ) :
    Tracks (fun i => hAllRow (T i)) (fourierMat n *ᵥ ψ) := fun i => by
  change (hAllRow (T (inr i))).mat *ᵥ _ = _
  rw [Matrix.mulVec_mulVec, ← fourier_row, ← Matrix.mulVec_mulVec]
  exact congrArg _ (h i)

/-! ## The layer of `H` gates is the transform -/

theorem prod_on1 {R : Type*} [CommRing R] (m : Matrix (ZMod 2) (ZMod 2) R) :
    ∀ l : List (Fin n), l.Nodup →
      (l.map fun a => on1 a m).prod = tensor fun j => if j ∈ l then m else 1
  | [], _ => by
    simp only [List.map_nil, List.prod_nil, List.not_mem_nil, if_false]
    exact tensor_one.symm
  | a :: l, hl => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, prod_on1 m l hl.2, on1, tensor_mul]
    congr 1
    funext j
    by_cases hj : j = a
    · subst hj
      rw [if_pos rfl, if_neg hl.1, mul_one, if_pos (List.mem_cons_self ..)]
    · rw [if_neg hj, one_mul]
      simp only [List.mem_cons, hj, false_or]

theorem prod_on1_univ {R : Type*} [CommRing R] (m : Matrix (ZMod 2) (ZMod 2) R) :
    ((List.finRange n).map fun a => on1 a m).prod = tensor fun _ : Fin n => m := by
  rw [prod_on1 m _ (List.nodup_finRange n)]
  exact congrArg tensor (funext fun j => if_pos (List.mem_finRange j))

theorem prod_smul_list {α : Type*} (c : ℂ) (l : List α)
    (f : α → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    (l.map fun a => c • f a).prod = c ^ l.length • (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.length_cons,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_succ]

theorem prod_map_cx {α : Type*} (l : List α)
    (M : α → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) GaussianInt) :
    (l.map fun a => (M a).map cx).prod = ((l.map M).prod).map cx := by
  induction l with
  | nil => simp [Matrix.map_one cx (map_zero cx) (map_one cx)]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, ← Matrix.map_mul]

/-- **The `H` layer is the Fourier transform**: the product of the `n` unitaries `H a` is `fourierMat n`. -/
theorem hLayer_matC : ((List.finRange n).map fun a => (Gate.H a).matC).prod = fourierMat n := by
  have h1 : ∀ a : Fin n, (Gate.H a).matC = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ((on1 a hMat).map cx) := by
    intro a
    simp [Gate.matC, Gate.mat, Gate.scale]
  simp only [h1]
  rw [prod_smul_list, prod_map_cx, prod_on1_univ, List.length_finRange, fourierMat, hAll]
  congr 1
  push_cast
  rw [inv_pow]

/-! ## The layer on a row -/

theorem act_H_list : ∀ l : List (Fin n), l.Nodup → ∀ P : Row n,
    l.foldl (fun P a => P.act (.H a)) P
      = ⟨fun j => if j ∈ l then hBit (P.p j) else P.p j,
         P.r + (l.map fun a => (P.p a).1 * (P.p a).2).sum⟩
  | [], _, P => by simp
  | a :: l, hl, P => by
    rw [List.nodup_cons] at hl
    rw [List.foldl_cons, act_H_list l hl.2]
    have hb : ∀ j, (P.act (Gate.H a)).p j = if j = a then hBit (P.p j) else P.p j := fun j => by
      simp only [Row.act, Gate.bits, at1]
    have hr : (P.act (Gate.H a)).r = P.r + (P.p a).1 * (P.p a).2 := rfl
    refine Row.ext (funext fun j => ?_) ?_
    · dsimp only
      by_cases hj : j ∈ l
      · have hja : j ≠ a := fun e => hl.1 (by rwa [e] at hj)
        rw [if_pos hj, hb j, if_neg hja, if_pos (List.mem_cons_of_mem a hj)]
      · rw [if_neg hj, hb j]
        by_cases hja : j = a
        · subst hja; simp
        · rw [if_neg hja]; simp [hja, hj]
    · dsimp only
      have hm : (l.map fun b => ((P.act (Gate.H a)).p b).1 * ((P.act (Gate.H a)).p b).2)
          = l.map fun b => (P.p b).1 * (P.p b).2 :=
        List.map_congr_left fun b hb' => by
          rw [hb b, if_neg (fun e => hl.1 (by rwa [e] at hb'))]
      rw [hm, hr, List.map_cons, List.sum_cons, add_assoc]

/-- **The layer is the swap, on the tableau**: `H` on every qubit sends a row to `hAllRow`. -/
theorem act_hLayer (P : Row n) :
    (List.finRange n).foldl (fun P a => P.act (.H a)) P = hAllRow P := by
  rw [act_H_list _ (List.nodup_finRange n)]
  refine Row.ext (funext fun j => ?_) ?_
  · dsimp only
    rw [if_pos (List.mem_finRange j)]
    rfl
  · dsimp only
    rw [hAllRow, Fin.sum_univ_def]

/-! ## The modes, read off the tableau -/

theorem σ_zType : ∀ z b : ZMod 2, σ (0, z) b b = iu (dbl (z * b)) := by decide

theorem σ_eq_zero (u : Pauli1) (c b : ZMod 2) (h : c ≠ b + u.1) : σ u c b = 0 := if_neg h

theorem σ_zType_ne (z c b : ZMod 2) (h : c ≠ b) : σ (0, z) c b = 0 :=
  σ_eq_zero _ _ _ (by simpa using h)

/-- A row with no `x` bits is diagonal: its sign on the string `b` is `(−1)^(r + Σ z_j b_j)`. -/
theorem zType_mat {P : Row n} (hx : ∀ j, (P.p j).1 = 0) :
    P.mat = Matrix.diagonal fun b => cx (iu (dbl (P.r + ∑ j, (P.p j).2 * b j))) := by
  have hp : ∀ j, P.p j = (0, (P.p j).2) := fun j => Prod.ext (hx j) rfl
  ext1 c b
  simp only [Row.mat, decodeC, decode, Row.toPauli, Matrix.map_apply, Matrix.smul_apply, tensor_apply,
    smul_eq_mul]
  by_cases h : c = b
  · subst h
    rw [Matrix.diagonal_apply_eq]
    congr 1
    rw [map_add, iu_add]
    congr 1
    rw [map_sum, iu_sum]
    exact prod_congr rfl fun j _ => by rw [hp j]; exact σ_zType _ _
  · rw [Matrix.diagonal_apply_ne _ h]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    rw [prod_eq_zero (mem_univ j) (by rw [hp j]; exact σ_zType_ne _ _ _ hj), mul_zero, map_zero]

/-- A `Z`-type row that fixes a state kills every amplitude off its hyperplane. -/
theorem Row.Fixes.support {P : Row n} {φ : State n} (hx : ∀ j, (P.p j).1 = 0) (h : P.Fixes φ)
    {b : Fin n → ZMod 2} (hb : P.r + ∑ j, (P.p j).2 * b j = 1) : φ b = 0 := by
  have hv := congrFun h b
  rw [zType_mat hx, Matrix.mulVec_diagonal, hb, show iu (dbl (1 : ZMod 2)) = -1 from rfl, map_neg,
    map_one] at hv
  have h2 : (2 : ℂ) * φ b = 0 := by linear_combination -hv
  simpa using h2

/-- **The Fourier modes are read off the tableau**: a stabilizer with no `z` bits kills every Fourier
amplitude off the hyperplane its `x` column names. No state vector is consulted. -/
theorem Tracks.fourier_support {T : Tableau n} {ψ : State n} (h : Tracks T ψ) (i : Fin n)
    (hz : ∀ j, ((T (inr i)).p j).2 = 0) {b : Fin n → ZMod 2}
    (hb : (T (inr i)).r + ∑ j, ((T (inr i)).p j).1 * b j = 1) :
    (fourierMat n *ᵥ ψ) b = 0 := by
  have hr : (hAllRow (T (inr i))).r = (T (inr i)).r := by
    simp only [hAllRow]
    rw [sum_eq_zero fun j _ => by rw [hz j, mul_zero], add_zero]
  refine Row.Fixes.support (P := hAllRow (T (inr i))) (fun j => hz j) (h.fourier i) ?_
  rw [hr]
  exact hb

/-- The transform of `|0…0⟩` is flat: every mode carries the same amplitude. -/
theorem fourier_ket0 :
    fourierMat n *ᵥ (ket0 : State n) = fun _ => ((Real.sqrt 2 ^ n : ℝ) : ℂ)⁻¹ := by
  funext b
  rw [ket0, Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, fourierMat, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    hAll_apply]
  simp

/-! ## Complementarity -/

theorem sqrt_two_pow_mul_self : (Real.sqrt 2 ^ n) * (Real.sqrt 2 ^ n) = 2 ^ n := by
  rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]

/-- **Every entry has the same modulus.** The `Z` basis and the Fourier basis are mutually unbiased: no
string of one is any nearer a string of the other. -/
theorem fourier_abs (c b : Fin n → ZMod 2) :
    ‖fourierMat n c b‖ = ((Real.sqrt 2 ^ n : ℝ))⁻¹ := by
  rw [fourierMat, Matrix.smul_apply, Matrix.map_apply, hAll_apply, smul_eq_mul, norm_mul]
  have h : ‖cx (iu (dbl (∑ j, c j * b j)))‖ = 1 := by
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (∑ j, c j * b j) with ht | ht <;> rw [ht]
    · rw [show iu (dbl (0 : ZMod 2)) = 1 from rfl, map_one, norm_one]
    · rw [show iu (dbl (1 : ZMod 2)) = -1 from rfl, map_neg, map_one, norm_neg, norm_one]
  rw [h, mul_one, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sqrt_two_pow_pos (n := n))]

/-- The same as a probability: reading a basis string in the other basis has chance `2^(−n)`, whatever the
two strings are. -/
theorem fourier_normSq (c b : Fin n → ZMod 2) :
    ‖fourierMat n c b‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
  rw [fourier_abs, inv_pow, sq, sqrt_two_pow_mul_self]

/-- **Parseval**: the transform keeps the length, so it changes no probability. -/
theorem len2_fourier (ψ : State n) : len2 (fourierMat n *ᵥ ψ) = len2 ψ := by
  have hu : (fourierMat n)ᴴ * fourierMat n = 1 := mul_eq_one_comm.1 fourierMat_unitary
  apply Complex.ofReal_injective
  rw [len2_eq, len2_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hu,
    Matrix.one_mulVec]

/-! ## What the layer costs

The `n` gates of the layer act on different qubits, so they can be taken in one pass over the row: an `AND`
per qubit for the `Y` mask, then the parity of that mask into the sign. The swap of the `x` and `z` columns
is rewiring and is charged nothing, as `Cost.lean`'s `hRow` already charges nothing for one qubit's swap.
-/

theorem natCast_val_sum (x : Fin n → ZMod 2) : ((∑ j, (x j).val : ℕ) : ZMod 2) = ∑ j, x j := by
  rw [Nat.cast_sum]
  exact sum_congr rfl fun j _ => (by decide : ∀ y : ZMod 2, ((y.val : ℕ) : ZMod 2) = y) _

/-- The `Y` mask of a row: one `AND` per qubit. -/
def yMask (P : Row n) : Counted (Fin n → ZMod 2) :=
  ⟨fun j => (andB (P.p j).1 (P.p j).2).val, ∑ j, (andB (P.p j).1 (P.p j).2).cost⟩

/-- **The whole layer on one row**: the `Y` mask, its parity into the sign, and the free swap. -/
def hAllProg (P : Row n) : Counted (Row n) :=
  ⟨⟨fun j => hBit (P.p j), P.r + (((popcount (yMask P).val).val : ℕ) : ZMod 2)⟩,
   (yMask P).cost + (popcount (yMask P).val).cost⟩

/-- The program computes the layer. -/
theorem hAllProg_val (P : Row n) : (hAllProg P).val = hAllRow P := by
  refine Row.ext rfl ?_
  change P.r + ((∑ j, ((andB (P.p j).1 (P.p j).2).val).val : ℕ) : ZMod 2) = P.r + _
  rw [natCast_val_sum]
  rfl

/-- **The layer costs `2n` bit operations a row**: `n` `AND`s and one popcount. By comparison the `n`
gates taken one at a time cost `14n` a row (`rowProg_cost_le`). -/
theorem hAllProg_cost (P : Row n) : (hAllProg P).cost = 2 * n := by
  change (∑ _j : Fin n, 1) + n = 2 * n
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  ring

theorem hAllProg_tableau_val (T : Tableau n) : (onAll hAllProg T).val = fun i => hAllRow (T i) :=
  funext fun i => hAllProg_val (T i)

/-- **The transform on the tableau is `4n²` bit operations**, against the `2ⁿ` amplitudes a dense
Walsh--Hadamard transform would touch. -/
theorem hAllProg_tableau_cost (T : Tableau n) : (onAll hAllProg T).cost = 4 * n ^ 2 := by
  change (∑ i : Fin n ⊕ Fin n, (hAllProg (T i)).cost) = 4 * n ^ 2
  rw [sum_congr rfl fun i _ => hAllProg_cost (T i), sum_const, card_univ, Fintype.card_sum,
    Fintype.card_fin, smul_eq_mul]
  ring

/-- **And `2n` deep**, with one processor per row. The depth is the parity, not the swap: with one
processor per qubit as well the `AND`s are one step and the parity a tree, but this model counts bit
operations along a row. -/
theorem hAllProg_depth (T : Tableau n) : onAllDepth hAllProg T ≤ 2 * n :=
  Finset.sup_le fun i _ => le_of_eq (hAllProg_cost (T i))

/-! ## The other Fourier transform: `ZMod 4` leaves the lattice -/

/-- The number a two-qubit string stands for, qubit `0` the high bit. -/
def val2 (e : Fin 2 → ZMod 2) : ℕ := 2 * (e 0).val + (e 1).val

/-- **The QFT over `ZMod 4`** on two qubits: the entry is `i^(jk)/2`. -/
noncomputable def qft4 : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ :=
  Matrix.of fun c b => (2 : ℂ)⁻¹ * Complex.I ^ (val2 c * val2 b)

theorem qft4_apply (c b : Fin 2 → ZMod 2) :
    qft4 c b = (2 : ℂ)⁻¹ * Complex.I ^ (val2 c * val2 b) := rfl

/-- A Pauli moves a basis string by its `x` bits: every other entry is zero. -/
theorem decodeC_eq_zero {P : Pauli n} {c e : Fin n → ZMod 2} (h : e ≠ c + fun j => (P.p j).1) :
    decodeC P c e = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  have hne : c j ≠ e j + (P.p j).1 := fun hc => hj (by
    rw [Pi.add_apply, hc, add_assoc, two_smul_bit, add_zero])
  rw [decodeC, Matrix.map_apply, decode, Matrix.smul_apply, tensor_apply,
    prod_eq_zero (mem_univ j) (σ_eq_zero _ _ _ hne), smul_zero, map_zero]

/-- **The QFT over `ZMod 4` has no row rule**: no Pauli `Q` satisfies `F · Z₀ = Q · F`, the shape
`mat_decode` gives a Clifford gate. Over `ZMod 2` the transform is `H`, which has one; two levels up it is
gone, and `Tracks.fourier` has no counterpart there. -/
theorem qft4_not_clifford : ¬ ∃ Q : Pauli 2, qft4 * (zRow 0 0).mat = decodeC Q * qft4 := by
  rintro ⟨Q, hQ⟩
  set x : Fin 2 → ZMod 2 := fun j => (Q.p j).1 with hxdef
  have hz : ∀ e : Fin 2 → ZMod 2, e ≠ x → decodeC Q 0 e = 0 := fun e he =>
    decodeC_eq_zero (by rw [zero_add, ← hxdef]; exact he)
  -- the right-hand product has one term: the Pauli moves `0` to `x`
  have hR : ∀ b, (decodeC Q * qft4) 0 b = decodeC Q 0 x * qft4 x b := fun b => by
    rw [Matrix.mul_apply]
    exact sum_eq_single x (fun e _ he => by rw [hz e he, zero_mul]) (by simp)
  -- the left-hand product is the diagonal sign of `Z` on qubit `0`
  have hL : ∀ b : Fin 2 → ZMod 2,
      (qft4 * (zRow (0 : Fin 2) 0).mat) (0 : Fin 2 → ZMod 2) b
        = qft4 0 b * (if b 0 = 0 then (1 : ℂ) else -1) := fun b => by
    rw [zRow_mat, Matrix.mul_diagonal]
  have key : ∀ b : Fin 2 → ZMod 2,
      qft4 0 b * (if b 0 = 0 then (1 : ℂ) else -1) = decodeC Q 0 x * qft4 x b := fun b => by
    rw [← hL, ← hR, hQ]
  have hhalf : (2 : ℂ)⁻¹ ≠ 0 := by norm_num
  have hv0 : val2 0 = 0 := by decide
  have hcol0 : ∀ c : Fin 2 → ZMod 2, qft4 c 0 = (2 : ℂ)⁻¹ := fun c => by
    rw [qft4_apply, hv0, Nat.mul_zero, pow_zero, mul_one]
  -- with `b = 0` every entry is `1/2`, so the Pauli's entry is `1`
  have h0 : decodeC Q 0 x = 1 := by
    have hk := key 0
    rw [hcol0, hcol0, Pi.zero_apply, if_pos rfl, mul_one] at hk
    exact (mul_right_cancel₀ hhalf (by rw [one_mul]; exact hk)).symm
  -- with `b = 01` the entry `i^(val x)` must be `1`, so `x = 0`
  have hI : Complex.I ^ val2 x = 1 := by
    have hk := key ![0, 1]
    rw [h0, one_mul] at hk
    simp only [qft4_apply, hv0, pow_zero, mul_one,
      (by decide : val2 ![0, 1] = 1), (by decide : (![0, 1] : Fin 2 → ZMod 2) 0 = 0),
      if_true] at hk
    exact mul_left_cancel₀ hhalf (by rw [mul_one]; exact hk.symm)
  have hx0 : x = 0 := by
    have hb : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    rcases hb (x 0) with h0' | h0' <;> rcases hb (x 1) with h1' | h1'
    · refine funext fun j => ?_
      rw [Pi.zero_apply]
      fin_cases j
      exacts [h0', h1']
    · rw [show val2 x = 1 from by rw [val2, h0', h1']; decide, pow_one] at hI
      norm_num [Complex.ext_iff] at hI
    · rw [show val2 x = 2 from by rw [val2, h0', h1']; decide, Complex.I_sq] at hI
      norm_num at hI
    · rw [show val2 x = 3 from by rw [val2, h0', h1']; decide,
        show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq] at hI
      norm_num [Complex.ext_iff] at hI
  -- with `b = 10` the sign is `−1` on the left and `+1` on the right
  have hk := key ![1, 0]
  rw [h0, one_mul, hx0] at hk
  simp only [qft4_apply, hv0, Nat.zero_mul, pow_zero, mul_one,
    (by decide : (![1, 0] : Fin 2 → ZMod 2) 0 = 1), if_neg (by decide : ¬ (1 : ZMod 2) = 0)] at hk
  norm_num at hk

end CliffordMachine
