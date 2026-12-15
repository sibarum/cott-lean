import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic

/-!
# Pauli strings as bits

A single-qubit Pauli is a pair of bits `(x, z)`: `I = (0,0)`, `X = (1,0)`, `Z = (0,1)`, `Y = (1,1)`.

Two types carry strings of them:

* `Pauli n` is `i^k · P` with `k : ZMod 4`. It is a group, and multiplication never loses a phase.
* `Row n` is `(−1)^r · P` with one sign bit: a row of the tableau, which is what the kernels store.

A row is a Pauli by `Row.toPauli`. The product of two rows is a row exactly when they commute
(`total_even_iff`), and then `Row.mul`, the rule of `rowsum`, is the group's product (`toPauli_mul`).
That is the reason one sign bit is enough for the stabilizers.
-/

namespace CliffordMachine

open Finset

/-! ## One qubit -/

/-- The bits `(x, z)` of a single-qubit Pauli. Addition is XOR on both. -/
abbrev Pauli1 := ZMod 2 × ZMod 2

/-- A sign bit as an exponent of `i`: `(−1)^r = i^(2r)`. -/
def dbl : ZMod 2 →+ ZMod 4 where
  toFun r := if r = 0 then 0 else 2
  map_zero' := by decide
  map_add' := by decide

theorem dbl_injective : Function.Injective dbl := by decide

/-- The phase exponent of the product of two single-qubit Paulis, by cases on the first, as an integer. -/
def gInt (u v : Pauli1) : ℤ :=
  if u.1 = 0 then
    if u.2 = 0 then 0 else v.1.val * (1 - 2 * v.2.val)
  else
    if u.2 = 0 then v.2.val * (2 * v.1.val - 1) else v.2.val - v.1.val

/-- The phase exponent in `ZMod 4`. -/
def g (u v : Pauli1) : ZMod 4 := gInt u v

/-- `g` is always `−1`, `0` or `1`. -/
theorem gInt_range : ∀ u v, gInt u v = -1 ∨ gInt u v = 0 ∨ gInt u v = 1 := by decide

/-- The symplectic product of two single-qubit Paulis. -/
def symp1 (u v : Pauli1) : ZMod 2 := u.1 * v.2 + u.2 * v.1

theorem g_zero_left : ∀ u, g 0 u = 0 := by decide
theorem g_zero_right : ∀ u, g u 0 = 0 := by decide
theorem g_self : ∀ u, g u u = 0 := by decide

/-- Associativity of the product, read on the phases. -/
theorem g_cocycle : ∀ u v w : Pauli1, g u v + g (u + v) w = g v w + g u (v + w) := by decide

/-- Swapping the two factors costs `−1` exactly when they anticommute. -/
theorem g_swap : ∀ u v, g u v = g v u + dbl (symp1 u v) := by decide

/-- Reduction of a phase exponent mod 2: `0` for the signs `±1`, `1` for `±i`. -/
def parity : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

theorem parity_g : ∀ u v, parity (g u v) = symp1 u v := by decide
theorem parity_dbl : ∀ r, parity (dbl r) = 0 := by decide

/-- The bits where `g = +1`, as a formula in ANDs and XORs. -/
def plusMask (u v : Pauli1) : ZMod 2 :=
  u.1 * u.2 * (v.1 + 1) * v.2 + u.1 * (u.2 + 1) * v.1 * v.2 + (u.1 + 1) * u.2 * v.1 * (v.2 + 1)

/-- The bits where `g = −1`. -/
def minusMask (u v : Pauli1) : ZMod 2 :=
  u.1 * u.2 * v.1 * (v.2 + 1) + u.1 * (u.2 + 1) * (v.1 + 1) * v.2 + (u.1 + 1) * u.2 * v.1 * v.2

theorem g_masks : ∀ u v, g u v = ((plusMask u v).val : ZMod 4) - ((minusMask u v).val : ZMod 4) := by
  decide

/-! ## Strings of bits -/

variable {n : ℕ}

/-- The bits of a Pauli string, without its phase. -/
abbrev Bits (n : ℕ) := Fin n → Pauli1

/-- The symplectic product: `Σ (x_a z'_a + z_a x'_a)` mod 2. -/
def symp (u v : Bits n) : ZMod 2 := ∑ j, symp1 (u j) (v j)

/-- The phase exponent of a product of strings: the sum of `g` over the qubits. -/
def gSum (u v : Bits n) : ZMod 4 := ∑ j, g (u j) (v j)

/-- The sum of `g` is a difference of two popcounts. -/
theorem gSum_popcount (u v : Bits n) :
    gSum u v = ((∑ j, (plusMask (u j) (v j)).val : ℕ) : ZMod 4)
      - ((∑ j, (minusMask (u j) (v j)).val : ℕ) : ZMod 4) := by
  simp only [gSum, g_masks, sum_sub_distrib, Nat.cast_sum]

theorem symp_comm (u v : Bits n) : symp u v = symp v u :=
  sum_congr rfl fun j _ => by simp only [symp1]; ring

theorem symp_add_left (u v w : Bits n) : symp (u + v) w = symp u w + symp v w := by
  simp only [symp, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by simp only [symp1, Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring

theorem symp_add_right (u v w : Bits n) : symp u (v + w) = symp u v + symp u w := by
  rw [symp_comm, symp_add_left, symp_comm v, symp_comm w]

theorem symp_smul_left (c : ZMod 2) (u v : Bits n) : symp (c • u) v = c * symp u v := by
  simp only [symp, mul_sum]
  exact sum_congr rfl fun j _ => by
    simp only [symp1, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem symp_smul_right (c : ZMod 2) (u v : Bits n) : symp u (c • v) = c * symp u v := by
  rw [symp_comm, symp_smul_left, symp_comm]

@[simp] theorem symp_zero_left (v : Bits n) : symp 0 v = 0 := by simp [symp, symp1]
@[simp] theorem symp_zero_right (v : Bits n) : symp v 0 = 0 := by rw [symp_comm, symp_zero_left]

theorem symp_self (u : Bits n) : symp u u = 0 :=
  sum_eq_zero fun j _ => (by decide : ∀ p : Pauli1, symp1 p p = 0) (u j)

theorem symp_sum_left {ι : Type*} (s : Finset ι) (f : ι → Bits n) (v : Bits n) :
    symp (∑ i ∈ s, f i) v = ∑ i ∈ s, symp (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, symp_add_left, ih]

theorem gSum_cocycle (u v w : Bits n) : gSum u v + gSum (u + v) w = gSum v w + gSum u (v + w) := by
  simp only [gSum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => g_cocycle _ _ _

theorem gSum_swap (u v : Bits n) : gSum u v = gSum v u + dbl (symp u v) := by
  simp only [gSum, symp, map_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => g_swap _ _

theorem parity_gSum (u v : Bits n) : parity (gSum u v) = symp u v := by
  simp only [gSum, symp, map_sum, parity_g]

/-! ## The Pauli group, phases in `ZMod 4` -/

/-- `i^k` times the Pauli string with the given bits. -/
@[ext] structure Pauli (n : ℕ) where
  /-- The exponent of `i`. -/
  k : ZMod 4
  /-- The bits. -/
  p : Bits n
deriving DecidableEq

namespace Pauli

instance : Mul (Pauli n) := ⟨fun P Q => ⟨P.k + Q.k + gSum P.p Q.p, P.p + Q.p⟩⟩
instance : One (Pauli n) := ⟨⟨0, 0⟩⟩
instance : Inv (Pauli n) := ⟨fun P => ⟨-P.k, P.p⟩⟩

@[simp] theorem mul_k (P Q : Pauli n) : (P * Q).k = P.k + Q.k + gSum P.p Q.p := rfl
@[simp] theorem mul_p (P Q : Pauli n) : (P * Q).p = P.p + Q.p := rfl
@[simp] theorem one_k : (1 : Pauli n).k = 0 := rfl
@[simp] theorem one_p : (1 : Pauli n).p = 0 := rfl

theorem bits_add_self (u : Bits n) : u + u = 0 :=
  funext fun j => (by decide : ∀ p : Pauli1, p + p = 0) (u j)

instance : Group (Pauli n) :=
  Group.ofLeftAxioms
    (fun P Q R => by
      ext1
      · simp only [mul_k, mul_p]
        linear_combination gSum_cocycle P.p Q.p R.p
      · simp only [mul_p, add_assoc])
    (fun P => by ext1 <;> simp [gSum, g_zero_left])
    (fun P => by
      ext1
      · change -P.k + P.k + gSum P.p P.p = 0
        simp [gSum, g_self]
      · exact bits_add_self P.p)

/-- Two Paulis commute exactly when their symplectic product is `0`. -/
theorem commute_iff (P Q : Pauli n) : P * Q = Q * P ↔ symp P.p Q.p = 0 := by
  constructor
  · intro h
    have hk := congrArg Pauli.k h
    simp only [mul_k] at hk
    rw [gSum_swap] at hk
    exact dbl_injective (by rw [map_zero]; linear_combination hk)
  · intro h
    ext1
    · simp only [mul_k]
      rw [gSum_swap, h, map_zero]; ring
    · simp only [mul_p, add_comm]

/-- If they do not commute they anticommute: the orders differ by `i² = −1`. -/
theorem anticommute (P Q : Pauli n) (h : symp P.p Q.p = 1) : P * Q = ⟨2, 0⟩ * (Q * P) := by
  ext1
  · simp only [mul_k]
    rw [gSum_swap, h, show dbl 1 = 2 from rfl]
    simp [gSum, g_zero_left]; ring
  · simp [add_comm]

end Pauli

/-! ## Rows: one sign bit -/

/-- A row of the tableau: `(−1)^r` times the Pauli string with the given bits. -/
@[ext] structure Row (n : ℕ) where
  /-- The bits; `(p j).1` is `x_j` and `(p j).2` is `z_j`. -/
  p : Bits n
  /-- The sign bit. -/
  r : ZMod 2
deriving DecidableEq

namespace Row

/-- The row as an element of the Pauli group. -/
def toPauli (P : Row n) : Pauli n := ⟨dbl P.r, P.p⟩

theorem toPauli_injective : Function.Injective (toPauli (n := n)) := fun P Q h => by
  have hk := congrArg Pauli.k h
  have hp := congrArg Pauli.p h
  exact Row.ext hp (dbl_injective hk)

/-- The identity row: all bits and the sign `0`. -/
instance : One (Row n) := ⟨⟨0, 0⟩⟩

@[simp] theorem one_p : (1 : Row n).p = 0 := rfl
@[simp] theorem toPauli_one : (1 : Row n).toPauli = 1 := by
  ext1
  · exact map_zero dbl
  · rfl

/-- The total of `rowsum`: `2r + 2r' + Σ g`, mod 4. -/
def total (P Q : Row n) : ZMod 4 := dbl P.r + dbl Q.r + gSum P.p Q.p

/-- The sign bit read off a total: its high bit, so `0 ↦ 0` and `2 ↦ 1`. -/
def signBit (t : ZMod 4) : ZMod 2 := (t.val / 2 : ℕ)

/-- The rule of `rowsum`: the product with one sign bit. `P.mul Q` is `P` times `Q`. -/
def mul (P Q : Row n) : Row n := ⟨P.p + Q.p, signBit (total P Q)⟩

@[simp] theorem mul_p (P Q : Row n) : (P.mul Q).p = P.p + Q.p := rfl

/-- **rowsum is well formed**: the total is `0` or `2` exactly when the two rows commute. -/
theorem total_even_iff (P Q : Row n) : (total P Q = 0 ∨ total P Q = 2) ↔ symp P.p Q.p = 0 := by
  have h : parity (total P Q) = symp P.p Q.p := by
    simp only [total, map_add, parity_dbl, parity_gSum, zero_add]
  rw [← h]
  exact (by decide : ∀ t : ZMod 4, (t = 0 ∨ t = 2) ↔ parity t = 0) _

/-- On commuting rows `rowsum` is the product of the Pauli group, sign included. -/
theorem toPauli_mul (P Q : Row n) (h : symp P.p Q.p = 0) :
    (P.mul Q).toPauli = P.toPauli * Q.toPauli := by
  ext1
  · exact (by decide : ∀ t : ZMod 4, (t = 0 ∨ t = 2) → dbl (signBit t) = t) _ ((total_even_iff P Q).2 h)
  · rfl

end Row

/-! ## Order-free reduction -/

/-- A way to multiply rows together: any bracketing, in any order. -/
inductive Reduction (n : ℕ) where
  /-- One row. -/
  | leaf (P : Row n)
  /-- The product of two partial results. -/
  | node (a b : Reduction n)

namespace Reduction

/-- The rows, left to right. -/
def leaves : Reduction n → List (Row n)
  | leaf P => [P]
  | node a b => a.leaves ++ b.leaves

/-- Carry the reduction out with `rowsum`'s rule at every node. -/
def eval : Reduction n → Row n
  | leaf P => P
  | node a b => a.eval.mul b.eval

/-- The rows commute pairwise. -/
def Commuting (l : List (Row n)) : Prop := ∀ P ∈ l, ∀ Q ∈ l, symp P.p Q.p = 0

theorem symp_eval (t : Reduction n) (v : Bits n) (h : ∀ P ∈ t.leaves, symp P.p v = 0) :
    symp t.eval.p v = 0 := by
  induction t with
  | leaf P => exact h P (by simp [leaves])
  | node a b iha ihb =>
    simp only [leaves, List.mem_append] at h
    rw [eval, Row.mul_p, symp_add_left, iha fun P hP => h P (.inl hP), ihb fun P hP => h P (.inr hP),
      add_zero]

/-- Every reduction of commuting rows is the group's product of them. -/
theorem toPauli_eval (t : Reduction n) (h : Commuting t.leaves) :
    t.eval.toPauli = (t.leaves.map Row.toPauli).prod := by
  induction t with
  | leaf P => simp [eval, leaves]
  | node a b iha ihb =>
    simp only [Commuting, leaves, List.mem_append] at h
    rw [eval, Row.toPauli_mul, iha fun P hP Q hQ => h P (.inl hP) Q (.inl hQ),
      ihb fun P hP Q hQ => h P (.inr hP) Q (.inr hQ), leaves, List.map_append, List.prod_append]
    refine symp_eval a _ fun P hP => ?_
    rw [symp_comm]
    exact symp_eval b _ fun Q hQ => h Q (.inr hQ) P (.inl hP)

/-- **Order-free reduction**: two reductions of the same commuting rows, in any order and any bracketing,
give the same row, sign included. -/
theorem eval_eq_of_perm (s t : Reduction n) (hp : s.leaves.Perm t.leaves) (h : Commuting s.leaves) :
    s.eval = t.eval := by
  have ht : Commuting t.leaves := fun P hP Q hQ => h P (hp.mem_iff.2 hP) Q (hp.mem_iff.2 hQ)
  apply Row.toPauli_injective
  rw [toPauli_eval s h, toPauli_eval t ht]
  refine (hp.map _).prod_eq' ?_
  refine List.pairwise_map.2 (List.pairwise_of_forall_mem_list fun P hP Q hQ => ?_)
  exact (Pauli.commute_iff _ _).2 (h P hP Q hQ)

end Reduction

end CliffordMachine
