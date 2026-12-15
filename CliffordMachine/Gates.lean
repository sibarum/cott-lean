import CliffordMachine.Pauli

/-!
# The Clifford gates as row updates

Each gate is a map on bits (`Gate.bits`) and a sign flip read from the old bits (`Gate.sgn`): exactly the
two halves of a kernel, the XORs on the `x` and `z` columns and the XOR into the sign column.

`H`, `S`, `X`, `Y`, `Z` take one qubit. `CZ` and `CNOT` take two *different* qubits; the type asks for the
proof. The rule for `CZ` is harmless when the two coincide (`czBits_self`), so the diagonal layer
(`Diag`) allows every choice of indices.
-/

namespace CliffordMachine

open Finset

variable {n : ℕ}

/-! ## The rules -/

/-- Apply `f` to qubit `a` and leave the others. -/
def at1 (a : Fin n) (f : Pauli1 → Pauli1) (u : Bits n) : Bits n := fun j => if j = a then f (u j) else u j

/-- `swap(x, z)`. -/
def hBit (u : Pauli1) : Pauli1 := (u.2, u.1)

/-- `z ^= x`. -/
def sBit (u : Pauli1) : Pauli1 := (u.1, u.2 + u.1)

/-- `z[a] ^= x[b]; z[b] ^= x[a]`. -/
def czBits (a b : Fin n) (u : Bits n) : Bits n := fun j =>
  ((u j).1, (u j).2 + (if j = a then (u b).1 else 0) + (if j = b then (u a).1 else 0))

/-- `x[a] & x[b] & (z[a] ^ z[b])`. -/
def czSgn (a b : Fin n) (u : Bits n) : ZMod 2 := (u a).1 * (u b).1 * ((u a).2 + (u b).2)

/-- `x[b] ^= x[a]; z[a] ^= z[b]`. -/
def cnotBits (a b : Fin n) (u : Bits n) : Bits n := fun j =>
  ((u j).1 + (if j = b then (u a).1 else 0), (u j).2 + (if j = a then (u b).2 else 0))

/-- `x[a] & z[b] & (x[b] ^ z[a] ^ 1)`. -/
def cnotSgn (a b : Fin n) (u : Bits n) : ZMod 2 := (u a).1 * (u b).2 * ((u b).1 + (u a).2 + 1)

/-- The gates. `CNOT a b` has control `a` and target `b`. -/
inductive Gate (n : ℕ) where
  | H (a : Fin n)
  | S (a : Fin n)
  | X (a : Fin n)
  | Y (a : Fin n)
  | Z (a : Fin n)
  | CZ (a b : Fin n) (h : a ≠ b)
  | CNOT (a b : Fin n) (h : a ≠ b)

namespace Gate

/-- What the gate does to the `x` and `z` bits. -/
def bits : Gate n → Bits n → Bits n
  | H a => at1 a hBit
  | S a => at1 a sBit
  | X _ | Y _ | Z _ => id
  | CZ a b _ => czBits a b
  | CNOT a b _ => cnotBits a b

/-- What the gate XORs into the sign bit, from the bits before the update. -/
def sgn : Gate n → Bits n → ZMod 2
  | H a | S a => fun u => (u a).1 * (u a).2
  | X a => fun u => (u a).2
  | Y a => fun u => (u a).1 + (u a).2
  | Z a => fun u => (u a).1
  | CZ a b _ => czSgn a b
  | CNOT a b _ => cnotSgn a b

end Gate

/-- A gate acts on a row. This is the map the kernels implement. -/
def Row.act (G : Gate n) (P : Row n) : Row n := ⟨G.bits P.p, P.r + G.sgn P.p⟩

/-- A gate acts on the Pauli group, phases in `ZMod 4`. -/
def Pauli.act (G : Gate n) (P : Pauli n) : Pauli n := ⟨P.k + dbl (G.sgn P.p), G.bits P.p⟩

theorem Row.toPauli_act (G : Gate n) (P : Row n) : (P.act G).toPauli = P.toPauli.act G := by
  ext1
  · exact map_add dbl _ _
  · rfl

/-! ## Splitting a sum at one or two qubits -/

theorem sum_split1 {M : Type*} [AddCommMonoid M] (a : Fin n) (F : Fin n → M) :
    ∑ j, F j = F a + ∑ j ∈ univ.erase a, F j := (add_sum_erase _ _ (mem_univ a)).symm

theorem sum_split2 {M : Type*} [AddCommMonoid M] {a b : Fin n} (h : a ≠ b) (F : Fin n → M) :
    ∑ j, F j = F a + (F b + ∑ j ∈ (univ.erase a).erase b, F j) := by
  rw [sum_split1 a, add_sum_erase _ _ (mem_erase.2 ⟨h.symm, mem_univ b⟩)]

/-! ## Gates are homomorphisms -/

theorem Gate.bits_add (G : Gate n) (u v : Bits n) : G.bits (u + v) = G.bits u + G.bits v := by
  cases G <;> funext j <;>
    simp only [Gate.bits, at1, czBits, cnotBits, id, Pi.add_apply] <;>
    (try split_ifs) <;> ext <;> simp [hBit, sBit] <;> ring

/-- A one-qubit rule keeps `g` up to its signs, if it does so on that qubit. -/
theorem phase_at1 (a : Fin n) (f : Pauli1 → Pauli1) (s : Pauli1 → ZMod 2)
    (hf : ∀ u v, g (f u) (f v) + dbl (s u) + dbl (s v) = g u v + dbl (s (u + v))) (u v : Bits n) :
    gSum (at1 a f u) (at1 a f v) + dbl (s (u a)) + dbl (s (v a)) = gSum u v + dbl (s ((u + v) a)) := by
  have hr : ∑ j ∈ univ.erase a, g (at1 a f u j) (at1 a f v j) = ∑ j ∈ univ.erase a, g (u j) (v j) :=
    sum_congr rfl fun j hj => by simp only [at1, if_neg (ne_of_mem_erase hj)]
  rw [gSum, gSum, sum_split1 a, sum_split1 a (fun j => g (u j) (v j)), hr]
  simp only [at1, if_true, Pi.add_apply]
  linear_combination hf (u a) (v a)

set_option maxRecDepth 4000 in
theorem cz_local : ∀ u₁ u₂ v₁ v₂ : Pauli1,
    g (u₁.1, u₁.2 + u₂.1) (v₁.1, v₁.2 + v₂.1) + g (u₂.1, u₂.2 + u₁.1) (v₂.1, v₂.2 + v₁.1)
      + dbl (u₁.1 * u₂.1 * (u₁.2 + u₂.2)) + dbl (v₁.1 * v₂.1 * (v₁.2 + v₂.2))
    = g u₁ v₁ + g u₂ v₂ + dbl ((u₁ + v₁).1 * (u₂ + v₂).1 * ((u₁ + v₁).2 + (u₂ + v₂).2)) := by decide

set_option maxRecDepth 4000 in
theorem cnot_local : ∀ u₁ u₂ v₁ v₂ : Pauli1,
    g (u₁.1, u₁.2 + u₂.2) (v₁.1, v₁.2 + v₂.2) + g (u₂.1 + u₁.1, u₂.2) (v₂.1 + v₁.1, v₂.2)
      + dbl (u₁.1 * u₂.2 * (u₂.1 + u₁.2 + 1)) + dbl (v₁.1 * v₂.2 * (v₂.1 + v₁.2 + 1))
    = g u₁ v₁ + g u₂ v₂ + dbl ((u₁ + v₁).1 * (u₂ + v₂).2 * ((u₂ + v₂).1 + (u₁ + v₁).2 + 1)) := by decide

/-- The phases a gate leaves behind are exactly the signs it writes. -/
theorem Gate.phase (G : Gate n) (u v : Bits n) :
    gSum (G.bits u) (G.bits v) + dbl (G.sgn u) + dbl (G.sgn v) = gSum u v + dbl (G.sgn (u + v)) := by
  cases G with
  | H a => exact phase_at1 a hBit (fun p => p.1 * p.2) (by decide) u v
  | S a => exact phase_at1 a sBit (fun p => p.1 * p.2) (by decide) u v
  | X a | Y a | Z a =>
    simp only [Gate.bits, Gate.sgn, id, Pi.add_apply, Prod.fst_add, Prod.snd_add, map_add]; ring
  | CZ a b h =>
    have hr : ∑ j ∈ (univ.erase a).erase b, g (czBits a b u j) (czBits a b v j)
        = ∑ j ∈ (univ.erase a).erase b, g (u j) (v j) := sum_congr rfl fun j hj => by
      have hb := ne_of_mem_erase hj
      have ha := ne_of_mem_erase (mem_of_mem_erase hj)
      simp only [czBits, if_neg ha, if_neg hb, add_zero]
    simp only [Gate.bits, Gate.sgn]
    rw [gSum, gSum, sum_split2 h, sum_split2 h (fun j => g (u j) (v j)), hr]
    simp only [czBits, czSgn, if_true, if_neg h, if_neg h.symm, add_zero, Pi.add_apply]
    linear_combination cz_local (u a) (u b) (v a) (v b)
  | CNOT a b h =>
    have hr : ∑ j ∈ (univ.erase a).erase b, g (cnotBits a b u j) (cnotBits a b v j)
        = ∑ j ∈ (univ.erase a).erase b, g (u j) (v j) := sum_congr rfl fun j hj => by
      have hb := ne_of_mem_erase hj
      have ha := ne_of_mem_erase (mem_of_mem_erase hj)
      simp only [cnotBits, if_neg ha, if_neg hb, add_zero]
    simp only [Gate.bits, Gate.sgn]
    rw [gSum, gSum, sum_split2 h, sum_split2 h (fun j => g (u j) (v j)), hr]
    simp only [cnotBits, cnotSgn, if_true, if_neg h, if_neg h.symm, add_zero, Pi.add_apply]
    linear_combination cnot_local (u a) (u b) (v a) (v b)

/-- **Gates are homomorphisms** of the Pauli group, signs included. -/
theorem Pauli.act_mul (G : Gate n) (P Q : Pauli n) : (P * Q).act G = P.act G * Q.act G := by
  ext1
  · simp only [Pauli.act, Pauli.mul_k, Pauli.mul_p]
    linear_combination -G.phase P.p Q.p
  · exact G.bits_add _ _

/-- **Gates are symplectic**: they keep which strings commute. -/
theorem Gate.symp_bits (G : Gate n) (u v : Bits n) : symp (G.bits u) (G.bits v) = symp u v := by
  have h₁ := G.phase u v
  have h₂ := G.phase v u
  rw [add_comm v u] at h₂
  rw [gSum_swap] at h₁
  rw [gSum_swap u v] at h₁
  exact dbl_injective (by linear_combination h₁ - h₂)

/-- The same on rows: a gate passes through `rowsum` on commuting rows. -/
theorem Row.act_mul (G : Gate n) (P Q : Row n) (h : symp P.p Q.p = 0) :
    (P.mul Q).act G = (P.act G).mul (Q.act G) := by
  apply Row.toPauli_injective
  rw [Row.toPauli_act, Row.toPauli_mul _ _ h, Pauli.act_mul, Row.toPauli_mul, Row.toPauli_act,
    Row.toPauli_act]
  exact (G.symp_bits _ _).trans h

/-! ## Orders of the gates -/

theorem two_smul_bit (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x

theorem czBits_symm (a b : Fin n) (u : Bits n) : czBits a b u = czBits b a u :=
  funext fun j => by ext <;> simp only [czBits]; ring

theorem czSgn_symm (a b : Fin n) (u : Bits n) : czSgn a b u = czSgn b a u := by simp only [czSgn]; ring

/-- `CZ` on one qubit twice over is the identity, so coinciding indices do no harm. -/
theorem czBits_self (a : Fin n) (u : Bits n) : czBits a a u = u := funext fun j => by
  ext
  · rfl
  · simp only [czBits, add_assoc, two_smul_bit, add_zero]

theorem czSgn_self (a : Fin n) (u : Bits n) : czSgn a a u = 0 := by
  simp only [czSgn, two_smul_bit, mul_zero]

/-- `H` twice is the identity. -/
theorem H_H (a : Fin n) (P : Row n) : (P.act (.H a)).act (.H a) = P := by
  ext1
  · funext j; simp only [Row.act, Gate.bits, at1]; split_ifs <;> rfl
  · simp only [Row.act, Gate.bits, Gate.sgn, at1, if_true, hBit]
    rw [mul_comm (P.p a).2, add_assoc, two_smul_bit, add_zero]

/-- `S` twice is `Z`. -/
theorem S_S (a : Fin n) (P : Row n) : (P.act (.S a)).act (.S a) = P.act (.Z a) := by
  ext1
  · funext j; simp only [Row.act, Gate.bits, at1, id]
    split_ifs
    · exact (by decide : ∀ p, sBit (sBit p) = p) _
    · rfl
  · simp only [Row.act, Gate.bits, Gate.sgn, at1, if_true]
    rw [add_assoc]
    exact congrArg _ ((by decide : ∀ p : Pauli1, p.1 * p.2 + (sBit p).1 * (sBit p).2 = p.1) _)

theorem Z_Z (a : Fin n) (P : Row n) : (P.act (.Z a)).act (.Z a) = P := by
  ext1
  · rfl
  · simp only [Row.act, Gate.bits, Gate.sgn, id, add_assoc, two_smul_bit, add_zero]

/-- `S` four times is the identity. -/
theorem S_four (a : Fin n) (P : Row n) :
    (((P.act (.S a)).act (.S a)).act (.S a)).act (.S a) = P := by
  rw [S_S, S_S, Z_Z]

/-- `CZ` twice is the identity. -/
theorem CZ_CZ (a b : Fin n) (h : a ≠ b) (P : Row n) : (P.act (.CZ a b h)).act (.CZ a b h) = P := by
  ext1
  · funext j; ext
    · rfl
    · simp only [Row.act, Gate.bits, czBits]
      linear_combination two_smul_bit (if j = a then (P.p b).1 else 0)
        + two_smul_bit (if j = b then (P.p a).1 else 0)
  · simp only [Row.act, Gate.bits, Gate.sgn, czBits, czSgn, if_true, if_neg h, if_neg h.symm, add_zero]
    linear_combination (by decide : ∀ p q r s : ZMod 2,
      p * q * (r + s) + p * q * (r + q + (s + p)) = 0) (P.p a).1 (P.p b).1 (P.p a).2 (P.p b).2

/-- `CZ` is symmetric in its two qubits. -/
theorem CZ_symm (a b : Fin n) (h : a ≠ b) (P : Row n) : P.act (.CZ a b h) = P.act (.CZ b a h.symm) := by
  simp only [Row.act, Gate.bits, Gate.sgn, czBits_symm a b, czSgn_symm a b]

/-- **`CZ` is `CNOT` between two `H` on the target**, on rows, signs included. -/
theorem H_CNOT_H (a b : Fin n) (h : a ≠ b) (P : Row n) :
    ((P.act (.H b)).act (.CNOT a b h)).act (.H b) = P.act (.CZ a b h) := by
  refine Row.ext (funext fun j => ?_) ?_
  · by_cases hb : j = b
    · subst hb
      simp [Row.act, Gate.bits, at1, hBit, cnotBits, czBits, h, h.symm]
    · by_cases ha : j = a
      · subst ha
        simp [Row.act, Gate.bits, at1, hBit, cnotBits, czBits, h]
      · simp [Row.act, Gate.bits, at1, cnotBits, czBits, ha, hb]
  · simp only [Row.act, Gate.bits, Gate.sgn, at1, hBit, cnotBits, cnotSgn, czSgn, if_true, if_neg h,
      if_neg h.symm, add_zero]
    generalize P.p a = u, P.p b = v, P.r = r
    revert u v r; decide

/-! ## The diagonal layer -/

/-- The diagonal gates, for every choice of indices: `CZ a a` is allowed and does nothing. -/
inductive Diag (n : ℕ) where
  | Z (a : Fin n)
  | S (a : Fin n)
  | CZ (a b : Fin n)

namespace Diag

/-- The bits XORed into the `z` column. They depend on the `x` column only. -/
def dz : Diag n → (Fin n → ZMod 2) → Fin n → ZMod 2
  | Z _ => fun _ _ => 0
  | S a => fun x j => if j = a then x a else 0
  | CZ a b => fun x j => (if j = a then x b else 0) + (if j = b then x a else 0)

/-- The sign flip. -/
def sgn : Diag n → Bits n → ZMod 2
  | Z a => fun u => (u a).1
  | S a => fun u => (u a).1 * (u a).2
  | CZ a b => czSgn a b

/-- A diagonal gate leaves `x` alone and XORs into `z` and the sign. -/
def act (D : Diag n) (P : Row n) : Row n :=
  ⟨fun j => ((P.p j).1, (P.p j).2 + D.dz (fun i => (P.p i).1) j), P.r + D.sgn P.p⟩

theorem act_Z (a : Fin n) (P : Row n) : (Z a).act P = P.act (.Z a) := by
  ext1
  · funext j; ext <;> simp [act, dz, Row.act, Gate.bits]
  · rfl

theorem act_S (a : Fin n) (P : Row n) : (S a).act P = P.act (.S a) := by
  ext1
  · funext j
    by_cases h : j = a
    · subst h; simp [act, dz, Row.act, Gate.bits, at1, sBit]
    · simp [act, dz, Row.act, Gate.bits, at1, h]
  · rfl

theorem act_CZ (a b : Fin n) (h : a ≠ b) (P : Row n) : (CZ a b).act P = P.act (.CZ a b h) := by
  ext1
  · funext j; ext <;> simp [act, dz, Row.act, Gate.bits, czBits, add_assoc]
  · rfl

theorem act_CZ_self (a : Fin n) (P : Row n) : (CZ a a).act P = P := by
  ext1
  · funext j; ext <;> simp [act, dz, two_smul_bit]
  · simp [act, sgn, czSgn_self]

/-- The sign `D` gains when the bits `d` have been XORed into `z` first. -/
def cross : Diag n → (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2
  | Z _ => fun _ _ => 0
  | S a => fun x d => x a * d a
  | CZ a b => fun x d => x a * x b * (d a + d b)

theorem sgn_act (D E : Diag n) (P : Row n) :
    E.sgn (D.act P).p = E.sgn P.p + E.cross (fun i => (P.p i).1) (D.dz fun i => (P.p i).1) := by
  cases E <;> simp only [act, sgn, cross, czSgn] <;> ring

/-- A shared qubit contributes the same sign to both orders, `CZ` against `CZ`. -/
theorem shared (x : Fin n → ZMod 2) (a b c d : Fin n) :
    x a * x b * (if a = c then x d else 0) = x c * x d * (if c = a then x b else 0) := by
  by_cases h : a = c
  · subst h; simp only [if_true]; ring
  · simp only [if_neg h, if_neg (Ne.symm h), mul_zero]

/-- The same, `S` against `CZ`. -/
theorem shared_S (x : Fin n → ZMod 2) (a b c : Fin n) :
    x a * (if a = b then x c else 0) = x b * x c * (if b = a then x a else 0) := by
  by_cases h : a = b
  · subst h; simp only [if_true]
    exact (by decide : ∀ p q : ZMod 2, p * q = p * q * p) _ _
  · simp only [if_neg h, if_neg (Ne.symm h), mul_zero]

/-- What one gate's sign gains from the other having gone first is symmetric in the two. This is the whole
reason the layer commutes. -/
theorem cross_symm (D E : Diag n) (x : Fin n → ZMod 2) : E.cross x (D.dz x) = D.cross x (E.dz x) := by
  cases D with
  | Z a => cases E <;> simp [cross, dz]
  | S a =>
    cases E with
    | Z b => simp [cross, dz]
    | S b =>
      simp only [cross, dz]
      by_cases h : a = b
      · subst h; rfl
      · simp only [if_neg h, if_neg (Ne.symm h), mul_zero]
    | CZ b c =>
      simp only [cross, dz]
      linear_combination -shared_S x a b c - shared_S x a c b
  | CZ a b =>
    cases E with
    | Z c => simp [cross, dz]
    | S c =>
      simp only [cross, dz]
      linear_combination shared_S x c a b + shared_S x c b a
    | CZ c d =>
      simp only [cross, dz]
      linear_combination shared x c d a b + shared x c d b a + shared x d c a b + shared x d c b a

/-- **The diagonal layer is abelian**: any two of `Z`, `S`, `CZ` commute on rows, for all indices. -/
theorem act_comm (D E : Diag n) (P : Row n) : E.act (D.act P) = D.act (E.act P) := by
  ext1
  · funext j; ext
    · rfl
    · simp only [act]; ring
  · have h₁ := sgn_act D E P
    have h₂ := sgn_act E D P
    have h₃ := cross_symm D E fun i => (P.p i).1
    change P.r + D.sgn P.p + E.sgn (D.act P).p = P.r + E.sgn P.p + D.sgn (E.act P).p
    linear_combination h₁ - h₂ + h₃

end Diag

end CliffordMachine
