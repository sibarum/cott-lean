import CliffordMachine.Tableau
import Mathlib.Data.Nat.Log

/-!
# What the rules cost, and how deep they are

The theorems elsewhere say the rules are *right*. These say they are *cheap*, which is the other half of
Gottesman–Knill: a gate is `O(n)` bit operations and a measurement `O(n²)`.

## The model

`Counted α` is a value together with the number of elementary bit operations spent reaching it, the usual
ticked monad. The primitives are `andB`, `xorB` and `notB`, each costing `1`, and `popcount`, charged `n`
for an `n`-bit mask (on the target machine it is one `BIT_COUNT` per word, so the charge is an upper bound).

Each primitive takes bits and returns a bit, so an operation cannot be hidden inside an argument *unless a
compound expression is written there by hand*. That discipline is the one thing a reader checks, as in any
cost model; the proofs below take it as given. Rewiring is free: `H`'s swap of the `x` and `z` words costs
nothing, while every XOR and AND is counted.

Each program is proved to compute the rule it implements — `rowProg_val`, `rowsumProg_val` — so these are
the costs of *these* algorithms, not of a separate account of them.

## What comes out

| | bit operations | depth, one processor per row |
|---|---|---|
| one gate | `≤ 14n` (`gate_cost_le`) | `≤ 7` (`gate_depth_le`) |
| one `rowsum` | `= 34n` (`rowsumProg_cost`) | |
| measurement, random | `≤ 68n² + n` (`randomCost_le`) | |
| measurement, deterministic | `≤ 34n² + n` (`detCost_le`) | `⌈log₂ n⌉` rowsums (`scratch_log_depth`) |

The last is the one worth having. `Reduction.eval_eq_of_perm` already said the deterministic product may be
taken in any order; `scratch_log_depth` says a *balanced* order exists, so the measurement is `O(log n)`
deep. That is the shape of Aaronson and Gottesman's result that stabilizer simulation lies in `⊕L ⊆ NC²`,
stated here for this algorithm and without a model of computation.
-/

namespace CliffordMachine

open Finset Sum

universe u

variable {n : ℕ}

/-! ## The ticked monad -/

/-- A value together with the number of elementary bit operations spent computing it. -/
structure Counted (α : Type*) where
  /-- The value. -/
  val : α
  /-- The operations spent. -/
  cost : ℕ

namespace Counted

instance : Monad Counted where
  pure a := ⟨a, 0⟩
  bind x f := ⟨(f x.val).val, x.cost + (f x.val).cost⟩

@[simp] theorem pure_val {α : Type u} (a : α) : (pure a : Counted α).val = a := rfl
@[simp] theorem pure_cost {α : Type u} (a : α) : (pure a : Counted α).cost = 0 := rfl
@[simp] theorem bind_val {α β : Type u} (x : Counted α) (f : α → Counted β) :
    (x >>= f).val = (f x.val).val := rfl
@[simp] theorem bind_cost {α β : Type u} (x : Counted α) (f : α → Counted β) :
    (x >>= f).cost = x.cost + (f x.val).cost := rfl

end Counted

/-- AND of two bits. -/
def andB (x y : ZMod 2) : Counted (ZMod 2) := ⟨x * y, 1⟩

/-- XOR of two bits. -/
def xorB (x y : ZMod 2) : Counted (ZMod 2) := ⟨x + y, 1⟩

/-- NOT of a bit. -/
def notB (x : ZMod 2) : Counted (ZMod 2) := ⟨x + 1, 1⟩

/-- `BIT_COUNT` of an `n`-bit mask, charged `n`: a bit-level upper bound on the word-level instruction. -/
def popcount (m : Fin n → ZMod 2) : Counted ℕ := ⟨∑ j, (m j).val, n⟩

@[simp] theorem andB_val (x y : ZMod 2) : (andB x y).val = x * y := rfl
@[simp] theorem xorB_val (x y : ZMod 2) : (xorB x y).val = x + y := rfl
@[simp] theorem notB_val (x : ZMod 2) : (notB x).val = x + 1 := rfl
@[simp] theorem popcount_val (m : Fin n → ZMod 2) : (popcount m).val = ∑ j, (m j).val := rfl

/-! ## A gate on one row -/

/-- `r ^= x[a] & z[a]`, then swap the two words (free). -/
def hRow (a : Fin n) (P : Row n) : Counted (Row n) := do
  let s ← andB (P.p a).1 (P.p a).2
  let r ← xorB P.r s
  pure ⟨at1 a hBit P.p, r⟩

/-- `r ^= x[a] & z[a]; z[a] ^= x[a]`. -/
def sRow (a : Fin n) (P : Row n) : Counted (Row n) := do
  let s ← andB (P.p a).1 (P.p a).2
  let r ← xorB P.r s
  let z ← xorB (P.p a).2 (P.p a).1
  pure ⟨fun j => if j = a then ((P.p a).1, z) else P.p j, r⟩

/-- `r ^= z[a]`. -/
def xRowOp (a : Fin n) (P : Row n) : Counted (Row n) := do
  let r ← xorB P.r (P.p a).2
  pure ⟨P.p, r⟩

/-- `r ^= x[a] ^ z[a]`. -/
def yRowOp (a : Fin n) (P : Row n) : Counted (Row n) := do
  let s ← xorB (P.p a).1 (P.p a).2
  let r ← xorB P.r s
  pure ⟨P.p, r⟩

/-- `r ^= x[a]`. -/
def zRowOp (a : Fin n) (P : Row n) : Counted (Row n) := do
  let r ← xorB P.r (P.p a).1
  pure ⟨P.p, r⟩

/-- `r ^= x[a] & x[b] & (z[a] ^ z[b]); z[a] ^= x[b]; z[b] ^= x[a]`. -/
def czRow (a b : Fin n) (P : Row n) : Counted (Row n) := do
  let t ← xorB (P.p a).2 (P.p b).2
  let u ← andB (P.p a).1 (P.p b).1
  let v ← andB u t
  let r ← xorB P.r v
  let za ← xorB (P.p a).2 (P.p b).1
  let zb ← xorB (P.p b).2 (P.p a).1
  pure ⟨fun j => if j = a then ((P.p a).1, za) else if j = b then ((P.p b).1, zb) else P.p j, r⟩

/-- `r ^= x[a] & z[b] & (x[b] ^ z[a] ^ 1); x[b] ^= x[a]; z[a] ^= z[b]`. -/
def cnotRow (a b : Fin n) (P : Row n) : Counted (Row n) := do
  let t ← xorB (P.p b).1 (P.p a).2
  let t' ← notB t
  let u ← andB (P.p a).1 (P.p b).2
  let v ← andB u t'
  let r ← xorB P.r v
  let xb ← xorB (P.p b).1 (P.p a).1
  let za ← xorB (P.p a).2 (P.p b).2
  pure ⟨fun j => if j = a then ((P.p a).1, za) else if j = b then (xb, (P.p b).2) else P.p j, r⟩

/-- The program of a gate, on one row. -/
def Gate.rowProg : Gate n → Row n → Counted (Row n)
  | H a => hRow a
  | S a => sRow a
  | X a => xRowOp a
  | Y a => yRowOp a
  | Z a => zRowOp a
  | CZ a b _ => czRow a b
  | CNOT a b _ => cnotRow a b

/-- Each program computes its gate's row rule. -/
theorem rowProg_val (G : Gate n) (P : Row n) : (G.rowProg P).val = P.act G := by
  cases G with
  | H a => rfl
  | X a => rfl
  | Y a => simp only [Gate.rowProg, yRowOp, Row.act, Gate.bits, Gate.sgn, Counted.bind_val,
      Counted.pure_val, xorB_val, id]
  | Z a => rfl
  | S a =>
    refine Row.ext (funext fun j => ?_) rfl
    simp only [Gate.rowProg, sRow, Counted.bind_val, Counted.pure_val, xorB_val, Row.act, Gate.bits, at1]
    by_cases h : j = a
    · subst h; simp [sBit]
    · simp [h]
  | CZ a b h =>
    refine Row.ext (funext fun j => ?_) ?_
    · simp only [Gate.rowProg, czRow, Counted.bind_val, Counted.pure_val, xorB_val, Row.act, Gate.bits,
        czBits]
      by_cases hja : j = a <;> by_cases hjb : j = b <;> simp_all [Prod.ext_iff]
    · simp only [Gate.rowProg, czRow, Counted.bind_val, Counted.pure_val, xorB_val, andB_val, Row.act,
        Gate.sgn, czSgn, mul_assoc]
  | CNOT a b h =>
    refine Row.ext (funext fun j => ?_) ?_
    · simp only [Gate.rowProg, cnotRow, Counted.bind_val, Counted.pure_val, xorB_val, Row.act, Gate.bits,
        cnotBits]
      by_cases hja : j = a <;> by_cases hjb : j = b <;> simp_all [Prod.ext_iff]
    · simp only [Gate.rowProg, cnotRow, Counted.bind_val, Counted.pure_val, xorB_val, andB_val, notB_val,
        Row.act, Gate.sgn, cnotSgn, mul_assoc]

/-- A gate costs at most seven operations on a row, whatever `n` is. -/
theorem rowProg_cost_le (G : Gate n) (P : Row n) : (G.rowProg P).cost ≤ 7 := by
  cases G <;> simp [Gate.rowProg, hRow, sRow, xRowOp, yRowOp, zRowOp, czRow, cnotRow, andB, xorB, notB]

/-! ## A gate on the tableau -/

/-- The rows are independent, so a row operation applied to all of them costs their sum. -/
def onAll (f : Row n → Counted (Row n)) (T : Tableau n) : Counted (Tableau n) :=
  ⟨fun i => (f (T i)).val, ∑ i, (f (T i)).cost⟩

/-- Its depth, with one processor per row. -/
def onAllDepth (f : Row n → Counted (Row n)) (T : Tableau n) : ℕ := univ.sup fun i => (f (T i)).cost

theorem gate_val (G : Gate n) (T : Tableau n) : (onAll G.rowProg T).val = T.act G :=
  funext fun i => rowProg_val G (T i)

/-- **A gate is `O(n)`**: at most `14n` bit operations. -/
theorem gate_cost_le (G : Gate n) (T : Tableau n) : (onAll G.rowProg T).cost ≤ 14 * n := by
  change (∑ i, (G.rowProg (T i)).cost) ≤ 14 * n
  refine le_trans (Finset.sum_le_sum (g := fun _ : Fin n ⊕ Fin n => 7)
    fun i _ => rowProg_cost_le G (T i)) ?_
  rw [Finset.sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, smul_eq_mul]
  omega

/-- **A gate is `O(1)` deep**, with one processor per row, however many qubits there are. -/
theorem gate_depth_le (G : Gate n) (T : Tableau n) : onAllDepth G.rowProg T ≤ 7 :=
  Finset.sup_le fun i _ => rowProg_cost_le G (T i)

/-! ## rowsum -/

/-- The bits where `g = +1`, as a circuit. -/
def plusStep (u v : Pauli1) : Counted (ZMod 2) := do
  let nx ← notB v.1
  let nz ← notB v.2
  let nu ← notB u.2
  let nw ← notB u.1
  let a₁ ← andB u.1 u.2
  let a₂ ← andB a₁ nx
  let a₃ ← andB a₂ v.2
  let b₁ ← andB u.1 nu
  let b₂ ← andB b₁ v.1
  let b₃ ← andB b₂ v.2
  let c₁ ← andB nw u.2
  let c₂ ← andB c₁ v.1
  let c₃ ← andB c₂ nz
  let s ← xorB a₃ b₃
  xorB s c₃

/-- The bits where `g = −1`. -/
def minusStep (u v : Pauli1) : Counted (ZMod 2) := do
  let nx ← notB v.1
  let nz ← notB v.2
  let nu ← notB u.2
  let nw ← notB u.1
  let a₁ ← andB u.1 u.2
  let a₂ ← andB a₁ v.1
  let a₃ ← andB a₂ nz
  let b₁ ← andB u.1 nu
  let b₂ ← andB b₁ nx
  let b₃ ← andB b₂ v.2
  let c₁ ← andB nw u.2
  let c₂ ← andB c₁ v.1
  let c₃ ← andB c₂ v.2
  let s ← xorB a₃ b₃
  xorB s c₃

/-- `x ^= x'; z ^= z'` on one qubit. -/
def bitsStep (u v : Pauli1) : Counted Pauli1 := do
  let x ← xorB u.1 v.1
  let z ← xorB u.2 v.2
  pure (x, z)

theorem plusStep_val (u v : Pauli1) : (plusStep u v).val = plusMask u v := by
  simp only [plusStep, Counted.bind_val, andB_val, xorB_val, notB_val, plusMask]

theorem minusStep_val (u v : Pauli1) : (minusStep u v).val = minusMask u v := by
  simp only [minusStep, Counted.bind_val, andB_val, xorB_val, notB_val, minusMask]

theorem bitsStep_val (u v : Pauli1) : (bitsStep u v).val = u + v := rfl

/-- One qubit's work in `rowsum`: the two mask bits and the two bit XORs. -/
def rowsumStep (u v : Pauli1) : ℕ :=
  (bitsStep u v).cost + (plusStep u v).cost + (minusStep u v).cost

theorem rowsumStep_eq (u v : Pauli1) : rowsumStep u v = 32 := by
  simp [rowsumStep, bitsStep, plusStep, minusStep, andB, xorB, notB]

/-- The per-qubit pass: the new bits and the two masks. -/
def masks (P Q : Row n) : Counted (Bits n × (Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  ⟨(fun j => (bitsStep (P.p j) (Q.p j)).val,
    fun j => (plusStep (P.p j) (Q.p j)).val,
    fun j => (minusStep (P.p j) (Q.p j)).val),
   ∑ j, rowsumStep (P.p j) (Q.p j)⟩

/-- `rowsum(h, i)` as a program: one pass over the qubits, then two popcounts. -/
def rowsumProg (P Q : Row n) : Counted (Row n) :=
  ⟨⟨(masks P Q).val.1,
    Row.signBit (dbl P.r + dbl Q.r + (((popcount (masks P Q).val.2.1).val : ℕ) : ZMod 4)
      - (((popcount (masks P Q).val.2.2).val : ℕ) : ZMod 4))⟩,
   (masks P Q).cost + (popcount (masks P Q).val.2.1).cost + (popcount (masks P Q).val.2.2).cost⟩

/-- The program computes `rowsum`'s rule, sign included. -/
theorem rowsumProg_val (P Q : Row n) : (rowsumProg P Q).val = P.mul Q := by
  refine Row.ext (funext fun j => ?_) ?_
  · exact bitsStep_val (P.p j) (Q.p j)
  · change Row.signBit _ = Row.signBit _
    congr 1
    rw [Row.total, gSum_popcount]
    simp only [masks, popcount, plusStep_val, minusStep_val]
    ring

/-- **One `rowsum` is `O(n)`**: exactly `34n` bit operations in this model. -/
theorem rowsumProg_cost (P Q : Row n) : (rowsumProg P Q).cost = 34 * n := by
  change (∑ j, rowsumStep (P.p j) (Q.p j)) + n + n = 34 * n
  rw [Finset.sum_congr rfl fun j _ => rowsumStep_eq (P.p j) (Q.p j), Finset.sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

/-! ## Measurement -/

/-- The random case: the pivot search, then one `rowsum` per row that step 1 multiplies. -/
def randomCost (T : Tableau n) (a p : Fin n) : ℕ :=
  n + ∑ i : Fin n ⊕ Fin n, if i ≠ inr p ∧ (T i).x a = 1 then (rowsumProg (T (inr p)) (T i)).cost else 0

/-- Step 1 is exactly those `rowsum`s, so `randomCost` is the cost of this algorithm. -/
theorem step1_eq_rowsumProg (T : Tableau n) (a p : Fin n) (i : Fin n ⊕ Fin n) :
    step1 T a p i = if i ≠ inr p ∧ (T i).x a = 1 then (rowsumProg (T (inr p)) (T i)).val else T i := by
  rw [step1, rowsumProg_val]

/-- **The random case is `O(n²)`.** -/
theorem randomCost_le (T : Tableau n) (a p : Fin n) : randomCost T a p ≤ 68 * n ^ 2 + n := by
  have h : ∑ i : Fin n ⊕ Fin n,
      (if i ≠ inr p ∧ (T i).x a = 1 then (rowsumProg (T (inr p)) (T i)).cost else 0) ≤ 68 * n ^ 2 := by
    refine le_trans (Finset.sum_le_sum (g := fun _ : Fin n ⊕ Fin n => 34 * n) fun i _ => ?_) ?_
    · split
      · exact le_of_eq (rowsumProg_cost _ _)
      · exact Nat.zero_le _
    · rw [Finset.sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, smul_eq_mul]
      calc (n + n) * (34 * n) = 68 * n ^ 2 := by ring
        _ ≤ 68 * n ^ 2 := le_rfl
  calc randomCost T a p ≤ n + 68 * n ^ 2 := Nat.add_le_add_left h n
    _ = 68 * n ^ 2 + n := by ring

/-- The deterministic case: the search, then one `rowsum` per selected stabilizer. -/
def detCost (T : Tableau n) (a : Fin n) : ℕ := n + (selected T a).length * (34 * n)

theorem selected_length_le (T : Tableau n) (a : Fin n) : (selected T a).length ≤ n := by
  rw [selected, List.length_map]
  exact le_trans (List.length_filter_le _ _) (le_of_eq List.length_finRange)

/-- **The deterministic case is `O(n²)`.** -/
theorem detCost_le (T : Tableau n) (a : Fin n) : detCost T a ≤ 34 * n ^ 2 + n := by
  calc detCost T a ≤ n + n * (34 * n) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (selected_length_le T a)) n
    _ = 34 * n ^ 2 + n := by ring

/-! ## Depth: the deterministic product in `log n` rounds -/

namespace Reduction

/-- How many `rowsum`s deep the tree is. -/
def depth : Reduction n → ℕ
  | leaf _ => 0
  | node a b => max a.depth b.depth + 1

/-- Every nonempty list of rows has a balanced reduction. -/
theorem exists_balanced (k : ℕ) : ∀ l : List (Row n), l ≠ [] → l.length ≤ k →
    ∃ t : Reduction n, t.leaves = l ∧ t.depth ≤ Nat.clog 2 l.length := by
  induction k with
  | zero =>
    intro l h1 h2
    exact absurd (List.length_eq_zero_iff.1 (Nat.le_zero.1 h2)) h1
  | succ k ih =>
    intro l h1 h2
    have hpos : 0 < l.length := Nat.pos_of_ne_zero fun hz => h1 (List.length_eq_zero_iff.1 hz)
    rcases Nat.lt_or_ge l.length 2 with hlt | hge
    · obtain ⟨P, rfl⟩ := List.length_eq_one_iff.1 (by omega : l.length = 1)
      exact ⟨leaf P, rfl, by simp [depth]⟩
    · set m := l.length / 2 with hm
      have hm2 : m < l.length := by omega
      have hl₁ : (l.take m).length = m := by rw [List.length_take, Nat.min_eq_left hm2.le]
      have hl₂ : (l.drop m).length = l.length - m := List.length_drop
      have h₁ : l.take m ≠ [] := fun h => by
        rw [← List.length_eq_zero_iff, hl₁] at h; omega
      have h₂ : l.drop m ≠ [] := fun h => by
        rw [← List.length_eq_zero_iff, hl₂] at h; omega
      obtain ⟨t₁, ht₁, hd₁⟩ := ih (l.take m) h₁ (by omega)
      obtain ⟨t₂, ht₂, hd₂⟩ := ih (l.drop m) h₂ (by omega)
      refine ⟨node t₁ t₂, by rw [leaves, ht₁, ht₂, List.take_append_drop], ?_⟩
      rw [hl₁] at hd₁
      rw [hl₂] at hd₂
      have hhalf : l.length - m = (l.length + 2 - 1) / 2 := by omega
      have hstep : Nat.clog 2 l.length = Nat.clog 2 ((l.length + 2 - 1) / 2) + 1 :=
        Nat.clog_of_two_le (by norm_num) hge
      have hmono : Nat.clog 2 m ≤ Nat.clog 2 (l.length - m) := Nat.clog_mono_right 2 (by omega)
      simp only [depth]
      rw [hstep, ← hhalf]
      omega

end Reduction

/-- **The deterministic measurement is `O(log n)` deep.** Some balanced tree of the selected stabilizers
evaluates to the scratch row, so the product needs `⌈log₂ n⌉` rounds of `rowsum`, not `n` of them. -/
theorem scratch_log_depth {T : Tableau n} (h : Valid T) (a : Fin n) (hne : selected T a ≠ []) :
    ∃ t : Reduction n, t.eval = scratch T a ∧ t.depth ≤ Nat.clog 2 n := by
  obtain ⟨t, hl, hd⟩ := Reduction.exists_balanced (selected T a).length (selected T a) hne le_rfl
  refine ⟨t, h.reduction_eq_scratch a t (by rw [hl]), le_trans hd ?_⟩
  exact Nat.clog_mono_right 2 (selected_length_le T a)

end CliffordMachine
