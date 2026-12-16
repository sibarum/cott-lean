import CliffordMachine.Spectrum
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Analysis.Matrix.PosDef

/-!
# Certificates for the lowest levels

A Hamiltonian too large for closed forms can still have its lowest levels proved, by a certificate found in floating
point and checked in whole numbers. To show that every eigenvalue is at least `λ`, write

`H − λ = Gᵀ G + E`

with `G` rounded to ten places. The first part is positive whatever `G` is, and `E` is the rounding, small enough to be
diagonally dominant, so positive too by Gershgorin. Nothing exact has to be factored, so the numbers stay short.

With `H + w wᵀ` in place of `H` the same check shows that at most one eigenvalue lies below `λ`, because a lift along one
vector can move only one level. A trial vector bounds the lowest level from above. Together (`Coded.certified`) they
give the ground level in an interval, and a gap with nothing in it.

The Hamiltonian is kept as whole numbers on `X^x Z^z`, with `x` and `z` the binary digits of natural numbers
(`Coded`), because the kernel is fast on those. `Coded.ham` is the same as a list of rows with coefficients.
-/

namespace CliffordMachine

open Finset Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-! ## Basis states as numbers -/

/-- The binary digits of a number, as a bit string. -/
def bitsOf (n k : ℕ) : Fin n → ZMod 2 := fun j => tb (k.testBit j)

theorem tb_injective : Function.Injective tb := by decide

theorem bitsOf_xor (n a b : ℕ) : bitsOf n (a ^^^ b) = bitsOf n a + bitsOf n b := by
  funext j; simp [bitsOf, Nat.testBit_xor, tb_xor]

theorem bitsOf_inj {a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : bitsOf n a = bitsOf n b) : a = b := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < n
  · exact tb_injective (congrFun h ⟨j, hj⟩)
  · have hp : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hj)
    rw [Nat.testBit_lt_two_pow (ha.trans_le hp), Nat.testBit_lt_two_pow (hb.trans_le hp)]

/-- Numbers below `2^n` are the basis states. -/
noncomputable def codes (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → ZMod 2) :=
  Equiv.ofBijective (fun k => bitsOf n k) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨fun a b h => Fin.ext (bitsOf_inj a.2 b.2 h), by simp [ZMod.card]⟩)

/-- The number of a basis state. -/
noncomputable def num (s : Fin n → ZMod 2) : ℕ := ((codes n).symm s).1

theorem num_lt (s : Fin n → ZMod 2) : num s < 2 ^ n := ((codes n).symm s).2
theorem bitsOf_num (s : Fin n → ZMod 2) : bitsOf n (num s) = s := (codes n).apply_symm_apply s
theorem num_inj {s t : Fin n → ZMod 2} (h : num s = num t) : s = t := by rw [← bitsOf_num s, h, bitsOf_num]
theorem num_bitsOf {k : ℕ} (h : k < 2 ^ n) : num (bitsOf n k) = k := bitsOf_inj (num_lt _) h (bitsOf_num _)

/-- A sum over basis states is a sum over numbers. -/
theorem sum_num {M : Type*} [AddCommMonoid M] (f : ℕ → M) : ∑ s : Fin n → ZMod 2, f (num s) = ∑ k ∈ range (2 ^ n), f k := by
  rw [← Equiv.sum_comp (codes n), Finset.sum_range]
  exact sum_congr rfl fun k _ => by rw [num, Equiv.symm_apply_apply]

/-! ## The Hamiltonian in whole numbers -/

/-- The parity of the first `n` digits. -/
def par : ℕ → ℕ → Bool
  | 0, _ => false
  | n + 1, k => k.testBit n ^^ par n k

theorem tb_par (n k : ℕ) : tb (par n k) = ∑ j : Fin n, tb (k.testBit j) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [par, tb_xor, ih, Fin.sum_univ_castSucc, add_comm]; rfl

/-- The sign of `n` digits. -/
def sgnZ (n k : ℕ) : ℤ := if par n k then -1 else 1

/-- The number of `Y`s of `X^x Z^z`, mod 4. -/
def yCount (n x z : ℕ) : ZMod 4 := ∑ j : Fin n, if (tb (x.testBit j), tb (z.testBit j)) = ((1, 1) : Pauli1) then 1 else 0

/-- `X^x Z^z` as a row, for an even number of `Y`s: the sign makes up for `Y = i X Z`. -/
def codeRow (n x z : ℕ) : Row n := ⟨fun j => (tb (x.testBit j), tb (z.testBit j)), if yCount n x z = 2 then 1 else 0⟩

theorem codeRow_mat {x z i j : ℕ} (hy : yCount n x z = 0 ∨ yCount n x z = 2) (hx : x < 2 ^ n) (hi : i < 2 ^ n)
    (hj : j < 2 ^ n) :
    (codeRow n x z).mat (bitsOf n i) (bitsOf n j) = if i ^^^ j = x then ((sgnZ n (z &&& j) : ℤ) : ℂ) else 0 := by
  simp only [Row.mat, decodeC, decode, Row.toPauli, Matrix.map_apply, Matrix.smul_apply, tensor_apply, smul_eq_mul]
  by_cases h : i ^^^ j = x
  · have hb : bitsOf n i = bitsOf n j + bitsOf n x := by
      rw [← h, ← bitsOf_xor, Nat.xor_comm i j, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    have hp : ∀ a : Fin n, σ ((codeRow n x z).p a) (bitsOf n i a) (bitsOf n j a)
        = iu (dbl (tb ((z &&& j).testBit a)) + if (codeRow n x z).p a = (1, 1) then 1 else 0) := fun a => by
      rw [hb, Nat.testBit_and, tb_and]
      exact if_pos rfl
    rw [if_pos h, prod_congr rfl fun a _ => hp a, ← iu_sum, ← iu_add, sum_add_distrib, ← map_sum, ← tb_par]
    have hc : dbl (codeRow n x z).r + (dbl (tb (par n (z &&& j))) + yCount n x z) = dbl (tb (par n (z &&& j))) := by
      exact (by decide : ∀ (y : ZMod 4) (t : ZMod 2), y = 0 ∨ y = 2 →
        dbl (if y = 2 then 1 else 0) + (dbl t + y) = dbl t) _ _ hy
    change cx (iu (dbl (codeRow n x z).r + (dbl (tb (par n (z &&& j))) + yCount n x z))) = _
    rw [hc, sgnZ]
    cases par n (z &&& j)
    · simp [tb, iu]
    · rw [show iu (dbl (tb true)) = -1 from by decide]; simp
  · rw [if_neg h]
    have hb : bitsOf n i ≠ bitsOf n j + bitsOf n x := fun e => h <| by
      rw [← bitsOf_xor] at e
      rw [bitsOf_inj hi (Nat.xor_lt_two_pow hj hx) e, Nat.xor_comm j x, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hb
    rw [prod_eq_zero (mem_univ a), mul_zero, map_zero]
    exact if_neg ha

/-- A real Hamiltonian in units of `10⁻¹²`: for each flip `x`, coefficients of `X^x Z^z` with their `z`. -/
abbrev Coded := List (ℕ × List (ℤ × ℕ))

namespace Coded

/-- The Hamiltonian itself. -/
noncomputable def ham (gs : Coded) (n : ℕ) : Ham n :=
  gs.flatMap fun g => g.2.map fun t => ((t.1 : ℝ) / 10 ^ 12, codeRow n g.1 t.2)

/-- One flip's part of the matrix, in column `j`. -/
def val (n : ℕ) (l : List (ℤ × ℕ)) (j : ℕ) : ℤ := (l.map fun t => t.1 * sgnZ n (t.2 &&& j)).sum

/-- The matrix, in units of `10⁻¹²`. -/
def entry (n : ℕ) (gs : Coded) (i j : ℕ) : ℤ := (gs.map fun g => if i ^^^ j = g.1 then val n g.2 j else 0).sum

/-- Every flip is in range and every string has an even number of `Y`s. -/
def Good (n : ℕ) (gs : Coded) : Prop := ∀ g ∈ gs, g.1 < 2 ^ n ∧ ∀ t ∈ g.2, yCount n g.1 t.2 = 0 ∨ yCount n g.1 t.2 = 2

instance (n : ℕ) (gs : Coded) : Decidable (Good n gs) := by unfold Good; infer_instance

theorem _root_.CliffordMachine.Ham.mat_append (H K : Ham n) : Ham.mat (H ++ K) = H.mat + K.mat := by
  simp [Ham.mat]

theorem mat_apply (gs : Coded) (h : Good n gs) (s t : Fin n → ZMod 2) :
    (gs.ham n).mat s t = (((entry n gs (num s) (num t) : ℤ) : ℝ) / 10 ^ 12 : ℝ) := by
  induction gs with
  | nil => simp [ham, entry]
  | cons g gs ih =>
    have e : (Coded.ham (g :: gs) n).mat s t
        = Ham.mat (g.2.map fun t => ((t.1 : ℝ) / 10 ^ 12, codeRow n g.1 t.2)) s t + (Coded.ham gs n).mat s t := by
      rw [← Matrix.add_apply, ← Ham.mat_append]; rfl
    have hg := h g (by simp)
    have hl : ∀ l : List (ℤ × ℕ), (∀ t ∈ l, yCount n g.1 t.2 = 0 ∨ yCount n g.1 t.2 = 2) →
        Ham.mat (l.map fun t => ((t.1 : ℝ) / 10 ^ 12, codeRow n g.1 t.2)) s t
          = (((if num s ^^^ num t = g.1 then val n l (num t) else 0 : ℤ) : ℝ) / 10 ^ 12 : ℝ) := fun l => by
      induction l with
      | nil => intro _; simp [val]
      | cons u l il =>
        intro hu
        rw [List.map_cons, Ham.mat_cons, Matrix.add_apply, il fun t ht => hu t (by simp [ht]), Matrix.smul_apply]
        have := codeRow_mat (hu u (by simp)) hg.1 (num_lt s) (num_lt t)
        rw [bitsOf_num, bitsOf_num] at this
        rw [this]
        split_ifs
        · simp only [val, List.map_cons, List.sum_cons]; push_cast; rw [smul_eq_mul]; ring
        · simp
    rw [e, ih fun g hg => h g (by simp [hg]), hl _ hg.2]
    simp only [entry, List.map_cons, List.sum_cons]
    push_cast; ring

/-- A sum along a row only meets the flips. -/
theorem sum_entry (gs : Coded) (h : Good n gs) (i : ℕ) (hi : i < 2 ^ n) (f : ℕ → ℤ) :
    ∑ j ∈ range (2 ^ n), entry n gs i j * f j = (gs.map fun g => val n g.2 (i ^^^ g.1) * f (i ^^^ g.1)).sum := by
  induction gs with
  | nil => simp [entry]
  | cons g gs ih =>
    have hx := (h g (by simp)).1
    simp only [entry, List.map_cons, List.sum_cons, add_mul, sum_add_distrib] at ih ⊢
    rw [ih fun g hg => h g (by simp [hg]), sum_eq_single (i ^^^ g.1)]
    · rw [if_pos (by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor])]
    · intro j _ hj
      rw [if_neg fun e => hj (by rw [← e, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]), zero_mul]
    · exact fun hn => absurd (mem_range.2 (Nat.xor_lt_two_pow hi hx)) hn

/-! ### The same for the kernel

The functions above are for reading. The ones here are for computing: plain recursions with the operations of `ℕ` and
`ℤ` the kernel does directly. -/

theorem beq_eq (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

theorem val_cons (n : ℕ) (t : ℤ × ℕ) (l : List (ℤ × ℕ)) (j : ℕ) :
    val n (t :: l) j = t.1 * sgnZ n (t.2 &&& j) + val n l j := rfl

theorem entry_cons (n : ℕ) (g : ℕ × List (ℤ × ℕ)) (gs : Coded) (i j : ℕ) :
    entry n (g :: gs) i j = (if i ^^^ j = g.1 then val n g.2 j else 0) + entry n gs i j := rfl

/-- `par`, from the last digit up. -/
def parK : ℕ → ℕ → Bool
  | 0, _ => false
  | n + 1, k => Nat.beq (k % 2) 1 ^^ parK n (k / 2)

theorem parK_eq (n k : ℕ) : parK n k = par n k := by
  apply tb_injective
  rw [tb_par]
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [parK, tb_xor, ih, Fin.sum_univ_succ]
    congr 1
    · rw [Fin.val_zero, Nat.testBit_zero, beq_eq]
    · exact sum_congr rfl fun j _ => by rw [Fin.val_succ, Nat.testBit_succ]

/-- `val`. -/
def valK (n : ℕ) : List (ℤ × ℕ) → ℕ → ℤ
  | [], _ => 0
  | t :: l, j => bif parK n (Nat.land t.2 j) then Int.sub (valK n l j) t.1 else Int.add (valK n l j) t.1

theorem valK_eq (n : ℕ) (l : List (ℤ × ℕ)) (j : ℕ) : valK n l j = val n l j := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [valK, ih, parK_eq, val_cons, sgnZ]
    change (bif par n (t.2 &&& j) then val n l j - t.1 else val n l j + t.1) = _ + val n l j
    cases par n (t.2 &&& j) <;> simp <;> ring

/-- `entry`. -/
def entryK (n : ℕ) : Coded → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | g :: gs, i, j => bif Nat.beq (Nat.xor i j) g.1 then Int.add (valK n g.2 j) (entryK n gs i j) else entryK n gs i j

theorem entryK_eq (n : ℕ) (gs : Coded) (i j : ℕ) : entryK n gs i j = entry n gs i j := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [entryK, ih, valK_eq, entry_cons, beq_eq]
    change (bif decide (i ^^^ j = g.1) then val n g.2 j + entry n gs i j else entry n gs i j) = _ + entry n gs i j
    by_cases h : i ^^^ j = g.1
    · rw [if_pos h, decide_eq_true h]; rfl
    · rw [if_neg h, decide_eq_false h, zero_add]; rfl

/-! ## The lower bound -/

/-- A table read by the binary digits of its index, lowest first: a list would be walked from the front at every
reading. -/
inductive Table (α : Type) where
  /-- One value for every index. -/
  | leaf (a : α)
  /-- Even and odd indices. -/
  | node (even odd : Table α)

/-- Read a table. -/
def Table.get {α : Type} : Table α → ℕ → α
  | .leaf a, _ => a
  | .node l r, k => bif Nat.beq (k % 2) 0 then l.get (k / 2) else r.get (k / 2)

/-- The columns of a table have a common bound on their lengths. -/
theorem Table.exists_length {α : Type} (t : Table (List α)) : ∃ K, ∀ k, (t.get k).length ≤ K := by
  induction t with
  | leaf a => exact ⟨a.length, fun _ => le_rfl⟩
  | node l r hl hr =>
    obtain ⟨K, hK⟩ := hl
    obtain ⟨L, hL⟩ := hr
    refine ⟨max K L, fun k => ?_⟩
    rw [Table.get]
    cases Nat.beq (k % 2) 0
    · exact (hL _).trans (le_max_right _ _)
    · exact (hK _).trans (le_max_left _ _)

/-- A certificate that `H + w wᵀ` is at least `lam · 10⁻⁶`. The basis states are sorted into blocks, and `w` lives in the
block `home`. -/
structure Cert where
  /-- The block of each basis state. -/
  owner : Table ℕ
  /-- The basis states of each block. -/
  blocks : Table (List ℕ)
  /-- The lift, in units of `10⁻¹⁰`. -/
  w : Table ℤ
  /-- The block of the lift. -/
  home : ℕ
  /-- The columns of `G`, in units of `10⁻¹⁰`. -/
  cols : Table (List ℤ)
  /-- The bound, in units of `10⁻⁶`. -/
  lam : ℤ

/-- The product of two columns, as far as the shorter one goes. -/
def dot : List ℤ → List ℤ → ℤ
  | a :: l, b :: m => Int.add (Int.mul a b) (dot l m)
  | _, _ => 0

theorem dot_eq (l m : List ℤ) (K : ℕ) (h : l.length ≤ K) : dot l m = ∑ k ∈ range K, l.getD k 0 * m.getD k 0 := by
  induction l generalizing m K with
  | nil => simp [dot]
  | cons a l ih =>
    cases m with
    | nil => simp [dot]
    | cons b m =>
      obtain ⟨K, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by simp at h; omega⟩
      rw [dot, ih m K (by simpa using h), sum_range_succ', add_comm]
      change a * b + _ = _
      simp

namespace Cert

/-- The block of `i`. -/
def own (c : Cert) (i : ℕ) : ℕ := c.owner.get i
/-- The states in the block of `i`. -/
def mates (c : Cert) (i : ℕ) : List ℕ := c.blocks.get (c.own i)
/-- The lift at `i`. -/
def lift (c : Cert) (i : ℕ) : ℤ := c.w.get i
/-- Column `i` of `G`. -/
def col (c : Cert) (i : ℕ) : List ℤ := c.cols.get i

/-- What the rounding leaves, in units of `10⁻²⁰`. -/
def rest (n : ℕ) (gs : Coded) (c : Cert) (i j : ℕ) : ℤ :=
  100000000 * entryK n gs i j + c.lift i * c.lift j - (if i = j then c.lam * 100000000000000 else 0)
    - if c.own i = c.own j then dot (c.col i) (c.col j) else 0

/-- The sizes of the rest along a row, off the diagonal. -/
def offK (n : ℕ) (gs : Coded) (c : Cert) (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | j :: l => bif Nat.beq j i then offK n gs c i l else Nat.add (Int.natAbs (rest n gs c i j)) (offK n gs c i l)

theorem offK_eq (n : ℕ) (gs : Coded) (c : Cert) (i : ℕ) (l : List ℕ) :
    ((offK n gs c i l : ℕ) : ℤ) = (l.map fun j => if j = i then 0 else |rest n gs c i j|).sum := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons, List.sum_cons, ← ih, offK, beq_eq]
    by_cases h : j = i
    · rw [if_pos h, decide_eq_true h, zero_add]; rfl
    · rw [if_neg h, decide_eq_false h]
      change ((Int.natAbs (rest n gs c i j) + offK n gs c i l : ℕ) : ℤ) = _
      rw [Nat.cast_add, Int.natCast_natAbs]

/-- The check of one row: the block is closed, and the rest is diagonally dominant. -/
def RowOk (n : ℕ) (gs : Coded) (c : Cert) (i : ℕ) : Prop :=
  i ∈ c.mates i ∧ (c.lift i = 0 ∨ c.own i = c.home) ∧
    (∀ g ∈ gs, (i ^^^ g.1) ∈ c.mates i ∨ valK n g.2 (i ^^^ g.1) = 0) ∧
    ((offK n gs c i (c.mates i) : ℕ) : ℤ) ≤ rest n gs c i i

instance (n : ℕ) (gs : Coded) (c : Cert) (i : ℕ) : Decidable (c.RowOk n gs i) := by unfold RowOk; infer_instance

/-- The whole check. -/
def Ok (n : ℕ) (gs : Coded) (c : Cert) : Prop := ∀ i ∈ List.range (2 ^ n), c.RowOk n gs i

instance (n : ℕ) (gs : Coded) (c : Cert) : Decidable (c.Ok n gs) := by unfold Ok; infer_instance

theorem rest_eq_zero {gs : Coded} {c : Cert} (h : c.Ok n gs) {i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n)
    (hm : j ∉ c.mates i) : c.rest n gs i j = 0 := by
  obtain ⟨hi1, hi2, hi3, -⟩ := h i (List.mem_range.2 hi)
  obtain ⟨hj1, hj2, -⟩ := h j (List.mem_range.2 hj)
  have ho : c.own i ≠ c.own j := fun e => hm (by rw [mates, e]; exact hj1)
  have he : entry n gs i j = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    split_ifs with e
    · have e' : j = i ^^^ g.1 := by rw [← e, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rcases hi3 g hg with h1 | h1
      · exact absurd (e' ▸ h1) hm
      · rw [e', ← valK_eq]; exact h1
    · rfl
  have hw : c.lift i * c.lift j = 0 := by
    rcases hi2 with h1 | h1
    · rw [h1, zero_mul]
    · rcases hj2 with h2 | h2
      · rw [h2, mul_zero]
      · exact absurd (h1.trans h2.symm) ho
  rw [rest, entryK_eq, he, hw, if_neg (show ¬ i = j from fun e => hm (e ▸ hi1)), if_neg ho]; rfl

theorem sum_le_list (l : List ℕ) (s : Finset ℕ) (f : ℕ → ℤ) (h0 : ∀ i, 0 ≤ f i)
    (hs : ∀ i ∈ s, i ∉ l → f i = 0) : ∑ i ∈ s, f i ≤ (l.map f).sum := by
  induction l generalizing s with
  | nil => exact (sum_eq_zero fun i hi => hs i hi (by simp)).le
  | cons a l ih =>
    have h1 := ih (s.erase a) fun i hi hl => hs i (mem_of_mem_erase hi) (by simp [ne_of_mem_erase hi, hl])
    rw [List.map_cons, List.sum_cons]
    by_cases ha : a ∈ s
    · rw [← add_sum_erase _ _ ha]; linarith
    · rw [erase_eq_of_notMem ha] at h1; linarith [h0 a]

/-- The lift as a vector. -/
noncomputable def vec (n : ℕ) (c : Cert) : State n := fun s => ((c.lift (num s) : ℝ) / 10 ^ 10 : ℝ)

/-- **The check is sound**: `H + w wᵀ − λ` is positive. -/
theorem posSemidef {gs : Coded} (hg : Good n gs) {c : Cert} (h : c.Ok n gs) :
    ((gs.ham n).mat + vecMulVec (c.vec n) (star (c.vec n)) - ((c.lam / 10 ^ 6 : ℝ) : ℂ) • 1).PosSemidef := by
  set P := (gs.ham n).mat + vecMulVec (c.vec n) (star (c.vec n)) - ((c.lam / 10 ^ 6 : ℝ) : ℂ) • 1 with hP
  obtain ⟨K, hK⟩ : ∃ K, ∀ i, (c.col i).length ≤ K := c.cols.exists_length
  let u : ℕ → ℕ → State n := fun b k s =>
    if c.own (num s) = b then ((((c.col (num s)).getD k 0 : ℤ) : ℝ) / 10 ^ 10 : ℝ) else 0
  let O : Finset ℕ := univ.image fun s : Fin n → ZMod 2 => c.own (num s)
  let Q : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ := ∑ b ∈ O, ∑ k ∈ range K, vecMulVec (u b k) (star (u b k))
  have hQ : Q.PosSemidef := posSemidef_sum _ fun b _ => posSemidef_sum _ fun k _ => posSemidef_vecMulVec_self_star _
  have hQa : ∀ s t, Q s t = (((if c.own (num s) = c.own (num t) then dot (c.col (num s)) (c.col (num t)) else 0 : ℤ) : ℝ)
      / 10 ^ 20 : ℝ) := fun s t => by
    have hb : c.own (num s) ∈ O := mem_image_of_mem _ (mem_univ s)
    simp only [Q, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, u]
    rw [sum_eq_single (c.own (num s)) (fun b _ hb => by simp [hb.symm]) fun h => absurd hb h]
    by_cases ho : c.own (num s) = c.own (num t)
    · rw [if_pos ho, dot_eq _ _ K (hK _)]
      push_cast
      rw [sum_div]
      refine sum_congr rfl fun k _ => ?_
      rw [if_pos rfl, if_pos ho.symm]
      simp only [Complex.star_def, map_div₀, map_pow, map_ofNat, map_intCast]
      ring
    · simp [ho, Ne.symm ho]
  have hPH : P.IsHermitian := by
    refine ((Ham.mat_hermitian _).add (posSemidef_vecMulVec_self_star _).isHermitian).sub ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have hE : ∀ s t, (P - Q) s t = (((c.rest n gs (num s) (num t) : ℤ) : ℝ) / 10 ^ 20 : ℝ) := fun s t => by
    rw [Matrix.sub_apply, hQa, hP, Matrix.sub_apply, Matrix.add_apply, mat_apply gs hg, vecMulVec_apply, Matrix.smul_apply,
      Matrix.one_apply, rest, entryK_eq, Pi.star_apply, vec, vec, Complex.star_def, Complex.conj_ofReal]
    have hst : (num s = num t) ↔ s = t := ⟨num_inj, fun e => e ▸ rfl⟩
    simp only [hst]
    split_ifs <;> push_cast <;> simp only [smul_eq_mul] <;> ring
  have hEp : (P - Q).PosSemidef := by
    rw [(hPH.sub hQ.isHermitian).posSemidef_iff_eigenvalues_nonneg]
    intro i
    change (0 : ℝ) ≤ _
    have hev : Module.End.HasEigenvalue (Matrix.toLin' (P - Q))
        (((hPH.sub hQ.isHermitian).eigenvalues i : ℝ) : ℂ) := by
      rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']
      have := (hPH.sub hQ.isHermitian).eigenvalues_mem_spectrum_real i
      exact (spectrum.algebraMap_mem_iff ℂ).2 this
    obtain ⟨s, hs⟩ := eigenvalue_mem_ball hev
    obtain ⟨-, -, -, hr⟩ := h (num s) (List.mem_range.2 (num_lt s))
    rw [offK_eq] at hr
    have hsum : ∑ t ∈ univ.erase s, ‖(P - Q) s t‖ ≤ ((c.rest n gs (num s) (num s) : ℤ) : ℝ) / 10 ^ 20 := by
      have h1 : ∑ t ∈ univ.erase s, ‖(P - Q) s t‖
          = ((∑ k ∈ range (2 ^ n), if k = num s then 0 else |c.rest n gs (num s) k| : ℤ) : ℝ) / 10 ^ 20 := by
        rw [← sum_num (n := n) (fun k => if k = num s then 0 else |c.rest n gs (num s) k|),
          ← add_sum_erase _ _ (mem_univ s), if_pos rfl, zero_add]
        push_cast
        rw [sum_div]
        refine sum_congr rfl fun t ht => ?_
        rw [hE, if_neg fun e => ne_of_mem_erase ht (num_inj e), Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < 10 ^ 20)]
      rw [h1]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (sum_le_list (c.mates (num s)) _ _ (fun k => by split_ifs <;> positivity) fun k hk hm => by
        split_ifs
        · rfl
        · rw [rest_eq_zero h (num_lt s) (mem_range.1 hk) hm, abs_zero]).trans hr
    rw [Metric.mem_closedBall, hE, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hs
    linarith [(abs_le.1 (hs.trans hsum)).1]
  have := hEp.add hQ
  rwa [sub_add_cancel] at this

end Cert

/-! ## The upper bound -/

/-- The energy of a trial vector against `U · 10⁻⁶`, in whole numbers. -/
def Below (n : ℕ) (gs : Coded) (v : Table ℤ) (U : ℤ) : Prop :=
  0 < ((List.range (2 ^ n)).map fun i => v.get i ^ 2).sum ∧
  ((List.range (2 ^ n)).map fun i => if v.get i = 0 then 0 else
      v.get i * (gs.map fun g => valK n g.2 (i ^^^ g.1) * v.get (i ^^^ g.1)).sum).sum
    ≤ U * 10 ^ 6 * ((List.range (2 ^ n)).map fun i => v.get i ^ 2).sum

instance (n : ℕ) (gs : Coded) (v : Table ℤ) (U : ℤ) : Decidable (Below n gs v U) := by unfold Below; infer_instance

theorem range_sum (N : ℕ) (f : ℕ → ℤ) : ((List.range N).map f).sum = ∑ i ∈ range N, f i := by
  induction N with
  | zero => rfl
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- The quadratic form in the eigenbasis. -/
theorem quad_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (φ : ι → ℂ) :
    star ((hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ φ) ⬝ᵥ A *ᵥ ((hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ φ)
      = ((∑ i, hA.eigenvalues i * Complex.normSq (φ i) : ℝ) : ℂ) := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have h1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hs : A * U = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    conv_lhs => rw [this]
    change U * _ * Uᴴ * U = _
    rw [Matrix.mul_assoc, h1, Matrix.mul_one]; rfl
  rw [Matrix.mulVec_mulVec, hs, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
  push_cast
  exact sum_congr rfl fun i _ => by rw [Complex.normSq_eq_conj_mul_self]; ring

theorem dot_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (φ : ι → ℂ) :
    star ((hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ φ) ⬝ᵥ ((hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ φ)
      = ((∑ i, Complex.normSq (φ i) : ℝ) : ℂ) := by
  have h1 : (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * hA.eigenvectorUnitary = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  simp [dotProduct, Complex.normSq_eq_conj_mul_self]

theorem exists_le {gs : Coded} (hg : Good n gs) {v : Table ℤ} {U : ℤ} (h : Below n gs v U) :
    ∃ i, (gs.ham n).mat_hermitian.eigenvalues i ≤ U / 10 ^ 6 := by
  obtain ⟨h0, h1⟩ := h
  simp only [valK_eq] at h1
  set hA := (gs.ham n).mat_hermitian
  let ψ : State n := fun s => ((v.get (num s) : ℤ) : ℂ)
  let W : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ := hA.eigenvectorUnitary
  have h2 : W * Wᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  set φ := Wᴴ *ᵥ ψ with hφ
  have hψ : W *ᵥ φ = ψ := by rw [hφ, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  have q := quad_eigen hA φ
  have d := dot_eigen hA φ
  change star (W *ᵥ φ) ⬝ᵥ _ *ᵥ (W *ᵥ φ) = _ at q
  change star (W *ᵥ φ) ⬝ᵥ (W *ᵥ φ) = _ at d
  rw [hψ] at q d
  rw [range_sum] at h0 h1
  rw [range_sum] at h1
  have hd : star ψ ⬝ᵥ ψ = ((∑ i ∈ range (2 ^ n), v.get i ^ 2 : ℤ) : ℂ) := by
    rw [← sum_num (n := n) (fun i => v.get i ^ 2)]
    simp only [dotProduct, Pi.star_apply, ψ, Complex.star_def, map_intCast]
    push_cast
    exact sum_congr rfl fun s _ => by ring
  have hq : star ψ ⬝ᵥ (gs.ham n).mat *ᵥ ψ = ((∑ i ∈ range (2 ^ n), if v.get i = 0 then 0 else
      v.get i * (gs.map fun g => val n g.2 (i ^^^ g.1) * v.get (i ^^^ g.1)).sum : ℤ) : ℂ) / 10 ^ 12 := by
    have : ∀ i ∈ range (2 ^ n), (if v.get i = 0 then 0 else
        v.get i * (gs.map fun g => val n g.2 (i ^^^ g.1) * v.get (i ^^^ g.1)).sum)
        = v.get i * ∑ j ∈ range (2 ^ n), entry n gs i j * v.get j := fun i hi => by
      rw [sum_entry gs hg i (mem_range.1 hi) fun j => v.get j]
      split_ifs with e
      · rw [e, zero_mul]
      · rfl
    rw [sum_congr rfl this,
      ← sum_num (n := n) (fun i => v.get i * ∑ j ∈ range (2 ^ n), entry n gs i j * v.get j)]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ψ, Complex.star_def, map_intCast]
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_num (n := n) (fun j => ((entry n gs (num s) j : ℤ) : ℂ) * ((v.get j : ℤ) : ℂ)), mul_div_assoc, sum_div]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [mat_apply gs hg]; push_cast; ring
  rw [hd] at d
  rw [hq] at q
  have d' : ((∑ i ∈ range (2 ^ n), v.get i ^ 2 : ℤ) : ℝ) = ∑ i, Complex.normSq (φ i) := by exact_mod_cast d
  have q' : ((∑ i ∈ range (2 ^ n), if v.get i = 0 then 0 else
      v.get i * (gs.map fun g => val n g.2 (i ^^^ g.1) * v.get (i ^^^ g.1)).sum : ℤ) : ℝ) / 10 ^ 12
      = ∑ i, hA.eigenvalues i * Complex.normSq (φ i) := by
    apply Complex.ofReal_injective
    rw [← q, Complex.ofReal_div, Complex.ofReal_intCast]
    norm_num
  by_contra hc
  push Not at hc
  have h0' : (0 : ℝ) < ∑ i, Complex.normSq (φ i) := by rw [← d']; exact_mod_cast h0
  have h1' := (Int.cast_le (R := ℝ)).2 h1
  rw [Int.cast_mul, d'] at h1'
  have hlt : (U / 10 ^ 6 : ℝ) * ∑ i, Complex.normSq (φ i) < ∑ i, hA.eigenvalues i * Complex.normSq (φ i) := by
    rw [mul_sum]
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h0'.ne'
    exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (hc i).le (Complex.normSq_nonneg _))
      ⟨i, mem_univ i, mul_lt_mul_of_pos_right (hc i) (lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm hi))⟩
  rw [← q'] at hlt
  push_cast at h1' hlt
  rw [lt_div_iff₀ (by positivity)] at hlt
  linarith

/-! ## The lowest levels -/

/-- With no lift, every eigenvalue is at least `λ`. -/
theorem Cert.le_eigenvalues {gs : Coded} (hg : Good n gs) {c : Cert} (h : c.Ok n gs) (hw : c.w = .leaf 0) (i : Fin n → ZMod 2) :
    (c.lam / 10 ^ 6 : ℝ) ≤ (gs.ham n).mat_hermitian.eigenvalues i := by
  have hp := Cert.posSemidef hg h
  have hv : c.vec n = 0 := by funext s; simp [Cert.vec, Cert.lift, hw, Table.get]
  rw [hv, Matrix.zero_vecMulVec, add_zero] at hp
  set hA := (gs.ham n).mat_hermitian
  have q := hp.dotProduct_mulVec_nonneg ((hA.eigenvectorUnitary : Matrix _ _ ℂ) *ᵥ Pi.single i 1)
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, quad_eigen, dot_eigen,
    smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub] at q
  have q' := Complex.zero_le_real.1 q
  simp only [Pi.single_apply, apply_ite Complex.normSq, map_one, map_zero, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, if_true] at q'
  linarith

/-- With a lift, at most one eigenvalue is below `λ`. -/
theorem Cert.eq_of_lt {gs : Coded} (hg : Good n gs) {c : Cert} (h : c.Ok n gs) {i j : Fin n → ZMod 2}
    (hi : (gs.ham n).mat_hermitian.eigenvalues i < c.lam / 10 ^ 6)
    (hj : (gs.ham n).mat_hermitian.eigenvalues j < c.lam / 10 ^ 6) : i = j := by
  by_contra hij
  have hp := Cert.posSemidef hg h
  set hA := (gs.ham n).mat_hermitian
  let W : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ := hA.eigenvectorUnitary
  let y : State n := star (c.vec n) ᵥ* W
  -- a combination of the two eigenvectors that the lift does not see
  obtain ⟨a, b, hab, h0⟩ : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a * y i + b * y j = 0 := by
    by_cases hy : y i = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by rw [hy]; ring⟩
    · exact ⟨-y j, y i, Or.inr hy, by ring⟩
  let φ : State n := Pi.single i a + Pi.single j b
  have hφi : φ i = a := by simp [φ, Pi.single_eq_of_ne hij]
  have hφj : φ j = b := by simp [φ, Pi.single_eq_of_ne (Ne.symm hij)]
  have hφ0 : ∀ k, k ≠ i → k ≠ j → φ k = 0 := fun k h1 h2 => by simp [φ, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
  have hsum : ∀ f : (Fin n → ZMod 2) → ℝ, ∑ k, f k * Complex.normSq (φ k)
      = f i * Complex.normSq a + f j * Complex.normSq b := fun f => by
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.2 ⟨Ne.symm hij, mem_univ j⟩), hφi, hφj,
      sum_eq_zero, add_zero]
    intro k hk
    rw [hφ0 k (ne_of_mem_erase (mem_of_mem_erase hk)) (ne_of_mem_erase hk), map_zero, mul_zero]
  have hw : star (c.vec n) ⬝ᵥ (W *ᵥ φ) = 0 := by
    rw [Matrix.dotProduct_mulVec]
    change y ⬝ᵥ φ = 0
    rw [dotProduct_add, dotProduct_single, dotProduct_single, mul_comm (y i), mul_comm (y j)]; exact h0
  have q := hp.dotProduct_mulVec_nonneg (W *ᵥ φ)
  have hl : vecMulVec (c.vec n) (star (c.vec n)) *ᵥ (W *ᵥ φ) = 0 := by
    rw [Matrix.vecMulVec_mulVec, hw]; simp
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, hl, add_zero, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, quad_eigen, dot_eigen, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub] at q
  have q' := Complex.zero_le_real.1 q
  have h1 := hsum fun _ => 1
  simp only [one_mul] at h1
  rw [hsum, h1] at q'
  have ha := Complex.normSq_nonneg a
  have hb := Complex.normSq_nonneg b
  rcases hab with h2 | h2
  · nlinarith [mul_pos (sub_pos.2 hi) (Complex.normSq_pos.2 h2), mul_nonneg (sub_pos.2 hj).le hb]
  · nlinarith [mul_pos (sub_pos.2 hj) (Complex.normSq_pos.2 h2), mul_nonneg (sub_pos.2 hi).le ha]

/-- No term moves the basis state `j`. -/
def Alone (n : ℕ) (gs : Coded) (j : ℕ) : Prop := ∀ g ∈ gs, g.1 = 0 ∨ valK n g.2 j = 0

instance (n : ℕ) (gs : Coded) (j : ℕ) : Decidable (Alone n gs j) := by unfold Alone; infer_instance

/-- **A basis state that no term moves is an exact level**, with its diagonal entry. -/
theorem mem_spectrum_of_alone {gs : Coded} (hg : Good n gs) {j : ℕ} (hj : j < 2 ^ n) (h : Alone n gs j) :
    (((entryK n gs j j : ℤ) / 10 ^ 12 : ℝ) : ℂ) ∈ spectrum ℂ (gs.ham n).mat := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := Pi.single (bitsOf n j) 1)
    ⟨Module.End.mem_eigenspace_iff.2 ?_, fun e => one_ne_zero (α := ℂ) (by simpa using congrFun e (bitsOf n j))⟩
  funext s
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply, mat_apply gs hg, num_bitsOf hj, entryK_eq]
  by_cases hs : s = bitsOf n j
  · rw [hs, num_bitsOf hj]; simp
  · have h0 : entry n gs (num s) j = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨g, hg', rfl⟩ := List.mem_map.1 hx
      split_ifs with e
      · rcases h g hg' with h1 | h1
        · rw [h1] at e
          have e2 : num s = j := by
            calc num s = num s ^^^ j ^^^ j := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
              _ = j := by rw [e, Nat.zero_xor]
          exact absurd (by rw [← bitsOf_num s, e2]) hs
        · rw [← valK_eq]; exact h1
      · rfl
    rw [h0]; simp [Pi.single_eq_of_ne hs]

/-- **The lowest two levels, certified.**
 Exactly one eigenvalue, with multiplicities counted, lies below `c₁.lam`, and it
is between `c₀.lam` and `U`, all in units of `10⁻⁶`. -/
theorem certified (n : ℕ) (gs : Coded) (c₀ c₁ : Cert) (v : Table ℤ) (U : ℤ) (hg : Good n gs)
    (h₀ : c₀.w = .leaf 0 ∧ c₀.Ok n gs) (h₁ : c₁.Ok n gs) (hv : Below n gs v U) (hU : U < c₁.lam) :
    ∃ i, (c₀.lam / 10 ^ 6 : ℝ) ≤ (gs.ham n).mat_hermitian.eigenvalues i ∧
      (gs.ham n).mat_hermitian.eigenvalues i ≤ U / 10 ^ 6 ∧
      ∀ j ≠ i, (c₁.lam / 10 ^ 6 : ℝ) ≤ (gs.ham n).mat_hermitian.eigenvalues j := by
  obtain ⟨i, hi⟩ := exists_le hg hv
  have hU' : (U / 10 ^ 6 : ℝ) < c₁.lam / 10 ^ 6 := by
    have : (U : ℝ) < c₁.lam := by exact_mod_cast hU
    linarith
  refine ⟨i, Cert.le_eigenvalues hg h₀.2 h₀.1 i, hi, fun j hj => ?_⟩
  by_contra hc
  exact hj (Cert.eq_of_lt hg h₁ (not_le.1 hc) (hi.trans_lt hU'))

end Coded

end CliffordMachine
