import CliffordMachine.Gates

/-!
# The tableau and measurement

A tableau has `2n` rows. Row `inl i` is destabilizer `i`, row `inr i` is stabilizer `i`; in the kernels
these are rows `i` and `n + i`. Three invariants (`Valid`) hold at `|0…0⟩` and survive every gate and every
measurement (`valid_run`).

They are what makes a measurement right. In the deterministic case the scratch row always comes out as
`± Z_a`, so its sign is the outcome (`scratch_eq`); that rests on the `2n` rows being a basis of all bit
strings (`Valid.spans`), which follows from the invariants alone.

**One correction to the textbook remark that `rowsum`'s total is never odd.** In the random case the pivot
`p` is also multiplied into its own destabilizer when that row has `x = 1`. Those two rows anticommute, so
the total *is* odd (`odd_total_occurs`) and the row written is meaningless. It does no harm, because the next
step overwrites exactly that row. For every other row the total is even (`step1_total_even`). A kernel must
not assert evenness on row `p − n`, or must skip it.
-/

namespace CliffordMachine

open Finset Sum

variable {n : ℕ}

/-- The tableau: destabilizers on the left, stabilizers on the right. -/
abbrev Tableau (n : ℕ) := Fin n ⊕ Fin n → Row n

/-- The row `X_i`. -/
def xRow (i : Fin n) : Row n := ⟨Pi.single i (1, 0), 0⟩

/-- The row `(−1)^r Z_a`. -/
def zRow (a : Fin n) (r : ZMod 2) : Row n := ⟨Pi.single a (0, 1), r⟩

/-- The tableau of `|0…0⟩`. -/
def init : Tableau n
  | inl i => xRow i
  | inr i => zRow i 0

/-- The `x` bit of qubit `a`. -/
def Row.x (P : Row n) (a : Fin n) : ZMod 2 := (P.p a).1

/-- The invariants. -/
structure Valid (T : Tableau n) : Prop where
  /-- The stabilizers commute. -/
  stab : ∀ i j, symp (T (inr i)).p (T (inr j)).p = 0
  /-- The destabilizers commute. -/
  destab : ∀ i j, symp (T (inl i)).p (T (inl j)).p = 0
  /-- Destabilizer `i` anticommutes with stabilizer `i` and commutes with the others. -/
  pair : ∀ i j, symp (T (inl i)).p (T (inr j)).p = if i = j then 1 else 0

theorem symp_single_left (a : Fin n) (p : Pauli1) (v : Bits n) :
    symp (Pi.single a p) v = symp1 p (v a) := by
  rw [symp, sum_eq_single a]
  · rw [Pi.single_eq_same]
  · intro j _ hj; rw [Pi.single_eq_of_ne hj]; simp [symp1]
  · simp

/-- `Z_a` sees exactly the `x` bit of qubit `a`. -/
theorem symp_zRow (a : Fin n) (r : ZMod 2) (v : Bits n) : symp (zRow a r).p v = (v a).1 := by
  rw [zRow, symp_single_left]; simp [symp1]

theorem valid_init : Valid (init (n := n)) where
  stab i j := by
    change symp (zRow i 0).p (zRow j 0).p = 0
    rw [symp_zRow]; by_cases h : i = j
    · subst h; simp [zRow]
    · simp [zRow, Pi.single_eq_of_ne h]
  destab i j := by
    change symp (Pi.single i (1, 0)) (Pi.single j (1, 0)) = 0
    rw [symp_single_left]; by_cases h : i = j
    · subst h; simp [symp1]
    · simp [Pi.single_eq_of_ne h, symp1]
  pair i j := by
    change symp (Pi.single i (1, 0)) (Pi.single j (0, 1)) = _
    rw [symp_single_left]; by_cases h : i = j
    · subst h; simp [symp1]
    · simp [symp1, h]

/-- A gate acts on every row. -/
def Tableau.act (T : Tableau n) (G : Gate n) : Tableau n := fun i => (T i).act G

theorem Valid.act {T : Tableau n} (h : Valid T) (G : Gate n) : Valid (T.act G) where
  stab i j := (G.symp_bits _ _).trans (h.stab i j)
  destab i j := (G.symp_bits _ _).trans (h.destab i j)
  pair i j := (G.symp_bits _ _).trans (h.pair i j)

/-! ## The rows are a basis -/

theorem symp_combination {T : Tableau n} (h : Valid T) (c : Fin n ⊕ Fin n → ZMod 2) (j : Fin n ⊕ Fin n) :
    symp (∑ i, c i • (T i).p) (T j).p = c j.swap := by
  rw [symp_sum_left, Fintype.sum_sum_type]
  simp only [symp_smul_left]
  cases j with
  | inl j =>
    simp only [h.destab, mul_zero, sum_const_zero, zero_add, Sum.swap_inl]
    rw [sum_eq_single j]
    · rw [symp_comm, h.pair, if_pos rfl, mul_one]
    · intro i _ hi; rw [symp_comm, h.pair, if_neg (Ne.symm hi), mul_zero]
    · simp
  | inr j =>
    simp only [h.stab, mul_zero, sum_const_zero, add_zero, Sum.swap_inr, h.pair]
    simp

/-- Every bit string is a product of rows. -/
theorem Valid.spans {T : Tableau n} (h : Valid T) :
    Function.Surjective fun c : Fin n ⊕ Fin n → ZMod 2 => ∑ i, c i • (T i).p := by
  refine ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun c d hcd => funext fun i => ?_, ?_⟩).2
  · have := congrArg (fun v => symp v (T i.swap).p) hcd
    simp only [symp_combination h] at this
    rwa [Sum.swap_swap] at this
  · simp only [Fintype.card_pi, Fintype.card_prod, ZMod.card, prod_const, card_univ, Fintype.card_sum,
      Fintype.card_fin]
    rw [← two_mul, pow_mul]; norm_num

/-- A string that commutes with every row is the identity. -/
theorem Valid.eq_zero {T : Tableau n} (h : Valid T) (v : Bits n) (hv : ∀ i, symp v (T i).p = 0) :
    v = 0 := by
  obtain ⟨c, rfl⟩ := h.spans v
  have hc : c = 0 := funext fun i => by
    have := hv i.swap
    rw [symp_combination h, Sum.swap_swap] at this
    exact this
  simp [hc]

/-! ## rowsum -/

/-- `rowsum(h, i)`: set row `h` to row `i` times row `h`. -/
def rowsum (T : Tableau n) (h i : Fin n ⊕ Fin n) : Tableau n := Function.update T h ((T i).mul (T h))

open scoped Classical in
/-- Rowsums that read one row `q` and write other, distinct rows do not interact: carried out one after
another, in any order, they give what they give in parallel. -/
theorem rowsum_parallel (q : Fin n ⊕ Fin n) (l : List (Fin n ⊕ Fin n)) (hl : l.Nodup) (hq : q ∉ l)
    (T : Tableau n) :
    l.foldl (fun T h => rowsum T h q) T = fun i => if i ∈ l then (T q).mul (T i) else T i := by
  induction l generalizing T with
  | nil => simp
  | cons h l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.mem_cons, not_or] at hq
    rw [List.foldl_cons, ih hl.2 hq.2]
    funext i
    have hqh : rowsum T h q q = T q := Function.update_of_ne hq.1 _ _
    rw [hqh]
    by_cases hi : i = h
    · subst hi; simp [hl.1, rowsum]
    · simp [hi, rowsum]

/-! ## Measurement, random case -/

/-- Step 1: multiply the pivot into every other row with `x_a = 1`. -/
def step1 (T : Tableau n) (a p : Fin n) : Tableau n := fun i =>
  if i ≠ inr p ∧ (T i).x a = 1 then (T (inr p)).mul (T i) else T i

theorem step1_bits (T : Tableau n) (a p : Fin n) (i : Fin n ⊕ Fin n) (hi : i ≠ inr p) :
    (step1 T a p i).p = (T i).x a • (T (inr p)).p + (T i).p := by
  unfold step1
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) ((T i).x a) with h | h <;> simp [h, hi]

/-- Away from the pivot's own destabilizer, the total of every rowsum in step 1 is even. -/
theorem step1_total_even {T : Tableau n} (h : Valid T) (p : Fin n) (i : Fin n ⊕ Fin n) (hi : i ≠ inl p) :
    Row.total (T (inr p)) (T i) = 0 ∨ Row.total (T (inr p)) (T i) = 2 := by
  rw [Row.total_even_iff]
  cases i with
  | inl i => rw [symp_comm, h.pair, if_neg fun e => hi (by rw [e])]
  | inr i => exact h.stab p i

/-- On the pivot's own destabilizer it is odd, always. -/
theorem step1_total_odd {T : Tableau n} (h : Valid T) (p : Fin n) :
    ¬ (Row.total (T (inr p)) (T (inl p)) = 0 ∨ Row.total (T (inr p)) (T (inl p)) = 2) := by
  rw [Row.total_even_iff, symp_comm, h.pair, if_pos rfl]; decide

/-- And step 1 does reach that row: after `S` then `H` on one qubit, both rows have `x = 1` and the total
is `3`. -/
theorem odd_total_occurs :
    let T : Tableau 1 := (init.act (.S 0)).act (.H 0)
    (T (inl 0)).x 0 = 1 ∧ (T (inr 0)).x 0 = 1 ∧ Row.total (T (inr 0)) (T (inl 0)) = 3 := by decide

/-- The random case: pivot `p`, random bit `c`. -/
def measureRandom (T : Tableau n) (a p : Fin n) (c : ZMod 2) : Tableau n
  | inl i => if i = p then T (inr p) else step1 T a p (inl i)
  | inr i => if i = p then zRow a c else step1 T a p (inr i)

theorem Valid.measureRandom {T : Tableau n} (h : Valid T) (a p : Fin n) (hp : (T (inr p)).x a = 1)
    (c : ZMod 2) : Valid (measureRandom T a p c) := by
  have bit : ∀ x : ZMod 2, x * 1 + x = 0 := by decide
  -- `Z_a` commutes with every row that step 1 has cleared
  have hz : ∀ i, i ≠ inr p → symp (zRow a c).p (step1 T a p i).p = 0 := fun i hi => by
    rw [symp_zRow, step1_bits T a p i hi]
    simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [show ((T (inr p)).p a).1 = 1 from hp]
    exact bit _
  -- the pivot commutes with every row but its destabilizer
  have hq : ∀ i, i ≠ inl p → symp (T (inr p)).p (T i).p = 0 := fun i hi =>
    (Row.total_even_iff _ _).1 (step1_total_even h p i hi)
  have hq' : ∀ i, i ≠ inl p → i ≠ inr p → symp (T (inr p)).p (step1 T a p i).p = 0 := fun i hi hi' => by
    rw [step1_bits T a p i hi', symp_add_right, symp_smul_right, symp_self, hq i hi, mul_zero, add_zero]
  -- step 1 keeps the products of the other rows
  have hs : ∀ i j, i ≠ inl p → i ≠ inr p → j ≠ inl p → j ≠ inr p →
      symp (step1 T a p i).p (step1 T a p j).p = symp (T i).p (T j).p := fun i j hi hi' hj hj' => by
    rw [step1_bits T a p i hi', symp_add_left, symp_smul_left, hq' j hj hj', step1_bits T a p j hj',
      symp_add_right, symp_smul_right, symp_comm (T i).p (T (inr p)).p, hq i hi]
    ring
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩ <;> simp only [CliffordMachine.measureRandom] <;>
    by_cases hi : i = p <;> by_cases hj : j = p <;> simp only [hi, hj, if_true, if_false]
  · exact symp_self _
  · exact hz _ (by simpa using hj)
  · rw [symp_comm]; exact hz _ (by simpa using hi)
  · rw [hs _ _ (by simp) (by simpa using hi) (by simp) (by simpa using hj)]; exact h.stab i j
  · exact symp_self _
  · exact hq' _ (by simpa using hj) (by simp)
  · rw [symp_comm]; exact hq' _ (by simpa using hi) (by simp)
  · rw [hs _ _ (by simpa using hi) (by simp) (by simpa using hj) (by simp)]; exact h.destab i j
  · rw [symp_comm, symp_zRow]; exact hp
  · rw [if_neg (Ne.symm hj)]; exact hq' _ (by simp) (by simpa using hj)
  · rw [symp_comm]; exact hz _ (by simp)
  · rw [hs _ _ (by simpa using hi) (by simp) (by simp) (by simpa using hj)]; exact h.pair i j

/-! ## Measurement, deterministic case -/

/-- The stabilizers to multiply: those whose destabilizer has `x_a = 1`. -/
def selected (T : Tableau n) (a : Fin n) : List (Row n) :=
  ((List.finRange n).filter fun i => (T (inl i)).x a = 1).map fun i => T (inr i)

/-- The scratch row: start from the identity and multiply the selected stabilizers in. -/
def scratch (T : Tableau n) (a : Fin n) : Row n := (selected T a).foldr Row.mul 1

theorem foldr_bits (l : List (Row n)) : (l.foldr Row.mul 1).p = (l.map Row.p).sum := by
  induction l with
  | nil => rfl
  | cons P l ih => rw [List.foldr_cons, Row.mul_p, ih, List.map_cons, List.sum_cons]

theorem symp_list_sum (l : List (Row n)) (v : Bits n) (h : ∀ P ∈ l, symp P.p v = 0) :
    symp (l.map Row.p).sum v = 0 := by
  induction l with
  | nil => simp
  | cons P l ih =>
    rw [List.map_cons, List.sum_cons, symp_add_left, h P (by simp), ih fun Q hQ => h Q (by simp [hQ]),
      add_zero]

theorem toPauli_foldr (l : List (Row n)) (h : Reduction.Commuting l) :
    (l.foldr Row.mul 1).toPauli = (l.map Row.toPauli).prod := by
  induction l with
  | nil => simp
  | cons P l ih =>
    rw [List.foldr_cons, Row.toPauli_mul, ih fun Q hQ R hR => h Q (by simp [hQ]) R (by simp [hR]),
      List.map_cons, List.prod_cons]
    rw [foldr_bits, symp_comm]
    exact symp_list_sum l _ fun Q hQ => h Q (by simp [hQ]) P (by simp)

theorem Valid.selected_commuting {T : Tableau n} (h : Valid T) (a : Fin n) :
    Reduction.Commuting (selected T a) := fun P hP Q hQ => by
  simp only [selected, List.mem_map] at hP hQ
  obtain ⟨i, _, rfl⟩ := hP
  obtain ⟨j, _, rfl⟩ := hQ
  exact h.stab i j

/-- **The parallel tree is licensed**: any reduction of the selected stabilizers, in any order and any
bracketing, is the scratch row, sign included. -/
theorem Valid.reduction_eq_scratch {T : Tableau n} (h : Valid T) (a : Fin n) (t : Reduction n)
    (ht : t.leaves.Perm (selected T a)) : t.eval = scratch T a := by
  have hc := h.selected_commuting a
  have hc' : Reduction.Commuting t.leaves := fun P hP Q hQ => hc P (ht.mem_iff.1 hP) Q (ht.mem_iff.1 hQ)
  apply Row.toPauli_injective
  rw [Reduction.toPauli_eval t hc', scratch, toPauli_foldr _ hc]
  refine (ht.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall_mem_list fun P hP Q hQ => ?_))
  exact (Pauli.commute_iff _ _).2 (hc' P hP Q hQ)

theorem scratch_bits (T : Tableau n) (a : Fin n) :
    (scratch T a).p = ∑ i, (T (inl i)).x a • (T (inr i)).p := by
  rw [scratch, foldr_bits, selected, Fin.sum_univ_def]
  induction List.finRange n with
  | nil => rfl
  | cons i l ih =>
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) ((T (inl i)).x a) with h | h <;>
      simp_all

/-- **The deterministic outcome is right**: when no stabilizer has `x_a = 1`, the scratch row is
`(−1)^r Z_a`, so `± Z_a` is already in the stabilizer group and the sign is the outcome. -/
theorem scratch_eq {T : Tableau n} (h : Valid T) (a : Fin n) (hd : ∀ p, (T (inr p)).x a = 0) :
    scratch T a = zRow a (scratch T a).r := by
  refine Row.ext ?_ rfl
  have hc := symp_combination h (Sum.elim 0 fun i => (T (inl i)).x a)
  have hb : (∑ i, (Sum.elim 0 fun i => (T (inl i)).x a : Fin n ⊕ Fin n → ZMod 2) i • (T i).p)
      = (scratch T a).p := by
    rw [scratch_bits, Fintype.sum_sum_type]; simp
  rw [hb] at hc
  have h0 : (scratch T a).p + (zRow a (scratch T a).r).p = 0 := h.eq_zero _ fun i => by
    rw [symp_add_left, hc, symp_zRow]
    cases i with
    | inl i => exact two_smul_bit _
    | inr i => exact (add_eq_zero_iff_eq_neg.2 (by rw [show ((T (inr i)).p a).1 = 0 from hd i]; rfl))
  have := congrArg (· + (zRow a (scratch T a).r).p) h0
  simpa only [add_assoc, Pauli.bits_add_self, add_zero, zero_add] using this

/-! ## Measurement, and whole circuits -/

/-- The first stabilizer with `x_a = 1`, if there is one. -/
def pivot (T : Tableau n) (a : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun p => (T (inr p)).x a = 1

/-- Measure `Z_a` with random bit `c`: the new tableau and the outcome. -/
def measureZ (T : Tableau n) (a : Fin n) (c : ZMod 2) : Tableau n × ZMod 2 :=
  match pivot T a with
  | some p => (measureRandom T a p c, c)
  | none => (T, (scratch T a).r)

theorem pivot_some {T : Tableau n} {a p : Fin n} (h : pivot T a = some p) : (T (inr p)).x a = 1 := by
  simpa using List.find?_some h

theorem pivot_none {T : Tableau n} {a : Fin n} (h : pivot T a = none) (p : Fin n) :
    (T (inr p)).x a = 0 := by
  have := List.find?_eq_none.1 h p (List.mem_finRange p)
  exact (by decide : ∀ x : ZMod 2, x ≠ 1 → x = 0) _ (by simpa using this)

theorem Valid.measureZ {T : Tableau n} (h : Valid T) (a : Fin n) (c : ZMod 2) :
    Valid (measureZ T a c).1 := by
  unfold CliffordMachine.measureZ
  split
  · next p hp => exact h.measureRandom a p (pivot_some hp) c
  · exact h

/-- One step of a circuit. -/
inductive Op (n : ℕ) where
  /-- Apply a gate. -/
  | gate (G : Gate n)
  /-- Measure `Z_a`; `c` is the random bit to use if one is needed. -/
  | measure (a : Fin n) (c : ZMod 2)

/-- Run a circuit, collecting the outcomes in order. -/
def run : List (Op n) → Tableau n → Tableau n × List (ZMod 2)
  | [], T => (T, [])
  | .gate G :: l, T => run l (T.act G)
  | .measure a c :: l, T =>
    let m := measureZ T a c
    let r := run l m.1
    (r.1, m.2 :: r.2)

/-- **The invariants are preserved** by every circuit. -/
theorem Valid.run {T : Tableau n} (h : Valid T) (l : List (Op n)) : Valid (run l T).1 := by
  induction l generalizing T with
  | nil => exact h
  | cons o l ih =>
    cases o with
    | gate G => exact ih (h.act G)
    | measure a c => exact ih (h.measureZ a c)

/-- Every tableau reached from `|0…0⟩` is valid. -/
theorem valid_run (l : List (Op n)) : Valid (run l init).1 := valid_init.run l

/-- After a random measurement every stabilizer has `x_a = 0`, and the pivot's is the only destabilizer
with `x_a = 1`. -/
theorem measureRandom_x {T : Tableau n} {a p : Fin n} (hp : (T (inr p)).x a = 1) (c : ZMod 2) :
    (∀ i, (measureRandom T a p c (inr i)).x a = 0) ∧
      ∀ i, (measureRandom T a p c (inl i)).x a = 1 ↔ i = p := by
  have hs : ∀ i, i ≠ inr p → (step1 T a p i).x a = 0 := fun i hi => by
    rw [Row.x, step1_bits T a p i hi]
    simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [show ((T (inr p)).p a).1 = 1 from hp, mul_one]
    exact two_smul_bit _
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> by_cases hi : i = p <;>
    simp only [measureRandom, hi, if_true, if_false]
  · simp [Row.x, zRow]
  · exact hs _ (by simpa using hi)
  · simp [hp]
  · rw [hs _ (by simp)]; simp

/-- A measurement repeated at once gives the same outcome, whatever the second random bit. -/
theorem measure_twice (T : Tableau n) (a : Fin n) (c d : ZMod 2) :
    (measureZ (measureZ T a c).1 a d).2 = (measureZ T a c).2 := by
  cases hp : pivot T a with
  | none => simp only [measureZ, hp]
  | some p =>
    obtain ⟨hs, hl⟩ := measureRandom_x (pivot_some hp) c
    have hn : pivot (measureRandom T a p c) a = none :=
      List.find?_eq_none.2 fun i _ => by simp [hs i]
    simp only [measureZ, hp, hn]
    have hsel : selected (measureRandom T a p c) a = [zRow a c] := by
      simp only [selected, hl]
      rw [List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange p)]
      simp [measureRandom]
    have : scratch (measureRandom T a p c) a = zRow a c := by
      apply Row.toPauli_injective
      rw [scratch, hsel, toPauli_foldr _ (by simp [Reduction.Commuting, symp_self])]
      simp
    rw [this]; rfl

/-- A Bell pair, run by the definitions above: the first outcome is the random bit, and the second, whatever
bit it is offered, agrees with it. -/
theorem bell : ∀ c d : ZMod 2,
    (run [.gate (.H 0), .gate (.CNOT 0 1 (by decide)), .measure 0 c, .measure 1 d] (init (n := 2))).2
      = [c, c] := by decide

end CliffordMachine
