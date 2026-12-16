import CliffordMachine.Packed

/-!
# The deterministic measurement on the columns

`scratchW` copies the selected rows out of the columns before it multiplies them. That is not needed. Multiply the
selected stabilizers in the order of their rows: before each one, the scratch row's bits at a qubit are the parities of
the bits of the rows already in it. Those are running parities down the qubit's own column (`running`, with a carry from
word to word), so each qubit finds its part of the phase alone (`detQubit`), from its own two columns and the marks of
the selected rows. The marks are the destabilizers' `x` bits at the measured qubit, moved up by `n` rows (`up`).

The parts are added mod 4 with the signs, and bit 1 of the total is the outcome (`detW_eq`). The order is the reverse of
`scratch`'s, so this needs the selected rows to commute, which a valid tableau gives.

A column is a function on all word numbers here (`wd`), `0` past the end. A kernel may skip the words below `n / 32`,
where nothing is marked.
-/

namespace CliffordMachine

open Finset Sum

variable {n m : ℕ}

/-! ## Columns as functions on word numbers -/

/-- A column, `0` past its last word. -/
def wd (c : Col m) (w : ℕ) : Word := if h : w < m then c ⟨w, h⟩ else 0

/-- Bit `k` of a run of words. -/
def nb (X : ℕ → Word) (k : ℕ) : ZMod 2 := bt (X (k / 32)) ⟨k % 32, Nat.mod_lt _ (by norm_num)⟩

theorem nb_word (X : ℕ → Word) (w : ℕ) (b : Fin 32) : nb X (32 * w + b) = bt (X w) b := by
  have h1 : (32 * w + b.1) / 32 = w := by omega
  have h2 : (32 * w + b.1) % 32 = b.1 := by omega
  simp only [nb, h1, h2]

theorem nb_wd (c : Col m) (k : ℕ) (h : k < 32 * m) : nb (wd c) k = rd c (slot k h) := by
  simp only [nb, wd, rd, slot, dif_pos (Nat.div_lt_of_lt_mul h)]

theorem nb_and (X Y : ℕ → Word) (k : ℕ) : nb (fun w => X w &&& Y w) k = nb X k * nb Y k := bt_and _ _ _

/-- A sum over the bits of `k` words. -/
theorem sum_words {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∑ i ∈ range (32 * (k + 1)), f i = ∑ i ∈ range (32 * k), f i + ∑ b : Fin 32, f (32 * k + b) := by
  rw [Nat.mul_succ, sum_range_add, Finset.sum_range (n := 32)]

/-! ## Running parities -/

/-- Bit `k` is the parity of bits `0 … k`, by five doublings. -/
def running (v : Word) : Word :=
  let v := v ^^^ v <<< 1
  let v := v ^^^ v <<< 2
  let v := v ^^^ v <<< 4
  let v := v ^^^ v <<< 8
  v ^^^ v <<< 16

theorem running_xor (v : Word) : running v ^^^ running v <<< 1 = v := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [running, BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add]
  simp only [BitVec.getElem_xor, BitVec.getElem_shiftLeft]
  interval_cases i <;> simp

theorem bt_shift_one (v : Word) (b : Fin 32) :
    bt (v <<< 1) b = if h : 0 < b.1 then bt v ⟨b - 1, by omega⟩ else 0 := by
  rcases b with ⟨b, hb⟩
  by_cases h : 0 < b
  · simp [bt, BitVec.getElem_shiftLeft, h, show ¬ b < 1 by omega]
  · have : b = 0 := by omega
    subst this; simp [bt, tb]

/-- `running` is the running parity. -/
theorem bt_running (v : Word) (b : Fin 32) :
    bt (running v) b = ∑ c ∈ range (b + 1), if h : c < 32 then bt v ⟨c, h⟩ else 0 := by
  have key : ∀ b : Fin 32, bt v b = bt (running v) b + bt (running v <<< 1) b := fun b => by
    rw [← bt_xor, running_xor]
  rcases b with ⟨b, hb⟩
  induction b with
  | zero => rw [sum_range_one, dif_pos hb, key, bt_shift_one]; simp
  | succ b ih =>
    rw [sum_range_succ, ← ih (by omega), dif_pos hb, key ⟨b + 1, hb⟩, bt_shift_one, dif_pos (by simp)]
    simp only [Nat.add_sub_cancel]
    generalize bt (running v) ⟨b + 1, hb⟩ = p
    generalize bt (running v) ⟨b, _⟩ = q
    revert p q; decide

/-! ## One qubit -/

/-- What a qubit carries from word to word: the parities so far, spread, and its count. -/
structure Run where
  /-- The parity of the `x` bits so far. -/
  cx : Word
  /-- The parity of the `z` bits so far. -/
  cz : Word
  /-- The count, read mod 4. -/
  t : Word

/-- One word of rows. `x` and `z` are the qubit's bits in the marked rows. -/
def Run.step (x z : Word) (s : Run) : Run :=
  let px := running x ^^^ s.cx
  let pz := running z ^^^ s.cz
  ⟨spread px[31], spread pz[31],
    s.t + BitVec.ofNat 32 (bitCount (plusW x z (px ^^^ x) (pz ^^^ z)))
      - BitVec.ofNat 32 (bitCount (minusW x z (px ^^^ x) (pz ^^^ z)))⟩

/-- The first `k` words. -/
def runs (X Z : ℕ → Word) : ℕ → Run
  | 0 => ⟨0, 0, 0⟩
  | k + 1 => (runs X Z k).step (X k) (Z k)

theorem bt_carry (v : Word) (c : ZMod 2) (w : Word) (hw : ∀ b, bt w b = c) (b : Fin 32) :
    bt (spread (running v ^^^ w)[31]) b = c + ∑ i : Fin 32, bt v i := by
  have hs : ∑ i ∈ range 32, (if h : i < 32 then bt v ⟨i, h⟩ else 0) = ∑ i : Fin 32, bt v i := by
    rw [Finset.sum_range]
    exact sum_congr rfl fun i _ => dif_pos i.2
  have h31 : bt (running v) 31 = ∑ i : Fin 32, bt v i := (bt_running v 31).trans hs
  rw [bt_spread]
  change bt (running v ^^^ w) 31 = _
  rw [bt_xor, hw, h31, add_comm]

theorem runs_carry (X Z : ℕ → Word) (k : ℕ) (b : Fin 32) :
    bt (runs X Z k).cx b = ∑ i ∈ range (32 * k), nb X i ∧ bt (runs X Z k).cz b = ∑ i ∈ range (32 * k), nb Z i := by
  induction k generalizing b with
  | zero => exact ⟨bt_zero b, bt_zero b⟩
  | succ k ih =>
    simp only [sum_words, nb_word]
    exact ⟨bt_carry _ _ _ (fun b => (ih b).1) b, bt_carry _ _ _ (fun b => (ih b).2) b⟩

/-- The parity before a bit, inside a word. -/
theorem bt_before (X : ℕ → Word) (k : ℕ) (w : Word) (hw : ∀ b, bt w b = ∑ i ∈ range (32 * k), nb X i) (b : Fin 32) :
    bt (running (X k) ^^^ w ^^^ X k) b = ∑ i ∈ range (32 * k + b), nb X i := by
  have hs : ∑ c ∈ range b, (if h : c < 32 then bt (X k) ⟨c, h⟩ else 0) = ∑ c ∈ range b, nb X (32 * k + c) :=
    sum_congr rfl fun c hc => by
      have : c < 32 := (mem_range.1 hc).trans b.2
      rw [dif_pos this, ← nb_word X k ⟨c, this⟩]
  rw [bt_xor, bt_xor, hw, bt_running, sum_range_succ, dif_pos b.2, sum_range_add, hs]
  generalize ∑ c ∈ range b.1, nb X (32 * k + c) = p
  generalize ∑ i ∈ range (32 * k), nb X i = q
  generalize bt (X k) _ = r
  revert p q r; decide

theorem mod4_masks (ux uz vx vz : Word) :
    ((bitCount (plusW ux uz vx vz) : ℕ) : ZMod 4) - ((bitCount (minusW ux uz vx vz) : ℕ) : ZMod 4)
      = ∑ b, g (bt ux b, bt uz b) (bt vx b, bt vz b) := by
  simp only [bitCount, bt_plusW, bt_minusW, Nat.cast_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun b _ => (g_masks _ _).symm

/-- **One qubit's count**: every `g` of the reduction at this qubit, the left factor a row and the right one the
product of the rows before it. -/
theorem runs_count (X Z : ℕ → Word) (k : ℕ) : PRow.mod4 (runs X Z k).t
    = ∑ i ∈ range (32 * k), g (nb X i, nb Z i) (∑ l ∈ range i, nb X l, ∑ l ∈ range i, nb Z l) := by
  induction k with
  | zero => simp [runs, PRow.mod4]
  | succ k ih =>
    rw [sum_words, ← ih]
    have hc := fun b => (runs_carry X Z k b).1
    have hc' := fun b => (runs_carry X Z k b).2
    rw [runs]
    generalize runs X Z k = s at *
    simp only [Run.step, PRow.mod4_sub, PRow.mod4_add, PRow.mod4_ofNat, add_sub_assoc, mod4_masks, nb_word]
    rw [add_right_inj]
    refine sum_congr rfl fun b _ => ?_
    rw [bt_before X k _ hc, bt_before Z k _ hc']

/-! ## The marks -/

/-- A run of words moved up by `n` bits. -/
def up (n : ℕ) (X : ℕ → Word) (w : ℕ) : Word :=
  (if n / 32 ≤ w then X (w - n / 32) <<< (n % 32) else 0)
    ||| (if n / 32 < w then X (w - n / 32 - 1) >>> (32 - n % 32) else 0)

theorem bt_getLsbD (v : Word) (i : Fin 32) : bt v i = tb (v.getLsbD i) := by
  simp [bt]

theorem nb_up (n : ℕ) (X : ℕ → Word) (k : ℕ) : nb (up n X) k = if n ≤ k then nb X (k - n) else 0 := by
  simp only [nb, bt_getLsbD, up, BitVec.getLsbD_or]
  by_cases hk : n ≤ k
  · rw [if_pos hk]
    by_cases hb : n % 32 ≤ k % 32
    · have h1 : n / 32 ≤ k / 32 := by omega
      have h2 : (k - n) / 32 = k / 32 - n / 32 := by omega
      have h3 : (k - n) % 32 = k % 32 - n % 32 := by omega
      have h4 : k % 32 < 32 := Nat.mod_lt _ (by norm_num)
      rw [if_pos h1, h2]
      have : (if n / 32 < k / 32 then X (k / 32 - n / 32 - 1) >>> (32 - n % 32) else 0).getLsbD (k % 32) = false := by
        split_ifs
        · rw [BitVec.getLsbD_ushiftRight]; exact BitVec.getLsbD_of_ge _ _ (by omega)
        · simp
      rw [this, Bool.or_false, BitVec.getLsbD_shiftLeft]
      simp [h3, h4, show ¬ k % 32 < n % 32 by omega]
    · have h1 : n / 32 < k / 32 := by omega
      have h2 : (k - n) / 32 = k / 32 - n / 32 - 1 := by omega
      have h3 : (k - n) % 32 = 32 - n % 32 + k % 32 := by omega
      rw [if_pos h1, if_pos h1.le, h2, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      simp [h3, show k % 32 < n % 32 by omega]
  · rw [if_neg hk]
    by_cases h1 : n / 32 ≤ k / 32
    · rw [if_pos h1, if_neg (by omega), BitVec.getLsbD_shiftLeft]
      simp [show k % 32 < n % 32 by omega, tb]
    · rw [if_neg h1, if_neg (by omega)]; simp [tb]

/-- The marks: stabilizer `i` is marked when destabilizer `i` has an `x` bit at `a`. -/
def marks (M : Packed n m) (a : Fin n) (w : ℕ) : Word := up n (wd (M.x a)) w &&& wd (stabMask (m := m) n) w

theorem nb_stabMask (k : ℕ) (h : k < 32 * m) :
    nb (wd (stabMask (m := m) n)) k = if n ≤ k ∧ k < 2 * n then 1 else 0 := by
  rw [nb_wd _ _ h, rd, stabMask, bt_ofBitsW]
  change tb (decide (n ≤ pos (slot k h) ∧ pos (slot k h) < 2 * n)) = _
  rw [pos_slot]
  split_ifs with hk <;> simp [hk, tb]

theorem nb_marks_stab (h : 2 * n ≤ 32 * m) (M : Packed n m) (a i : Fin n) :
    nb (marks M a) (n + i) = (M.decode h (inl i)).x a := by
  have hi := i.2
  rw [show marks M a = fun w => up n (wd (M.x a)) w &&& wd (stabMask (m := m) n) w from rfl, nb_and, nb_up,
    if_pos (Nat.le_add_right _ _), nb_stabMask _ (by omega), if_pos (by omega), mul_one, Nat.add_sub_cancel_left,
    nb_wd _ _ (by omega)]
  have : slot i.1 (by omega) = addr h (inl i) := pos_injective (by rw [pos_slot, pos_inl])
  rw [this]; rfl

theorem nb_marks_other (M : Packed n m) (a : Fin n) (k : ℕ) (hk : k < 32 * m) (h : ¬ (n ≤ k ∧ k < 2 * n)) :
    nb (marks M a) k = 0 := by
  rw [show marks M a = fun w => up n (wd (M.x a)) w &&& wd (stabMask (m := m) n) w from rfl, nb_and, nb_stabMask _ hk,
    if_neg h, mul_zero]

/-! ## The outcome -/

/-- One qubit's part of the count: the column words, marked rows only. -/
def detQubit (M : Packed n m) (a j : Fin n) : Word :=
  (runs (fun w => wd (M.x j) w &&& marks M a w) (fun w => wd (M.z j) w &&& marks M a w) m).t

/-- Twice the number of marked rows with a sign. -/
def detSigns (M : Packed n m) (a : Fin n) : Word :=
  BitVec.ofNat 32 (2 * ∑ w ∈ range m, bitCount (wd M.r w &&& marks M a w))

/-- The deterministic outcome: the counts of all qubits and the signs, added in any order, and bit 1 read. -/
def detW (M : Packed n m) (a : Fin n) : Bool :=
  (((List.finRange n).map (detQubit M a)).foldr (· + ·) (detSigns M a))[1]

theorem mod4_foldr (l : List Word) (s : Word) :
    PRow.mod4 (l.foldr (· + ·) s) = (l.map PRow.mod4).sum + PRow.mod4 s := by
  induction l with
  | nil => simp
  | cons v l ih => rw [List.foldr_cons, PRow.mod4_add, ih, List.map_cons, List.sum_cons, add_assoc]

/-- A sum over all places is a sum over the stabilizers, when the rest is `0`. -/
theorem sum_stab {M : Type*} [AddCommMonoid M] (h : 2 * n ≤ 32 * m) (f : ℕ → M)
    (hf : ∀ k < 32 * m, ¬ (n ≤ k ∧ k < 2 * n) → f k = 0) : ∑ k ∈ range (32 * m), f k = ∑ i ∈ range n, f (n + i) := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h
  rw [he, sum_range_add, two_mul, sum_range_add]
  rw [sum_eq_zero (s := range n) (f := f) fun k hk => hf k (by have := mem_range.1 hk; omega)
    (by have := mem_range.1 hk; omega)]
  rw [sum_eq_zero (s := range e) fun k hk => hf _ (by have := mem_range.1 hk; omega) (by omega)]
  simp

/-- The parity before a stabilizer is that of the stabilizers before it. -/
theorem sum_stab_before (h : 2 * n ≤ 32 * m) (f : ℕ → ZMod 2)
    (hf : ∀ k < 32 * m, ¬ (n ≤ k ∧ k < 2 * n) → f k = 0) (i : ℕ) :
    ∑ k ∈ range (n + i), f k = ∑ t ∈ range i, f (n + t) := by
  rw [sum_range_add]
  by_cases hm : n = 0
  · subst hm; simp
  · rw [sum_eq_zero (s := range n) (f := f) fun k hk => hf k (by have := mem_range.1 hk; omega)
      (by have := mem_range.1 hk; omega), zero_add]

/-- The product of `Q 0 … Q (k − 1)`, each new factor on the left. -/
def stack (Q : ℕ → Pauli n) : ℕ → Pauli n
  | 0 => 1
  | k + 1 => Q k * stack Q k

theorem stack_p (Q : ℕ → Pauli n) (k : ℕ) : (stack Q k).p = ∑ t ∈ range k, (Q t).p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stack, Pauli.mul_p, ih, sum_range_succ, add_comm]

theorem stack_k (Q : ℕ → Pauli n) (k : ℕ) :
    (stack Q k).k = ∑ t ∈ range k, (Q t).k + ∑ t ∈ range k, gSum (Q t).p (∑ l ∈ range t, (Q l).p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stack, Pauli.mul_k, ih, stack_p, sum_range_succ, sum_range_succ]; ring

theorem stack_prod (Q : ℕ → Pauli n) (hQ : ∀ s t, Commute (Q s) (Q t)) (k : ℕ) :
    stack Q k = ((List.range k).map Q).prod := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stack, ih, List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    refine (Commute.list_prod_right _ _ fun P hP => ?_).eq
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hP
    exact hQ k t

/-- The factor of stabilizer `t`: itself if it is selected, and `1` if not. -/
def factor (T : Tableau n) (a : Fin n) (t : ℕ) : Pauli n :=
  if h : t < n then if (T (inl ⟨t, h⟩)).x a = 1 then (T (inr ⟨t, h⟩)).toPauli else 1 else 1

theorem factor_val (T : Tableau n) (a i : Fin n) :
    factor T a i = ⟨dbl ((T (inr i)).r * (T (inl i)).x a), (T (inl i)).x a • (T (inr i)).p⟩ := by
  rw [factor, dif_pos i.2]
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) ((T (inl i)).x a) with e | e
  · rw [if_neg (by rw [e]; decide), e, mul_zero, zero_smul, map_zero]; rfl
  · rw [if_pos e, e, mul_one, one_smul]; rfl

theorem factor_comm {T : Tableau n} (hT : Valid T) (a : Fin n) (s t : ℕ) :
    Commute (factor T a s) (factor T a t) := by
  unfold factor
  split_ifs <;> first | exact Commute.one_left _ | exact Commute.one_right _ | skip
  exact (Pauli.commute_iff _ _).2 (hT.stab _ _)

/-- The factors in a row are the scratch row. -/
theorem stack_factor {T : Tableau n} (hT : Valid T) (a : Fin n) :
    stack (factor T a) n = (scratch T a).toPauli := by
  rw [stack_prod _ (factor_comm hT a), scratch, toPauli_foldr _ (hT.selected_commuting a), selected, List.map_map,
    ← List.map_coe_finRange_eq_range, List.map_map]
  induction List.finRange n with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.filter_cons]
    by_cases e : (T (inl i)).x a = 1 <;> simp [factor, e]

/-- **The deterministic measurement needs no row copied out**: on the buffers of a valid tableau, the outcome read off
the columns is the sign of the scratch row. -/
theorem detW_eq (h : 2 * n ≤ 32 * m) {M : Packed n m} (hM : Valid (M.decode h)) (a : Fin n) :
    tb (detW M a) = (scratch (M.decode h) a).r := by
  set T := M.decode h with hT
  -- a marked column, at a stabilizer and elsewhere
  have hz : ∀ (c : Col m) (k : ℕ), k < 32 * m → ¬ (n ≤ k ∧ k < 2 * n) →
      nb (fun w => wd c w &&& marks M a w) k = 0 := fun c k hk hk' => by
    rw [nb_and, nb_marks_other M a k hk hk', mul_zero]
  have hs : ∀ (c : Col m) (i : Fin n), nb (fun w => wd c w &&& marks M a w) (n + i)
      = rd c (addr h (inr i)) * (T (inl i)).x a := fun c i => by
    have hi := i.2
    rw [nb_and, nb_marks_stab h, nb_wd _ _ (by omega)]
    have : slot (n + i.1) (by omega) = addr h (inr i) := pos_injective (by rw [pos_slot, pos_inr])
    rw [this]
  have hfx : ∀ (j i : Fin n), nb (fun w => wd (M.x j) w &&& marks M a w) (n + i) = ((factor T a i).p j).1 :=
    fun j i => by rw [hs, factor_val, mul_comm]; rfl
  have hfz : ∀ (j i : Fin n), nb (fun w => wd (M.z j) w &&& marks M a w) (n + i) = ((factor T a i).p j).2 :=
    fun j i => by rw [hs, factor_val, mul_comm]; rfl
  -- one qubit
  have hq : ∀ j, PRow.mod4 (detQubit M a j)
      = ∑ i ∈ range n, g ((factor T a i).p j) ((∑ l ∈ range i, (factor T a l).p) j) := fun j => by
    rw [detQubit, runs_count, sum_stab h _ fun k hk hk' => by rw [hz _ k hk hk', hz _ k hk hk']; exact g_zero_left _]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [sum_stab_before h _ (hz _), sum_stab_before h _ (hz _), hfx j ⟨i, hi⟩, hfz j ⟨i, hi⟩]
    congr 1
    rw [Finset.sum_apply]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      exact sum_congr rfl fun l hl => hfx j ⟨l, (mem_range.1 hl).trans hi⟩
    · rw [Prod.snd_sum]
      exact sum_congr rfl fun l hl => hfz j ⟨l, (mem_range.1 hl).trans hi⟩
  -- the signs
  have hd : ∀ x : ZMod 2, (2 : ZMod 4) * ((x.val : ℕ) : ZMod 4) = dbl x := by decide
  have hw : ∀ k, ((∑ w ∈ range k, bitCount (wd M.r w &&& marks M a w) : ℕ) : ZMod 4)
      = ∑ i ∈ range (32 * k), (((nb (fun w => wd M.r w &&& marks M a w) i).val : ℕ) : ZMod 4) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, Nat.cast_add, ih, sum_words]; simp only [nb_word, bitCount, Nat.cast_sum]
  have hr : PRow.mod4 (detSigns M a) = ∑ i ∈ range n, (factor T a i).k := by
    rw [detSigns, PRow.mod4_ofNat, Nat.cast_mul, hw, sum_stab h _ fun k hk hk' => by rw [hz _ k hk hk']; rfl, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have := hs M.r ⟨i, mem_range.1 hi⟩
    rw [factor_val T a ⟨i, mem_range.1 hi⟩]
    simp only at this ⊢
    rw [this]
    exact hd _
  -- together
  have ht : PRow.mod4 (((List.finRange n).map (detQubit M a)).foldr (· + ·) (detSigns M a))
      = dbl (scratch T a).r := by
    have hk := congrArg Pauli.k (stack_factor hM a)
    rw [stack_k] at hk
    change _ = dbl (scratch T a).r at hk
    rw [mod4_foldr, hr, List.map_map, ← hk, add_comm]
    congr 1
    rw [← Fin.sum_univ_def]
    simp only [Function.comp, hq, gSum]
    exact sum_comm
  rw [detW, PRow.signBit_mod4, ht]
  exact (by decide : ∀ x : ZMod 2, Row.signBit (dbl x) = x) _

/-- Measure `Z_a` on the columns alone, both cases. -/
def measureC (h : 2 * n ≤ 32 * m) (M : Packed n m) (a : Fin n) (c : Bool) : Packed n m × Bool :=
  match pivotW M a with
  | some p => (randomW h M a p c, c)
  | none => (M, detW M a)

/-- **The columnar measurement is right**: new tableau and outcome. -/
theorem measureC_correct (h : 2 * n ≤ 32 * m) {M : Packed n m} (hM : Valid (M.decode h)) (a : Fin n) (c : Bool) :
    ((measureC h M a c).1.decode h, tb (measureC h M a c).2) = measureZ (M.decode h) a (tb c) := by
  unfold measureC measureZ
  rw [pivotW_eq h]
  cases pivot (M.decode h) a with
  | some p => simp only [decode_randomW]
  | none => exact Prod.ext rfl (detW_eq h hM a)

/-- Run a circuit on the columns alone. -/
def runC (h : 2 * n ≤ 32 * m) : List (Op n) → Packed n m → Packed n m × List Bool
  | [], M => (M, [])
  | .gate G :: l, M => runC h l (M.act G)
  | .measure a c :: l, M =>
    let k := measureC h M a (decide (c = 1))
    let r := runC h l k.1
    (r.1, k.2 :: r.2)

/-- **The machine the kernels implement is the specification**, from the buffers of any valid tableau. -/
theorem runC_correct (h : 2 * n ≤ 32 * m) (l : List (Op n)) (M : Packed n m) (hM : Valid (M.decode h)) :
    ((runC h l M).1.decode h, (runC h l M).2.map tb) = run l (M.decode h) := by
  induction l generalizing M with
  | nil => rfl
  | cons o l ih =>
    cases o with
    | gate G => rw [runC, ih _ (by rw [decode_act]; exact hM.act G), decode_act]; rfl
    | measure a c =>
      have hm := measureC_correct h hM a (decide (c = 1))
      rw [tb_decide] at hm
      have hv : Valid ((measureC h M a (decide (c = 1))).1.decode h) := by
        have := congrArg Prod.fst hm
        simp only at this
        rw [this]; exact hM.measureZ a c
      have hi := ih (measureC h M a (decide (c = 1))).1 hv
      simp only [runC, run, ← hm, ← hi, List.map_cons]

/-- Started from `|0…0⟩`. -/
theorem runC_init (h : 2 * n ≤ 32 * m) (l : List (Op n)) :
    ((runC h l (encode h init)).1.decode h, (runC h l (encode h init)).2.map tb) = run l init := by
  rw [runC_correct h l _ (by rw [decode_encode]; exact valid_init), decode_encode]

end CliffordMachine
