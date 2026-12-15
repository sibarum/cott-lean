import CliffordMachine.Tableau
import Batteries.Data.BitVec

/-!
# The packed layout

The kernels do not store rows. They store columns: for each qubit a run of 32-bit words for `x` and one for
`z`, one bit per row, and one more run for the signs. Row `k` of the tableau is bit `k % 32` of word `k / 32`
(`slot`), with the destabilizers first and the stabilizers after them (`addr`). This file writes the kernels on
words and proves that they compute the row rules, whatever `n` is and whatever the unused bits of the last word
hold.

* **Gates** (`Packed.act`): the row rule with `&`, `^` and `~` on whole words, so 32 rows at once
  (`decode_act`).
* **The pivot** (`pivotW`): the lowest set bit of the first nonzero word, after a mask. The mask is needed: the
  stabilizers start inside a word unless `32 ∣ n`, and the last word can have bits that are no row.
* **The random measurement** (`randomW`) on the columns as they are, with no row-major copy. Every `rowsum` of
  the step runs at once, the phases counted mod 4 in two bit-sliced words (`stepPhase`). The theorem is
  `decode_randomW`.
* **The row-major `rowsum`** (`PRow.mul`), with two `BIT_COUNT`s and 32-bit arithmetic that may wrap
  (`PRow.unpack_mul`). Here the unused bits of the left factor must be `0` (`PRow.Clean`).
* **The deterministic measurement** (`scratchW`) copies the selected rows out and multiplies them with it, in
  order or as any tree (`tree_scratch`).

Together they run any circuit (`runW_correct`).

A kernel is a function from the old buffers to the new ones, so "read before write" is built in; a kernel that
updates in place has to keep that order itself.
-/

namespace CliffordMachine

open Finset Sum

variable {n m : ℕ}

/-! ## Words -/

/-- A machine word. -/
abbrev Word := BitVec 32

/-- A Boolean as a bit. -/
def tb (b : Bool) : ZMod 2 := if b then 1 else 0

theorem tb_xor : ∀ a b, tb (a ^^ b) = tb a + tb b := by decide
theorem tb_and : ∀ a b, tb (a && b) = tb a * tb b := by decide
theorem tb_not : ∀ a, tb (!a) = tb a + 1 := by decide
theorem tb_eq_one : ∀ a, tb a = 1 ↔ a = true := by decide
theorem tb_decide : ∀ x : ZMod 2, tb (decide (x = 1)) = x := by decide

/-- Bit `i` of a word. -/
def bt (v : Word) (i : Fin 32) : ZMod 2 := tb v[i.1]

theorem bt_xor (v w : Word) (i : Fin 32) : bt (v ^^^ w) i = bt v i + bt w i := by simp [bt, tb_xor]
theorem bt_and (v w : Word) (i : Fin 32) : bt (v &&& w) i = bt v i * bt w i := by simp [bt, tb_and]
theorem bt_not (v : Word) (i : Fin 32) : bt (~~~v) i = bt v i + 1 := by simp [bt, tb_not]
theorem bt_zero (i : Fin 32) : bt 0 i = 0 := by simp [bt, tb]

/-- A word with given bits. -/
def ofBitsW (f : Fin 32 → Bool) : Word := BitVec.ofFnLE f

theorem bt_ofBitsW (f : Fin 32 → Bool) (i : Fin 32) : bt (ofBitsW f) i = tb (f i) := by
  simp [bt, ofBitsW]

/-- One bit copied to all 32 places: `0 − b`. -/
def spread (b : Bool) : Word := if b then BitVec.allOnes 32 else 0

theorem bt_spread (b : Bool) (i : Fin 32) : bt (spread b) i = tb b := by
  cases b
  · simp [bt, spread, tb]
  · rw [bt, spread, if_pos rfl, BitVec.getElem_allOnes]

/-! ## Columns -/

/-- A column: one bit per row, in `m` words. -/
abbrev Col (m : ℕ) := Fin m → Word

/-- The place of a bit in a column: its word, and the bit in the word. -/
abbrev Slot (m : ℕ) := Fin m × Fin 32

/-- Bit `k` is bit `k % 32` of word `k / 32`. -/
def slot (k : ℕ) (h : k < 32 * m) : Slot m :=
  (⟨k / 32, Nat.div_lt_of_lt_mul h⟩, ⟨k % 32, Nat.mod_lt _ (by norm_num)⟩)

/-- The bit number of a place. -/
def pos (s : Slot m) : ℕ := 32 * s.1 + s.2

theorem pos_slot (k : ℕ) (h : k < 32 * m) : pos (slot k h) = k := Nat.div_add_mod k 32

theorem pos_injective : Function.Injective (pos (m := m)) := fun s t h => by
  have h1 := s.2.2; have h2 := t.2.2
  simp only [pos] at h
  ext <;> omega

/-- Read one bit, as a Boolean. -/
def get (c : Col m) (s : Slot m) : Bool := (c s.1)[s.2.1]

/-- Read one bit. -/
def rd (c : Col m) (s : Slot m) : ZMod 2 := bt (c s.1) s.2

theorem tb_get (c : Col m) (s : Slot m) : tb (get c s) = rd c s := rfl

/-- The word with the one bit `s` set, at the word that holds it. -/
def only (s : Slot m) (w : Fin m) : Word := if w = s.1 then BitVec.twoPow 32 s.2 else 0

theorem bt_only (s t : Slot m) : bt (only s t.1) t.2 = if t = s then 1 else 0 := by
  unfold only
  by_cases h : t.1 = s.1
  · by_cases h' : t.2 = s.2
    · rw [if_pos h, if_pos (Prod.ext h h')]; simp [bt, BitVec.getElem_twoPow, h', tb]
    · rw [if_pos h, if_neg fun e => h' (congrArg Prod.snd e)]
      have : (t.2 : ℕ) ≠ s.2 := fun e => h' (Fin.ext e)
      simp [bt, BitVec.getElem_twoPow, this, tb]
  · rw [if_neg h, if_neg fun e => h (congrArg Prod.fst e), bt_zero]

/-- Write one bit: clear it, then XOR the new value in. -/
def put (c : Col m) (s : Slot m) (b : Bool) : Col m := fun w =>
  (c w &&& ~~~only s w) ^^^ (spread b &&& only s w)

theorem rd_put (c : Col m) (s t : Slot m) (b : Bool) : rd (put c s b) t = if t = s then tb b else rd c t := by
  simp only [rd, put, bt_xor, bt_and, bt_not, bt_only, bt_spread]
  split_ifs
  · rw [show (1 : ZMod 2) + 1 = 0 from rfl]; ring
  · ring

/-! ## The packed tableau -/

/-- The buffers: `x` and `z` per qubit, and the signs. -/
structure Packed (n m : ℕ) where
  /-- The `x` columns. -/
  x : Fin n → Col m
  /-- The `z` columns. -/
  z : Fin n → Col m
  /-- The signs. -/
  r : Col m

/-- The row held in one place of every column. It need not be a row of the tableau. -/
def Packed.row (M : Packed n m) (s : Slot m) : Row n := ⟨fun j => (rd (M.x j) s, rd (M.z j) s), rd M.r s⟩

theorem addr_lt (h : 2 * n ≤ 32 * m) (i : Fin n ⊕ Fin n) : (finSumFinEquiv i).1 < 32 * m := by
  have := (finSumFinEquiv i).2; omega

/-- Where a row is: destabilizer `i` is row `i`, stabilizer `i` is row `n + i`. -/
def addr (h : 2 * n ≤ 32 * m) (i : Fin n ⊕ Fin n) : Slot m := slot _ (addr_lt h i)

theorem pos_inl (h : 2 * n ≤ 32 * m) (i : Fin n) : pos (addr h (inl i)) = i := by simp [addr, pos_slot]
theorem pos_inr (h : 2 * n ≤ 32 * m) (i : Fin n) : pos (addr h (inr i)) = n + i := by
  rw [addr, pos_slot, finSumFinEquiv_apply_right]; rfl

theorem addr_injective (h : 2 * n ≤ 32 * m) : Function.Injective (addr h) := fun i j e => by
  have := congrArg pos e
  simp only [addr, pos_slot] at this
  exact finSumFinEquiv.injective (Fin.ext this)

/-- The tableau the buffers stand for. -/
def Packed.decode (h : 2 * n ≤ 32 * m) (M : Packed n m) : Tableau n := fun i => M.row (addr h i)

/-- A column with given bits, `0` where there is no row. -/
def packCol (h : 2 * n ≤ 32 * m) (f : Fin n ⊕ Fin n → ZMod 2) : Col m := fun w =>
  ofBitsW fun b => decide (∃ i, addr h i = (w, b) ∧ f i = 1)

theorem rd_packCol (h : 2 * n ≤ 32 * m) (f : Fin n ⊕ Fin n → ZMod 2) (i : Fin n ⊕ Fin n) :
    rd (packCol h f) (addr h i) = f i := by
  rw [rd, packCol, bt_ofBitsW, ← tb_decide (f i)]
  congr 1
  exact decide_eq_decide.2 ⟨fun ⟨j, hj, e⟩ => addr_injective h hj ▸ e, fun e => ⟨i, rfl, e⟩⟩

/-- Put a tableau into buffers. -/
def encode (h : 2 * n ≤ 32 * m) (T : Tableau n) : Packed n m where
  x j := packCol h fun i => ((T i).p j).1
  z j := packCol h fun i => ((T i).p j).2
  r := packCol h fun i => (T i).r

/-- The layout loses nothing. -/
theorem decode_encode (h : 2 * n ≤ 32 * m) (T : Tableau n) : (encode h T).decode h = T := by
  funext i
  simp only [Packed.decode, Packed.row, encode, rd_packCol]

/-! ## Gates -/

/-- The gates on words. Each output word depends on the input words of the same number alone. -/
def Packed.act (M : Packed n m) : Gate n → Packed n m
  | .H a => ⟨fun j => if j = a then M.z a else M.x j, fun j => if j = a then M.x a else M.z j,
      fun w => M.r w ^^^ (M.x a w &&& M.z a w)⟩
  | .S a => ⟨M.x, fun j => if j = a then fun w => M.z a w ^^^ M.x a w else M.z j,
      fun w => M.r w ^^^ (M.x a w &&& M.z a w)⟩
  | .X a => ⟨M.x, M.z, fun w => M.r w ^^^ M.z a w⟩
  | .Y a => ⟨M.x, M.z, fun w => M.r w ^^^ (M.x a w ^^^ M.z a w)⟩
  | .Z a => ⟨M.x, M.z, fun w => M.r w ^^^ M.x a w⟩
  | .CZ a b _ => ⟨M.x,
      fun j => if j = a then fun w => M.z a w ^^^ M.x b w
        else if j = b then fun w => M.z b w ^^^ M.x a w else M.z j,
      fun w => M.r w ^^^ (M.x a w &&& M.x b w &&& (M.z a w ^^^ M.z b w))⟩
  | .CNOT a b _ => ⟨fun j => if j = b then fun w => M.x b w ^^^ M.x a w else M.x j,
      fun j => if j = a then fun w => M.z a w ^^^ M.z b w else M.z j,
      fun w => M.r w ^^^ (M.x a w &&& M.z b w &&& ~~~(M.x b w ^^^ M.z a w))⟩

/-- A gate on words is the row rule in every place, used or not. -/
theorem row_act (M : Packed n m) (G : Gate n) (s : Slot m) : (M.act G).row s = (M.row s).act G := by
  cases G with
  | H a =>
    refine Row.ext (funext fun j => ?_) (by simp [Packed.act, Packed.row, rd, Row.act, Gate.sgn, bt_xor, bt_and])
    by_cases h : j = a <;> simp [Packed.act, Packed.row, Row.act, Gate.bits, at1, hBit, h]
  | S a =>
    refine Row.ext (funext fun j => ?_) (by simp [Packed.act, Packed.row, rd, Row.act, Gate.sgn, bt_xor, bt_and])
    by_cases h : j = a <;> simp [Packed.act, Packed.row, Row.act, Gate.bits, at1, sBit, h, rd, bt_xor]
  | X a | Y a | Z a =>
    exact Row.ext rfl (by simp [Packed.act, Packed.row, rd, Row.act, Gate.sgn, bt_xor])
  | CZ a b hab =>
    refine Row.ext (funext fun j => ?_)
      (by simp [Packed.act, Packed.row, rd, Row.act, Gate.sgn, czSgn, bt_xor, bt_and])
    by_cases h : j = a
    · subst h; simp [Packed.act, Packed.row, Row.act, Gate.bits, czBits, hab, rd, bt_xor]
    · by_cases h' : j = b
      · subst h'; simp [Packed.act, Packed.row, Row.act, Gate.bits, czBits, h, rd, bt_xor]
      · simp [Packed.act, Packed.row, Row.act, Gate.bits, czBits, h, h']
  | CNOT a b hab =>
    refine Row.ext (funext fun j => ?_)
      (by simp [Packed.act, Packed.row, rd, Row.act, Gate.sgn, cnotSgn, bt_xor, bt_and, bt_not])
    by_cases h : j = a
    · subst h; simp [Packed.act, Packed.row, Row.act, Gate.bits, cnotBits, hab, rd, bt_xor]
    · by_cases h' : j = b
      · subst h'; simp [Packed.act, Packed.row, Row.act, Gate.bits, cnotBits, h, rd, bt_xor]
      · simp [Packed.act, Packed.row, Row.act, Gate.bits, cnotBits, h, h']

/-- **The gate kernels are right.** -/
theorem decode_act (h : 2 * n ≤ 32 * m) (M : Packed n m) (G : Gate n) :
    (M.act G).decode h = (M.decode h).act G := funext fun i => row_act M G (addr h i)

/-! ## The pivot -/

/-- The bits that are stabilizers. -/
def stabMask (n : ℕ) (w : Fin m) : Word := ofBitsW fun b => decide (n ≤ pos (w, b) ∧ pos (w, b) < 2 * n)

/-- `LOWEST_BIT`: the place of the lowest set bit. -/
def lowBit (v : Word) : Option (Fin 32) := (List.finRange 32).find? fun i => v[i.1]

/-- The first set bit of a column: the first word with a set bit, and its lowest. -/
def firstBit (c : Col m) : Option (Slot m) := (List.finRange m).findSome? fun w => (lowBit (c w)).map (Prod.mk w)

theorem find_finRange_some {k : ℕ} {p : Fin k → Bool} {i : Fin k} (h : (List.finRange k).find? p = some i) :
    p i = true ∧ ∀ j < i, p j = false := by
  obtain ⟨hp, l, hl, e, hlt⟩ := List.find?_eq_some_iff_getElem.1 h
  refine ⟨hp, fun j hj => ?_⟩
  have hi : l = i.1 := by rw [← e]; simp
  simpa using hlt j (by rw [hi]; exact hj)

theorem firstBit_some {c : Col m} {s : Slot m} (h : firstBit c = some s) :
    get c s = true ∧ ∀ t : Slot m, pos t < pos s → get c t = false := by
  unfold firstBit at h
  obtain ⟨l₁, w, l₂, e, hw, hl⟩ := List.findSome?_eq_some_iff.1 h
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hw
  obtain ⟨h1, h2⟩ := find_finRange_some hb
  refine ⟨h1, fun t ht => ?_⟩
  have hle : t.1.1 ≤ w.1 := by
    have := b.2; have := t.2.2
    simp only [pos] at ht; omega
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · -- an earlier word is zero
    have hs : (List.finRange m).Pairwise (· < ·) := List.pairwise_lt_finRange m
    have hm : t.1 ∈ l₁ := by
      have hmem := List.mem_finRange t.1
      rw [e] at hmem hs
      rcases List.mem_append.1 hmem with hm | hm
      · exact hm
      · rcases List.mem_cons.1 hm with hm | hm
        · rw [hm] at hlt; exact absurd hlt (lt_irrefl _)
        · have := (List.pairwise_cons.1 (List.pairwise_append.1 hs).2.1).1 _ hm
          rw [Fin.lt_def] at this; omega
    have := hl _ hm
    rw [Option.map_eq_none_iff, lowBit, List.find?_eq_none] at this
    simpa [get] using this t.2 (List.mem_finRange _)
  · have hwt : t.1 = w := Fin.ext heq
    have := h2 t.2 (by rw [Fin.lt_def]; simp only [pos] at ht; omega)
    simpa only [get, hwt] using this

theorem firstBit_none {c : Col m} (h : firstBit c = none) (t : Slot m) : get c t = false := by
  have := List.findSome?_eq_none_iff.1 h t.1 (List.mem_finRange _)
  rw [Option.map_eq_none_iff, lowBit, List.find?_eq_none] at this
  simpa [get] using this t.2 (List.mem_finRange _)

/-- The pivot search: mask the `x` column to the stabilizers, take the first set bit, subtract `n`. -/
def pivotW (M : Packed n m) (a : Fin n) : Option (Fin n) :=
  (firstBit fun w => M.x a w &&& stabMask n w).bind fun s =>
    if h : pos s - n < n then some ⟨pos s - n, h⟩ else none

theorem masked_get (M : Packed n m) (a : Fin n) (s : Slot m) :
    get (fun w => M.x a w &&& stabMask n w) s = true ↔ rd (M.x a) s = 1 ∧ n ≤ pos s ∧ pos s < 2 * n := by
  rw [← tb_eq_one, tb_get, rd, bt_and, stabMask, bt_ofBitsW]
  change rd (M.x a) s * tb (decide (n ≤ pos s ∧ pos s < 2 * n)) = 1 ↔ _
  by_cases h : n ≤ pos s ∧ pos s < 2 * n <;> simp [h, tb]

/-- **The pivot search is right.** -/
theorem pivotW_eq (h : 2 * n ≤ 32 * m) (M : Packed n m) (a : Fin n) : pivotW M a = pivot (M.decode h) a := by
  unfold pivotW
  cases hf : firstBit fun w => M.x a w &&& stabMask n w with
  | none =>
    symm
    refine List.find?_eq_none.2 fun p _ hp => ?_
    have := firstBit_none hf (addr h (inr p))
    rw [(masked_get M a _).2 ⟨of_decide_eq_true hp, by rw [pos_inr]; omega, by rw [pos_inr]; omega⟩] at this
    cases this
  | some s =>
    obtain ⟨hs, hlt⟩ := firstBit_some hf
    obtain ⟨hx, h1, h2⟩ := (masked_get M a s).1 hs
    have hs' : pos s - n < n := by omega
    have ha : addr h (inr ⟨pos s - n, hs'⟩) = s := pos_injective (by rw [pos_inr]; simp only; omega)
    simp only [Option.bind_some, dif_pos hs']
    symm
    refine List.find?_eq_some_iff_getElem.2 ⟨?_, pos s - n, by simpa using hs', by simp, fun j hj => ?_⟩
    · exact decide_eq_true (by rw [Packed.decode, ha]; exact hx)
    · have hjn : j < n := by omega
      have hf := hlt (addr h (inr ⟨j, hjn⟩)) (by rw [pos_inr]; simp only; omega)
      have hne : rd (M.x a) (addr h (inr ⟨j, hjn⟩)) ≠ 1 := fun e => by
        rw [(masked_get M a _).2 ⟨e, by rw [pos_inr]; omega, by rw [pos_inr]; simp only; omega⟩] at hf
        cases hf
      simpa [Packed.decode, Packed.row, Row.x] using hne

/-! ## Every rowsum of a random measurement at once -/

/-- A counter mod 4 for each of 32 rows, as two words: the low bits and the high bits. -/
abbrev Count := Word × Word

/-- The counter of one row. -/
def Count.val (c : Count) (b : Fin 32) : ZMod 4 := ((bt c.1 b).val : ℕ) + dbl (bt c.2 b)

/-- Add `1` where `plus`, subtract `1` where `minus`. -/
def Count.step (c : Count) (plus minus : Word) : Count :=
  (c.1 ^^^ (plus ^^^ minus), c.2 ^^^ ((c.1 &&& plus) ^^^ (~~~c.1 &&& minus)))

/-- The positions where `g = +1`, for words of bits. -/
def plusW (ux uz vx vz : Word) : Word :=
  (ux &&& uz &&& ~~~vx &&& vz) ^^^ (ux &&& ~~~uz &&& vx &&& vz) ^^^ (~~~ux &&& uz &&& vx &&& ~~~vz)

/-- The positions where `g = −1`, for words of bits. -/
def minusW (ux uz vx vz : Word) : Word :=
  (ux &&& uz &&& vx &&& ~~~vz) ^^^ (ux &&& ~~~uz &&& ~~~vx &&& vz) ^^^ (~~~ux &&& uz &&& vx &&& vz)

theorem bt_plusW (ux uz vx vz : Word) (b : Fin 32) :
    bt (plusW ux uz vx vz) b = plusMask (bt ux b, bt uz b) (bt vx b, bt vz b) := by
  simp only [plusW, plusMask, bt_xor, bt_and, bt_not]

theorem bt_minusW (ux uz vx vz : Word) (b : Fin 32) :
    bt (minusW ux uz vx vz) b = minusMask (bt ux b, bt uz b) (bt vx b, bt vz b) := by
  simp only [minusW, minusMask, bt_xor, bt_and, bt_not]

set_option maxRecDepth 4000 in
theorem count_local : ∀ (l h : ZMod 2) (u v : Pauli1),
    (((l + (plusMask u v + minusMask u v)).val : ℕ) : ZMod 4)
      + dbl (h + (l * plusMask u v + (l + 1) * minusMask u v)) = ((l.val : ℕ) : ZMod 4) + dbl h + g u v := by
  decide

/-- One qubit's part of the phase, on 32 rows: the factor on the left is the pivot's bit, spread. -/
def stepPhase (M : Packed n m) (k : Slot m) (w : Fin m) (c : Count) (j : Fin n) : Count :=
  let ux := spread (get (M.x j) k)
  let uz := spread (get (M.z j) k)
  c.step (plusW ux uz (M.x j w) (M.z j w)) (minusW ux uz (M.x j w) (M.z j w))

theorem stepPhase_val (M : Packed n m) (k : Slot m) (w : Fin m) (c : Count) (j : Fin n) (b : Fin 32) :
    (stepPhase M k w c j).val b = c.val b + g ((M.row k).p j) ((M.row (w, b)).p j) := by
  simp only [stepPhase, Count.step, Count.val, bt_xor, bt_and, bt_not, bt_plusW, bt_minusW, bt_spread, tb_get]
  exact count_local _ _ _ _

/-- The phases of 32 rowsums. -/
def phaseW (M : Packed n m) (k : Slot m) (w : Fin m) : Count := (List.finRange n).foldl (stepPhase M k w) (0, 0)

theorem phaseW_val (M : Packed n m) (k : Slot m) (w : Fin m) (b : Fin 32) :
    (phaseW M k w).val b = gSum (M.row k).p (M.row (w, b)).p := by
  have : ∀ (l : List (Fin n)) (c : Count), (l.foldl (stepPhase M k w) c).val b
      = c.val b + (l.map fun j => g ((M.row k).p j) ((M.row (w, b)).p j)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih => intro c; rw [List.foldl_cons, ih, stepPhase_val, List.map_cons, List.sum_cons, add_assoc]
  rw [phaseW, this, gSum, Fin.sum_univ_def]
  simp [Count.val, bt, tb]

theorem signBit_count : ∀ a b l h : ZMod 2,
    Row.signBit (dbl a + dbl b + (((l.val : ℕ) : ZMod 4) + dbl h)) = b + (a + h) := by decide

/-- The rows to multiply: `x[a]` set, the pivot itself left out. -/
def selW (M : Packed n m) (a : Fin n) (k : Slot m) (w : Fin m) : Word := M.x a w &&& ~~~only k w

/-- Multiply row `k` into every selected row, in the columns. -/
def step1W (M : Packed n m) (a : Fin n) (k : Slot m) : Packed n m where
  x j w := M.x j w ^^^ (spread (get (M.x j) k) &&& selW M a k w)
  z j w := M.z j w ^^^ (spread (get (M.z j) k) &&& selW M a k w)
  r w := M.r w ^^^ ((spread (get M.r k) ^^^ (phaseW M k w).2) &&& selW M a k w)

/-- In every place, odd totals included, this is the `rowsum` of the specification. -/
theorem row_step1W (M : Packed n m) (a : Fin n) (k s : Slot m) : (step1W M a k).row s =
    if s ≠ k ∧ (M.row s).x a = 1 then (M.row k).mul (M.row s) else M.row s := by
  have hsel : bt (selW M a k s.1) s.2 = if s ≠ k ∧ (M.row s).x a = 1 then 1 else 0 := by
    rw [selW, bt_and, bt_not, bt_only]
    change rd (M.x a) s * _ = if s ≠ k ∧ rd (M.x a) s = 1 then 1 else 0
    by_cases h : s = k
    · simp [h, show (1 : ZMod 2) + 1 = 0 from rfl]
    · rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (rd (M.x a) s) with e | e <;> simp [h, e]
  have hr : (Row.mul (M.row k) (M.row s)).r = rd M.r s + (rd M.r k + bt (phaseW M k s.1).2 s.2) := by
    rw [Row.mul, Row.total, show M.row s = M.row (s.1, s.2) from rfl, ← phaseW_val]
    exact signBit_count _ _ _ _
  by_cases h : s ≠ k ∧ (M.row s).x a = 1
  · rw [if_pos h] at hsel ⊢
    refine Row.ext (funext fun j => Prod.ext ?_ ?_) ?_
    · simp only [Packed.row, step1W, rd, bt_xor, bt_and, hsel, bt_spread, mul_one, tb_get, Row.mul_p,
        Pi.add_apply, Prod.fst_add]; ring
    · simp only [Packed.row, step1W, rd, bt_xor, bt_and, hsel, bt_spread, mul_one, tb_get, Row.mul_p,
        Pi.add_apply, Prod.snd_add]; ring
    · rw [hr]; simp only [Packed.row, step1W, rd, bt_xor, bt_and, hsel, bt_spread, mul_one, tb_get]
  · rw [if_neg h] at hsel ⊢
    refine Row.ext (funext fun j => Prod.ext ?_ ?_) ?_ <;>
      simp only [Packed.row, step1W, rd, bt_xor, bt_and, hsel, mul_zero, add_zero]

theorem decode_step1W (h : 2 * n ≤ 32 * m) (M : Packed n m) (a p : Fin n) :
    (step1W M a (addr h (inr p))).decode h = step1 (M.decode h) a p := funext fun i => by
  simp only [Packed.decode, row_step1W, step1, ne_eq, (addr_injective h).eq_iff]
  congr

/-- The random case: all the rowsums, then row `p` copied to row `p − n`, then `(−1)^c Z_a` written to row
`p`. -/
def randomW (h : 2 * n ≤ 32 * m) (M : Packed n m) (a p : Fin n) (c : Bool) : Packed n m :=
  let k := addr h (inr p)
  let d := addr h (inl p)
  let N := step1W M a k
  { x := fun j => put (put (N.x j) d (get (M.x j) k)) k false
    z := fun j => put (put (N.z j) d (get (M.z j) k)) k (decide (j = a))
    r := put (put N.r d (get M.r k)) k c }

/-- **The random measurement is right**, on the columns as they are. -/
theorem decode_randomW (h : 2 * n ≤ 32 * m) (M : Packed n m) (a p : Fin n) (c : Bool) :
    (randomW h M a p c).decode h = measureRandom (M.decode h) a p (tb c) := by
  have hrow : ∀ s, (randomW h M a p c).row s = if s = addr h (inr p) then zRow a (tb c)
      else if s = addr h (inl p) then M.row (addr h (inr p)) else (step1W M a (addr h (inr p))).row s := by
    intro s
    by_cases h1 : s = addr h (inr p)
    · rw [if_pos h1]
      refine Row.ext (funext fun j => ?_) (by simp [Packed.row, randomW, rd_put, h1, zRow])
      by_cases hj : j = a
      · subst hj; simp [Packed.row, randomW, rd_put, h1, zRow, tb]
      · simp [Packed.row, randomW, rd_put, h1, zRow, tb, hj]
    · rw [if_neg h1]
      by_cases h2 : s = addr h (inl p)
      · rw [if_pos h2]
        simp [Packed.row, randomW, rd_put, h2, (addr_injective h).eq_iff, tb_get]
      · simp [Packed.row, randomW, rd_put, h1, h2]
  funext i
  have hs := congrFun (decode_step1W h M a p) i
  simp only [Packed.decode] at hs ⊢
  rw [hrow, hs]
  cases i with
  | inl i => by_cases hi : i = p <;> simp [(addr_injective h).eq_iff, measureRandom, hi, Packed.decode]
  | inr i => by_cases hi : i = p <;> simp [(addr_injective h).eq_iff, measureRandom, hi]

/-! ## One rowsum, row-major -/

/-- A row as words along the qubits. -/
structure PRow (q : ℕ) where
  /-- The `x` bits. -/
  x : Col q
  /-- The `z` bits. -/
  z : Col q
  /-- The sign. -/
  r : Bool

/-- `BIT_COUNT`. -/
def bitCount (v : Word) : ℕ := ∑ b, (bt v b).val

namespace PRow

variable {q : ℕ}

/-- The bits of one place. -/
def bitsAt (P : PRow q) (s : Slot q) : Pauli1 := (rd P.x s, rd P.z s)

/-- The place of qubit `j`. -/
def qslot (h : n ≤ 32 * q) (j : Fin n) : Slot q := slot j (lt_of_lt_of_le j.2 h)

/-- The row the words stand for. -/
def unpack (h : n ≤ 32 * q) (P : PRow q) : Row n := ⟨fun j => P.bitsAt (qslot h j), tb P.r⟩

/-- The bits past the last qubit are `0`. -/
def Clean (n : ℕ) (P : PRow q) : Prop := ∀ s, n ≤ pos s → P.bitsAt s = 0

/-- The total of `rowsum` in 32-bit arithmetic, which may wrap. -/
def totalW (P Q : PRow q) : Word :=
  (if Q.r then 2 else 0) + (if P.r then 2 else 0)
    + BitVec.ofNat 32 (∑ w, bitCount (plusW (P.x w) (P.z w) (Q.x w) (Q.z w)))
    - BitVec.ofNat 32 (∑ w, bitCount (minusW (P.x w) (P.z w) (Q.x w) (Q.z w)))

/-- `rowsum` on words: XOR the bits, and read the sign off bit 1 of the total. -/
def mul (P Q : PRow q) : PRow q :=
  ⟨fun w => P.x w ^^^ Q.x w, fun w => P.z w ^^^ Q.z w, (totalW P Q)[1]⟩

/-- The value of a word mod 4. Wrapping does not change it. -/
def mod4 (v : Word) : ZMod 4 := (v.toNat : ZMod 4)

theorem cast_mod (k : ℕ) : ((k % 2 ^ 32 : ℕ) : ZMod 4) = k := by
  rw [ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_modEq k (2 ^ 32)).of_dvd (by norm_num)

theorem mod4_add (v w : Word) : mod4 (v + w) = mod4 v + mod4 w := by
  rw [mod4, BitVec.toNat_add, cast_mod, Nat.cast_add]; rfl

theorem mod4_sub (v w : Word) : mod4 (v - w) = mod4 v - mod4 w := by
  have := mod4_add (v - w) w
  rw [BitVec.sub_add_cancel] at this
  rw [this]; ring

theorem mod4_ofNat (k : ℕ) : mod4 (BitVec.ofNat 32 k) = k := by rw [mod4, BitVec.toNat_ofNat, cast_mod]

theorem signBit_mod4 (v : Word) : tb v[1] = Row.signBit (mod4 v) := by
  rw [Row.signBit, mod4, ZMod.val_natCast, BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  have h : v.toNat % 4 / 2 = v.toNat / 2 ^ 1 % 2 := by omega
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one (v.toNat / 2 ^ 1) with e | e <;> rw [e] <;> rfl

/-- A sum over places is a sum over the qubits, when the rest is `0`. -/
theorem sum_slots {M : Type*} [AddCommMonoid M] (h : n ≤ 32 * q) (f : Slot q → M)
    (hf : ∀ s : Slot q, n ≤ pos s → f s = 0) : ∑ s, f s = ∑ j : Fin n, f (qslot h j) := by
  have hinj : Function.Injective (qslot h) := fun i j e => by
    have := congrArg pos e
    simpa [qslot, pos_slot, Fin.ext_iff] using this
  rw [← sum_image (s := univ) (g := qslot h) (f := f) fun i _ j _ e => hinj e]
  symm
  refine sum_subset (subset_univ _) fun s _ hs => hf s ?_
  by_contra hlt
  push Not at hlt
  exact hs (mem_image.2 ⟨⟨pos s, hlt⟩, mem_univ _, pos_injective (pos_slot _ _)⟩)

theorem mod4_totalW (h : n ≤ 32 * q) {P : PRow q} (hP : P.Clean n) (Q : PRow q) :
    mod4 (totalW P Q) = Row.total (P.unpack h) (Q.unpack h) := by
  have h2 : ∀ b : Bool, mod4 (if b then 2 else 0) = dbl (tb b) := by decide
  have hs : ((∑ w, bitCount (plusW (P.x w) (P.z w) (Q.x w) (Q.z w)) : ℕ) : ZMod 4)
      - ((∑ w, bitCount (minusW (P.x w) (P.z w) (Q.x w) (Q.z w)) : ℕ) : ZMod 4)
      = gSum (P.unpack h).p (Q.unpack h).p := by
    change _ = ∑ j : Fin n, g (P.bitsAt (qslot h j)) (Q.bitsAt (qslot h j))
    rw [← sum_slots h (fun s => g (P.bitsAt s) (Q.bitsAt s)) fun s hs => by simp only [hP s hs, g_zero_left],
      Fintype.sum_prod_type]
    simp only [bitCount, bt_plusW, bt_minusW, Nat.cast_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun w _ => sum_congr rfl fun b _ => (g_masks _ _).symm
  rw [totalW, mod4_sub, mod4_add, mod4_add, h2, h2, mod4_ofNat, mod4_ofNat, Row.total, ← hs]
  simp only [unpack]; ring

/-- **The row-major `rowsum` is right**, when the unused bits of the left factor are `0`. -/
theorem unpack_mul (h : n ≤ 32 * q) {P : PRow q} (hP : P.Clean n) (Q : PRow q) :
    (P.mul Q).unpack h = (P.unpack h).mul (Q.unpack h) := by
  refine Row.ext (funext fun j => ?_) ?_
  · simp [unpack, mul, bitsAt, rd, bt_xor]
  · change tb (totalW P Q)[1] = _
    rw [signBit_mod4, mod4_totalW h hP]; rfl

/-- The product keeps the unused bits `0`. -/
theorem Clean.mul {P Q : PRow q} (hP : P.Clean n) (hQ : Q.Clean n) : (P.mul Q).Clean n := fun s hs => by
  have : (P.mul Q).bitsAt s = P.bitsAt s + Q.bitsAt s := by simp [PRow.mul, bitsAt, rd, bt_xor]
  rw [this, hP s hs, hQ s hs, add_zero]

/-- The row `1`. -/
def one : PRow q := ⟨fun _ => 0, fun _ => 0, false⟩

theorem unpack_one (h : n ≤ 32 * q) : (one : PRow q).unpack h = 1 :=
  Row.ext (funext fun _ => by simp [unpack, one, bitsAt, rd, bt, tb]) rfl

/-- A reduction carried out on words. -/
inductive Tree (q : ℕ) where
  /-- One row. -/
  | leaf (P : PRow q)
  /-- The product of two partial results. -/
  | node (s t : Tree q)

namespace Tree

/-- The rows, left to right. -/
def leaves : Tree q → List (PRow q)
  | leaf P => [P]
  | node s t => s.leaves ++ t.leaves

/-- Carry it out. -/
def eval : Tree q → PRow q
  | leaf P => P
  | node s t => s.eval.mul t.eval

/-- The reduction it stands for. -/
def unpack (h : n ≤ 32 * q) : Tree q → Reduction n
  | leaf P => .leaf (P.unpack h)
  | node s t => .node (s.unpack h) (t.unpack h)

theorem leaves_unpack (h : n ≤ 32 * q) (t : Tree q) : (t.unpack h).leaves = t.leaves.map (PRow.unpack h) := by
  induction t with
  | leaf P => rfl
  | node s t hs ht => simp only [unpack, Reduction.leaves, leaves, hs, ht, List.map_append]

theorem unpack_eval (h : n ≤ 32 * q) (t : Tree q) (hc : ∀ P ∈ t.leaves, P.Clean n) :
    t.eval.Clean n ∧ t.eval.unpack h = (t.unpack h).eval := by
  induction t with
  | leaf P => exact ⟨hc P (by simp [leaves]), rfl⟩
  | node s t hs ht =>
    simp only [leaves, List.mem_append] at hc
    obtain ⟨c1, e1⟩ := hs fun P hP => hc P (.inl hP)
    obtain ⟨c2, e2⟩ := ht fun P hP => hc P (.inr hP)
    exact ⟨c1.mul c2, by rw [eval, unpack_mul h c1, e1, e2]; rfl⟩

end Tree

end PRow

/-! ## The deterministic measurement -/

/-- Copy one row out of the columns: the transpose, with `0` past the last qubit. -/
def Packed.copyRow (q : ℕ) (M : Packed n m) (s : Slot m) : PRow q where
  x w := ofBitsW fun b => if h : pos (w, b) < n then get (M.x ⟨_, h⟩) s else false
  z w := ofBitsW fun b => if h : pos (w, b) < n then get (M.z ⟨_, h⟩) s else false
  r := get M.r s

theorem copyRow_at (q : ℕ) (M : Packed n m) (s : Slot m) (t : Slot q) :
    (M.copyRow q s).bitsAt t = if h : pos t < n then (M.row s).p ⟨pos t, h⟩ else 0 := by
  simp only [PRow.bitsAt, Packed.copyRow, rd, bt_ofBitsW]
  change (tb (if h : pos t < n then _ else _), tb (if h : pos t < n then _ else _)) = _
  split_ifs <;> rfl

theorem copyRow_clean (q : ℕ) (M : Packed n m) (s : Slot m) : (M.copyRow q s).Clean n := fun t ht => by
  rw [copyRow_at, dif_neg (by omega)]

theorem unpack_copyRow {q : ℕ} (h : n ≤ 32 * q) (M : Packed n m) (s : Slot m) :
    (M.copyRow q s).unpack h = M.row s := by
  refine Row.ext (funext fun j => ?_) rfl
  have hp : pos (PRow.qslot h j) = j := pos_slot _ _
  change (M.copyRow q s).bitsAt _ = _
  rw [copyRow_at, dif_pos (by rw [hp]; exact j.2)]
  congr 1
  exact Fin.ext hp

/-- The selected stabilizers, copied out. -/
def selectedW (q : ℕ) (h : 2 * n ≤ 32 * m) (M : Packed n m) (a : Fin n) : List (PRow q) :=
  ((List.finRange n).filter fun i => get (M.x a) (addr h (inl i))).map fun i => M.copyRow q (addr h (inr i))

theorem selectedW_clean (q : ℕ) (h : 2 * n ≤ 32 * m) (M : Packed n m) (a : Fin n) :
    ∀ P ∈ selectedW q h M a, P.Clean n := fun P hP => by
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hP; exact copyRow_clean q M _

theorem unpack_selectedW {q : ℕ} (hq : n ≤ 32 * q) (h : 2 * n ≤ 32 * m) (M : Packed n m) (a : Fin n) :
    (selectedW q h M a).map (PRow.unpack hq) = selected (M.decode h) a := by
  rw [selectedW, selected, List.map_map]
  have hf : (fun i => get (M.x a) (addr h (inl i)))
      = fun i => decide ((M.decode h (inl i)).x a = 1) := funext fun i => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, ← tb_eq_one]; rfl
  rw [hf]
  congr 1
  exact funext fun i => unpack_copyRow hq M _

/-- The scratch row on words, the selected rows multiplied in order. -/
def scratchW (q : ℕ) (h : 2 * n ≤ 32 * m) (M : Packed n m) (a : Fin n) : PRow q :=
  (selectedW q h M a).foldr PRow.mul .one

/-- **The deterministic scratch row is right.** -/
theorem unpack_scratchW {q : ℕ} (hq : n ≤ 32 * q) (h : 2 * n ≤ 32 * m) (M : Packed n m) (a : Fin n) :
    (scratchW q h M a).unpack hq = scratch (M.decode h) a := by
  have : ∀ l : List (PRow q), (∀ P ∈ l, P.Clean n) →
      (l.foldr PRow.mul .one).unpack hq = (l.map (PRow.unpack hq)).foldr Row.mul 1 := by
    intro l
    induction l with
    | nil => exact fun _ => PRow.unpack_one hq
    | cons P l ih =>
      intro hl
      rw [List.foldr_cons, PRow.unpack_mul hq (hl P (by simp)), ih fun Q hQ => hl Q (by simp [hQ])]; rfl
  rw [scratchW, this _ (selectedW_clean q h M a), unpack_selectedW hq, scratch]

/-- **Any tree will do**: the selected rows, in any order and any bracketing, multiplied on words. -/
theorem tree_scratch {q : ℕ} (hq : n ≤ 32 * q) (h : 2 * n ≤ 32 * m) {M : Packed n m} (hM : Valid (M.decode h))
    (a : Fin n) (t : PRow.Tree q) (ht : t.leaves.Perm (selectedW q h M a)) :
    t.eval.unpack hq = scratch (M.decode h) a := by
  rw [(t.unpack_eval hq fun P hP => selectedW_clean q h M a P (ht.mem_iff.1 hP)).2]
  refine hM.reduction_eq_scratch a _ ?_
  rw [PRow.Tree.leaves_unpack, ← unpack_selectedW hq]
  exact ht.map _

/-! ## Whole circuits -/

/-- Measure `Z_a` on words. -/
def measureW (q : ℕ) (h : 2 * n ≤ 32 * m) (M : Packed n m) (a : Fin n) (c : Bool) : Packed n m × Bool :=
  match pivotW M a with
  | some p => (randomW h M a p c, c)
  | none => (M, (scratchW q h M a).r)

/-- **The measurement kernel is right**: new tableau and outcome. -/
theorem measureW_correct {q : ℕ} (hq : n ≤ 32 * q) (h : 2 * n ≤ 32 * m) (M : Packed n m) (a : Fin n)
    (c : Bool) : ((measureW q h M a c).1.decode h, tb (measureW q h M a c).2) = measureZ (M.decode h) a (tb c) := by
  unfold measureW measureZ
  rw [pivotW_eq h]
  cases pivot (M.decode h) a with
  | some p => simp only [decode_randomW]
  | none => exact Prod.ext rfl (congrArg Row.r (unpack_scratchW hq h M a))

/-- Run a circuit on words. -/
def runW (q : ℕ) (h : 2 * n ≤ 32 * m) : List (Op n) → Packed n m → Packed n m × List Bool
  | [], M => (M, [])
  | .gate G :: l, M => runW q h l (M.act G)
  | .measure a c :: l, M =>
    let k := measureW q h M a (decide (c = 1))
    let r := runW q h l k.1
    (r.1, k.2 :: r.2)

/-- **The packed machine is the specification**: from any buffers, every circuit of gates and measurements ends
in buffers that stand for the specified tableau, with the specified outcomes. -/
theorem runW_correct {q : ℕ} (hq : n ≤ 32 * q) (h : 2 * n ≤ 32 * m) (l : List (Op n)) (M : Packed n m) :
    ((runW q h l M).1.decode h, (runW q h l M).2.map tb) = run l (M.decode h) := by
  induction l generalizing M with
  | nil => rfl
  | cons o l ih =>
    cases o with
    | gate G => rw [runW, ih, decode_act]; rfl
    | measure a c =>
      have hm := measureW_correct hq h M a (decide (c = 1))
      rw [tb_decide] at hm
      have hi := ih (measureW q h M a (decide (c = 1))).1
      simp only [runW, run, ← hm, ← hi, List.map_cons]

/-- Started from `|0…0⟩`. -/
theorem runW_init {q : ℕ} (hq : n ≤ 32 * q) (h : 2 * n ≤ 32 * m) (l : List (Op n)) :
    ((runW q h l (encode h init)).1.decode h, (runW q h l (encode h init)).2.map tb) = run l init := by
  rw [runW_correct hq h, decode_encode]

end CliffordMachine
