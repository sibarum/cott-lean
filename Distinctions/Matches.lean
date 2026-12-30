import Distinctions.Filter

/-!
# Only the match is a fact

A filter that keeps a record leaves a table with both answers in it (`Filter.lean`). What the table holds is what still **fits**: an answer fits when the pair beside it is not `0`.
A value is **forced** when nothing else fits. Here others read the device's note, each with a note of its own. To read is to flip one's own note when the device's says *stopped*, so reading
twice is undoing it.

* **Both answers still fit after the light met the device** (`both_fit_iff`), unless the light was already aligned with it or with its opposite.
* **Any number of readers all agree, and both answers still fit** (`fits_iff`, `match_forced`, `answer_not_forced`). A reader adds one unknown and one constraint. So the matches are forced,
  and what they match on is not.
* **The light comes back exactly when every reading is undone** (`back_iff`): between filters at 0° and 90° a device at 30° then lets `0` through, and with even one reader left over `3/8`
  (`left_over`). That is so although the device's own note is blank again (`note_blank`), and it is then too late for the readers to undo theirs (`too_late`).

So what makes a note last is not a special moment. It is a copy that was not undone.

Assumed: the step of `Filter.lean`, that readers read the device and not each other, and, where a share of light is named, the squared rule. Not explained: that one sees only one of the answers.
-/

namespace Distinctions.Matches

open Real Distinctions.Joining Distinctions.Chains Distinctions.Polarizers Distinctions.Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The light beside each answer of the device and each combination of the readers' notes. `false` is *passed*, and a blank note. -/
abbrev World (ι : Type*) := Bool → (ι → Bool) → Fin 2 → ℝ

/-- Nobody has met anything: every note is blank. -/
def start (v : Fin 2 → ℝ) : World ι := fun d r => if d = false ∧ r = fun _ => false then v else 0

/-- The device at `u` meets the light. No reader is touched. -/
def meet (u : Fin 2 → ℝ) (M : World ι) : World ι := fun d r => along u (M d r) + along (opp u) (M (!d) r)

/-- The readers in `S` read the device: each flips its own note if the device says *stopped*. -/
def readBy (S : Finset ι) (M : World ι) : World ι := fun d r => M d fun k => xor (r k) (d && decide (k ∈ S))

/-- The direction that goes with an answer. -/
def side (u : Fin 2 → ℝ) (d : Bool) : Fin 2 → ℝ := if d then opp u else u

/-- The notes when everyone in `S` has copied the answer `d`. -/
def copied (S : Finset ι) (d : Bool) : ι → Bool := fun k => d && decide (k ∈ S)

/-- What still fits. -/
def Fits (M : World ι) (d : Bool) (r : ι → Bool) : Prop := M d r ≠ 0

/-- How often a later filter at `w` lets the light through, whatever the notes say. -/
def share (w : Fin 2 → ℝ) (M : World ι) : ℝ := ∑ d, ∑ r, dot w (M d r) ^ 2

/-! ## The steps are those of `Filter.lean`, and can be undone -/

omit [Fintype ι] [DecidableEq ι] in
/-- For any notes of the readers, the device does the step of `Filter.lean`. -/
theorem meet_is_step (u : Fin 2 → ℝ) (M : World ι) (r : ι → Bool) : ![meet u M false r, meet u M true r] = step u ![M false r, M true r] := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem meet_twice {u : Fin 2 → ℝ} (h : Filter.sq u = 1) (M : World ι) : meet u (meet u M) = M := by
  funext d r
  have e := step_twice h ![M false r, M true r]
  rw [← meet_is_step, ← meet_is_step] at e
  cases d
  · exact congrFun e 0
  · exact congrFun e 1

omit [Fintype ι] in
/-- Readings pile up, and two by the same reader cancel. So who has read and not undone it is all that counts. -/
theorem read_read (S T : Finset ι) (M : World ι) : readBy T (readBy S M) = readBy (symmDiff S T) M := by
  funext d r
  simp only [readBy]
  congr 1
  funext k
  by_cases a : k ∈ S <;> by_cases b : k ∈ T <;> cases d <;> cases r k <;> simp [Finset.mem_symmDiff, a, b]

omit [Fintype ι] in
theorem read_none (M : World ι) : readBy ∅ M = M := by funext d r; simp [readBy]

omit [Fintype ι] in
/-- **Reading twice undoes it.** -/
theorem read_twice (S : Finset ι) (M : World ι) : readBy S (readBy S M) = M := by rw [read_read, symmDiff_self]; exact read_none M

/-! ## What fits -/

theorem along_zero (u : Fin 2 → ℝ) : along u 0 = 0 := by simp [along, dot]

/-- The whole table, once the light met the device and those in `S` read it. -/
theorem table (u v : Fin 2 → ℝ) (S : Finset ι) (d : Bool) (r : ι → Bool) :
    readBy S (meet u (start v)) d r = if r = copied S d then along (side u d) v else 0 := by
  have e : (fun k => xor (r k) (d && decide (k ∈ S))) = (fun _ => false) ↔ r = copied S d := by
    simp only [funext_iff, copied]
    exact forall_congr' fun k => by cases r k <;> cases d && decide (k ∈ S) <;> simp
  by_cases h : r = copied S d
  · have e2 := e.2 h
    simp only [readBy, meet, start, e2, if_pos h]; cases d <;> simp [side, along_zero]
  · have h' := mt e.1 h
    simp only [readBy, meet, start, h, h']; simp [along_zero]

theorem along_ne {u : Fin 2 → ℝ} (h : Filter.sq u = 1) (v : Fin 2 → ℝ) : along u v ≠ 0 ↔ dot u v ≠ 0 := by
  have u0 : u ≠ 0 := by rintro rfl; simp [Filter.sq] at h
  simp [along, u0]

theorem sq_side {u : Fin 2 → ℝ} (h : Filter.sq u = 1) (d : Bool) : Filter.sq (side u d) = 1 := by cases d <;> simp [side, h, sq_opp]

/-- **What fits after any number of readings**: every reader has the device's answer, and the light has some part along it. -/
theorem fits_iff {u : Fin 2 → ℝ} (h : Filter.sq u = 1) (v : Fin 2 → ℝ) (S : Finset ι) (d : Bool) (r : ι → Bool) :
    Fits (readBy S (meet u (start v))) d r ↔ r = copied S d ∧ dot (side u d) v ≠ 0 := by
  rw [Fits, table]
  by_cases e : r = copied S d
  · simp [e, along_ne (sq_side h d)]
  · simp [e]

/-- The light is aligned neither with the device nor with its opposite. -/
def Askew (u v : Fin 2 → ℝ) : Prop := ¬ Same u v ∧ ¬ Same (opp u) v

theorem askew_iff (u v : Fin 2 → ℝ) : Askew u v ↔ ∀ d, dot (side u d) v ≠ 0 := by
  have a : Same u v ↔ dot (opp u) v = 0 := by
    simp only [Same, dot, opp, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> intro h <;> linear_combination h
  have b : Same (opp u) v ↔ dot u v = 0 := by
    simp only [Same, dot, opp, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> intro h <;> linear_combination -h
  simp [Askew, a, b, side, and_comm]

omit [DecidableEq ι] in
/-- **1. After the light met the device, both answers fit**, exactly when the light was not already aligned with it or its opposite. -/
theorem both_fit_iff {u : Fin 2 → ℝ} (h : Filter.sq u = 1) (v : Fin 2 → ℝ) :
    (∀ d, ∃ r, Fits (meet u (start (ι := ι) v)) d r) ↔ Askew u v := by
  classical
  rw [askew_iff, ← read_none (meet u (start v))]
  exact forall_congr' fun d => by simp [fits_iff h]

/-- **2a. The matches are forced**: whatever fits, every reader has the device's answer. So any two readers agree. -/
theorem match_forced {u : Fin 2 → ℝ} (h : Filter.sq u = 1) {v : Fin 2 → ℝ} {S : Finset ι} {d : Bool} {r : ι → Bool}
    (f : Fits (readBy S (meet u (start v))) d r) {k : ι} (hk : k ∈ S) : r k = d := by
  rw [((fits_iff h v S d r).1 f).1]; simp [copied, hk]

/-- **2b. The answer is not forced**: with any number of readers, both answers fit, each with all the readers on it. -/
theorem answer_not_forced {u : Fin 2 → ℝ} (h : Filter.sq u = 1) {v : Fin 2 → ℝ} (a : Askew u v) (S : Finset ι) (d : Bool) :
    ∃ r, Fits (readBy S (meet u (start v))) d r ∧ ∀ k ∈ S, r k = d :=
  have f := (fits_iff h v S d _).2 ⟨rfl, (askew_iff u v).1 a d⟩
  ⟨_, f, fun _ hk => match_forced h f hk⟩

/-! ## Undoing -/

omit [Fintype ι] in
theorem copied_eq {S : Finset ι} : (copied S false = copied S true) ↔ S = ∅ := by
  simp [copied, funext_iff, Finset.eq_empty_iff_forall_notMem]

theorem along_along {u : Fin 2 → ℝ} (h : Filter.sq u = 1) (v : Fin 2 → ℝ) : along u (along u v) = along u v := by
  have e : dot u (along u v) = dot u v * Filter.sq u := by simp only [dot, along, Filter.sq, Pi.smul_apply, smul_eq_mul]; ring
  rw [along, e, h, mul_one, along]

theorem along_other (u v : Fin 2 → ℝ) : along (opp u) (along u v) = 0 ∧ along u (along (opp u) v) = 0 := by
  constructor <;> ext i <;> fin_cases i <;> simp [along, dot, opp] <;> ring_nf <;> simp

/-- The table once the device has undone its own step, with the readings of `S` still there: the two parts of the light, each beside what the readers copied. -/
theorem table_undone {u : Fin 2 → ℝ} (h : Filter.sq u = 1) (v : Fin 2 → ℝ) (S : Finset ι) (r : ι → Bool) :
    meet u (readBy S (meet u (start v))) false r = (if r = copied S false then along u v else 0) + (if r = copied S true then along (opp u) v else 0) ∧
      meet u (readBy S (meet u (start v))) true r = 0 := by
  have ho : Filter.sq (opp u) = 1 := by rw [sq_opp, h]
  constructor <;> simp only [meet, table, side, Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true, if_false]
  · congr 1 <;> split_ifs <;> simp [along_along h, along_along ho, along_zero]
  · split_ifs <;> simp [along_other, along_zero]

/-- **The device's own note is blank again**, whoever has read it. -/
theorem note_blank {u : Fin 2 → ℝ} (h : Filter.sq u = 1) (v : Fin 2 → ℝ) (S : Finset ι) (r : ι → Bool) : ¬ Fits (meet u (readBy S (meet u (start v)))) true r :=
  not_not.2 (table_undone h v S r).2

/-- **Then it is too late to undo a reading**: there is nothing left to read. -/
theorem too_late {u : Fin 2 → ℝ} (h : Filter.sq u = 1) (v : Fin 2 → ℝ) (S T : Finset ι) :
    readBy T (meet u (readBy S (meet u (start v)))) = meet u (readBy S (meet u (start v))) := by
  funext d r
  cases d
  · simp [readBy]
  · rw [readBy, (table_undone h v S _).2, (table_undone h v S _).2]

/-- **If every reading is undone first, everything is as it was.** -/
theorem all_undone {u : Fin 2 → ℝ} (h : Filter.sq u = 1) (v : Fin 2 → ℝ) (S : Finset ι) : meet u (readBy S (readBy S (meet u (start v)))) = start v := by
  rw [read_twice, meet_twice h]

/-- **The light behind a later filter**, once the device's step is undone and the readings of `S` are not. The two parts of the light act together only if nobody is left. -/
theorem share_undone {u : Fin 2 → ℝ} (h : Filter.sq u = 1) (v w : Fin 2 → ℝ) (S : Finset ι) :
    share w (meet u (readBy S (meet u (start v)))) =
      if S = ∅ then dot w v ^ 2 else (dot w u * dot u v) ^ 2 + (dot w (opp u) * dot (opp u) v) ^ 2 := by
  have da : ∀ x, dot w (along x v) = dot w x * dot x v := fun x => by simp only [dot, along, Pi.smul_apply, smul_eq_mul]; ring
  have d0 : dot w 0 = 0 := by simp [dot]
  have dd : ∀ x y, dot w (x + y) = dot w x + dot w y := fun x y => by simp only [dot, Pi.add_apply]; ring
  have z : ∀ r : ι → Bool, dot w (meet u (readBy S (meet u (start v))) true r) ^ 2 = 0 := fun r => by rw [(table_undone h v S r).2, d0]; ring
  rw [share, Fintype.sum_bool, Finset.sum_congr rfl fun r _ => z r, Finset.sum_const_zero, zero_add]
  simp only [fun r => (table_undone h v S r).1, dd, apply_ite (dot w), d0, da]
  split_ifs with e
  · rw [copied_eq.2 e]
    have p : dot w u * dot u v + dot w (opp u) * dot (opp u) v = dot w v := by rw [← da, ← da, ← dd, parts h]
    rw [← p, Finset.sum_eq_single (copied S true)]
    · simp
    · intro r _ hr; simp [hr]
    · simp
  · have ne : copied S false ≠ copied S true := mt copied_eq.1 e
    have s : ∀ r : ι → Bool, ((if r = copied S false then dot w u * dot u v else 0) + if r = copied S true then dot w (opp u) * dot (opp u) v else 0) ^ 2 =
        (if r = copied S false then (dot w u * dot u v) ^ 2 else 0) + if r = copied S true then (dot w (opp u) * dot (opp u) v) ^ 2 else 0 := fun r => by
      by_cases a : r = copied S false
      · simp [a, ne]
      · simp [a]
    simp [s, Finset.sum_add_distrib]

/-! ## Three polarizers -/

/-- Light at 0° meets a device at 30°, those in `S` read it, those in `T` read again, and then the device undoes its own step. -/
noncomputable def tried (S T : Finset ι) : World ι := meet (hand 1) (readBy T (readBy S (meet (hand 1) (start (hand 0)))))

theorem share_tried (S T : Finset ι) : share (hand 3) (tried S T) = if S = T then 0 else 3 / 8 := by
  rw [tried, read_read, share_undone (u := hand 1) (sq_filter _)]
  have e : symmDiff S T = ∅ ↔ S = T := symmDiff_eq_bot
  have a : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have t : (3 : ℝ) * (π / 6) = π / 2 := by ring
  simp only [e]
  split_ifs
  · simp [dot, hand, filter, t]
  · simp [dot, opp, hand, filter, t]
    linear_combination a / 8

/-- **3. Behind a filter at 90° there is no light again exactly when every reading is undone.** -/
theorem back_iff (S T : Finset ι) : share (hand 3) (tried S T) = 0 ↔ S = T := by
  rw [share_tried]; split_ifs with h <;> simp [h]

/-- **One reader left over is enough** for 3/8, as if the device had kept its own note (`Filter.only_recording`). -/
theorem left_over {S T : Finset ι} (h : S ≠ T) : share (hand 3) (tried S T) = 3 / 8 := by rw [share_tried, if_neg h]

/-- The light at 0° is askew to the device at 30°, so 1 and 2 apply to this example. -/
theorem hand_askew : Askew (hand 1) (hand 0) := by
  rw [askew_iff]
  intro d
  cases d <;> simp [side, dot, opp, hand, filter]

end Distinctions.Matches
