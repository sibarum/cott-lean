import Distinctions.ReuseRule
import Distinctions.Retire

/-!
# The program that says whether a record can be retired is right

`Retire.lean` has the program. `ready` reads a circuit and cuts it at the last meeting with record `0`. This file proves, for every circuit it reads:

* `RETIRE` exactly when no test can tell "used again" from "fresh record", also with a reference (`retire_right`);
* `KEEP_LOCAL` exactly when a test of the signal alone can (`local_right`);
* `KEEP_JOINT` exactly when only a test with a reference can (`joint_right`);
* the gaps in its explanation are the differences in chance (`gap_signed`, `gap_flipped`, `gap_both`).

Tests and circuits are those of `ReuseRule.lean` and `RecordReuse.lean`, with the size of each turn divided out (`unit`). **No limit on how often a record is met, or in which order**, is needed for this. It only matters for how long the program runs, and nothing is proved about that.

**How**: a term reads one number from two states (`val`). One step of the circuit changes this number as the program changes the term (`val_turn`, `val_meet`, `val_spin`), and a blank record gives `val_blank`. So a table read at the start gives what the
test reads at the end (`den_back`). `den_change` is the step that saves the most: the table of the difference alone is enough.

Not proved: that `ready` accepts every circuit of the right form, and the reading of the text into numbers (`tools/record-reuse/Checker.lean`).
-/

namespace Distinctions.Retire

open Matrix Finset Function Distinctions.RecordReuse Distinctions.ReuseRule

/-! ## What a term reads -/

def fl (b : Bool) (s : Fin 2) : Fin 2 := if b then s + 1 else s
def sg (b : Bool) (s : Fin 2) : ℝ := if b ∧ s = 1 then -1 else 1

section
variable {R : Type} [Fintype R] [DecidableEq R]

/-- What two states read of one term. -/
def val (a e : Bool) (x z : R → Bool) (f h : State R) : ℝ :=
  ∑ s, ∑ r : R → Fin 2, (sg e s * ∏ j, sg (z j) (r j)) * (f s r * h (fl a s) fun j => fl (x j) (r j))

/-- A turn on both sides of one of the four kinds. -/
theorem turn_both (p q : ℝ) (b c : Bool) (u w : Fin 2 → ℝ) :
    ∑ v, sg c v * ((∑ x, turnBy p q v x * u x) * ∑ x, turnBy p q (fl b v) x * w x) =
      if b = c then (p * p + q * q) * ∑ v, sg c v * (u v * w (fl b v))
      else (p * p - q * q) * ∑ v, sg c v * (u v * w (fl b v)) + (if b then -(2 * p * q) else 2 * p * q) * ∑ v, sg (!c) v * (u v * w (fl (!b) v)) := by
  have two : (1 : Fin 2) + 1 = 0 := rfl
  cases b <;> cases c <;> simp [turnBy, Fin.sum_univ_two, fl, sg, two] <;> ring

theorem val_turn (p q : ℝ) (a e : Bool) (x z : R → Bool) (f h : State R) :
    val a e x z (act (.turn p q) f) (act (.turn p q) h) =
      if a = e then (p * p + q * q) * val a e x z f h
      else (p * p - q * q) * val a e x z f h + (if a then -(2 * p * q) else 2 * p * q) * val (!a) (!e) x z f h := by
  have out : ∀ (a e : Bool) (f h : State R), val a e x z f h = ∑ r : R → Fin 2, (∏ j, sg (z j) (r j)) * ∑ s, sg e s * (f s r * h (fl a s) fun j => fl (x j) (r j)) := fun a e f h => by
    rw [val, sum_comm]
    exact sum_congr rfl fun r _ => by rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
  simp only [out, act, turn_both]
  split_ifs <;> simp only [mul_sum, ← sum_add_distrib] <;> exact sum_congr rfl fun r _ => by simp only [Fin.sum_univ_two]; ring

theorem val_meet (i : R) (a e : Bool) (x z : R → Bool) (f h : State R) :
    val a e x z (act (.meet i) f) (act (.meet i) h) = val a (e ^^ z i) (if a then update x i (!x i) else x) z f h := by
  have two : ∀ s t : Fin 2, s + t + t = s := by decide
  refine sum_congr rfl fun s _ => ?_
  refine Fintype.sum_bijective (fun r : R → Fin 2 => update r i (r i + s)) (Involutive.bijective fun r => by simp [two]) _ _ fun r => ?_
  have p : ∏ j, sg (z j) (update r i (r i + s) j) = sg (z i) s * ∏ j, sg (z j) (r j) := by
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun j => sg (z j) (r j)) (mem_univ i), ← mul_assoc]
    congr 1
    · rw [update_self]; generalize z i = b; generalize r i = t
      cases b <;> fin_cases s <;> fin_cases t <;> simp [sg]
    · exact prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
  rw [p]
  have q : sg (e ^^ z i) s * (sg (z i) s * ∏ j, sg (z j) (r j)) = sg e s * ∏ j, sg (z j) (r j) := by
    rw [← mul_assoc]; congr 1
    generalize z i = b; cases b <;> cases e <;> fin_cases s <;> simp [sg]
  rw [q]
  simp only [act]
  congr 3
  funext j
  have key : ∀ (a b : Bool) (s t : Fin 2), fl b t + fl a s = fl (if a then !b else b) (t + s) := by decide
  by_cases hj : j = i
  · subst hj
    simp only [update_self, key]
    cases a <;> simp
  · cases a <;> simp [hj]

theorem sum_twice (i : R) (F : (R → Fin 2) → ℝ) : ∑ r, ∑ v, F (update r i v) = 2 * ∑ r, F r := by
  rw [sum_swap i fun r _ => F r, mul_sum]; simp

theorem val_spin (i : R) (p q : ℝ) (a e : Bool) (x z : R → Bool) (f h : State R) :
    val a e x z (act (.spin i p q) f) (act (.spin i p q) h) =
      if x i = z i then (p * p + q * q) * val a e x z f h
      else (p * p - q * q) * val a e x z f h + (if x i then -(2 * p * q) else 2 * p * q) * val a e (update x i (!x i)) (update z i (!z i)) f h := by
  refine mul_left_cancel₀ (two_ne_zero (α := ℝ)) ?_
  have out : ∀ (x z : R → Bool) (f h : State R), 2 * val a e x z f h = ∑ s, ∑ r : R → Fin 2, (sg e s * ∏ j ∈ univ.erase i, sg (z j) (r j)) *
      ∑ v, sg (z i) v * (f s (update r i v) * h (fl a s) (update (fun j => fl (x j) (r j)) i (fl (x i) v))) := fun x z f h => by
    rw [val, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_twice i]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have e1 : ∏ j ∈ univ.erase i, sg (z j) (update r i v j) = ∏ j ∈ univ.erase i, sg (z j) (r j) :=
      prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
    have e2 : (fun j => fl (x j) (update r i v j)) = update (fun j => fl (x j) (r j)) i (fl (x i) v) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [← mul_prod_erase univ _ (mem_univ i), update_self, e1, e2]; ring
  have e2 : ∀ (r : R → Fin 2) (w : Fin 2), update (fun j => fl (update x i (!x i) j) (r j)) i w = update (fun j => fl (x j) (r j)) i w := fun r w => by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have e3 : ∀ r : R → Fin 2, ∏ j ∈ univ.erase i, sg (update z i (!z i) j) (r j) = ∏ j ∈ univ.erase i, sg (z j) (r j) := fun r =>
    prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
  have rhs : 2 * (if x i = z i then (p * p + q * q) * val a e x z f h
      else (p * p - q * q) * val a e x z f h + (if x i then -(2 * p * q) else 2 * p * q) * val a e (update x i (!x i)) (update z i (!z i)) f h) =
      if x i = z i then (p * p + q * q) * (2 * val a e x z f h)
      else (p * p - q * q) * (2 * val a e x z f h) + (if x i then -(2 * p * q) else 2 * p * q) * (2 * val a e (update x i (!x i)) (update z i (!z i)) f h) := by
    split_ifs <;> ring
  rw [rhs, out, out, out]
  simp only [e2, e3, update_self, act, update_idem, turn_both p q (x i) (z i) (fun v => f _ (update _ i v)) (fun v => h _ (update _ i v))]
  split_ifs <;> simp only [mul_sum, ← sum_add_distrib] <;> exact sum_congr rfl fun s _ => sum_congr rfl fun r _ => by simp only [Fin.sum_univ_two]; ring

/-- A blank record is not flipped, and its sign does nothing. -/
theorem val_blank {i : R} {f h : State R} (hf : Blank i f) (hh : Blank i h) (a e : Bool) (x z : R → Bool) :
    (x i = true → val a e x z f h = 0) ∧ val a e x (update z i false) f h = val a e x z f h := by
  constructor
  · intro hx
    refine sum_eq_zero fun s _ => sum_eq_zero fun r _ => ?_
    by_cases hr : r i = 0
    · rw [hh _ _ (by simp [hx, fl, hr])]; ring
    · rw [hf _ _ hr]; ring
  · refine sum_congr rfl fun s _ => sum_congr rfl fun r _ => ?_
    by_cases hr : r i = 0
    · congr 2
      refine prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [hr, sg]
      · rw [update_of_ne hj]
    · rw [hf _ _ hr]; ring

theorem val_start (a e : Bool) (x z : R → Bool) (i j : Fin 2) :
    val a e x z (start i) (start j) = if fl a i = j ∧ x = fun _ => false then sg e i else 0 := by
  rw [val, sum_eq_single i, sum_eq_single 0]
  · have : (fun k => fl (x k) ((0 : R → Fin 2) k)) = 0 ↔ x = fun _ => false := by
      simp only [funext_iff]
      refine forall_congr' fun k => ?_
      cases x k <;> simp [fl]
    simp only [start, this]; simp [sg]
  · intro r _ hr; simp [start, hr]
  · simp
  · intro s _ hs; exact sum_eq_zero fun r _ => by simp [start, hs]
  · simp
end

/-! ## What a table reads -/

section
variable {M : ℕ}

def bits (M : ℕ) (X : ℕ) : Fin M → Bool := fun j => X.testBit j

theorem bits_flip (X : ℕ) (i : Fin M) : bits M (X ^^^ 2 ^ (i : ℕ)) = update (bits M X) i (!bits M X i) := by
  funext j
  by_cases h : j = i
  · subst h; simp [bits]
  · have : (i : ℕ) ≠ j := fun e => h (Fin.ext e.symm)
    simp [bits, h, this]

def tv (f h : State (Fin M)) (t : Term) : ℝ := t.c * val t.a t.e (bits M t.x) (bits M t.z) f h
def den (T : Table) (f h : State (Fin M)) : ℝ := (T.map (tv f h)).sum

theorem den_cons (t : Term) (T : Table) (f h : State (Fin M)) : den (t :: T) f h = tv f h t + den T f h := by simp [den]

theorem den_push (t : Term) (T : Table) (f h : State (Fin M)) : den (push t T) f h = tv f h t + den T f h := by
  unfold push; split_ifs with c
  · simp [tv, c]
  · exact den_cons ..

theorem den_squash (T : Table) : ∀ (t : Term) (out : Table) (f h : State (Fin M)), den (squash t T out) f h = tv f h t + den T f h + den out f h := by
  induction T with
  | nil => intro t out f h; rw [squash, den_push]; simp [den]
  | cons u T ih =>
    intro t out f h
    rw [squash, den_cons]
    split_ifs with s
    · simp only [Term.same, Bool.and_eq_true, beq_iff_eq] at s
      obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := s
      rw [ih]; simp only [tv, a, b, c, d]; push_cast; ring
    · rw [ih, den_push]; ring

theorem den_tidy (T : Table) (f h : State (Fin M)) : den (tidy T) f h = den T f h := by
  have p : den (T.mergeSort Term.before) f h = den T f h := ((List.mergeSort_perm T _).map _).sum_eq
  rw [← p, tidy]
  cases T.mergeSort Term.before with
  | nil => rfl
  | cons t T => simp only [den_squash, den_cons]; simp [den]

theorem den_flatMap (T : Table) (F : Term → Table) (f h : State (Fin M)) : den (T.flatMap F) f h = (T.map fun t => den (F t) f h).sum := by
  induction T with
  | nil => rfl
  | cons t T ih => rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]; simp [den]

/-- The circuit with whole numbers, as steps of `RecordReuse.lean`. -/
def raw (N : ℕ) : Gate → Step (Fin (N + 1))
  | .turn p q => .turn p q
  | .meet i => .meet (Fin.ofNat (N + 1) i)
  | .spin i p q => .spin (Fin.ofNat (N + 1) i) p q

/-- The record of a step is one of those there are. -/
def Within (N : ℕ) (g : Gate) : Prop := ∀ i, g.record = some i → i < N + 1

theorem den_pull {N : ℕ} {g : Gate} (ok : Within N g) (T : Table) (f h : State (Fin (N + 1))) :
    den (pull g T) f h = den T (act (raw N g) f) (act (raw N g) h) := by
  cases g with
  | turn p q =>
    rw [pull, den_tidy, den_flatMap, den]
    congr 1; refine List.map_congr_left fun t _ => ?_
    simp only [tv, raw, val_turn, turnTerm]
    cases t.a <;> cases t.e <;> simp [den, tv] <;> ring
  | meet i =>
    have hi : ((Fin.ofNat (N + 1) i : Fin (N + 1)) : ℕ) = i := Nat.mod_eq_of_lt (ok i rfl)
    rw [pull, den, den, List.map_map]
    congr 1; refine List.map_congr_left fun t _ => ?_
    have z : bits (N + 1) t.z (Fin.ofNat (N + 1) i) = t.z.testBit i := by rw [bits, hi]
    simp only [Function.comp_apply, tv, raw, val_meet, pullMeet, z]
    have b := bits_flip t.x (Fin.ofNat (N + 1) i)
    rw [hi] at b
    cases t.a
    · rfl
    · simp only [if_true, b]
  | spin i p q =>
    have hi : ((Fin.ofNat (N + 1) i : Fin (N + 1)) : ℕ) = i := Nat.mod_eq_of_lt (ok i rfl)
    rw [pull, den_tidy, den_flatMap, den]
    congr 1; refine List.map_congr_left fun t _ => ?_
    have b := bits_flip t.x (Fin.ofNat (N + 1) i)
    have b' := bits_flip t.z (Fin.ofNat (N + 1) i)
    rw [hi] at b b'
    have x : bits (N + 1) t.x (Fin.ofNat (N + 1) i) = t.x.testBit i := by rw [bits, hi]
    have z : bits (N + 1) t.z (Fin.ofNat (N + 1) i) = t.z.testBit i := by rw [bits, hi]
    simp only [tv, raw, val_spin, turnTerm, x, z]
    rw [x] at b; rw [z] at b'
    cases hx : t.x.testBit i <;> cases hz : t.z.testBit i <;> simp [den, tv, b, b', hx, hz] <;> ring

theorem den_close (i : Fin M) (T : Table) {f h : State (Fin M)} (hf : Blank i f) (hh : Blank i h) : den (close i T) f h = den T f h := by
  rw [close, den_tidy]
  induction T with
  | nil => rfl
  | cons t T ih =>
    rw [den_cons, ← ih, List.filter_cons]
    obtain ⟨b, c⟩ := val_blank hf hh t.a t.e (bits M t.x) (bits M t.z)
    cases hx : t.x.testBit i
    · simp only [Bool.not_false, if_true, List.map_cons, den_cons]
      congr 1
      split_ifs with hz
      · simp only [tv]
        rw [bits_flip, show (!bits M t.z i) = false by simp [bits, hz], c]
      · rfl
    · have : tv f h t = 0 := by rw [tv, b hx, mul_zero]
      simp [this]

/-! ## All steps -/

theorem blank_act {R : Type} [Fintype R] [DecidableEq R] {i : R} {f : State R} (b : Blank i f) (g : Step R)
    (h : match g with | .turn _ _ => True | .meet j => j ≠ i | .spin j _ _ => j ≠ i) : Blank i (act g f) := by
  intro s r hr
  cases g with
  | turn p q => simp [act, b _ r hr]
  | meet j => exact b _ _ (by rwa [update_of_ne (Ne.symm h)])
  | spin j p q => exact sum_eq_zero fun v _ => by rw [b _ _ (by rwa [update_of_ne (Ne.symm h)]), mul_zero]

/-- A step of other records leaves a record blank. -/
theorem blank_raw {N : ℕ} {g : Gate} (ok : Within N g) {i : Fin (N + 1)} {f : State (Fin (N + 1))} (b : Blank i f) (h : g.record ≠ some i) :
    Blank i (act (raw N g) f) := by
  refine blank_act b _ ?_
  cases g with
  | turn p q => trivial
  | meet j => exact fun e => h (by rw [← e]; simp [Gate.record, Nat.mod_eq_of_lt (ok j rfl)])
  | spin j p q => exact fun e => h (by rw [← e]; simp [Gate.record, Nat.mod_eq_of_lt (ok j rfl)])

theorem mark_bit (g : Gate) (seen i : ℕ) : (g.mark seen).testBit i = (seen.testBit i || decide (g.record = some i)) := by
  unfold Gate.mark
  cases g.record with
  | none => simp
  | some j => simp [Nat.testBit_two_pow]

theorem den_back {N : ℕ} (L : List Gate) (ok : ∀ g ∈ L, Within N g) : ∀ (seen : ℕ) (T : Table) (f h : State (Fin (N + 1))),
    (∀ i : Fin (N + 1), (∃ g ∈ L, g.record = some (i : ℕ)) → seen.testBit i = false → Blank i f ∧ Blank i h) →
    den (back seen L T) f h = den T (run (L.map (raw N)) f) (run (L.map (raw N)) h) := by
  induction L with
  | nil => intros; rfl
  | cons g L ih =>
    intro seen T f h b
    have okg := ok g (by simp)
    have tail := ih (fun g hg => ok g (by simp [hg])) (g.mark seen) T (act (raw N g) f) (act (raw N g) h) fun i hi hs => by
      rw [mark_bit, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hs
      obtain ⟨g', hg', e⟩ := hi
      obtain ⟨x, y⟩ := b i ⟨g', by simp [hg'], e⟩ hs.1
      exact ⟨blank_raw okg x hs.2, blank_raw okg y hs.2⟩
    rw [List.map_cons, run, run, ← tail, back, pullClose]
    cases e : g.record with
    | none => exact den_pull okg ..
    | some i =>
      dsimp only
      split_ifs with s
      · exact den_pull okg ..
      · have hi := okg i e
        obtain ⟨x, y⟩ := b ⟨i, hi⟩ ⟨g, by simp, e⟩ (by simpa using s)
        rw [den_close (⟨i, hi⟩ : Fin (N + 1)) _ x y]; exact den_pull okg ..

/-! ## Records that a table does not speak of -/

/-- Neither flipped nor signed. -/
def Off (k : ℕ) (T : Table) : Prop := ∀ t ∈ T, t.x.testBit k = false ∧ t.z.testBit k = false

theorem off_push {k : ℕ} {t : Term} {T : Table} (h : t.x.testBit k = false ∧ t.z.testBit k = false) (o : Off k T) : Off k (push t T) := by
  unfold push; split_ifs
  · exact o
  · intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h
    · exact o u hu

theorem off_squash {k : ℕ} (T : Table) : ∀ (t : Term) (out : Table), (t.x.testBit k = false ∧ t.z.testBit k = false) → Off k T → Off k out → Off k (squash t T out) := by
  induction T with
  | nil => intro t out h _ o; exact off_push h o
  | cons u T ih =>
    intro t out h o o'
    have oT : Off k T := fun v hv => o v (by simp [hv])
    rw [squash]; split_ifs
    · exact ih _ _ h oT o'
    · exact ih _ _ (o u (by simp)) oT (off_push h o')

theorem off_tidy {k : ℕ} {T : Table} (o : Off k T) : Off k (tidy T) := by
  have p : Off k (T.mergeSort Term.before) := fun t ht => o t ((List.mergeSort_perm T _).mem_iff.1 ht)
  unfold tidy
  revert p
  cases T.mergeSort Term.before with
  | nil => exact fun p => p
  | cons t T => exact fun p => off_squash T t [] (p t (by simp)) (fun u hu => p u (by simp [hu])) fun _ hu => by simp at hu

theorem off_turn {k : ℕ} {p q : ℤ} {a e : Bool} {t : Term} {swap : Term → Term} (h : t.x.testBit k = false ∧ t.z.testBit k = false)
    (h' : (swap t).x.testBit k = false ∧ (swap t).z.testBit k = false) : Off k (turnTerm p q a e t swap) := by
  intro u hu
  unfold turnTerm at hu
  split_ifs at hu <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  · subst hu; exact h
  all_goals rcases hu with rfl | rfl
  all_goals first | exact h | exact h'

theorem off_pull {k : ℕ} {g : Gate} {T : Table} (hg : g.record ≠ some k) (o : Off k T) : Off k (pull g T) := by
  cases g with
  | turn p q =>
    refine off_tidy fun u hu => ?_
    obtain ⟨t, ht, hu⟩ := List.mem_flatMap.1 hu
    exact off_turn (o t ht) (o t ht) u hu
  | meet i =>
    have ne : i ≠ k := fun e => hg (by rw [e]; rfl)
    intro u hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
    refine ⟨?_, (o t ht).2⟩
    simp only [pullMeet]; split_ifs <;> simp [ne, (o t ht).1]
  | spin i p q =>
    have ne : i ≠ k := fun e => hg (by rw [e]; rfl)
    refine off_tidy fun u hu => ?_
    obtain ⟨t, ht, hu⟩ := List.mem_flatMap.1 hu
    exact off_turn (o t ht) (by simp [ne, (o t ht).1, (o t ht).2]) u hu

theorem off_close {k i : ℕ} (ne : i ≠ k) {T : Table} (o : Off k T) : Off k (close i T) := by
  refine off_tidy fun u hu => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
  have := o t (List.mem_filter.1 ht).1
  split_ifs
  · simp [ne, this.1, this.2]
  · exact this

theorem off_back {k : ℕ} (L : List Gate) (h : ∀ g ∈ L, g.record ≠ some k) {T : Table} (o : Off k T) : ∀ seen, Off k (back seen L T) := by
  induction L with
  | nil => exact fun _ => o
  | cons g L ih =>
    intro seen
    have hg := h g (by simp)
    have := off_pull hg (ih (fun g hg => h g (by simp [hg])) (g.mark seen))
    rw [back, pullClose]
    cases e : g.record with
    | none => exact this
    | some i =>
      dsimp only
      split_ifs
      · exact this
      · exact off_close (fun c => hg (by rw [e, c])) this

/-! ## The difference -/

theorem run_append {R : Type} [Fintype R] [DecidableEq R] (L L' : List (Step R)) (f : State R) : run (L ++ L') f = run L' (run L f) := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih => exact ih _

theorem blank_run {N : ℕ} {i : Fin (N + 1)} (L : List Gate) (ok : ∀ g ∈ L, Within N g) (h : ∀ g ∈ L, g.record ≠ some (i : ℕ)) :
    ∀ {f : State (Fin (N + 1))}, Blank i f → Blank i (run (L.map (raw N)) f) := by
  induction L with
  | nil => exact fun b => b
  | cons g L ih =>
    intro f b
    exact ih (fun g hg => ok g (by simp [hg])) (fun g hg => h g (by simp [hg])) (blank_raw (ok g (by simp)) b (h g (by simp)))

theorem seen_bit (P : List Gate) (i : ℕ) : ∀ s : ℕ, (P.foldl (fun s g => g.mark s) s).testBit i = false → s.testBit i = false ∧ ∀ g ∈ P, g.record ≠ some i := by
  induction P with
  | nil => exact fun s h => ⟨h, by simp⟩
  | cons g P ih =>
    intro s h
    obtain ⟨a, b⟩ := ih _ h
    rw [mark_bit, Bool.or_eq_false_iff, decide_eq_false_iff_not] at a
    exact ⟨a.1, fun g' hg => by
      rcases List.mem_cons.1 hg with rfl | hg
      · exact a.2
      · exact b g' hg⟩

/-- **The table that the program makes is the difference of the two circuits**, seen by one test. Here `F` is the fresh record. -/
theorem den_change {N : ℕ} {P S : List Gate} {A F : ℕ} (hA : A < N + 1) (hF : F < N + 1)
    (okP : ∀ g ∈ P, Within N g) (okS : ∀ g ∈ S, Within N g) (PF : ∀ g ∈ P, g.record ≠ some F) (SA : ∀ g ∈ S, g.record ≠ some A) (SF : ∀ g ∈ S, g.record ≠ some F)
    (a e : Bool) {f h : State (Fin (N + 1))} (bl : ∀ i, Blank i f ∧ Blank i h) :
    den (change P A S a e) f h =
      den [⟨a, e, 0, 0, 1⟩] (run ((P ++ .meet A :: S).map (raw N)) f) (run ((P ++ .meet A :: S).map (raw N)) h) -
      den [⟨a, e, 0, 0, 1⟩] (run ((P ++ .meet F :: S).map (raw N)) f) (run ((P ++ .meet F :: S).map (raw N)) h) := by
  have okM : ∀ i, i < N + 1 → Within N (.meet i) := fun i hi j e => by cases e; exact hi
  set f' := run (P.map (raw N)) f with hf'
  set h' := run (P.map (raw N)) h with hh'
  set T := back (P.foldl (fun s g => g.mark s) 0) S [⟨a, e, 0, 0, 1⟩] with hT
  have one : ∀ k, k < N + 1 → (∀ g ∈ S, g.record ≠ some k) → den [⟨a, e, 0, 0, 1⟩] (run ((P ++ .meet k :: S).map (raw N)) f) (run ((P ++ .meet k :: S).map (raw N)) h) =
      den T (act (raw N (.meet k)) f') (act (raw N (.meet k)) h') := fun k hk Sk => by
    rw [List.map_append, run_append, run_append, List.map_cons, run, run, hT, den_back S okS]
    rintro i ⟨g, hg, e⟩ hs
    obtain ⟨_, c⟩ := seen_bit P i 0 hs
    have ne : (Gate.meet k).record ≠ some (i : ℕ) := fun c => Sk g hg (by rw [e, ← c]; rfl)
    exact ⟨blank_raw (okM k hk) (blank_run P okP c (bl i).1) ne, blank_raw (okM k hk) (blank_run P okP c (bl i).2) ne⟩
  rw [one A hA SA, one F hF SF, change, den_back P okP 0 _ f h fun i _ _ => bl i, ← hf', ← hh', ← hT]
  have oA : Off A T := off_back S SA (fun t ht => by simp at ht; subst ht; simp) _
  have oF : Off F T := off_back S SF (fun t ht => by simp at ht; subst ht; simp) _
  have bF : Blank (⟨F, hF⟩ : Fin (N + 1)) f' ∧ Blank (⟨F, hF⟩ : Fin (N + 1)) h' := ⟨blank_run P okP PF (bl _).1, blank_run P okP PF (bl _).2⟩
  rw [← den_pull (okM A hA), ← den_pull (okM F hF), pull, pull]
  clear_value T
  clear hT one
  induction T with
  | nil => simp [den]
  | cons t T ih =>
    have := ih (fun t ht => oA t (by simp [ht])) (fun t ht => oF t (by simp [ht]))
    obtain ⟨_, zA⟩ := oA t (by simp)
    obtain ⟨xF, zF⟩ := oF t (by simp)
    rw [List.map_cons, List.map_cons, den_cons, den_cons, List.filter_cons]
    cases ha : t.a
    · simp only [Bool.false_eq_true, if_false, this]
      have : pullMeet A t = pullMeet F t := by simp [pullMeet, ha, zA, zF]
      rw [this]; ring
    · simp only [if_true, List.map_cons, den_cons, this]
      have l : pullMeet A t = { t with x := t.x ^^^ 2 ^ A } := by simp [pullMeet, ha, zA]
      have r : tv f' h' (pullMeet F t) = 0 := by
        rw [tv, (val_blank bF.1 bF.2 ..).1 (by simp [pullMeet, ha, bits, xF]), mul_zero]
      rw [l, r]; ring
end

/-! ## From the four numbers to the tests -/

section
variable {P P' : Type} [Fintype P] [Fintype P']

/-- What a test of one of the four kinds makes of a signal map, summed over the final records. -/
def rd (a e : Bool) (K : P → Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) : ℝ := ∑ r, ∑ s, sg e s * (K r s i * K r (fl a s) j)

theorem rd_flip (K : P → Matrix (Fin 2) (Fin 2) ℝ) : rd true false K 1 0 = rd true false K 0 1 := by
  refine sum_congr rfl fun r _ => ?_
  have two : (1 : Fin 2) + 1 = 0 := rfl
  simp [sg, fl, Fin.sum_univ_two, two]; ring
theorem rd_sign (K : P → Matrix (Fin 2) (Fin 2) ℝ) : rd false true K 1 0 = rd false true K 0 1 := by
  refine sum_congr rfl fun r _ => ?_
  simp [sg, fl, Fin.sum_univ_two]; ring
theorem rd_det (K : P → Matrix (Fin 2) (Fin 2) ℝ) : rd true true K 0 0 = 0 ∧ rd true true K 1 1 = 0 ∧ rd true true K 0 1 = ∑ r, (K r).det ∧ rd true true K 1 0 = - ∑ r, (K r).det := by
  have two : (1 : Fin 2) + 1 = 0 := rfl
  rw [← sum_neg_distrib]
  refine ⟨sum_eq_zero fun r _ => ?_, sum_eq_zero fun r _ => ?_, sum_congr rfl fun r _ => ?_, sum_congr rfl fun r _ => ?_⟩ <;>
    simp [sg, fl, Fin.sum_univ_two, two, Matrix.det_fin_two] <;> ring

theorem odds_single (K : P → Matrix (Fin 2) (Fin 2) ℝ) (v w : Fin 2 → ℝ) :
    odds K (ReuseRule.single v w) = ∑ i, ∑ j, v i * v j * ((w 0 ^ 2 + w 1 ^ 2) / 2 * rd false false K i j + (w 0 ^ 2 - w 1 ^ 2) / 2 * rd false true K i j + w 0 * w 1 * rd true false K i j) := by
  have two : (1 : Fin 2) + 1 = 0 := rfl
  simp only [odds, rd, ReuseRule.single, Fin.sum_univ_two, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  simp [sg, fl, two]; ring

theorem alone_rd {K : P → Matrix (Fin 2) (Fin 2) ℝ} {K' : P' → Matrix (Fin 2) (Fin 2) ℝ} (e : ∀ i j, rd false false K i j = rd false false K' i j) :
    AgreeAlone K K' ↔ (∀ i j, rd true false K i j = rd true false K' i j) ∧ ∀ i j, rd false true K i j = rd false true K' i j := by
  constructor
  · intro h
    have g : ∀ v w : Fin 2 → ℝ, odds K (ReuseRule.single v w) = odds K' (ReuseRule.single v w) := h
    have s := rd_flip K; have s' := rd_flip K'; have t := rd_sign K; have t' := rd_sign K'
    simp only [odds_single, Fin.sum_univ_two, e] at g
    generalize rd false false K' = I at g
    generalize rd true false K = X at g s ⊢
    generalize rd true false K' = X' at g s' ⊢
    generalize rd false true K = Z at g t ⊢
    generalize rd false true K' = Z' at g t' ⊢
    have a1 := g ![1, 0] ![1, 0]
    have a2 := g ![0, 1] ![1, 0]
    have a3 := g ![1, 1] ![1, 0]
    have b1 := g ![1, 0] ![1, 1]
    have b2 := g ![0, 1] ![1, 1]
    have b3 := g ![1, 1] ![1, 1]
    simp only [cons_val_zero, cons_val_one] at a1 a2 a3 b1 b2 b3
    simp only [Fin.forall_fin_two]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · linear_combination b1
    · linear_combination (b3 - b1 - b2) / 2 - s / 2 + s' / 2
    · linear_combination (b3 - b1 - b2) / 2 + s / 2 - s' / 2
    · linear_combination b2
    · linear_combination 2 * a1
    · linear_combination a3 - a1 - a2 - t / 2 + t' / 2
    · linear_combination a3 - a1 - a2 + t / 2 - t' / 2
    · linear_combination 2 * a2
  · rintro ⟨a, b⟩ v w
    simp only [odds_single, e, a, b]

theorem jointly_rd {K : P → Matrix (Fin 2) (Fin 2) ℝ} {K' : P' → Matrix (Fin 2) (Fin 2) ℝ} :
    AgreeJointly K K' ↔ AgreeAlone K K' ∧ ∀ i j, rd true true K i j = rd true true K' i j := by
  have d : (∀ i j, rd true true K i j = rd true true K' i j) ↔ ∑ r, (K r).det = ∑ r, (K' r).det := by
    obtain ⟨a, b, c, d⟩ := rd_det K
    obtain ⟨a', b', c', d'⟩ := rd_det K'
    constructor
    · intro h; rw [← c, ← c', h]
    · intro h i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, a, b, c, d, a', b', c', d', h]
  rw [d]
  exact ⟨fun h => ⟨alone_of_jointly h, (jointly_iff (alone_of_jointly h)).1 h⟩, fun h => (jointly_iff h.1).2 h.2⟩
end

theorem den_one {N : ℕ} (a e : Bool) (L : List (Step (Fin (N + 1)))) (i j : Fin 2) :
    den [⟨a, e, 0, 0, 1⟩] (run L (start i)) (run L (start j)) = rd a e (sent L) i j := by
  simp only [den, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, tv, val, rd, sent, sum_comm (s := (univ : Finset (Fin 2)))]
  simp [bits, sg, fl]

/-! ## The numbers of the program -/

theorem coef_cons (N : ℕ) (t : Term) (T : Table) (a e : Bool) :
    coef N (t :: T) a e = (if t.a = a ∧ t.e = e ∧ bits (N + 1) t.x = fun _ => false then t.c else 0) + coef N T a e := by
  have b : ((List.range (N + 1)).all fun j => !t.x.testBit j) = true ↔ bits (N + 1) t.x = fun _ => false := by
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', funext_iff, bits]
    exact ⟨fun h j => h j j.2, fun h j hj => h ⟨j, hj⟩⟩
  simp only [coef, List.filter_cons, Bool.and_eq_true, beq_iff_eq, b, and_assoc]
  split_ifs <;> simp

theorem den_start (N : ℕ) (T : Table) (i j : Fin 2) :
    den (M := N + 1) T (start i) (start j) = if i = j then (coef N T false false : ℝ) + sg true i * coef N T false true else coef N T true false + sg true i * coef N T true true := by
  induction T with
  | nil => simp [den, coef]
  | cons t T ih =>
    rw [den_cons, ih, tv, val_start]
    simp only [coef_cons]
    by_cases b : bits (N + 1) t.x = fun _ => false
    · simp only [b, and_true]
      cases t.a <;> cases t.e <;> fin_cases i <;> fin_cases j <;> simp [fl, sg] <;> ring
    · simp [b]

theorem four_zero (N : ℕ) (T : Table) : (four N T).zero = true ↔ ∀ i j, den (M := N + 1) T (start i) (start j) = 0 := by
  simp only [den_start, four, Four.zero, Bool.and_eq_true, beq_iff_eq, and_assoc]
  constructor
  · rintro ⟨a, b, c, d⟩ i j; simp [a, b, c, d]
  · intro h
    have a := h 0 0
    have b := h 1 1
    have c := h 0 1
    have d := h 1 0
    simp [sg] at a b c d
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rify <;> linarith

/-! ## Sizes -/

/-- The same step with the size of the turn divided out. -/
noncomputable def unit (N : ℕ) : Gate → Step (Fin (N + 1))
  | .turn p q => .turn (p / √(p ^ 2 + q ^ 2)) (q / √(p ^ 2 + q ^ 2))
  | .meet i => .meet (Fin.ofNat (N + 1) i)
  | .spin i p q => .spin (Fin.ofNat (N + 1) i) (p / √(p ^ 2 + q ^ 2)) (q / √(p ^ 2 + q ^ 2))

noncomputable def factor : List Gate → ℝ
  | [] => 1
  | .turn p q :: L => (√((p : ℝ) ^ 2 + (q : ℝ) ^ 2))⁻¹ * factor L
  | .spin _ p q :: L => (√((p : ℝ) ^ 2 + (q : ℝ) ^ 2))⁻¹ * factor L
  | .meet _ :: L => factor L

theorem run_unit {N : ℕ} (L : List Gate) : ∀ (k : ℝ) (f : State (Fin (N + 1))) (s : Fin 2) (r : Fin (N + 1) → Fin 2),
    run (L.map (unit N)) (fun s r => k * f s r) s r = k * factor L * run (L.map (raw N)) f s r := by
  induction L with
  | nil => intro k f s r; simp [run, factor]
  | cons g L ih =>
    intro k f s r
    rw [List.map_cons, List.map_cons, run, run]
    have one : ∃ m : ℝ, factor (g :: L) = m * factor L ∧ act (unit N g) (fun s r => k * f s r) = fun s r => (k * m) * act (raw N g) f s r := by
      cases g with
      | turn p q =>
        refine ⟨_, rfl, ?_⟩
        funext s r
        fin_cases s <;> simp [unit, raw, act, turnBy, Fin.sum_univ_two, div_eq_mul_inv] <;> ring
      | meet i => exact ⟨1, by rw [one_mul]; rfl, by funext s r; simp [unit, raw, act]⟩
      | spin i p q =>
        refine ⟨_, rfl, ?_⟩
        funext s r
        simp only [unit, raw, act, Fin.sum_univ_two]
        generalize r (Fin.ofNat (N + 1) i) = v
        fin_cases v <;> simp [turnBy, div_eq_mul_inv] <;> ring
    obtain ⟨m, e, h⟩ := one
    rw [h, ih, e]; ring

theorem sent_unit {N : ℕ} (L : List Gate) (r : Fin (N + 1) → Fin 2) (s a : Fin 2) : sent (L.map (unit N)) r s a = factor L * sent (L.map (raw N)) r s a := by
  have := run_unit L 1 (start a) s r
  simpa [sent] using this

theorem factor_weight {N : ℕ} (L : List Gate) (h : ∀ g ∈ L, g.fine N = true) : factor L ^ 2 * (weight L : ℝ) = 1 := by
  have pos : ∀ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) → (√((p : ℝ) ^ 2 + (q : ℝ) ^ 2))⁻¹ ^ 2 * ((p : ℝ) * p + q * q) = 1 := fun p q h => by
    have : (0 : ℝ) < (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := by
      rcases h with h | h <;> have : ((_ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 h <;> positivity
    rw [inv_pow, Real.sq_sqrt this.le, ← sq, ← sq, inv_mul_cancel₀ this.ne']
  induction L with
  | nil => simp [factor, weight]
  | cons g L ih =>
    have i := ih fun g hg => h g (by simp [hg])
    have hg := h g (by simp)
    cases g with
    | turn p q =>
      simp [Gate.fine] at hg
      have := pos p q (by tauto)
      simp only [factor, weight]; push_cast
      linear_combination ((√((p : ℝ) ^ 2 + (q : ℝ) ^ 2))⁻¹ ^ 2 * ((p : ℝ) * p + q * q)) * i + this
    | meet _ => exact i
    | spin _ p q =>
      simp [Gate.fine] at hg
      have := pos p q (by tauto)
      simp only [factor, weight]; push_cast
      linear_combination ((√((p : ℝ) ^ 2 + (q : ℝ) ^ 2))⁻¹ ^ 2 * ((p : ℝ) * p + q * q)) * i + this

theorem factor_meet (P S : List Gate) (i k : ℕ) : factor (P ++ .meet i :: S) = factor (P ++ .meet k :: S) := by
  induction P with
  | nil => rfl
  | cons g P ih => cases g <;> simp only [List.cons_append, factor, ih]
theorem weight_meet (P S : List Gate) (i : ℕ) : weight (P ++ .meet i :: S) = weight (P ++ S) := by
  induction P with
  | nil => rfl
  | cons g P ih => cases g <;> simp only [List.cons_append, weight, ih]

theorem rd_unit {N : ℕ} (L : List Gate) (a e : Bool) (i j : Fin 2) : rd a e (sent (L.map (unit N))) i j = factor L ^ 2 * rd a e (sent (L.map (raw N))) i j := by
  simp only [rd, sent_unit, mul_sum]
  exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring

/-- The sum of both squares only grows by the sizes, whatever the records are. -/
theorem rd_nothing {N : ℕ} (L : List Gate) (i j : Fin 2) : rd false false (sent (L.map (raw N))) i j = weight L * if i = j then 1 else 0 := by
  have step : ∀ (L : List Gate) (f h : State (Fin (N + 1))), val false false (fun _ => false) (fun _ => false) (run (L.map (raw N)) f) (run (L.map (raw N)) h) =
      weight L * val false false (fun _ => false) (fun _ => false) f h := by
    intro L
    induction L with
    | nil => intro f h; simp [run, weight]
    | cons g L ih =>
      intro f h
      rw [List.map_cons, run, run, ih]
      cases g with
      | turn p q => simp only [raw, val_turn, weight, if_true]; push_cast; ring
      | meet k => simp [raw, val_meet, weight]
      | spin k p q => simp only [raw, val_spin, weight, if_true]; push_cast; ring
  rw [← den_one]
  have b : bits (N + 1) 0 = fun _ => false := by funext j; simp [bits]
  simp only [den, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, tv, b, step, val_start]
  simp [fl, sg]

/-! ## The program is right -/

/-- The circuit that was read, with record `0` used again, and with a fresh record at its last meeting. -/
noncomputable def Ready.reused (r : Ready) : List (Step (Fin (r.N + 1))) := (r.P ++ .meet 0 :: r.S).map (unit r.N)
noncomputable def Ready.fresh (r : Ready) : List (Step (Fin (r.N + 1))) := (r.P ++ .meet r.N :: r.S).map (unit r.N)

theorem cut_spec {A : ℕ} {L P S : List Gate} (h : cut A L = some (P, S)) : L = P ++ .meet A :: S := by
  induction L generalizing P S with
  | nil => simp [cut] at h
  | cons g L ih =>
    rw [cut] at h
    cases e : cut A L with
    | some x =>
      obtain ⟨P', S'⟩ := x
      rw [e] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [ih e]; rfl
    | none =>
      rw [e] at h; dsimp only at h
      split_ifs at h with c
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [c]; rfl

/-- **What is read is the circuit**, cut at the last step of record `0`. No turn is `(0, 0)`, and the fresh record has no other step. -/
theorem ready_spec {c : Case} {r : Ready} (h : ready c = some r) :
    steps c.meetings c.signal c.spins = some (r.P ++ .meet 0 :: r.S) ∧ (∀ g ∈ r.P, g.fine r.N = true) ∧ (∀ g ∈ r.S, g.fine r.N = true) ∧ ∀ g ∈ r.S, g.record ≠ some 0 := by
  unfold ready at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨L, hL, ⟨P, S⟩, hc, h⟩ := h
  dsimp only at h
  split_ifs at h with k
  simp only [Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, and_assoc] at k
  exact ⟨by rw [hL, cut_spec hc], k.1, k.2.1, k.2.2⟩

theorem fine_lt {N : ℕ} {g : Gate} (h : g.fine N = true) {i : ℕ} (e : g.record = some i) : i < N := by
  cases g <;> simp_all [Gate.fine, Gate.record]

/-- **Each number of the report is a difference of the two circuits**, with the sizes divided out. -/
theorem report_rd {c : Case} {r : Ready} (h : ready c = some r) (a e : Bool) (i j : Fin 2) :
    rd a e (sent r.reused) i j - rd a e (sent r.fresh) i j = den (M := r.N + 1) (change r.P 0 r.S a e) (start i) (start j) / weight (r.P ++ r.S) := by
  obtain ⟨_, hP, hS, h0⟩ := ready_spec h
  have bl : ∀ (k : Fin (r.N + 1)) (x : Fin 2), Blank k (start x) := fun k x s r hr => if_neg fun e => hr (by rw [e.2]; rfl)
  have w := factor_weight (r.P ++ r.S) fun g hg => (List.mem_append.1 hg).elim (hP g) (hS g)
  have f : ∀ k, factor (r.P ++ .meet k :: r.S) = factor (r.P ++ r.S) := fun k => by
    generalize r.P = P
    induction P with
    | nil => rfl
    | cons g P ih => cases g <;> simp only [List.cons_append, factor, ih]
  rw [Ready.reused, Ready.fresh, rd_unit, rd_unit, f, f, ← mul_sub, ← den_one, ← den_one,
    ← den_change (Nat.succ_pos _) (Nat.lt_succ_self _) (fun g hg i e => (fine_lt (hP g hg) e).trans (Nat.lt_succ_self _)) (fun g hg i e => (fine_lt (hS g hg) e).trans (Nat.lt_succ_self _))
      (fun g hg e => (fine_lt (hP g hg) e).ne rfl) h0 (fun g hg e => (fine_lt (hS g hg) e).ne rfl) a e fun k => ⟨bl k i, bl k j⟩]
  have : (weight (r.P ++ r.S) : ℝ) ≠ 0 := fun z => by rw [z, mul_zero] at w; exact zero_ne_one w
  rw [eq_div_iff this]; linear_combination den (change r.P 0 r.S a e) (start i) (start j) * w

theorem weight_ne {c : Case} {r : Ready} (h : ready c = some r) : (weight (r.P ++ r.S) : ℝ) ≠ 0 := fun z => by
  obtain ⟨_, hP, hS, _⟩ := ready_spec h
  have w := factor_weight (r.P ++ r.S) fun g hg => (List.mem_append.1 hg).elim (hP g) (hS g)
  rw [z, mul_zero] at w; exact zero_ne_one w

theorem nothing_eq {c : Case} {r : Ready} (h : ready c = some r) (i j : Fin 2) : rd false false (sent r.reused) i j = rd false false (sent r.fresh) i j := by
  rw [Ready.reused, Ready.fresh, rd_unit, rd_unit, rd_nothing, rd_nothing, weight_meet, weight_meet, factor_meet _ _ 0 r.N]

theorem zero_iff {c : Case} {r : Ready} (h : ready c = some r) (a e : Bool) :
    (four r.N (change r.P 0 r.S a e)).zero = true ↔ ∀ i j, rd a e (sent r.reused) i j = rd a e (sent r.fresh) i j := by
  rw [four_zero]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have g := report_rd h a e i j
  constructor
  · intro z; rw [z, zero_div] at g; exact sub_eq_zero.1 g
  · intro z; rw [sub_eq_zero.2 z] at g; exact (div_eq_zero_iff.1 g.symm).resolve_right (weight_ne h)

theorem alone_report {c : Case} {r : Ready} (h : ready c = some r) :
    AgreeAlone (sent r.reused) (sent r.fresh) ↔ (report r.N r.P 0 r.S).flipped.zero = true ∧ (report r.N r.P 0 r.S).signed.zero = true := by
  rw [alone_rd (nothing_eq h), report, zero_iff h, zero_iff h]

theorem jointly_report {c : Case} {r : Ready} (h : ready c = some r) :
    AgreeJointly (sent r.reused) (sent r.fresh) ↔ AgreeAlone (sent r.reused) (sent r.fresh) ∧ (report r.N r.P 0 r.S).both.zero = true := by
  rw [jointly_rd, report, zero_iff h]

/-- **The program says `RETIRE` exactly when no test can tell the two circuits apart**, also with a reference. -/
theorem retire_right {c : Case} {r : Ready} (h : ready c = some r) : classify c = some .retire ↔ AgreeJointly (sent r.reused) (sent r.fresh) := by
  rw [jointly_report h, alone_report h, classify, h, Option.map_some, Report.verdict]
  split_ifs <;> simp_all

/-- **It says `KEEP_LOCAL` exactly when a test of the signal alone can.** -/
theorem local_right {c : Case} {r : Ready} (h : ready c = some r) : classify c = some .keepLocal ↔ ¬ AgreeAlone (sent r.reused) (sent r.fresh) := by
  rw [alone_report h, classify, h, Option.map_some, Report.verdict]
  split_ifs <;> simp_all

/-- **It says `KEEP_JOINT` exactly when only a test with a reference can.** -/
theorem joint_right {c : Case} {r : Ready} (h : ready c = some r) :
    classify c = some .keepJoint ↔ AgreeAlone (sent r.reused) (sent r.fresh) ∧ ¬ AgreeJointly (sent r.reused) (sent r.fresh) := by
  rw [jointly_report h, alone_report h, classify, h, Option.map_some, Report.verdict]
  split_ifs <;> simp_all

/-- No answer without a circuit that was read. -/
theorem answered {c : Case} {v : Verdict} (h : classify c = some v) : ∃ r, ready c = some r := by
  unfold classify at h
  cases e : ready c with
  | none => rw [e] at h; simp at h
  | some r => exact ⟨r, rfl⟩

/-! ## The reported gaps are right -/

/-- The input, not divided by its size. -/
def Input.vec : Input → Fin 2 → ℝ
  | .zero => ![1, 0]
  | .one => ![0, 1]
  | .plus => ![1, 1]
  | .minus => ![1, -1]
def Input.size : Input → ℝ
  | .zero => 1
  | .one => 1
  | .plus => 2
  | .minus => 2

/-- The chance of the outcome `0`, with A used again minus with a fresh record. -/
theorem gap_signed {c : Case} {r : Ready} (h : ready c = some r) (v : Input) :
    (odds (sent r.reused) (ReuseRule.single v.vec ![1, 0]) - odds (sent r.fresh) (ReuseRule.single v.vec ![1, 0])) / v.size = (report r.N r.P 0 r.S).signed.at v / (2 * weight (r.P ++ r.S)) := by
  have g := fun i j => report_rd h false true i j
  have w := weight_ne h
  have g00 := g 0 0; have g01 := g 0 1; have g10 := g 1 0; have g11 := g 1 1
  rw [den_start, eq_div_iff w] at g00 g01 g10 g11
  simp only [odds_single, nothing_eq h, Fin.sum_univ_two, report, four]
  simp [sg] at g00 g01 g10 g11
  cases v <;> simp [Input.vec, Input.size, Four.at] <;> field_simp <;> linarith

/-- The same for the outcome `+`. -/
theorem gap_flipped {c : Case} {r : Ready} (h : ready c = some r) (v : Input) :
    (odds (sent r.reused) (ReuseRule.single v.vec ![1, 1]) - odds (sent r.fresh) (ReuseRule.single v.vec ![1, 1])) / (2 * v.size) = (report r.N r.P 0 r.S).flipped.at v / (2 * weight (r.P ++ r.S)) := by
  have g := fun i j => report_rd h true false i j
  have w := weight_ne h
  have g00 := g 0 0; have g01 := g 0 1; have g10 := g 1 0; have g11 := g 1 1
  rw [den_start, eq_div_iff w] at g00 g01 g10 g11
  simp only [odds_single, nothing_eq h, Fin.sum_univ_two, report, four]
  simp [sg] at g00 g01 g10 g11
  cases v <;> simp [Input.vec, Input.size, Four.at] <;> field_simp <;> linarith

/-- The chance of "the same or the opposite", for a signal that went in paired with a reference. -/
noncomputable def sameOrOpposite {P : Type} [Fintype P] (K : P → Matrix (Fin 2) (Fin 2) ℝ) : ℝ := (∑ r, ((K r 0 0 + K r 1 1) ^ 2 + (K r 0 1 - K r 1 0) ^ 2)) / 4

theorem gap_both {c : Case} {r : Ready} (h : ready c = some r) :
    sameOrOpposite (sent r.reused) - sameOrOpposite (sent r.fresh) = (report r.N r.P 0 r.S).both.j / (2 * weight (r.P ++ r.S)) := by
  have e : ∀ K : (Fin (r.N + 1) → Fin 2) → Matrix (Fin 2) (Fin 2) ℝ, sameOrOpposite K = (rd false false K 0 0 + rd false false K 1 1 + 2 * ∑ r, (K r).det) / 4 := fun K => by
    rw [sameOrOpposite]
    simp only [rd, mul_sum, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    simp [sg, fl, Fin.sum_univ_two, Matrix.det_fin_two]; ring
  have w := weight_ne h
  have g01 := report_rd h true true 0 1
  have g10 := report_rd h true true 1 0
  rw [den_start, eq_div_iff w] at g01 g10
  rw [(rd_det _).2.2.1, (rd_det _).2.2.1] at g01
  rw [(rd_det _).2.2.2, (rd_det _).2.2.2] at g10
  rw [e, e, nothing_eq h, nothing_eq h]
  simp only [report, four]
  simp [sg] at g01 g10
  field_simp; linarith

end Distinctions.Retire
