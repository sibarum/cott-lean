import Distinctions.Polarizers

/-!
# Where a filter keeps what it takes

`Polarizers.lean` assumes that a filter realigns the light whatever came before, and that the odds of filters in a row multiply. Here both are derived. The filter is one of the
things in the world: it has a record with two answers, *passed* and *stopped*, and meeting it is a step that can be undone.

The state is a table: a pair for the light beside each answer of the record. Assumed about the step:

* it is linear;
* light that is already aligned with the filter, or with its opposite, stays as it is;
* the record comes to differ between those two.

Then there is one such step (`forced`), and:

* **It is its own undoing** (`step_twice`), and keeps the sum of squares (`step_whole`). So nothing is lost.
* **Beside *passed* the light is aligned with the filter, whatever it was** (`realigned`). What it was is in the two parts together (`nothing_lost`).
* **The odds multiply** (`share_is_through`): the squared rule used **once**, on the whole table behind all the filters, gives what `through` gets filter by filter.
* **It is the record that does it** (`record_does_it`). If the filter's record does not come to differ, a later filter finds the light as if this one were not there (`no_record`).

Not explained: that one of the answers occurs, and the squared rule itself.
-/

namespace Distinctions.Filter

open Real Distinctions.Joining Distinctions.Chains Distinctions.Polarizers

/-- How far `v` goes along `u`. -/
def dot (u v : Fin 2 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1

/-- The sum of squares. -/
def sq (v : Fin 2 → ℝ) : ℝ := v 0 ^ 2 + v 1 ^ 2

/-- The part of `v` along `u`. -/
def along (u v : Fin 2 → ℝ) : Fin 2 → ℝ := dot u v • u

theorem sq_opp (u : Fin 2 → ℝ) : sq (opp u) = sq u := by simp [sq, opp]; ring

theorem parts {u : Fin 2 → ℝ} (h : sq u = 1) (v : Fin 2 → ℝ) : along u v + along (opp u) v = v := by
  unfold sq at h
  ext i; fin_cases i <;> simp [along, dot, opp]
  · linear_combination v 0 * h
  · linear_combination v 1 * h

theorem sq_along {u : Fin 2 → ℝ} (h : sq u = 1) (v : Fin 2 → ℝ) : sq (along u v) = dot u v ^ 2 := by
  unfold sq at h
  simp only [sq, along, Pi.smul_apply, smul_eq_mul]
  linear_combination dot u v ^ 2 * h

theorem sq_parts {u : Fin 2 → ℝ} (h : sq u = 1) (v : Fin 2 → ℝ) : dot u v ^ 2 + dot (opp u) v ^ 2 = sq v := by
  unfold sq at h
  simp only [dot, opp, sq, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * h

/-! ## One filter, as a step that can be undone -/

/-- The light beside each answer of the record: `0` is *passed*, `1` is *stopped*. -/
abbrev Both := Fin 2 → Fin 2 → ℝ

/-- Before they meet, the record says *passed*. -/
def before (v : Fin 2 → ℝ) : Both := ![v, 0]

/-- The filter at `u`: the part along `u` leaves the record alone, the part along the opposite flips it. -/
def step (u : Fin 2 → ℝ) (M : Both) : Both := ![along u (M 0) + along (opp u) (M 1), along u (M 1) + along (opp u) (M 0)]

/-- **Doing it twice undoes it.** -/
theorem step_twice {u : Fin 2 → ℝ} (h : sq u = 1) (M : Both) : step u (step u M) = M := by
  unfold sq at h
  have e0 : ∀ N, step u N 0 = along u (N 0) + along (opp u) (N 1) := fun _ => rfl
  have e1 : ∀ N, step u N 1 = along u (N 1) + along (opp u) (N 0) := fun _ => rfl
  have key : ∀ r i, step u (step u M) r i = M r i := by
    simp only [Fin.forall_fin_two, e0, e1, along, dot, opp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · linear_combination M 0 0 * (u 0 ^ 2 + u 1 ^ 2 + 1) * h
    · linear_combination M 0 1 * (u 0 ^ 2 + u 1 ^ 2 + 1) * h
    · linear_combination M 1 0 * (u 0 ^ 2 + u 1 ^ 2 + 1) * h
    · linear_combination M 1 1 * (u 0 ^ 2 + u 1 ^ 2 + 1) * h
  exact funext fun r => funext (key r)

/-- The sum of squares over both answers stays. -/
theorem step_whole {u : Fin 2 → ℝ} (h : sq u = 1) (M : Both) : sq (step u M 0) + sq (step u M 1) = sq (M 0) + sq (M 1) := by
  unfold sq at h
  simp only [step, along, dot, opp, sq, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2 + 1) * h

/-- **Beside *passed* the light is aligned with the filter, whatever it was before.** -/
theorem realigned (u v : Fin 2 → ℝ) : step u (before v) 0 = dot u v • u := by
  ext i; simp [step, before, along, dot]

theorem stopped (u v : Fin 2 → ℝ) : step u (before v) 1 = dot (opp u) v • opp u := by
  ext i; simp [step, before, along, dot]

/-- **What it was is still there**, in the two parts together. -/
theorem nothing_lost {u : Fin 2 → ℝ} (h : sq u = 1) (v : Fin 2 → ℝ) : step u (before v) 0 + step u (before v) 1 = v := by
  rw [realigned, stopped]; exact parts h v

/-- **There is no other such step.** -/
theorem forced {u : Fin 2 → ℝ} (h : sq u = 1) (E : (Fin 2 → ℝ) →ₗ[ℝ] Both) (pass : E u = ![u, 0]) (stop : E (opp u) = ![0, opp u]) (v : Fin 2 → ℝ) :
    E v = step u (before v) := by
  conv_lhs => rw [← parts h v, map_add, along, along, map_smul, map_smul, pass, stop]
  ext r i
  fin_cases r <;> simp [step, before, along, dot]

/-! ## It is the record that does it -/

/-- A step that leaves aligned light as it is, with the record at `a` for light along `u` and at `b` for light along the opposite. -/
def marks (u a b v : Fin 2 → ℝ) : Both := fun r => (a r * dot u v) • u + (b r * dot (opp u) v) • opp u

/-- How often a later filter at `w` lets the light through, whatever the record says. -/
def later (w : Fin 2 → ℝ) (M : Both) : ℝ := dot w (M 0) ^ 2 + dot w (M 1) ^ 2

theorem marks_step (u v : Fin 2 → ℝ) : marks u ![1, 0] ![0, 1] v = step u (before v) := by
  ext r i; fin_cases r <;> simp [marks, step, before, along, dot]

/-- **How far the two routes still act together is how alike the two records are.** -/
theorem record_does_it {a b : Fin 2 → ℝ} (ha : sq a = 1) (hb : sq b = 1) (u v w : Fin 2 → ℝ) :
    later w (marks u a b v) = (dot w u * dot u v) ^ 2 + (dot w (opp u) * dot (opp u) v) ^ 2 +
      2 * dot a b * (dot w u * dot u v) * (dot w (opp u) * dot (opp u) v) := by
  have e : ∀ r, dot w (marks u a b v r) = a r * (dot w u * dot u v) + b r * (dot w (opp u) * dot (opp u) v) := fun r => by
    simp only [marks, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  unfold sq at ha hb
  rw [later, e, e, show dot a b = a 0 * b 0 + a 1 * b 1 from rfl]
  linear_combination (dot w u * dot u v) ^ 2 * ha + (dot w (opp u) * dot (opp u) v) ^ 2 * hb

/-- If the record does not come to differ, it is as if the filter were not there. -/
theorem no_record {a u : Fin 2 → ℝ} (ha : sq a = 1) (h : sq u = 1) (v w : Fin 2 → ℝ) : later w (marks u a a v) = dot w v ^ 2 := by
  have aa : dot a a = 1 := by unfold sq at ha; unfold dot; linear_combination ha
  have e : dot w u * dot u v + dot w (opp u) * dot (opp u) v = dot w v := by
    conv_rhs => rw [← parts h v]
    simp only [dot, along, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [record_does_it ha ha, aa, ← e]; ring

/-! ## Filters in a row -/

theorem sq_filter (x : ℝ) : sq (filter x) = 1 := by simp [sq, filter]

theorem dot_filter (x y : ℝ) : dot (filter y) (filter x) = cos (y - x) := by simp [dot, filter, cos_sub]

/-- The light beside *passed* on every record, for filters each with a record of its own. -/
def passed : List (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ
  | [], v => v
  | u :: l, v => passed l (step u (before v) 0)

/-- The sum of squares over every combination of answers. -/
def whole : List (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ
  | [], v => sq v
  | u :: l, v => whole l (step u (before v) 0) + whole l (step u (before v) 1)

theorem whole_kept : ∀ (l : List (Fin 2 → ℝ)), (∀ u ∈ l, sq u = 1) → ∀ v, whole l v = sq v
  | [], _, _ => rfl
  | u :: l, h, v => by
    have hu := h u List.mem_cons_self
    have hl := whole_kept l fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [whole, hl, hl, step_whole hu]
    simp [before, sq]

theorem passed_smul : ∀ (l : List (Fin 2 → ℝ)) (c : ℝ) (v : Fin 2 → ℝ), sq (passed l (c • v)) = c ^ 2 * sq (passed l v)
  | [], c, v => by simp [passed, sq]; ring
  | u :: l, c, v => by
    rw [passed, passed, realigned, realigned, show dot u (c • v) = c * dot u v by simp [dot]; ring, passed_smul l, passed_smul l]; ring

/-- The filters of `Polarizers.lean`, in steps of 30°. -/
noncomputable def hand (n : ℕ) : Fin 2 → ℝ := filter (n * (π / 6))

/-- **The odds of filters in a row multiply**: the squared rule, used once on the whole table, gives what `through` gets filter by filter. -/
theorem share_is_through {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ} (O : Odds D A) (H : Asks D A) :
    ∀ (l : List ℕ) (m : ℕ), sq (passed (l.map hand) (hand m)) / whole (l.map hand) (hand m) = through D m l := by
  have key : ∀ (l : List ℕ) (m : ℕ), sq (passed (l.map hand) (hand m)) = through D m l := by
    intro l
    induction l with
    | nil => intro m; simp [passed, through, hand, sq_filter]
    | cons n l ih =>
      intro m
      rw [List.map_cons, passed, realigned, passed_smul, ih, through, passes_eq O H, hand, hand, dot_filter]
  intro l m
  rw [key, whole_kept _ (fun u hu => by obtain ⟨n, _, rfl⟩ := List.mem_map.1 hu; exact sq_filter _), hand, sq_filter, div_one]

/-- Three turns of 30°, with one use of the rule: 27 of 64. -/
theorem three : sq (passed ([1, 2, 3].map hand) (hand 0)) / whole ([1, 2, 3].map hand) (hand 0) = 27 / 64 := by
  rw [share_is_through born_odds born_asks, met, three_turns]; norm_num

/-- A device at 30° that stops nothing and only records: behind a filter at 90° there is then 3/8 of the light. -/
theorem only_recording : later (hand 3) (step (hand 1) (before (hand 0))) = 3 / 8 := by
  rw [later, realigned, stopped]
  simp [dot, opp, hand, filter, show (3 : ℝ) * (π / 6) = π / 2 by ring]
  have a : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  linear_combination a / 8

/-- Undone, it leaves nothing there again. -/
theorem undone : later (hand 3) (step (hand 1) (step (hand 1) (before (hand 0)))) = 0 := by
  rw [step_twice (u := hand 1) (sq_filter _)]
  simp [later, before, dot, hand, filter, show (3 : ℝ) * (π / 6) = π / 2 by ring]

end Distinctions.Filter
