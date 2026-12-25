import Distinctions.Links
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.ZMod.Basic

/-!
# Counting full turns by signs

Follow directions round a loop, each step going the short way, and note each time the starting direction is passed. That is done with sign
tests alone. This is `Loops` in `cott-ledger`, and `Spiral.lean` has it for eighth turns. Here the steps are any directions.

* **The count belongs to the loop**: it is the same from every starting direction (`turns_anywhere`), and in every order of the steps
  (`turns_perm`). Going back undoes it (`count_back`).
* **Directions with a count can be given to every node exactly when every loop comes back with no turns** (`sheets_iff`), or with a multiple
  of `k` of them if the count is only kept up to `k`. With one sheet only directions matter. With two a label is a choice of square
  root, and with `0` the count is kept in full.

No statement about counting mentions an angle. The proofs do: angles are how the count is checked (`turns_swing`). Directions are points
of the circle here, and any pair that comes round has the same signs (`unit_signs`).
-/

namespace Distinctions.Turns

open Complex Real

/-! ## The count -/

/-- Which side of `x` the direction `y` lies on. -/
def ahead (x y : ℂ) : ℝ := x.re * y.im - x.im * y.re

/-- Exactly half a turn, which has no short way. -/
def Half (s : ℂ) : Prop := s.re < 0 ∧ s.im = 0

/-- In the first half turn from the start, the start included. -/
def First (x : ℂ) : Prop := 0 < x.im ∨ x.im = 0 ∧ 0 < x.re

open Classical in
/-- How often the step `s` from `x` passes the start. Half a turn goes the way it is told to, and any other step goes the short way. -/
noncomputable def count (x s : ℂ) (way : Bool) : ℤ :=
  if Half s then (if way then (if First x then 0 else 1) else if First x then -1 else 0)
  else if x.im < 0 ∧ 0 ≤ (x * s).im ∧ 0 < ahead x (x * s) then 1
  else if 0 ≤ x.im ∧ (x * s).im < 0 ∧ ahead x (x * s) < 0 then -1 else 0

theorem neg_right {a b : ℝ} (hb : 0 < b) : a * b < 0 ↔ a < 0 :=
  ⟨fun h => by by_contra h'; nlinarith, fun h => mul_neg_of_neg_of_pos h hb⟩

/-- **Any pair that comes round has the same signs.** For a direction `q + p * u`, with the unit `u` above the line, the sign of `p` and the sign of
`q * p' - p * q'` are all the count looks at. -/
theorem unit_signs {u : ℂ} (hu : 0 < u.im) (q p q' p' : ℝ) :
    ((q + p * u : ℂ).im < 0 ↔ p < 0) ∧ (0 < ahead (q + p * u) (q' + p' * u) ↔ 0 < q * p' - p * q') ∧
      (ahead (q + p * u) (q' + p' * u) < 0 ↔ q * p' - p * q' < 0) := by
  have e : ahead (q + p * u) (q' + p' * u) = (q * p' - p * q') * u.im := by simp [ahead]; ring
  have i : (q + p * u : ℂ).im = p * u.im := by simp
  rw [e, i]
  exact ⟨neg_right hu, mul_pos_iff_of_pos_right hu, neg_right hu⟩

/-! ## Checking it with angles -/

/-- How far round from the start. -/
noncomputable def lap (x : ℂ) : ℝ := if x.im < 0 then arg x + 2 * π else arg x

/-- How far a step turns, and which way. -/
noncomputable def swing (s : ℂ) (way : Bool) : ℝ := if arg s = π then (if way then π else -π) else arg s

theorem lap_nonneg (x : ℂ) : 0 ≤ lap x := by
  unfold lap
  split_ifs with h
  · linarith [neg_pi_lt_arg x, pi_pos]
  · exact arg_nonneg_iff.2 (not_lt.1 h)

theorem lap_lt (x : ℂ) : lap x < 2 * π := by
  unfold lap
  split_ifs with h
  · linarith [arg_neg_iff.2 h]
  · linarith [arg_le_pi x, pi_pos]

theorem lap_gt_iff (x : ℂ) : π < lap x ↔ x.im < 0 := by
  unfold lap
  split_ifs with h
  · simp only [h, iff_true]; linarith [neg_pi_lt_arg x]
  · simp only [h, iff_false, not_lt]; exact arg_le_pi x

theorem half_iff (s : ℂ) : Half s ↔ arg s = π := arg_eq_pi_iff.symm

theorem first_iff {x : ℂ} (hx : x ≠ 0) : First x ↔ lap x < π := by
  unfold First lap
  split_ifs with h
  · constructor
    · rintro (h' | ⟨h', _⟩) <;> linarith
    · intro h'; linarith [neg_pi_lt_arg x]
  · rw [show arg x < π ↔ arg x ≠ π from ⟨ne_of_lt, lt_of_le_of_ne (arg_le_pi x)⟩, Ne, arg_eq_pi_iff]
    rcases (not_lt.1 h).lt_or_eq with h0 | h0
    · simp [h0, h0.ne']
    · have : x.re ≠ 0 := fun hr => hx (Complex.ext hr h0.symm)
      simp only [← h0, lt_self_iff_false, false_or, true_and, and_true, not_lt]
      exact ⟨le_of_lt, fun h' => lt_of_le_of_ne h' this.symm⟩

/-- The angles agree but for whole turns. -/
theorem lap_mul {x s : ℂ} (hx : x ≠ 0) (hs : s ≠ 0) (way : Bool) : ∃ k : ℤ, lap x + swing s way - lap (x * s) = 2 * π * k := by
  have h := (Real.Angle.angle_eq_iff_two_pi_dvd_sub (ψ := arg x + arg s) (θ := arg (x * s))).1
    (by rw [arg_mul_coe_angle hx hs, Real.Angle.coe_add])
  obtain ⟨k, hk⟩ := h
  have l : ∀ z : ℂ, ∃ j : ℤ, lap z = arg z + 2 * π * j := fun z => by
    unfold lap; split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  have w : ∃ j : ℤ, swing s way = arg s + 2 * π * j := by
    unfold swing
    split_ifs with h1 h2
    · exact ⟨0, by simp [h1]⟩
    · exact ⟨-1, by rw [h1]; push_cast; ring⟩
    · exact ⟨0, by simp⟩
  obtain ⟨a, ha⟩ := l x
  obtain ⟨b, hb⟩ := l (x * s)
  obtain ⟨c, hc⟩ := w
  exact ⟨a + c - b - k, by rw [ha, hb, hc]; push_cast; linear_combination -hk⟩

theorem whole_le {k c : ℤ} (h : 2 * π * k < 2 * π * (c + 1)) : k ≤ c := by
  have : (k : ℝ) < c + 1 := lt_of_mul_lt_mul_left h (by positivity)
  exact Int.lt_add_one_iff.1 (by exact_mod_cast this)

/-- **The sign tests count full turns.** -/
theorem count_swing {x s : ℂ} (hx : x ≠ 0) (hs : s ≠ 0) (way : Bool) :
    2 * π * count x s way = lap x + swing s way - lap (x * s) := by
  obtain ⟨k, hk⟩ := lap_mul hx hs way
  have x0 := lap_nonneg x
  have x1 := lap_lt x
  have y0 := lap_nonneg (x * s)
  have y1 := lap_lt (x * s)
  have pp := pi_pos
  rw [hk]
  congr 2
  unfold count
  by_cases hh : Half s
  · rw [if_pos hh]
    have hs' := (half_iff s).1 hh
    rw [first_iff hx]
    unfold swing at hk
    rw [if_pos hs'] at hk
    cases way <;> simp only [Bool.false_eq_true, if_true, if_false] at hk ⊢ <;> split_ifs with hf
    · exact le_antisymm (by
        have : -k ≤ 1 := whole_le (by push_cast; linarith)
        omega) (whole_le (by push_cast; linarith))
    · rw [not_lt] at hf
      exact le_antisymm (by
        have : -k ≤ 0 := whole_le (by push_cast; linarith)
        omega) (whole_le (by push_cast; linarith))
    · exact le_antisymm (by
        have : -k ≤ 0 := whole_le (by push_cast; linarith)
        omega) (whole_le (by push_cast; linarith))
    · rw [not_lt] at hf
      exact le_antisymm (by
        have : -k ≤ -1 := whole_le (by push_cast; linarith)
        omega) (whole_le (by push_cast; linarith))
  · rw [if_neg hh]
    have hs' : arg s ≠ π := fun h => hh ((half_iff s).2 h)
    unfold swing at hk
    rw [if_neg hs'] at hk
    have a0 := neg_pi_lt_arg s
    have a1 := lt_of_le_of_ne (arg_le_pi s) hs'
    have ah : ahead x (x * s) = normSq x * s.im := by simp [ahead, normSq_apply]; ring
    have nx := normSq_pos.2 hx
    have sp : 0 < s.im ↔ 0 < arg s := by
      constructor
      · intro h
        refine lt_of_le_of_ne (arg_nonneg_iff.2 h.le) fun h0 => ?_
        have := (arg_eq_zero_iff.1 h0.symm).2
        linarith
      · intro h
        refine lt_of_le_of_ne (arg_nonneg_iff.1 h.le) fun h0 => ?_
        rcases lt_or_ge s.re 0 with hr | hr
        · exact hh ⟨hr, h0.symm⟩
        · exact h.ne' (arg_eq_zero_iff.2 ⟨hr, h0.symm⟩)
    have c1 : 0 < ahead x (x * s) ↔ 0 < arg s := by rw [ah, mul_pos_iff_of_pos_left nx, sp]
    have c2 : ahead x (x * s) < 0 ↔ arg s < 0 := by rw [ah, mul_comm, neg_right nx, arg_neg_iff]
    have c3 : ∀ z : ℂ, 0 ≤ z.im ↔ lap z ≤ π := fun z => by rw [← not_lt, ← lap_gt_iff, not_lt]
    simp only [c1, c2, c3, ← lap_gt_iff]
    split_ifs with h1 h2
    · exact le_antisymm (by
        have : -k ≤ -1 := by
          have : -k < 0 := by
            have : (0 : ℝ) < k := by by_contra h; push Not at h; nlinarith
            have : 0 < k := by exact_mod_cast this
            omega
          omega
        omega) (whole_le (by push_cast; linarith))
    · have : (k : ℝ) < 0 := by by_contra h; push Not at h; nlinarith
      have : k < 0 := by exact_mod_cast this
      have : -k ≤ 1 := whole_le (by push_cast; linarith)
      omega
    · have u : k ≤ 1 := whole_le (by push_cast; linarith)
      have d : -k ≤ 1 := whole_le (by push_cast; linarith)
      have n1 : k ≠ 1 := by
        rintro rfl
        push_cast at hk
        exact h1 ⟨by linarith, by linarith, by linarith⟩
      have n2 : k ≠ -1 := by
        rintro rfl
        push_cast at hk
        exact h2 ⟨by linarith, by linarith, by linarith⟩
      omega

/-! ## Round a loop -/

/-- Steps in a row. -/
abbrev Route := List (Circle × Bool)

/-- Where a route ends. -/
noncomputable def ends (l : Route) (x : Circle) : Circle := x * (l.map Prod.fst).prod

/-- How often a route from `x` passes the start, forward less back. -/
noncomputable def turns : Route → Circle → ℤ
  | [], _ => 0
  | (s, w) :: l, x => count x s w + turns l (x * s)

/-- The turning adds up, wherever the route goes. -/
theorem turns_swing (l : Route) (x : Circle) :
    2 * π * turns l x = lap x + (l.map fun s => swing s.1 s.2).sum - lap (ends l x) := by
  induction l generalizing x with
  | nil => simp [turns, ends]
  | cons s l ih =>
    obtain ⟨s, w⟩ := s
    have h := count_swing (x := x) (s := s) (Circle.coe_ne_zero x) (Circle.coe_ne_zero s) w
    rw [turns, Int.cast_add, mul_add, h, ih, ← Circle.coe_mul]
    simp only [ends, List.map_cons, List.sum_cons, List.prod_cons, mul_assoc]
    ring

theorem turns_append (l m : Route) (x : Circle) : turns (l ++ m) x = turns l x + turns m (ends l x) := by
  induction l generalizing x with
  | nil => simp [turns, ends]
  | cons s l ih => simp [turns, ends, ih, add_assoc, mul_assoc]

theorem of_turns {j k : ℤ} (h : 2 * π * j = 2 * π * k) : j = k := by
  exact_mod_cast mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) h

/-- **The turns of a loop do not depend on where one starts.** -/
theorem turns_anywhere {l : Route} (h : (l.map Prod.fst).prod = 1) (x y : Circle) : turns l x = turns l y := by
  apply of_turns
  rw [turns_swing, turns_swing, ends, ends, h, mul_one, mul_one]
  ring

/-- **Nor on the order of the steps**, since they commute. -/
theorem turns_perm {l m : Route} (p : l.Perm m) (x : Circle) : turns l x = turns m x := by
  apply of_turns
  rw [turns_swing, turns_swing, ends, ends, (p.map _).prod_eq, (p.map _).sum_eq]

/-- **Going back undoes the count.** Half a turn goes back the way it came. -/
theorem count_back (x s : Circle) (w : Bool) : count (x * s : Circle) (s⁻¹ : Circle) (!w) = -count x s w := by
  apply of_turns
  push_cast
  have h1 := count_swing (x := x) (s := s) (Circle.coe_ne_zero x) (Circle.coe_ne_zero s) w
  have h2 := count_swing (x := (x * s : Circle)) (s := (s⁻¹ : Circle)) (Circle.coe_ne_zero _) (Circle.coe_ne_zero _) (!w)
  rw [← Circle.coe_mul, mul_inv_cancel_right] at h2
  have sw : swing (s⁻¹ : Circle) (!w) = -swing s w := by
    unfold swing
    rw [Circle.coe_inv, arg_inv]
    by_cases h : arg s = π
    · cases w <;> simp [h]
    · have : -arg s ≠ π := fun h' => by linarith [neg_pi_lt_arg (s : ℂ)]
      simp [h, this]
  rw [sw] at h2
  push_cast at h1 h2 ⊢
  linear_combination h2 + h1

/-! ## Labels with a count -/

/-- A direction and a count of full turns, kept up to `k`, or in full if `k` is `0`. -/
abbrev Place (k : ℕ) := Circle × ZMod k

/-- What a step does to a place. -/
noncomputable def go (k : ℕ) (s : Circle × Bool) : Equiv.Perm (Place k) where
  toFun p := (p.1 * s.1, p.2 + count p.1 s.1 s.2)
  invFun p := (p.1 * s.1⁻¹, p.2 + count p.1 (s.1⁻¹ : Circle) (!s.2))
  left_inv p := by
    refine Prod.ext (by simp) ?_
    have := count_back p.1 s.1 s.2
    simp only [this]
    push_cast; ring
  right_inv p := by
    refine Prod.ext (by simp) ?_
    have := count_back (p.1 * s.1⁻¹) s.1 s.2
    rw [inv_mul_cancel_right] at this
    simp only [this]
    push_cast; ring

variable {N L : Type*}

/-- Links whose steps are directions, read with the count kept up to `k`. -/
noncomputable def reading (k : ℕ) (G : Links.Net N L (Circle × Bool)) : Links.Net N L (Equiv.Perm (Place k)) :=
  ⟨G.src, G.dst, fun l => go k (G.step l)⟩

theorem walk_route {k : ℕ} {G : Links.Net N L (Circle × Bool)} {a b : N} {σ : Equiv.Perm (Place k)}
    (w : Links.Walk (reading k G) a b σ) : ∃ l : Route, ∀ p : Place k, σ p = (ends l p.1, p.2 + turns l p.1) := by
  induction w with
  | stay => exact ⟨[], fun p => by simp [ends, turns]⟩
  | along l _ ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r ++ [G.step l], fun p => ?_⟩
    rw [Equiv.Perm.mul_apply, hr]
    refine Prod.ext (by simp [reading, go, ends, mul_assoc]) ?_
    rw [turns_append]
    simp [reading, go, turns, add_assoc]
  | back l _ ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r ++ [((G.step l).1⁻¹, !(G.step l).2)], fun p => ?_⟩
    rw [Equiv.Perm.mul_apply, hr]
    change (go k (G.step l)).symm _ = _
    refine Prod.ext (by simp [go, ends, mul_assoc]) ?_
    rw [turns_append]
    simp [go, turns, add_assoc]

/-- **Every node can have a direction and a count exactly when every loop, followed from the start, comes back to it with no turns**, counted up
to `k`. So looking from one direction is enough, as the ledger does. -/
theorem sheets_iff (k : ℕ) (G : Links.Net N L (Circle × Bool)) :
    (∃ f : N → Place k, Links.Meets (reading k G) f) ↔ ∀ n σ, Links.Walk (reading k G) n n σ → σ (1, 0) = (1, 0) := by
  rw [Links.labels_iff]
  constructor
  · intro h n σ w
    obtain ⟨⟨x, m⟩, hx⟩ := h n
    obtain ⟨l, hl⟩ := walk_route w
    have e := hx σ w
    rw [Equiv.Perm.smul_def, hl] at e
    have e1 : ends l x = x := congrArg Prod.fst e
    have e2 : m + (turns l x : ZMod k) = m := congrArg Prod.snd e
    have p : (l.map Prod.fst).prod = 1 := by simpa [ends] using e1
    rw [hl]
    refine Prod.ext (by simp [ends, p]) ?_
    simpa [turns_anywhere p 1 x] using e2
  · exact fun h n => ⟨(1, 0), fun σ w => h n σ w⟩

end Distinctions.Turns
