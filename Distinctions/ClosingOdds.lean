import Distinctions.FourWays

/-!
# How often a loop closes in each way

`FourWays.lean` has the odds for two ports that are not connected yet. There the two far ends force them. Here the two ports belong to one graph, so joining them closes a loop, and there need not be a far end at all.

**Two open ports of any graph answer by the squares** (`two_ports`). `M` is what the graph reads at them. Assume only that either port can be asked first, that a value found acts as a port that holds it, that exactly one of a value and
its opposite occurs, and that what the graph settles never occurs. The odds at one port given the other are then the squared rule for one port. These two sets of odds fit together in one way only.

**So the four ways to close a loop occur by their shares** (`closing`). Put the two ports into the step of a filter, as in `FourWays.lean`. This closes a loop, which is read by the rule of two rounds (`joined_iff`).

**A turn in the loop decides how it closes** (`turn_closes`): the same way with `cos²`, the opposite way with `sin²`, and never one of the mirrors. Only the whole turn round the loop counts, and not where in the loop it sits
(`whole_turn`).

**The far end, if there is one, does not notice** (`far_quiet`): over the four ways together all squares are kept.

These are the odds that ordinary quantum mechanics gives for the same question, so nothing here tells the two apart. Not shown: which way occurs, and anything about ports that hold `i`.
-/

namespace Distinctions.ClosingOdds

open Matrix Real Distinctions.Joining Distinctions.Chains Distinctions.TwoAnswers Distinctions.Record Distinctions.Askable Distinctions.ClosedLoops Distinctions.FourWays

/-! ## Two open ports -/

/-- All the squares of what is read at two ports. -/
def size (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := M 0 0 ^ 2 + M 0 1 ^ 2 + (M 1 0 ^ 2 + M 1 1 ^ 2)

/-- The squares at the second port once the first gave `y`, and at the first once the second gave `z`. -/
def after (M : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) : ℝ := (y 0 * M 0 0 + y 1 * M 1 0) ^ 2 + (y 0 * M 0 1 + y 1 * M 1 1) ^ 2
def before (M : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 2 → ℝ) : ℝ := (M 0 0 * z 0 + M 0 1 * z 1) ^ 2 + (M 1 0 * z 0 + M 1 1 * z 1) ^ 2

/-- **Either of two ports can be asked first.** `R y z` is what the graph says of `y` and `z`, `J y z` how often both occur, and `α` and `β` how often one port gives a value when it is asked first. -/
structure TwoAsked (D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ) (R : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) (J : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (α β : (Fin 2 → ℝ) → ℝ) : Prop where
  /-- Exactly one of a value and its opposite occurs. -/
  whole : ∀ y, y ≠ 0 → α y + α (opp y) = 1
  second : ∀ y z, y ≠ 0 → z ≠ 0 → J y z + J y (opp z) = α y
  first : ∀ y z, y ≠ 0 → z ≠ 0 → J y z + J (opp y) z = β z
  /-- What the graph settles never occurs. -/
  never : ∀ y z, y ≠ 0 → z ≠ 0 → R y z → J y z = 0
  /-- A value found acts as a port that holds it, whichever port it was found at. -/
  found_y : ∀ y z, y ≠ 0 → z ≠ 0 → (∃ u, ¬ R y u) → J y z = α y * D (R y) z
  found_z : ∀ y z, y ≠ 0 → z ≠ 0 → (∃ u, ¬ R u z) → J y z = β z * D (fun y => R y z) y

theorem after_opp (M : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) : after M y + after M (opp y) = (y 0 ^ 2 + y 1 ^ 2) * size M := by simp [after, size, opp]; ring
theorem before_opp (M : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 2 → ℝ) : before M z + before M (opp z) = (z 0 ^ 2 + z 1 ^ 2) * size M := by simp [before, size, opp]; ring
theorem split_z (M : Matrix (Fin 2) (Fin 2) ℝ) (y z : Fin 2 → ℝ) : at2 M y z ^ 2 + at2 M y (opp z) ^ 2 = (z 0 ^ 2 + z 1 ^ 2) * after M y := by simp [at2, after, opp]; ring
theorem split_y (M : Matrix (Fin 2) (Fin 2) ℝ) (y z : Fin 2 → ℝ) : at2 M y z ^ 2 + at2 M (opp y) z ^ 2 = (y 0 ^ 2 + y 1 ^ 2) * before M z := by simp [at2, before, opp]; ring

theorem size_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ size M := by unfold size; positivity

section
variable {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ} (O : Odds D A) (H : Asks D A)
include O H

/-- The squared rule for one port, whatever it is that the relation is built from. -/
theorem one_port {R : (Fin 2 → ℝ) → Prop} {a b : ℝ} (hR : ∀ z, R z ↔ a * z 0 + b * z 1 = 0) (n : a ^ 2 + b ^ 2 ≠ 0) {z : Fin 2 → ℝ} (hz : z ≠ 0) :
    D R z = (a * z 0 + b * z 1) ^ 2 / ((a ^ 2 + b ^ 2) * (z 0 ^ 2 + z 1 ^ 2)) := by
  have w0 : (![b, -a] : Fin 2 → ℝ) ≠ 0 := fun e => n (by
    have x := congrFun e 0
    have y := congrFun e 1
    simp at x y
    rw [x, y]; ring)
  have e : R = (Tree.holds ![b, -a] w0 : Tree ℝ Unit).says := by
    funext z; apply propext; rw [hR]
    change _ ↔ b * z 1 - -a * z 0 = 0
    constructor <;> intro h <;> linear_combination h
  rw [e, squared_rule_of_chains O H w0 (fun _ => Iff.rfl) hz]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1 <;> ring

/-- **Two open ports answer by the squares.** Nothing is assumed about how often either gives a value when asked first. -/
theorem two_ports {R J α β} {M : Matrix (Fin 2) (Fin 2) ℝ} (hR : ∀ y z, R y z ↔ at2 M y z = 0) (Q : TwoAsked D R J α β) {y z : Fin 2 → ℝ} (hy : y ≠ 0) (hz : z ≠ 0) :
    J y z * ((y 0 ^ 2 + y 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2) * size M) = at2 M y z ^ 2 := by
  have A1 : ∀ y z : Fin 2 → ℝ, y ≠ 0 → z ≠ 0 → J y z * (after M y * (z 0 ^ 2 + z 1 ^ 2)) = α y * at2 M y z ^ 2 := fun y z hy hz => by
    have f : ∀ z, at2 M y z = (y 0 * M 0 0 + y 1 * M 1 0) * z 0 + (y 0 * M 0 1 + y 1 * M 1 1) * z 1 := fun z => by simp [at2]; ring
    by_cases n : after M y = 0
    · have r : at2 M y z = 0 := by
        have := split_z M y z
        rw [n, mul_zero] at this
        exact pow_eq_zero_iff two_ne_zero |>.1 ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 this).1
      rw [n, r]; ring
    · have ex : ∃ u, ¬ R y u := by
        by_contra h
        push Not at h
        have a := (hR y _).1 (h ![1, 0])
        have b := (hR y _).1 (h ![0, 1])
        rw [f] at a b
        simp at a b
        exact n (by rw [after, a, b]; ring)
      have q := (sq_pos hz).ne'
      have n' := n
      unfold after at n' ⊢
      rw [Q.found_y y z hy hz ex, one_port O H (fun z => by rw [hR, f]) n' hz, f]
      field_simp
  have B1 : ∀ y z : Fin 2 → ℝ, y ≠ 0 → z ≠ 0 → J y z * (before M z * (y 0 ^ 2 + y 1 ^ 2)) = β z * at2 M y z ^ 2 := fun y z hy hz => by
    have f : ∀ y, at2 M y z = (M 0 0 * z 0 + M 0 1 * z 1) * y 0 + (M 1 0 * z 0 + M 1 1 * z 1) * y 1 := fun y => by simp [at2]; ring
    by_cases n : before M z = 0
    · have r : at2 M y z = 0 := by
        have := split_y M y z
        rw [n, mul_zero] at this
        exact pow_eq_zero_iff two_ne_zero |>.1 ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 this).1
      rw [n, r]; ring
    · have ex : ∃ u, ¬ R u z := by
        by_contra h
        push Not at h
        have a := (hR _ z).1 (h ![1, 0])
        have b := (hR _ z).1 (h ![0, 1])
        rw [f] at a b
        simp at a b
        exact n (by rw [before, a, b]; ring)
      have q := (sq_pos hy).ne'
      have n' := n
      unfold before at n' ⊢
      rw [Q.found_z y z hy hz ex, one_port O H (fun y => by rw [hR, f]) n' hy, f]
      generalize M 0 0 * z 0 + M 0 1 * z 1 = p at n' ⊢
      generalize M 1 0 * z 0 + M 1 1 * z 1 = r at n' ⊢
      field_simp
  -- a port that says nothing after `y` means that `y` never occurs
  have none : ∀ y : Fin 2 → ℝ, y ≠ 0 → after M y = 0 → α y = 0 := fun y hy n => by
    have i : (![1, 0] : Fin 2 → ℝ) ≠ 0 := ne_left one_ne_zero
    have s := split_z M y ![1, 0]
    rw [n, mul_zero] at s
    obtain ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 s
    rw [← Q.second y _ hy i, Q.never y _ hy i ((hR _ _).2 (pow_eq_zero_iff two_ne_zero |>.1 a)),
      Q.never y _ hy (Polarizers.opp_ne i) ((hR _ _).2 (pow_eq_zero_iff two_ne_zero |>.1 b)), add_zero]
  have oy := Polarizers.opp_ne hy
  have qy := sq_pos hy
  have qz := sq_pos hz
  have sum := after_opp M y
  have one := Q.whole y hy
  have key : α y * ((y 0 ^ 2 + y 1 ^ 2) * size M) = after M y := by
    by_cases n : after M y = 0
    · rw [none y hy n, n]; ring
    · by_cases n' : after M (opp y) = 0
      · have := none _ oy n'
        rw [this, add_zero] at one
        rw [one]; linear_combination n' - sum
      · -- a value of the other port that neither rules out
        obtain ⟨u, u0, a, b⟩ : ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ at2 M y u ≠ 0 ∧ at2 M (opp y) u ≠ 0 := by
          by_contra h
          push Not at h
          have x₁ := h ![1, 0] (ne_left one_ne_zero)
          have x₂ := h ![0, 1] (ne_right one_ne_zero)
          have x₃ := h ![1, 1] (ne_left one_ne_zero)
          have f : ∀ y, at2 M y ![1, 1] = at2 M y ![1, 0] + at2 M y ![0, 1] := fun y => by simp [at2]; ring
          have g : ∀ y, after M y = at2 M y ![1, 0] ^ 2 + at2 M y ![0, 1] ^ 2 := fun y => by simp [at2, after]
          rw [f, f] at x₃
          rw [g] at n n'
          by_cases p : at2 M y ![1, 0] = 0
          · by_cases p' : at2 M y ![0, 1] = 0
            · exact n (by rw [p, p']; ring)
            · have r := x₂ p'
              have r' := x₃ (by rw [p, zero_add]; exact p')
              rw [r, add_zero] at r'
              exact n' (by rw [r, r']; ring)
          · have r := x₁ p
            by_cases p' : at2 M y ![0, 1] = 0
            · have r' := x₃ (by rw [p', add_zero]; exact p)
              rw [r, zero_add] at r'
              exact n' (by rw [r, r']; ring)
            · exact n' (by rw [r, x₂ p']; ring)
        have qu := sq_pos u0
        have both : ∀ y : Fin 2 → ℝ, y ≠ 0 → at2 M y u ≠ 0 → α y * (before M u * (y 0 ^ 2 + y 1 ^ 2)) = β u * (after M y * (u 0 ^ 2 + u 1 ^ 2)) := fun y hy r => by
          refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (α y * (before M u * (y 0 ^ 2 + y 1 ^ 2)) - β u * (after M y * (u 0 ^ 2 + u 1 ^ 2))) * at2 M y u ^ 2 = 0)).resolve_right (pow_ne_zero 2 r))
          linear_combination -(before M u * (y 0 ^ 2 + y 1 ^ 2)) * A1 y u hy u0 + (after M y * (u 0 ^ 2 + u 1 ^ 2)) * B1 y u hy u0
        have e := both y hy a
        have e' := both _ oy b
        rw [sq_opp] at e'
        have c : before M u = β u * ((u 0 ^ 2 + u 1 ^ 2) * size M) := by
          refine mul_right_cancel₀ qy.ne' ?_
          linear_combination e + e' - before M u * (y 0 ^ 2 + y 1 ^ 2) * one + β u * (u 0 ^ 2 + u 1 ^ 2) * sum
        have c0 : before M u ≠ 0 := fun z => a (by
          have := split_y M y u
          rw [z, mul_zero] at this
          exact pow_eq_zero_iff two_ne_zero |>.1 ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 this).1)
        have b0 : β u ≠ 0 := fun z => c0 (by rw [c, z, zero_mul])
        refine mul_left_cancel₀ (mul_ne_zero b0 qu.ne') ?_
        rw [c] at e
        linear_combination e
  by_cases n : after M y = 0
  · have r : at2 M y z = 0 := by
      have := split_z M y z
      rw [n, mul_zero] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 this).1
    rw [Q.never y z hy hz ((hR _ _).2 r), r]; ring
  · refine mul_left_cancel₀ n ?_
    linear_combination (y 0 ^ 2 + y 1 ^ 2) * size M * A1 y z hy hz + at2 M y z ^ 2 * key

/-- **Such odds exist**, for every graph that says anything at the two ports. -/
theorem two_met {R} {M : Matrix (Fin 2) (Fin 2) ℝ} (hR : ∀ y z, R y z ↔ at2 M y z = 0) (m : size M ≠ 0) : ∃ J α β, TwoAsked D R J α β := by
  refine ⟨fun y z => at2 M y z ^ 2 / ((y 0 ^ 2 + y 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2) * size M), fun y => after M y / ((y 0 ^ 2 + y 1 ^ 2) * size M), fun z => before M z / ((z 0 ^ 2 + z 1 ^ 2) * size M), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have a := (sq_pos hy).ne'
    rw [sq_opp, ← add_div, after_opp]; field_simp
  · intro y z hy hz
    have a := (sq_pos hy).ne'
    have b := (sq_pos hz).ne'
    rw [sq_opp, ← add_div, split_z]; field_simp
  · intro y z hy hz
    have a := (sq_pos hy).ne'
    have b := (sq_pos hz).ne'
    rw [sq_opp, ← add_div, split_y]; field_simp
  · intro y z _ _ h
    simp only [(hR y z).1 h]; simp
  · rintro y z hy hz ⟨u, hu⟩
    have a := (sq_pos hy).ne'
    have b := (sq_pos hz).ne'
    have f : ∀ z, at2 M y z = (y 0 * M 0 0 + y 1 * M 1 0) * z 0 + (y 0 * M 0 1 + y 1 * M 1 1) * z 1 := fun z => by simp [at2]; ring
    have n : (y 0 * M 0 0 + y 1 * M 1 0) ^ 2 + (y 0 * M 0 1 + y 1 * M 1 1) ^ 2 ≠ 0 := fun e => hu ((hR _ _).2 (by
      have h := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 e
      rw [f, pow_eq_zero_iff two_ne_zero |>.1 h.1, pow_eq_zero_iff two_ne_zero |>.1 h.2]; ring))
    rw [one_port O H (fun z => by rw [hR, f]) n hz, f, after]
    field_simp
  · rintro y z hy hz ⟨u, hu⟩
    have a := (sq_pos hy).ne'
    have b := (sq_pos hz).ne'
    have f : ∀ y, at2 M y z = (M 0 0 * z 0 + M 0 1 * z 1) * y 0 + (M 1 0 * z 0 + M 1 1 * z 1) * y 1 := fun y => by simp [at2]; ring
    have n : (M 0 0 * z 0 + M 0 1 * z 1) ^ 2 + (M 1 0 * z 0 + M 1 1 * z 1) ^ 2 ≠ 0 := fun e => hu ((hR _ _).2 (by
      have h := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 e
      rw [f, pow_eq_zero_iff two_ne_zero |>.1 h.1, pow_eq_zero_iff two_ne_zero |>.1 h.2]; ring))
    rw [one_port O H (fun y => by rw [hR, f]) n hy, f, before]
    generalize M 0 0 * z 0 + M 0 1 * z 1 = p at n ⊢
    generalize M 1 0 * z 0 + M 1 1 * z 1 = r at n ⊢
    field_simp
end

/-! ## Closing a loop -/

/-- Two ports of one graph are put into the step of a filter, the first as the light and the second as the record. The record then gives `y` and the light `z`. **The loop is read by the rule of two rounds.** -/
def Joined (M : Matrix (Fin 2) (Fin 2) ℝ) (y z : Fin 2 → ℝ) : Prop := TwoRounds (loop M (takes z y))

/-- What is read at the two ports that come out. -/
def out (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![M 0 0, M 1 1; M 0 1, M 1 0]

theorem joined_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (y z : Fin 2 → ℝ) : Joined M y z ↔ at2 (out M) y z = 0 := by
  rw [Joined, ← loop_iff two_ne_zero]
  have : added M (takes z y) = at2 (out M) y z := by
    simp [added, takes, meeting_eq, Ports.equal, Fin.sum_univ_two, opp, at2, out]; ring
  rw [this]

theorem out_size (M : Matrix (Fin 2) (Fin 2) ℝ) : size (out M) = size M := by simp [size, out]; ring

/-- **The far end does not notice.** Over all that can come out, the squares are those that went in. For a graph that can be asked, that is the sum of squares at the far end. -/
theorem far_quiet (t : Numbers) (v : Fin 2 → ℝ) : size (out (sheet t v)) = all t v := by rw [out_size, size, all_sheet]; ring

section
variable {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ} (O : Odds D A) (H : Asks D A)
include O H

/-- **A loop closes in each of the four ways by its share of the squares**: the same, the mirror, the crossed mirror and the opposite. -/
theorem closing {J α β} {M : Matrix (Fin 2) (Fin 2) ℝ} (Q : TwoAsked D (Joined M) J α β) :
    J ![1, 0] ![1, 1] * (2 * size M) = (M 0 0 + M 1 1) ^ 2 ∧ J ![1, 0] ![-1, 1] * (2 * size M) = (M 0 0 - M 1 1) ^ 2 ∧
      J ![0, 1] ![1, 1] * (2 * size M) = (M 0 1 + M 1 0) ^ 2 ∧ J ![0, 1] ![-1, 1] * (2 * size M) = (M 0 1 - M 1 0) ^ 2 := by
  have i : (![1, 0] : Fin 2 → ℝ) ≠ 0 := ne_left one_ne_zero
  have o : (![0, 1] : Fin 2 → ℝ) ≠ 0 := ne_right one_ne_zero
  have p : (![1, 1] : Fin 2 → ℝ) ≠ 0 := ne_left one_ne_zero
  have m : (![-1, 1] : Fin 2 → ℝ) ≠ 0 := ne_right one_ne_zero
  have a := two_ports O H (joined_iff M) Q i p
  have b := two_ports O H (joined_iff M) Q i m
  have c := two_ports O H (joined_iff M) Q o p
  have d := two_ports O H (joined_iff M) Q o m
  rw [out_size] at a b c d
  simp [at2, out] at a b c d
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination a
  · linear_combination b
  · linear_combination c
  · linear_combination d

/-- A turn of the pair by `θ`. -/
noncomputable def turn (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cos θ, -sin θ; sin θ, cos θ]

omit O H in
theorem turn_size (θ : ℝ) : size (turn θ) = 2 := by
  have := sin_sq_add_cos_sq θ
  simp [size, turn]; linarith

/-- **A loop with a turn in it closes the same way with `cos²` and the opposite way with `sin²`, and never as a mirror.** -/
theorem turn_closes {J α β} {θ : ℝ} (Q : TwoAsked D (Joined (turn θ)) J α β) :
    J ![1, 0] ![1, 1] = cos θ ^ 2 ∧ J ![0, 1] ![-1, 1] = sin θ ^ 2 ∧ J ![1, 0] ![-1, 1] = 0 ∧ J ![0, 1] ![1, 1] = 0 := by
  obtain ⟨a, b, c, d⟩ := closing O H Q
  rw [turn_size] at a b c d
  simp [turn] at a b c d
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination a / 4
  · linear_combination d / 4
  · linarith
  · linarith

omit O H in
theorem turn_mul (a b : ℝ) : turn a * turn b = turn (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [turn, Matrix.mul_apply, Fin.sum_univ_two, cos_add, sin_add] <;> ring

/-- **Only the whole turn round the loop counts.** However the turn is spread over the links, and in whichever order, the odds are those of the sum. -/
theorem whole_turn {J α β} (l : List ℝ) (Q : TwoAsked D (Joined (l.map turn).prod) J α β) : J ![1, 0] ![1, 1] = cos l.sum ^ 2 := by
  have e : ∀ l : List ℝ, (l.map turn).prod = turn l.sum := fun l => by
    induction l with
    | nil => ext i j; fin_cases i <;> fin_cases j <;> simp [turn]
    | cons a l ih => rw [List.map_cons, List.prod_cons, ih, turn_mul, List.sum_cons]
  rw [e] at Q
  exact (turn_closes O H Q).1
end

end Distinctions.ClosingOdds
