import Distinctions.Chains

/-!
# Three polarizers: the baseline of the probe model

One photon, one path, some filters on the way. Two rules:

* turns add along the path;
* a filter reads the total turn since the last filter. It stops the light, or passes it **aligned with the filter**, and the turn starts again from there.

What a filter does with a total turn is not put in. It is the squared rule of `Chains.lean`, which follows from the assumptions stated there (`Odds`, `Asks`):
`passes_eq`, `passes_turn`.

In steps of a twelfth of a turn (30°) everything is a whole number of quarters (`passes_hand`), and those come from the rule *next = current − previous* (`beat`):
`4, 3, 1, 0, 1, 3, 4`. So the light behind any row of filters is counted in whole numbers (`through_eq`): `0` of `4` behind one turn of 90°, and `27` of `64` behind three of 30°
(`one_turn`, `three_turns`).

* **No sorting does this** (`sorting_loses`): if light carried its answers and filters only read them, one more filter could never let more through.
* **An entangled pair is the same path with a bend** (`pair_hand`): the one difference is that the ends disagree where a single path agrees.
* **CHSH is only the check at the end** (`chsh_check`): `2 √2`.

Assumed here, beyond `Chains.lean`: that light which passed a filter is aligned with it whatever came before, and that the odds of filters in a row multiply (both are in the
definition `through`).
-/

namespace Distinctions.Polarizers

open Real Distinctions.Joining Distinctions.Chains

/-! ## One filter -/

theorem opp_ne {u : Fin 2 → ℝ} (h : u ≠ 0) : opp u ≠ 0 := fun e => h (by
  have a := congrFun e 0
  have b := congrFun e 1
  simp [opp] at a b
  ext i; fin_cases i <;> simp [a, b])

/-- Light that passed a filter at `u`: what it is now related to rules out the opposite of `u`, and says nothing else. -/
noncomputable def aligned (u : Fin 2 → ℝ) (h : u ≠ 0) : Tree ℝ Unit := .holds (opp u) (opp_ne h)

theorem aligned_says {u : Fin 2 → ℝ} (h : u ≠ 0) (v : Fin 2 → ℝ) : (aligned u h).says v ↔ Same (opp u) v := Iff.rfl

/-- A filter with its hand at angle `x`. -/
noncomputable def filter (x : ℝ) : Fin 2 → ℝ := ![cos x, sin x]

theorem filter_ne (x : ℝ) : filter x ≠ 0 := fun e => by
  have a := congrFun e 0
  have b := congrFun e 1
  simp [filter] at a b
  have := sin_sq_add_cos_sq x
  rw [a, b] at this
  norm_num at this

/-- How often light from a filter at `x` passes one at `y`. -/
noncomputable def passes (D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ) (x y : ℝ) : ℝ := D (aligned (filter x) (filter_ne x)).says (filter y)

section
variable {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ} (O : Odds D A)
include O

theorem passes_eq (H : Asks D A) (x y : ℝ) : passes D x y = cos (y - x) ^ 2 := by
  rw [passes, squared_rule_of_chains O H (opp_ne (filter_ne x)) (aligned_says (filter_ne x)) (filter_ne y)]
  have n : ((opp (filter x)) 0 ^ 2 + (opp (filter x)) 1 ^ 2) * ((filter y) 0 ^ 2 + (filter y) 1 ^ 2) = 1 := by
    simp [opp, filter]
  rw [n, div_one, cos_sub]
  simp [opp, filter]; ring

/-- Only the turn between the filters matters. -/
theorem passes_turn (H : Asks D A) (x y z : ℝ) : passes D (x + z) (y + z) = passes D x y := by
  rw [passes_eq O H, passes_eq O H, add_sub_add_right_eq_sub]

end

/-! ## Whole numbers -/

/-- Next = current − previous. -/
def beat : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n + 2 => beat (n + 1) - beat n

/-- Quarters of the light that pass after `n` steps of 30°. -/
def quarters (n : ℕ) : ℤ := 2 + beat n

theorem quarters_list : (List.range 7).map quarters = [4, 3, 1, 0, 1, 3, 4] := by decide

theorem beat_cos : ∀ n : ℕ, (beat n : ℝ) = 2 * cos (n * (π / 3))
  | 0 => by simp [beat]
  | 1 => by simp [beat]
  | n + 2 => by
    have a := beat_cos (n + 1)
    have b := beat_cos n
    have s := cos_add_cos ((n + 2 : ℕ) * (π / 3)) (n * (π / 3))
    rw [show (((n + 2 : ℕ) : ℝ) * (π / 3) + n * (π / 3)) / 2 = (n + 1 : ℕ) * (π / 3) by push_cast; ring,
      show (((n + 2 : ℕ) : ℝ) * (π / 3) - n * (π / 3)) / 2 = π / 3 by push_cast; ring, cos_pi_div_three] at s
    rw [beat, Int.cast_sub, a, b]
    linarith

theorem quarters_cos (n : ℕ) : (quarters n : ℝ) / 4 = cos (n * (π / 6)) ^ 2 := by
  rw [quarters, Int.cast_add, beat_cos, cos_sq, show 2 * ((n : ℝ) * (π / 6)) = n * (π / 3) by ring]
  push_cast; ring

/-- The turn between two filters, in steps. -/
def steps (m n : ℕ) : ℕ := ((n : ℤ) - m).natAbs

theorem cos_steps (m n : ℕ) : cos ((steps m n : ℕ) * (π / 6)) = cos (n * (π / 6) - m * (π / 6)) := by
  have e : ((steps m n : ℕ) : ℝ) = |(n : ℝ) - m| := by
    rw [steps, Nat.cast_natAbs]; push_cast; rfl
  rw [e, ← sub_mul]
  rcases abs_choice ((n : ℝ) - m) with h | h <;> rw [h]
  rw [neg_mul, cos_neg]

/-- Light from the filter at `m` steps passes the one at `n` steps this many times in four. -/
theorem passes_hand {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ} (O : Odds D A) (H : Asks D A) (m n : ℕ) :
    passes D (m * (π / 6)) (n * (π / 6)) = quarters (steps m n) / 4 := by
  rw [passes_eq O H, quarters_cos, cos_steps]

/-! ## Filters in a row -/

/-- The share of the light from a filter at `m` that is left behind the filters in the list. Each one starts the turn again. -/
noncomputable def through (D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 1
  | m, n :: l => passes D (m * (π / 6)) (n * (π / 6)) * through D n l

/-- The same, counted in whole numbers, of `4 ^ (number of filters)`. -/
def count : ℕ → List ℕ → ℤ
  | _, [] => 1
  | m, n :: l => quarters (steps m n) * count n l

theorem through_eq {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ} (O : Odds D A) (H : Asks D A) :
    ∀ (l : List ℕ) (m : ℕ), through D m l = count m l / 4 ^ l.length
  | [], _ => by simp [through, count]
  | n :: l, m => by
    rw [through, passes_hand O H, through_eq O H l n, count, List.length_cons, pow_succ]
    push_cast; field_simp

/-- One turn of 90°: nothing. -/
theorem one_turn : count 0 [3] = 0 := by decide

/-- Three turns of 30°: 27 of 64. -/
theorem three_turns : count 0 [1, 2, 3] = 27 := by decide

/-- 60° at once, 1 of 4, and with a stop half way, 9 of 16. -/
theorem stopping : count 0 [2] = 1 ∧ count 0 [1, 2] = 9 := by decide

/-- The same three filters in another order: nothing. -/
theorem order_matters : count 0 [2, 3] = 3 ∧ count 0 [3, 2] = 0 := by decide

/-- Turns add and what is stopped does not: 1 of 4 at each of two steps, 3 of 4 at both together. -/
theorem stopped_does_not_add : (4 - quarters 1) + (4 - quarters 1) < 4 - quarters 2 := by decide

/-- **If light carried its answers, one more filter could never let more through.** `P` is the light, and `lets i` which of it passes filter `i`. -/
theorem sorting_loses {Light : Type} [DecidableEq Light] (P : Finset Light) (lets : ℕ → Light → Bool) (few many : List ℕ) (h : few ⊆ many) :
    (P.filter fun x => many.all (lets · x)).card ≤ (P.filter fun x => few.all (lets · x)).card := by
  refine Finset.card_le_card fun x hx => ?_
  simp only [Finset.mem_filter, List.all_eq_true] at hx ⊢
  exact ⟨hx.1, fun i hi => hx.2 i (h hi)⟩

/-! ## The path with a bend -/

/-- An entangled pair: an answer `x` at one end rules out the same answer at the other. -/
noncomputable def pair (D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ) (x y : ℝ) : ℝ :=
  D (Tree.holds (filter x) (filter_ne x) : Tree ℝ Unit).says (filter y)

section
variable {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ} (O : Odds D A)
include O

/-- It is the single path, with passing and stopping exchanged. -/
theorem pair_eq (H : Asks D A) (x y : ℝ) : pair D x y = 1 - passes D x y := by
  rw [passes_eq O H, pair, squared_rule_of_chains O H (filter_ne x) (fun _ => Iff.rfl) (filter_ne y)]
  have n : ((filter x) 0 ^ 2 + (filter x) 1 ^ 2) * ((filter y) 0 ^ 2 + (filter y) 1 ^ 2) = 1 := by
    simp [filter]
  rw [n, div_one]
  have s := sin_sq_add_cos_sq (y - x)
  rw [show filter x 0 * filter y 1 - filter x 1 * filter y 0 = sin (y - x) by simp [filter, sin_sub]; ring]
  linarith

theorem pair_hand (H : Asks D A) (m n : ℕ) : pair D (m * (π / 6)) (n * (π / 6)) = (4 - quarters (steps m n)) / 4 := by
  rw [pair_eq O H, passes_hand O H]; ring

/-- The check at the end. `1 − 2 pair` is how much more often the ends differ than agree. -/
theorem chsh_check (H : Asks D A) :
    (1 - 2 * pair D 0 (π / 8)) + (1 - 2 * pair D (π / 4) (π / 8)) + (1 - 2 * pair D (π / 4) (3 * π / 8)) - (1 - 2 * pair D 0 (3 * π / 8)) = 2 * √2 := by
  have e : ∀ x y, 1 - 2 * pair D x y = cos (2 * (y - x)) := fun x y => by
    rw [pair_eq O H, passes_eq O H, cos_two_mul]; ring
  rw [e, e, e, e, show 2 * (π / 8 - 0) = π / 4 by ring, show 2 * (π / 8 - π / 4) = -(π / 4) by ring, show 2 * (3 * π / 8 - π / 4) = π / 4 by ring,
    show 2 * (3 * π / 8 - 0) = π - π / 4 by ring, cos_neg, cos_pi_sub, cos_pi_div_four]
  ring

end

/-- The assumptions can be met, so none of this is empty. -/
theorem met (l : List ℕ) (m : ℕ) : through born m l = count m l / 4 ^ l.length := through_eq born_odds born_asks l m

end Distinctions.Polarizers
