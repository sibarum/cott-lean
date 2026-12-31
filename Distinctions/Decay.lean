import Distinctions.TwoRoutes

/-!
# The simplest decay, with something between its two routes

The atom is one port. `1/0` is *still there* and `0` is *gone*. In each tick its pair turns, and then a filter with an unused record asks whether it is still there. The end can be reached by two routes, which turn the pair by `g`
and by `h`, and there may be a `−1` on the second.

**One end.**

* **The two turns add, and the sign turns one of them round** (`two_routes_turn`). It is a link that is passed on the way out and on the way back.
* **Watched, the atom runs down for good** (`still_eq`): in each tick the same share is left. Not watched, it swings back (`swings_back`). So it is the new records that make it a decay.
* **The sign changes how fast it goes** (`between_slows`). With equal routes and the sign between them, the atom never decays (`never_decays`).
* Looking half as often makes it go faster, as long as the turn is small (`watching_slows`).

**More than one end.** `a k` and `b k` are how strongly end `k` is reached by each route, and the pull of an end is the square of their sum. Here the squared rule is assumed for more than two answers.

* **The sign changes the total pull by four times what the routes have in common** (`pull_change`). So it changes how fast the atom goes exactly when that is not `0` (`same_pull_iff`).
* If the routes have nothing in common over all the ends together, only **where** it goes changes. With two ends it can change from always the one to always the other, at the same speed (`other_end`).
* **If the route is recorded the sign does nothing** (`recorded`): the pull is half way between the two.

Put in by hand: how far the pair turns in a tick, how strong the routes are, and that the sign is there. These are the odds of ordinary quantum mechanics.
-/

namespace Distinctions.Decay

open Matrix Real Finset Distinctions.ClosingOdds
open Distinctions.Filter (step sq dot)

/-! ## One end -/

/-- Still there. -/
def here : Fin 2 → ℝ := ![1, 0]

/-- What the second route does to the pair: past the sign, a turn, and past the sign again. -/
noncomputable def route (s h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, s] * turn h * !![1, 0; 0, s]

/-- **The turns of the two routes add, and a sign on one of them turns that one round.** -/
theorem two_routes_turn (g h : ℝ) : turn g * route 1 h = turn (g + h) ∧ turn g * route (-1) h = turn (g - h) := by
  constructor
  · rw [← turn_mul]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [route, turn, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  · rw [sub_eq_add_neg, ← turn_mul]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [route, turn, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

/-- One tick: the pair turns, and a filter with an unused record asks whether it is still there. This is what is beside *passed*. -/
noncomputable def tick (T : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ := step here (Filter.before (T *ᵥ v)) 0

/-- How much is still there after `n` ticks: the squares beside *passed* on every record. -/
noncomputable def still (T : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) : ℝ := sq ((tick T)^[n] here)

theorem tick_smul (θ c : ℝ) : tick (turn θ) (c • here) = (c * cos θ) • here := by
  rw [tick, Filter.realigned]
  ext i; fin_cases i <;> simp [here, turn, dot, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- **Watched, the same share is left in each tick.** -/
theorem still_eq (θ : ℝ) (n : ℕ) : still (turn θ) n = (cos θ ^ 2) ^ n := by
  have e : (tick (turn θ))^[n] here = (cos θ ^ n) • here := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, tick_smul, pow_succ]
  rw [still, e]; simp [Filter.sq, here]; ring

/-- So it runs down to nothing. -/
theorem runs_down {θ : ℝ} (h : cos θ ^ 2 < 1) : Filter.Tendsto (still (turn θ)) Filter.atTop (nhds 0) := by
  have := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (cos θ)) h
  exact this.congr fun n => (still_eq θ n).symm

/-- What would be found after `n` ticks if nobody asks before. -/
noncomputable def unwatched (θ : ℝ) (n : ℕ) : ℝ := dot here (turn (n * θ) *ᵥ here) ^ 2

theorem unwatched_eq (θ : ℝ) (n : ℕ) : unwatched θ n = cos (n * θ) ^ 2 := by simp [unwatched, dot, here, turn, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Not watched, it comes back.** With `1/n` of half a turn in each tick it is all there again after `n` ticks. With half as much in each tick it is all gone after `n`, and so on its way back. -/
theorem swings_back {n : ℕ} (hn : n ≠ 0) : unwatched (π / n) n = 1 ∧ unwatched (π / (2 * n : ℕ)) n = 0 := by
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  constructor
  · rw [unwatched_eq, mul_div_cancel₀ _ this, cos_pi]; norm_num
  · rw [unwatched_eq, show (n : ℝ) * (π / (2 * n : ℕ)) = π / 2 by push_cast; field_simp, cos_pi_div_two]; norm_num

/-- **Asking half as often lets more go**, while the turn between two questions is less than an eighth. -/
theorem watching_slows {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 4) (n : ℕ) (hn : n ≠ 0) : still (turn (2 * θ)) n < still (turn θ) (2 * n) := by
  rw [still_eq, still_eq, pow_mul]
  refine pow_lt_pow_left₀ ?_ (sq_nonneg _) hn
  have c := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], (by linarith [pi_pos] : θ < π / 2)⟩
  have s := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have c2 := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], (by linarith : 2 * θ < π / 2)⟩
  have e := sin_sq_add_cos_sq θ
  have d : cos (2 * θ) < cos θ ^ 2 := by rw [cos_two_mul]; nlinarith [mul_pos s s]
  exact pow_lt_pow_left₀ d c2.le two_ne_zero

/-- **With the sign between two routes the atom goes slower.** The turns are small and both the same way. -/
theorem between_slows {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (s : g + h ≤ π / 2) {n : ℕ} (hn : n ≠ 0) :
    still (turn g * route 1 h) n < still (turn g * route (-1) h) n := by
  rw [(two_routes_turn g h).1, (two_routes_turn g h).2, still_eq, still_eq]
  refine pow_lt_pow_left₀ ?_ (sq_nonneg _) hn
  have c := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], s⟩
  refine pow_lt_pow_left₀ ?_ c two_ne_zero
  rw [← cos_abs (g - h)]
  exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) (abs_lt.2 ⟨by linarith, by linarith⟩)

/-- **With equal routes and the sign between them it never decays.** -/
theorem never_decays (g : ℝ) (n : ℕ) : still (turn g * route (-1) g) n = 1 := by
  rw [(two_routes_turn g g).2, still_eq]; simp

/-! ## More than one end -/

section
variable {ι : Type*} [Fintype ι]

/-- How strongly end `k` pulls: the two routes add, and then it is squared. -/
def pull (s : ℝ) (a b : ι → ℝ) (k : ι) : ℝ := (a k + s * b k) ^ 2

/-- All ends together. -/
def total (s : ℝ) (a b : ι → ℝ) : ℝ := ∑ k, pull s a b k

/-- What is left after one tick, and what goes to end `k`. The pair turns towards the ends by the root of the total pull. -/
noncomputable def stays (s : ℝ) (a b : ι → ℝ) : ℝ := cos √(total s a b) ^ 2
noncomputable def goes (s : ℝ) (a b : ι → ℝ) (k : ι) : ℝ := sin √(total s a b) ^ 2 * (pull s a b k / total s a b)

/-- It stays or goes to exactly one end. -/
theorem stays_or_goes {s : ℝ} {a b : ι → ℝ} (h : total s a b ≠ 0) : stays s a b + ∑ k, goes s a b k = 1 := by
  have : ∑ k, goes s a b k = sin √(total s a b) ^ 2 := by
    simp only [goes]
    rw [← mul_sum, ← sum_div, show ∑ k, pull s a b k = total s a b from rfl, div_self h, mul_one]
  rw [this, stays]; linarith [sin_sq_add_cos_sq √(total s a b)]

/-- **The sign changes the total pull by four times what the routes have in common.** -/
theorem pull_change (a b : ι → ℝ) : total 1 a b - total (-1) a b = 4 * ∑ k, a k * b k := by
  rw [total, total, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun k _ => by simp only [pull]; ring

theorem same_pull_iff (a b : ι → ℝ) : total 1 a b = total (-1) a b ↔ ∑ k, a k * b k = 0 := by
  have := pull_change a b
  constructor <;> intro h <;> linarith

/-- **Then the atom goes at the same speed**, with the sign and without. -/
theorem same_speed {a b : ι → ℝ} (h : ∑ k, a k * b k = 0) : stays 1 a b = stays (-1) a b := by rw [stays, stays, (same_pull_iff a b).2 h]

/-- **If the route is recorded, the sign does nothing.** Each route then pulls by itself, and that is half way between the two. -/
theorem recorded (a b : ι → ℝ) : ∑ k, (a k ^ 2 + b k ^ 2) = (total 1 a b + total (-1) a b) / 2 := by
  rw [total, total, ← sum_add_distrib, sum_div]
  exact sum_congr rfl fun k _ => by simp only [pull]; ring
end

/-- **At the same speed, to the other end.** Two ends, reached by the first route with the same sign and by the second with opposite ones. Without the sign it only ever goes to the first end, and with it only to the second. -/
theorem other_end (g : ℝ) : stays 1 ![g, g] ![g, -g] = stays (-1) ![g, g] ![g, -g] ∧
    goes 1 ![g, g] ![g, -g] 1 = 0 ∧ goes (-1) ![g, g] ![g, -g] 0 = 0 := by
  refine ⟨same_speed (by simp [Fin.sum_univ_two]), ?_, ?_⟩ <;> simp [goes, pull]

end Distinctions.Decay
