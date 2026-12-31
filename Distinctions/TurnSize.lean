import Distinctions.LoopAsks
import Distinctions.ClosingOdds

/-!
# What could set the size of a turn

A turn in the links decides how many lines end on a grid of joins (`tools/join-grid`). Here are three things that could have fixed its size, for ports that hold real numbers. None does.

**The constraints a link is made of.** One link that keeps the usual opposite, made of

* one or two constraints, turns by nothing or by a quarter, or is a mirror (`two_constraints`; for a loop of one `+` and one `×` that is `LoopAsks.one_each`). So **no small turn is made of fewer than three**;
* three constraints, `+ × +`, turns by any amount (`three_constraints`). With a whole number `k` in the `+`, the pair turns by `1` in `k` (`whole_turn`). So with whole numbers there is a ladder of turns, `1/1`, `1/2`, `1/3`, ..., and it
  has no smallest step (`no_smallest`).

**The grid.** The same turn in every link, from one sort of node to the other, cancels round any hexagon (`round_hexagon`), whatever its size.

**That the graph holds together.** For every turn between nothing and an eighth some values fit all of a grid of `×` at once (`holds_together`).

So the turn is a free number here, or a free whole number. What it is made of puts it on a ladder and does not say on which rung.
-/

namespace Distinctions.TurnSize

open Matrix Real Distinctions.Chains Distinctions.LoopAsks

/-- The turn by `1` in `k`: the pair `(p, q)` goes to `(k p − q, p + k q)`. -/
def oneIn (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![k, -1; 1, k]

/-- Up to size it is the turn whose tangent is `1/k`. -/
theorem oneIn_turn {k : ℝ} (hk : 0 < k) : oneIn k = √(k ^ 2 + 1) • ClosingOdds.turn (arctan (1 / k)) := by
  have p : 0 < k ^ 2 + 1 := by positivity
  have r : √(1 + (1 / k) ^ 2) = √(k ^ 2 + 1) / k := by
    rw [show 1 + (1 / k) ^ 2 = (k ^ 2 + 1) / k ^ 2 by field_simp, Real.sqrt_div p.le, Real.sqrt_sq hk.le]
  have s := (Real.sqrt_pos.2 p).ne'
  ext i j; fin_cases i <;> fin_cases j <;> simp only [oneIn, ClosingOdds.turn, Matrix.smul_apply, smul_eq_mul, cos_arctan, sin_arctan, r] <;> simp <;> field_simp

theorem oneIn_keeps (k : ℝ) : Keeps (oneIn k) := (keeps_iff _).2 ⟨k ^ 2 + 1, by positivity, by
  ext i j; fin_cases i <;> fin_cases j <;> simp [oneIn, Matrix.mul_apply, Fin.sum_univ_two] <;> ring⟩

/-! ## What it is made of -/

/-- **One or two constraints make no small turn.** Past a `+` and a `×`, in either order, past two `+`, or past two `×`: if opposites stay opposites, one entry in each row is `0`. -/
theorem two_constraints {a b : ℝ} : (Keeps (plus a * part b) → a = 0 ∧ (b = 1 ∨ b = -1)) ∧ (Keeps (part b * plus a) → a = 0 ∧ (b = 1 ∨ b = -1)) ∧
    (Keeps (plus a * plus b) → a + b = 0) ∧ (Keeps (part a * part b) → a = b ∨ a = -b) := by
  have entries : ∀ {p q r s : ℝ}, Keeps !![p, q; r, s] → p * q + r * s = 0 ∧ p ^ 2 + r ^ 2 = q ^ 2 + s ^ 2 := fun {p q r s} h => by
    obtain ⟨z, -, e⟩ := (keeps_iff _).1 h
    have x := congrFun (congrFun e 0) 0
    have y := congrFun (congrFun e 0) 1
    have w := congrFun (congrFun e 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at x y w
    exact ⟨y, by linear_combination x - w⟩
  have one : ∀ {b : ℝ}, b ^ 2 = 1 → b = 1 ∨ b = -1 := fun h => sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [h, one_pow])
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [show plus a * part b = !![a, b; 1, 0] by simp [plus, part]] at h
    obtain ⟨x, y⟩ := entries h
    have b0 : b ≠ 0 := fun e => by rw [e] at y; linarith [sq_nonneg a]
    have a0 : a = 0 := (mul_eq_zero.1 (by linear_combination x : a * b = 0)).resolve_right b0
    exact ⟨a0, one (by rw [a0] at y; linear_combination -y)⟩
  · rw [show part b * plus a = !![0, b; 1, a] by simp [plus, part]] at h
    obtain ⟨x, y⟩ := entries h
    have a0 : a = 0 := by linear_combination x
    exact ⟨a0, one (by rw [a0] at y; linear_combination -y)⟩
  · rw [show plus a * plus b = !![1, b + a; 0, 1] by simp [plus]] at h
    linear_combination (entries h).1
  · rw [show part a * part b = !![a, 0; 0, b] by simp [part]] at h
    exact sq_eq_sq_iff_eq_or_eq_neg.1 (by linear_combination (entries h).2)

/-- **Three constraints make any turn**: `+ c`, then `×` with `−(1 + c²)`, then `+ c`. -/
theorem three_constraints (c : ℝ) : plus c * part (-(1 + c ^ 2)) * plus c = oneIn c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [plus, part, oneIn, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- With a whole number in the `+` the tangent is one over it, and the number in the `×` is whole too. -/
theorem whole_turn (k : ℕ) (hk : k ≠ 0) : ∃ m : ℤ, plus k * part m * plus k = √((k : ℝ) ^ 2 + 1) • ClosingOdds.turn (arctan (1 / k)) :=
  ⟨-(1 + k ^ 2), by rw [← oneIn_turn (Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)), ← three_constraints]; push_cast; rfl⟩

/-- **The ladder has no smallest step.** -/
theorem no_smallest {ε : ℝ} (h : 0 < ε) : ∃ k : ℕ, k ≠ 0 ∧ 0 < arctan (1 / (k : ℝ)) ∧ arctan (1 / (k : ℝ)) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
  have p : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
  refine ⟨n + 1, n.succ_ne_zero, arctan_pos.2 p, lt_of_le_of_lt ?_ (by push_cast; exact hn : 1 / ((n + 1 : ℕ) : ℝ) < ε)⟩
  have := le_tan (arctan_nonneg.2 p.le) (arctan_lt_pi_div_two (1 / ((n + 1 : ℕ) : ℝ)))
  rwa [tan_arctan] at this

/-! ## The grid -/

/-- **Round a hexagon the turns cancel**: out along a link from the first sort to the second, and back along the next, three times. -/
theorem round_hexagon (θ : ℝ) : (ClosingOdds.turn θ * ClosingOdds.turn (-θ)) ^ 3 = 1 := by
  have : ClosingOdds.turn θ * ClosingOdds.turn (-θ) = 1 := by
    rw [ClosingOdds.turn_mul, add_neg_cancel]; ext i j; fin_cases i <;> fin_cases j <;> simp [ClosingOdds.turn]
  rw [this, one_pow]

/-- A value past a turn with tangent `t`. -/
noncomputable def past (t a : ℝ) : ℝ := (a - t) / (a * t + 1)

/-- **For every turn some values fit the whole grid.** All nodes of the first sort hold `a`, `a` and `b` in their three directions, with product `1`, and what arrives at the second sort has product `1` as well. -/
theorem holds_together {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : ∃ a b : ℝ, a * a * b = 1 ∧ past t a * past t a * past t b = 1 := by
  let f : ℝ → ℝ := fun a => (1 + t) * a ^ 4 + 2 * (1 - t) * a ^ 3 + 2 * t ^ 2 * a ^ 2 + 2 * (1 + t) * a + (1 - t)
  have c : ContinuousOn f (Set.Icc (-1) 0) := by fun_prop
  have m : (0 : ℝ) ∈ Set.Icc (f (-1)) (f 0) := ⟨by
    have : f (-1) = 2 * (t - 1) * (t + 1) := by simp only [f]; ring
    rw [this]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith), by
    have : f 0 = 1 - t := by simp only [f]; ring
    rw [this]; linarith⟩
  obtain ⟨a, ⟨a1, a0⟩, e⟩ := intermediate_value_Icc (by norm_num) c m
  simp only [f] at e
  have an : a ≠ 0 := fun h => by rw [h] at e; norm_num at e; linarith
  have d : a * t + 1 ≠ 0 := by
    have := mul_le_mul_of_nonneg_right a1 h0.le
    linarith
  have d' : t + a ^ 2 ≠ 0 := by positivity
  refine ⟨a, 1 / a ^ 2, by field_simp, ?_⟩
  have b : past t (1 / a ^ 2) = (1 - t * a ^ 2) / (t + a ^ 2) := by
    unfold past
    have : 1 / a ^ 2 * t + 1 = (t + a ^ 2) / a ^ 2 := by field_simp
    rw [this]; field_simp
  rw [b, past, div_mul_div_comm, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero d d) d')]
  linear_combination -t * e

end Distinctions.TurnSize
