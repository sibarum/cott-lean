import Distinctions.Core
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# A node for `^`

`Raises a b x` says that `a` raised to `b` closes to `x`. It is one relation, as `+` and `*` are, but its sides are not
alike: `a` is the **base** and `b` the **count**. So completing it is two moves and not one.

* **Close**: from both sides, the power. **Root**: from the closing and the count, the base. **Log**: from the closing and
  the base, the count. For a positive base each has one answer (`root_settled`, `log_settled`), but for a count of `0` and
  a base of `1`, where anything fits or nothing does (`zero_count`, `one_base`).
* `Climb` is what all the moves reach from void and unit. Every root is there (`Climb.root_nat`), so `2` has a cube root
  (`cube_root_two`), and so are the logarithms (`Climb.log`).
* **Opening is no longer a move of its own.** Among real numbers, both sides of a pair are reached from its two closings by
  completing alone (`Climb.sides`).
* `x * (x * x) = y` and `x ^ 3 = y` allow the same values (`cube_iff`): one graph uses `x` three times, the other counts.
* No law is kept: the sides cannot change places and grouping matters (`no_order`, `no_grouping`). By `Laws.lean` that is no
  obstacle to following a graph. A `^` that fails still needs `+` to say what is missing, since `1` to no count is `2`.
-/

namespace Distinctions

/-- The base `a`, raised to the count `b`, closes to `x`. The base is positive. -/
def Raises (a b x : ℝ) : Prop := 0 < a ∧ a ^ b = x

section

variable {a a' b b' x : ℝ}

theorem Raises.pos (h : Raises a b x) : 0 < x := h.2 ▸ Real.rpow_pos_of_pos h.1 b

/-- **The base is settled** by the closing and the count. -/
theorem root_settled (hb : b ≠ 0) (h : Raises a b x) (h' : Raises a' b x) : a' = a := by
  have := congrArg (· ^ b⁻¹) (h'.2.trans h.2.symm)
  simpa only [Real.rpow_rpow_inv h.1.le hb, Real.rpow_rpow_inv h'.1.le hb] using this

/-- **The count is settled** by the closing and the base. -/
theorem log_settled (ha : a ≠ 1) (h : Raises a b x) (h' : Raises a b' x) : b' = b := by
  rw [← Real.logb_rpow h.1 ha (x := b'), ← Real.logb_rpow h.1 ha (x := b), h.2, h'.2]

/-- Whatever is positive has a base for any count but `0`. -/
theorem root_exists (hb : b ≠ 0) (hx : 0 < x) : Raises (x ^ b⁻¹) b x :=
  ⟨Real.rpow_pos_of_pos hx _, Real.rpow_inv_rpow hx.le hb⟩

/-- Whatever is positive has a count for any base but `1`. -/
theorem log_exists (ha : 0 < a) (ha1 : a ≠ 1) (hx : 0 < x) : Raises a (Real.logb a x) x :=
  ⟨ha, Real.rpow_logb ha ha1 hx⟩

/-- A count of `0`: every base fits `1`, and none fits anything else. -/
theorem zero_count : Raises a 0 x ↔ 0 < a ∧ x = 1 := by simp [Raises, eq_comm]

/-- A base of `1`: every count fits `1`, and none fits anything else. -/
theorem one_base : Raises 1 b x ↔ x = 1 := by simp [Raises, eq_comm]

/-- **Three uses of `x` with `*`, or one use and a count.** -/
theorem cube_iff (hx : 0 < x) (y : ℝ) : x * (x * x) = y ↔ Raises x 3 y := by
  have : x ^ (3 : ℝ) = x * (x * x) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  simp [Raises, hx, this]

end

/-- **The sides do not change places**, though now and then it makes no difference. -/
theorem no_order : (2 : ℝ) ^ (3 : ℝ) ≠ 3 ^ (2 : ℝ) ∧ (2 : ℝ) ^ (4 : ℝ) = 4 ^ (2 : ℝ) := by
  constructor <;> norm_num [← Real.rpow_natCast]

/-- **Grouping matters**: `64` one way and `256` the other. -/
theorem no_grouping : ((2 : ℝ) ^ (2 : ℝ)) ^ (3 : ℝ) = 64 ∧ (2 : ℝ) ^ ((2 : ℝ) ^ (3 : ℝ)) = 256 := by
  constructor <;> norm_num

/-- One pair that closes to one value by all three. -/
theorem all_three : (2 : ℝ) + 2 = 4 ∧ (2 : ℝ) * 2 = 4 ∧ Raises 2 2 4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## What the moves reach -/

/-- What closing and completing reach from void and unit, with `^` beside `+` and `*`. A move counts only if its answer is
settled. -/
inductive Climb : ℝ → Prop
  | void : Climb 0
  | unit : Climb 1
  | add {a b} : Climb a → Climb b → Climb (a + b)
  | mul {a b} : Climb a → Climb b → Climb (a * b)
  /-- Complete by `+`. -/
  | sub {a b x} : Climb x → Climb a → a + b = x → Climb b
  /-- Complete by `*`. -/
  | div {a b x} : Climb x → Climb a → a ≠ 0 → a * b = x → Climb b
  /-- Close by `^`. -/
  | pow {a b x} : Climb a → Climb b → Raises a b x → Climb x
  /-- Complete the base. -/
  | root {a b x} : Climb x → Climb b → b ≠ 0 → Raises a b x → Climb a
  /-- Complete the count. -/
  | log {a b x} : Climb x → Climb a → a ≠ 1 → Raises a b x → Climb b

namespace Climb

variable {a b x : ℝ}

theorem neg (h : Climb a) : Climb (-a) := .sub .void h (add_neg_cancel a)

theorem natCast (n : ℕ) : Climb n := by
  induction n with
  | zero => simpa using void
  | succ n ih => simpa using ih.add unit

theorem ratCast (q : ℚ) : Climb q := by
  have hz (z : ℤ) : Climb z := by
    obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
    · simpa using natCast n
    · simpa using (natCast n).neg
  refine .div (hz q.num) (natCast q.den) (by exact_mod_cast q.den_ne_zero) ?_
  exact_mod_cast q.den_mul_eq_num

/-- **Every root.** -/
theorem root_nat (hx : Climb x) (h0 : 0 < x) {n : ℕ} (hn : n ≠ 0) : ∃ a, 0 < a ∧ a ^ n = x ∧ Climb a := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h := root_exists hn' h0
  exact ⟨_, h.1, by rw [← Real.rpow_natCast]; exact h.2, .root hx (natCast n) hn' h⟩

/-- **Every logarithm.** -/
theorem logb (hx : Climb x) (h0 : 0 < x) (ha : Climb a) (ha0 : 0 < a) (ha1 : a ≠ 1) : Climb (Real.logb a x) :=
  .log hx ha ha1 (log_exists ha0 ha1 h0)

/-- **Opening comes free.** From the two closings of a pair of real numbers, its sides. -/
theorem sides (hs : Climb (a + b)) (hp : Climb (a * b)) : Climb a := by
  have h2 : Climb 2 := by simpa using natCast 2
  -- `(a - b)²`, then the gap between the sides, whichever is larger, then `a`.
  have hd : Climb ((a - b) ^ 2) := by
    have := (hs.mul hs).add ((natCast 4).mul hp).neg
    convert this using 1; push_cast; ring
  have hg : Climb |a - b| := by
    rcases eq_or_ne a b with h | h
    · simpa [h] using void
    · refine .root hd h2 two_ne_zero ⟨abs_pos.2 (sub_ne_zero.2 h), ?_⟩
      rw [Real.rpow_two, sq_abs]
  have hg' : Climb (a - b) := by
    rcases abs_choice (a - b) with h | h
    · rwa [h] at hg
    · simpa [h] using hg.neg
  exact .div (hs.add hg') h2 two_ne_zero (by ring)

end Climb

/-- **The cube root of `2`**. That `+`, `*` and opening pairs do not reach it is known, and not proved here. -/
theorem cube_root_two : ∃ a : ℝ, a * (a * a) = 2 ∧ Climb a := by
  obtain ⟨a, h0, h, ha⟩ := (show Climb 2 by simpa using Climb.natCast 2).root_nat two_pos three_ne_zero
  exact ⟨a, by rw [← h]; ring, ha⟩

/-- How many times to double for `3`. -/
theorem log_two_three : Climb (Real.logb 2 3) :=
  .logb (by simpa using Climb.natCast 3) (by norm_num) (by simpa using Climb.natCast 2) two_pos (by norm_num)

end Distinctions
