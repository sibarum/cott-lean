import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ones that count

`1` is `0 ^ 0` and `0` is `0 ^ 1`, so `1 * 1` is `0 ^ (0 + 0)`, which is `0 ^ (2 * 0)`: a one more. A value is kept by how many ones are in
each amount, and there is always at least one. This is how `Memory` in `cott-ledger` holds values.

* **Dividing takes ones out one at a time, and the last stays** (`takes_eq`), since `1/1` is `1`. So a count never falls below one
  (`takes_pos`), `1/1^n` is `1` (`one_over_ones`), and it is finished before anything uses it.
* **What a division did not find is owed** (`over`): `1/1^2` stands as `1` (`over_stands`) and owes one. So dividing can be undone too
  (`over_paid`), but for one case that `1/1 = 1` costs: `1/1` and `1^2/1` are the same (`over_same`).
* On zeros counts are plain whole numbers and `0` has none, so nothing is mixed up there (`on_zeros_undo`, `through_zero`).
* Multiplying can be undone (`times_undo`). Without what is owed, dividing forgets much more (`over_merges`).
* **`1^m - 1^n` is `0^(m/n)`** (`lands_self`, `lands_pos`): always on some zeros, so its value is `0`, and exactly `0` when `m = n`. From where
  it lands and one count, the other is known (`lands_left`, `lands_right`).
* Adding values with counts gives the sum of the values (`total_add`), and can be undone where they do not cancel, since counts are kept
  apart (`add_undo`).
* **Swapping the sides is not the opposite** (`lands_swap`), and multiplying both sides by `1` moves where it lands (`lands_moves`).
-/

namespace Distinctions.Ones

/-! ### Taking ones out -/

/-- Dividing by one `1`: it is taken out, unless it is the last. `1/1` is `1`. -/
def take (m : ℕ) : ℕ := if m ≤ 1 then 1 else m - 1

/-- Dividing by `1^n`, one at a time. -/
def takes (m n : ℕ) : ℕ := take^[n] m

theorem takes_eq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : takes m n = max (m - n) 1 := by
  unfold takes
  induction n with
  | zero => simp [hm]
  | succ n ih => rw [Function.iterate_succ_apply', ih, take]; split_ifs <;> omega

/-- **The last one stays.** -/
theorem takes_pos {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : 1 ≤ takes m n := by rw [takes_eq hm]; omega

/-- **`1/1^n` is `1`**, for any `n`. -/
theorem one_over_ones (n : ℕ) : takes 1 n = 1 := by rw [takes_eq le_rfl]; omega

/-- **Multiplying can be undone.** -/
theorem times_undo {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : takes (m + n) n = m := by rw [takes_eq (by omega)]; omega

/-- Dividing cannot always be: `1/1` and `1^2/1` are both `1`. -/
theorem over_merges : takes 1 1 = takes 2 1 := by decide

/-- It can where there were ones enough. -/
theorem over_undo {m n : ℕ} (h : n < m) : takes m n + n = m := by rw [takes_eq (by omega)]; omega

/-! ### What is owed -/

/-- The count a value is kept under, below zero if it owes ones. None is one, as `1/1` is `1`. -/
def counted (k : ℤ) : ℤ := if k = 0 then 1 else k

/-- Dividing `m` ones by `n`, all at once. -/
def over (m n : ℤ) : ℤ := counted (m - n)

/-- How many ones a count stands for when it is used: never less than one. -/
def stands (k : ℤ) : ℤ := max k 1

/-- **It stands as what one at a time leaves.** So what is owed never changes what it does, only what can be undone. -/
theorem over_stands {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : stands (over m n) = takes m n := by
  rw [takes_eq hm]; unfold stands over counted; split_ifs <;> omega

/-- **`1/1` is `1`, and owes nothing.** -/
theorem over_self (n : ℤ) : over n n = 1 := by simp [over, counted]

/-- `1/1^2` owes one. -/
theorem one_over_two : over 1 2 = -1 := by decide

/-- **What is owed is paid**: dividing and multiplying again gives back every count, but where they were the same. -/
theorem over_paid {m n : ℤ} (hm : m ≠ 0) (h : m ≠ n) : counted (over m n + n) = m := by
  unfold over counted; split_ifs <;> omega

/-- **That is the only loss**: two counts over `n` come out the same only if one is `n` and the other one more. -/
theorem over_same {m m' n : ℤ} (h : over m n = over m' n) : m = m' ∨ (m = n ∧ m' = n + 1) ∨ (m = n + 1 ∧ m' = n) := by
  unfold over counted at h; split_ifs at h <;> omega

/-- And it has to be lost, if `1/1` is `1` and dividing `1^2` by `1` leaves `1`. -/
theorem over_same_needed : over 1 1 = over 2 1 := by decide

/-- Dividing by what owes gives ones: `1/(1/1^2)` is `1^2`. -/
theorem over_owing : over 1 (over 1 2) = 2 := by decide

/-- A value that owes still lands on `0` when it cancels with `1`, whatever it owes. -/
theorem owing_lands {k : ℤ} (hk : k < 0) : stands k = 1 := by unfold stands; omega

/-! ### Ones on zeros

A typed `0` has no ones, and neither has `1 - 1`. On zeros none is none, so counts there are plain whole numbers, and nothing is mixed up. -/

/-- **By `0` and back**: what `m` ones were multiplied by `0` has `m` ones on a zero, and over `0` it is a value with `m` ones again. -/
theorem through_zero {m : ℤ} (hm : m ≠ 0) : counted (m + 0 - 0) = m := by simp [counted, hm]

/-- `0 / 0` is `1`, with one `1`. -/
theorem zero_over_zero : counted (0 - 0) = 1 := by decide

/-- On zeros **`1 * 0` over `1` is `0`** again, with none. In a value `1/1` keeps one. So only values have the pair that is mixed up. -/
theorem on_zeros_undo (m n : ℤ) : m + n - n = m := add_sub_cancel_right m n

theorem on_zeros_paid (m n : ℤ) : m - n + n = m := sub_add_cancel m n

/-- Multiplying values can mix up two counts only where a debt was paid to the last one. -/
theorem times_same {m m' n : ℤ} (h : counted (m + n) = counted (m' + n)) :
    m = m' ∨ (m = -n ∧ m' = 1 - n) ∨ (m = 1 - n ∧ m' = -n) := by
  unfold counted at h; split_ifs at h <;> omega

/-! ### Ones that cancel -/

/-- How many zeros `1^m - 1^n` is on. -/
def lands (m n : ℕ) : ℚ := m / n

/-- **`1^n - 1^n` is `0`**, exactly. -/
theorem lands_self {n : ℕ} (hn : 1 ≤ n) : lands n n = 1 := div_self (by positivity)

/-- **It is always on some zeros**, so the value is `0`, and nothing is over a zero. -/
theorem lands_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : 0 < lands m n := by unfold lands; positivity

theorem lands_left {m m' n : ℕ} (hn : 1 ≤ n) (h : lands m n = lands m' n) : m = m' := by
  have : (n : ℚ) ≠ 0 := by positivity
  exact_mod_cast (div_left_inj' this).1 h

theorem lands_right {m n n' : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hn' : 1 ≤ n') (h : lands m n = lands m n') : n = n' := by
  have h0 : (m : ℚ) ≠ 0 := by positivity
  have h1 : (n : ℚ) ≠ 0 := by positivity
  have h2 : (n' : ℚ) ≠ 0 := by positivity
  unfold lands at h
  rw [div_eq_div_iff h1 h2] at h
  exact_mod_cast (mul_left_cancel₀ h0 h).symm

/-- After any division it still lands on some zeros: `1/1^2 - 1` is `0`. -/
theorem finished_first (m n k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) : 0 < lands (takes m n) k := lands_pos (takes_pos hm n) hk

theorem finished_example : lands (takes 1 2) 1 = 1 := by rw [one_over_ones]; exact lands_self le_rfl

/-- **Swapping the sides** turns the number of zeros over. -/
theorem lands_swap (m n : ℕ) : lands n m = (lands m n)⁻¹ := by unfold lands; rw [inv_div]

/-- **One `1` more on both sides moves it**, unless the counts were the same. So multiplying does not go through. -/
theorem lands_moves {m n : ℕ} (hn : 1 ≤ n) : lands (m + 1) (n + 1) = lands m n ↔ m = n := by
  have h1 : (n : ℚ) ≠ 0 := by positivity
  have h2 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  unfold lands
  rw [div_eq_div_iff h2 h1]
  push_cast
  constructor
  · intro h
    have : (m : ℚ) = n := by linear_combination -h
    exact_mod_cast this
  · rintro rfl; ring

/-! ### Values with counts -/

variable {K J : Type*} [Field K]

/-- The value: all the amounts together, whatever ones are in them. -/
def total (v : J →₀ K) : K := v.sum fun _ x => x

theorem total_add (v w : J →₀ K) : total (v + w) = total v + total w :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

/-- What does not cancel **can be undone**, counts and all. -/
theorem add_undo {v v' w : J →₀ K} (h : v + w = v' + w) : v = v' := add_right_cancel h

/-- Dividing by `1^n` leaves the value alone. -/
theorem total_takes (v : ℕ →₀ K) (n : ℕ) : total (v.mapDomain fun m => takes m n) = total v :=
  Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl

/-- And so does owing them. -/
theorem total_over (v : ℤ →₀ K) (n : ℤ) : total (v.mapDomain fun m => over m n) = total v :=
  Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl

end Distinctions.Ones
