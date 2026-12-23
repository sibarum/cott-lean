import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.LinearCombination

/-!
# Fractions that remember what was erased

A **memory** is a value and its residue together: amounts, sorted by how many zeros are multiplied into each. The amount with
no zero is the value. An amount may have zeros below it, as in `5 / 0`. Amounts are in any field.

`x` and `/` are the ordinary ones, so whatever is remembered can be divided out again (`mul_undo`, `there_and_back`). `+` is
`close`: amounts add level by level, and **where they cancel, what cancelled goes up one level**, with one zero more.

* **A residue never changes a value** (`close_value`, `mul_value`), and nothing below zero is touched (`close_below`).
* **Closing can be undone** by whoever knows one side (`close_undo`), and with no zeros below, closing never leaves nothing
  (`close_ne_nothing`). So if a typed `0` counts as one zero, nothing is ever forgotten.
* `7 - 7` keeps `7` on one zero (`erase`), and multiplying by a number goes through (`close_scale`).
* **Going there and back by `+`** gives the value back, and remembers each time it passed `0` (`plus_and_back`).
* **An unordered pair** `{x, -x}` keeps `x` or `-x`, by which side comes first (`erase_other_way`). That is as much as its other
  closing says, and no less (`pair_remembers`).
* **Grouping changes what is remembered** and not the value (`grouping_matters`).
* Cancelling *below* zero moves nothing up. If it did, `(5/0 + 3) - 5/0` would be `8` (`past_a_pole`). So there `close` can
  forget (`below_forgets`).
-/

namespace Distinctions.Memory

open PowerSeries HahnSeries
open scoped Classical

variable {K : Type*} [Field K]

/-- A value and its residue. -/
abbrev Mem (K : Type*) [Field K] := LaurentSeries K

/-- A number, with nothing to remember. -/
noncomputable def num (x : K) : Mem K := HahnSeries.single 0 x

/-- `x` with `n` zeros multiplied in, or below it when `n` is below `0`. -/
noncomputable def on (n : ℤ) (x : K) : Mem K := HahnSeries.single n x

/-- What goes up from each level to the next: nothing, unless what is there cancels. -/
noncomputable def carry (a b : ℕ → K) : ℕ → K
  | 0 => 0
  | n + 1 => if a n + b n + carry a b n = 0 then (if a n = 0 then b n else a n) else 0

/-- Closing two sides by `+`. -/
noncomputable def close (p q : Mem K) : Mem K :=
  p + q + HahnSeries.ofPowerSeries ℤ K (PowerSeries.mk (carry (fun n => p.coeff n) (fun n => q.coeff n)))

theorem close_coeff (p q : Mem K) (n : ℕ) : (close p q).coeff n =
    p.coeff n + q.coeff n + carry (fun n => p.coeff n) (fun n => q.coeff n) n := by
  simp [close, HahnSeries.ofPowerSeries_apply_coeff]

/-- **Zeros below are only added.** -/
theorem close_below (p q : Mem K) {n : ℤ} (hn : n < 0) : (close p q).coeff n = p.coeff n + q.coeff n := by
  have := PowerSeries.coeff_coe (PowerSeries.mk (carry (fun n => p.coeff n) (fun n => q.coeff n))) n
  rw [if_pos hn] at this
  rw [close, HahnSeries.coeff_add, HahnSeries.coeff_add]
  simpa using this

/-! ### Values -/

/-- **The value of a sum is the sum of the values**, whatever is remembered. -/
theorem close_value (p q : Mem K) : (close p q).coeff 0 = p.coeff 0 + q.coeff 0 := by
  simpa [carry] using close_coeff p q 0

/-- And of a product, the product, when no zeros are below. -/
theorem mul_value (p q : PowerSeries K) :
    ((p : Mem K) * (q : Mem K)).coeff 0 = (p : Mem K).coeff 0 * (q : Mem K).coeff 0 := by
  have h (r : PowerSeries K) : (r : Mem K).coeff 0 = PowerSeries.constantCoeff r := by
    simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) r 0
  rw [← map_mul, h, h, h, map_mul]

/-! ### Nothing is lost -/

/-- **Closing can be undone.** -/
theorem close_undo {p p' q : Mem K} (h : close p q = close p' q) : p = p' := by
  have key (n : ℕ) : carry (fun n => p.coeff n) (fun n => q.coeff n) n =
      carry (fun n => p'.coeff n) (fun n => q.coeff n) n ∧ p.coeff n = p'.coeff n := by
    have step (n : ℕ) (hc : carry (fun n => p.coeff n) (fun n => q.coeff n) n =
        carry (fun n => p'.coeff n) (fun n => q.coeff n) n) : p.coeff n = p'.coeff n := by
      have := congrArg (·.coeff (n : ℤ)) h
      simp only [close_coeff, hc] at this
      linear_combination this
    induction n with
    | zero => exact ⟨rfl, step 0 rfl⟩
    | succ n ih =>
      have : carry (fun n => p.coeff n) (fun n => q.coeff n) (n + 1) =
          carry (fun n => p'.coeff n) (fun n => q.coeff n) (n + 1) := by simp only [carry, ih.1, ih.2]
      exact ⟨this, step _ this⟩
  ext n
  rcases lt_or_ge n 0 with hn | hn
  · have := congrArg (·.coeff n) h
    simp only [close_below _ _ hn] at this
    linear_combination this
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact (key m).2

/-- **Multiplying can be undone**, by anything that remembers something. A `0` with one zero counted does. -/
theorem mul_undo {p p' q : Mem K} (hq : q ≠ 0) (h : p * q = p' * q) : p = p' := mul_right_cancel₀ hq h

/-- Both sides stop: nothing has `N` zeros or more. -/
def Ends (N : ℕ) (p : Mem K) : Prop := ∀ n : ℕ, N ≤ n → p.coeff n = 0

/-- What stops still stops, at most one level higher. -/
theorem close_ends {N : ℕ} {p q : Mem K} (hp : Ends N p) (hq : Ends N q) : Ends (N + 1) (close p q) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h₁ := hp m (by omega); have h₂ := hq m (by omega)
  rw [close_coeff, hp _ (by omega), hq _ (by omega)]
  simp [carry, h₁, h₂]

/-- **Closing never leaves nothing**, when both sides stop and one has something with no zeros below. -/
theorem close_ne_nothing {N m : ℕ} {p q : Mem K} (hp : Ends N p) (hq : Ends N q)
    (hm : p.coeff m ≠ 0 ∨ q.coeff m ≠ 0) : close p q ≠ 0 := by
  intro h
  have hz (n : ℕ) : p.coeff n + q.coeff n + carry (fun n => p.coeff n) (fun n => q.coeff n) n = 0 := by
    rw [← close_coeff, h, HahnSeries.coeff_zero]
  have up (n : ℕ) (h : p.coeff n ≠ 0 ∨ q.coeff n ≠ 0 ∨ carry (fun n => p.coeff n) (fun n => q.coeff n) n ≠ 0) :
      carry (fun n => p.coeff n) (fun n => q.coeff n) (n + 1) ≠ 0 := by
    have e := hz n
    simp only [carry, if_pos e]
    split_ifs with ha
    · intro hb; simp_all
    · exact ha
  have all (k : ℕ) : carry (fun n => p.coeff n) (fun n => q.coeff n) (m + 1 + k) ≠ 0 := by
    induction k with
    | zero => exact up m (by tauto)
    | succ k ih => exact up _ (.inr (.inr ih))
  have hN := hz (m + 1 + N)
  rw [hp _ (by omega), hq _ (by omega), zero_add, zero_add] at hN
  exact all N hN

/-! ### What cancels -/

/-- Where nothing cancels, closing is adding. -/
theorem close_plain {p q : Mem K} (h : ∀ n : ℕ, p.coeff n + q.coeff n = 0 → p.coeff n = 0) : close p q = p + q := by
  have hc (n : ℕ) : carry (fun n => p.coeff n) (fun n => q.coeff n) n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [carry, ih, add_zero]
      split_ifs with h₁ h₂
      · simpa [h₂] using h₁
      · exact absurd (h n h₁) h₂
      · rfl
  have : PowerSeries.mk (carry (fun n => p.coeff n) (fun n => q.coeff n)) = 0 := by ext n; simp [hc]
  rw [close, this, map_zero, add_zero]

/-- Two numbers. -/
theorem close_num (x y : K) : close (num x) (num y) = num (x + y) + on 1 (if x + y = 0 then x else 0) := by
  ext n
  rcases lt_or_ge n 0 with hn | hn
  · rw [close_below _ _ hn]
    simp [num, on, HahnSeries.coeff_single_of_ne hn.ne, HahnSeries.coeff_single_of_ne (show n ≠ 1 by omega)]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [close_coeff]
    match m with
    | 0 => simp [num, on, carry]
    | 1 =>
      simp only [num, on, carry, HahnSeries.coeff_add, HahnSeries.coeff_single]
      by_cases hx : x = 0 <;> by_cases hs : x + y = 0 <;> simp_all
    | m + 2 =>
      have h1 : ((m : ℤ) + 2) ≠ 0 := by omega
      have h2 : ((m : ℤ) + 1) ≠ 0 := by omega
      have h3 : ((m : ℤ) + 2) ≠ 1 := by omega
      simp [num, on, carry, HahnSeries.coeff_single, h1, h2, h3]

/-- **`x - x` erases**: the value is `0`, and `x` is kept with one zero. -/
theorem erase (x : K) : close (num x) (num (-x)) = on 1 x := by
  rw [close_num]; simp [num]

/-- **An unordered pair.** The other way round it keeps `-x`. -/
theorem erase_other_way (x : K) : close (num (-x)) (num x) = on 1 (-x) := by
  rw [close_num]; simp [num]

/-- `x` up to its sign is what the pair's other closing says. -/
theorem pair_remembers {x y : K} : x * -x = y * -y ↔ y = x ∨ y = -x := by
  rw [mul_neg, mul_neg, neg_inj, eq_comm]
  exact mul_self_eq_mul_self_iff

/-- **Multiplying by a number goes through**: `7 - 7` times `3` is `21 - 21`. -/
theorem close_scale {c : K} (hc : c ≠ 0) (p q : Mem K) : num c * close p q = close (num c * p) (num c * q) := by
  have hm (r : Mem K) (n : ℤ) : (num c * r).coeff n = c * r.coeff n := by simp [num]
  have hk (n : ℕ) : carry (fun n => (num c * p).coeff n) (fun n => (num c * q).coeff n) n =
      c * carry (fun n => p.coeff n) (fun n => q.coeff n) n := by
    induction n with
    | zero => simp [carry]
    | succ n ih =>
      have h (a b k : K) : c * a + c * b + c * k = 0 ↔ a + b + k = 0 := by
        rw [← mul_add, ← mul_add, mul_eq_zero, or_iff_right hc]
      rw [carry, ih, hm, hm, h, carry]
      simp only [mul_eq_zero, hc, false_or]
      split_ifs <;> simp
  ext n
  rcases lt_or_ge n 0 with hn | hn
  · rw [hm, close_below _ _ hn, close_below _ _ hn, hm, hm, mul_add]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [hm, close_coeff, close_coeff, hk, hm, hm]
    ring

/-! ### There and back -/

theorem on_add (n : ℤ) (x y : K) : on n x + on n y = on n (x + y) := by
  ext m
  by_cases h : m = n <;> simp [on, h]

theorem on_mul (m n : ℤ) (x y : K) : on m x * on n y = on (m + n) (x * y) := by simp [on]

theorem on_ne_zero (n : ℤ) {x : K} (hx : x ≠ 0) : on n x ≠ 0 := by simpa [on] using hx

/-- **By `x`**: divided by `7 - 7`, and multiplied by it again, `5` is `5`. -/
theorem there_and_back (p : Mem K) {y : K} (hy : y ≠ 0) : p / on 1 y * on 1 y = p :=
  div_mul_cancel₀ _ (on_ne_zero 1 hy)

/-- `21` zeros over `7` zeros was `3`. -/
theorem zeros_over_zeros (x : K) {y : K} (hy : y ≠ 0) : on 1 x / on 1 y = num (x / y) := by
  rw [div_eq_iff (on_ne_zero 1 hy), num, ← on, on_mul, zero_add, div_mul_cancel₀ _ hy]

/-- **By `+`**: adding `y` and taking it away gives `x`, and remembers `x` if the sum was `0`, and `y` if `x` is `0`. -/
theorem plus_and_back (x y : K) : close (close (num x) (num y)) (num (-y)) =
    num x + on 1 ((if x + y = 0 then x else 0) + if x = 0 then y else 0) := by
  rw [close_num]
  ext n
  rcases lt_or_ge n 0 with hn | hn
  · rw [close_below _ _ hn]
    simp [num, on, HahnSeries.coeff_single_of_ne hn.ne, HahnSeries.coeff_single_of_ne (show n ≠ 1 by omega)]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [close_coeff]
    match m with
    | 0 => simp [num, on, carry]
    | 1 =>
      simp only [num, on, carry, HahnSeries.coeff_add, HahnSeries.coeff_single]
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hs : x + y = 0 <;> simp_all
    | 2 =>
      simp only [num, on, carry, HahnSeries.coeff_add, HahnSeries.coeff_single]
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hs : x + y = 0 <;> simp_all
    | m + 3 =>
      have h1 : ((m : ℤ) + 3) ≠ 0 := by omega
      have h2 : ((m : ℤ) + 2) ≠ 0 := by omega
      have h3 : ((m : ℤ) + 3) ≠ 1 := by omega
      have h4 : ((m : ℤ) + 2) ≠ 1 := by omega
      simp [num, on, carry, HahnSeries.coeff_single, h1, h2, h3, h4]

/-- **Grouping changes what is remembered.** `(x - x) + y` keeps `x`, and `x + (-x + y)` nothing. The value is `y` both ways. -/
theorem grouping_matters {x y : K} (hy : y ≠ 0) (h : y ≠ x) :
    close (close (num x) (num (-x))) (num y) = num y + on 1 x ∧ close (num x) (close (num (-x)) (num y)) = num y := by
  constructor
  · rw [erase, close_plain, add_comm]
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp [on]
    · simpa [num, on, HahnSeries.coeff_single, h0] using hn
  · have h' : -x + y ≠ 0 := fun e => h (by linear_combination e)
    rw [close_num (-x) y, if_neg h', show on 1 (0 : K) = 0 by simp [on], add_zero, close_num, add_neg_cancel_left, if_neg hy]
    simp [on]

/-! ### Below zero -/

/-- **Past a pole and back**: `(x/0 + y) - x/0` is `y`. Had the `x` that cancels gone up, it would be `x + y`. -/
theorem past_a_pole (x y : K) : close (close (on (-1) x) (num y)) (on (-1) (-x)) = num y := by
  have h (r : K) (n : ℕ) : (on (-1) r).coeff n = 0 := HahnSeries.coeff_single_of_ne (by omega)
  rw [close_plain (fun n _ => h x n), close_plain (fun n => by rw [h (-x) n, add_zero]; exact id)]
  rw [add_right_comm, on_add]
  simp [on]

/-- So there closing can forget: `x/0 - x/0` keeps nothing. -/
theorem below_forgets (x : K) : close (on (-1) x) (on (-1) (-x)) = 0 := by
  have h (r : K) (n : ℕ) : (on (-1) r).coeff n = 0 := HahnSeries.coeff_single_of_ne (by omega)
  rw [close_plain (fun n _ => h x n), on_add]
  simp [on]

end Distinctions.Memory
