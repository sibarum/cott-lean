import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.LinearCombination

/-!
# Fractions that remember what was erased

A **memory** is a value and its residue together: amounts, sorted by how many zeros are multiplied into each. The amount with
no zero is the value. An amount may have zeros below it, as in `5 / 0`. Amounts are in any field.

`*` and `/` are the ordinary ones, so whatever is remembered can be divided out again (`mul_undo`, `there_and_back`). `+` is
`close`: amounts add level by level. **Values that cancel leave what cancelled on one zero, and zeros that cancel stay** where they
are. So `1 - 1` is `0` and `0 - 0` is `0`: the identity comes back exactly (`zeros_stay`).

* **A residue never changes a value** (`close_value`, `mul_value`), and nothing below zero is touched (`close_below`).
* **Closing can be undone** by whoever knows one side, unless zeros cancelled (`close_undo`). Then two sides can give one result, as two
  zeros less one and one less one do (`zeros_merge`). Their values are still the same (`close_undo_value`).
* With no zeros below, closing never leaves nothing (`close_ne_nothing`).
* `7 - 7` keeps `7` on one zero (`erase`), and multiplying by a number goes through (`close_scale`).
* **Going there and back by `+`** gives the value back, and remembers each time it passed `0` (`plus_and_back`).
* **An unordered pair** `{x, -x}` keeps `x` or `-x`, by which side comes first (`erase_other_way`). That is as much as its other
  closing says, and no less (`pair_remembers`).
* **Grouping changes what is remembered** and not the value (`grouping_matters`).
* Below zero, what cancels is gone. If it went up or stayed, `(5/0 + 3) - 5/0` would not be `3` (`past_a_pole`). So there `close` can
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

/-- What is left of two amounts that cancel: the left one, or the right if there is none. -/
noncomputable def keep (a b : K) : K := if a = 0 then b else a

/-- What the values bring to the first level above them: what cancelled, if they did. -/
noncomputable def up (a b : ℕ → K) (n : ℕ) : K := if n = 0 ∧ a 0 + b 0 = 0 then keep (a 0) (b 0) else 0

/-- What there is at each level besides the two amounts. Values that cancel go up onto one zero. Zeros that cancel stay. -/
noncomputable def carry (a b : ℕ → K) : ℕ → K
  | 0 => 0
  | n + 1 => up a b n + if a (n + 1) + b (n + 1) + up a b n = 0 then keep (a (n + 1)) (b (n + 1)) else 0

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

theorem on_add (n : ℤ) (x y : K) : on n x + on n y = on n (x + y) := by
  ext m
  by_cases h : m = n <;> simp [on, h]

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

/-- Nothing on a zero cancels, but for amounts that are not there. -/
def NoneStay (p q : Mem K) : Prop := ∀ n : ℕ,
  p.coeff (n + 1 : ℕ) + q.coeff (n + 1 : ℕ) + up (fun n => p.coeff n) (fun n => q.coeff n) n = 0 →
    keep (p.coeff (n + 1 : ℕ)) (q.coeff (n + 1 : ℕ)) = 0

/-- **Closing can be undone**, unless zeros cancelled. The value and what is below zero can be, always (`close_undo_value`). -/
theorem close_undo {p p' q : Mem K} (h : close p q = close p' q) (hp : NoneStay p q) (hp' : NoneStay p' q) : p = p' := by
  have h0 : p.coeff 0 = p'.coeff 0 := by
    have := congrArg (·.coeff 0) h
    simp only [close_value] at this
    linear_combination this
  have hu (n : ℕ) : up (fun n => p.coeff n) (fun n => q.coeff n) n = up (fun n => p'.coeff n) (fun n => q.coeff n) n := by
    simp [up, h0]
  have hc {r : Mem K} (hr : NoneStay r q) (n : ℕ) : carry (fun n => r.coeff n) (fun n => q.coeff n) (n + 1) =
      up (fun n => r.coeff n) (fun n => q.coeff n) n := by
    simp only [carry]
    split_ifs with e
    · rw [hr n e, add_zero]
    · rw [add_zero]
  ext n
  rcases lt_or_ge n 0 with hn | hn
  · have := congrArg (·.coeff n) h
    simp only [close_below _ _ hn] at this
    linear_combination this
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    cases m with
    | zero => exact h0
    | succ m =>
      have := congrArg (·.coeff ((m + 1 : ℕ) : ℤ)) h
      simp only [close_coeff, hc hp, hc hp', hu] at this
      linear_combination this

/-- The value of one side is always known from the other and the result. -/
theorem close_undo_value {p p' q : Mem K} (h : close p q = close p' q) : p.coeff 0 = p'.coeff 0 := by
  have := congrArg (·.coeff 0) h
  simp only [close_value] at this
  linear_combination this

/-- **Multiplying can be undone**, by anything that remembers something. A `0` with one zero counted does. -/
theorem mul_undo {p p' q : Mem K} (hq : q ≠ 0) (h : p * q = p' * q) : p = p' := mul_right_cancel₀ hq h

theorem keep_eq_zero {a b : K} : keep a b = 0 ↔ a = 0 ∧ b = 0 := by
  unfold keep; split_ifs with h <;> simp [h]

/-- **Closing never leaves nothing**, when one side has something with no zeros below. -/
theorem close_ne_nothing {m : ℕ} {p q : Mem K} (hm : p.coeff m ≠ 0 ∨ q.coeff m ≠ 0) : close p q ≠ 0 := by
  intro h
  have hz (n : ℕ) : p.coeff n + q.coeff n + carry (fun n => p.coeff n) (fun n => q.coeff n) n = 0 := by
    rw [← close_coeff, h, HahnSeries.coeff_zero]
  have above (n : ℕ) : (p.coeff (n + 1 : ℕ) = 0 ∧ q.coeff (n + 1 : ℕ) = 0) ∧
      up (fun n => p.coeff n) (fun n => q.coeff n) n = 0 := by
    have e := hz (n + 1)
    simp only [carry] at e
    split_ifs at e with s
    · have k := keep_eq_zero.1 (show keep (p.coeff (n + 1 : ℕ)) (q.coeff (n + 1 : ℕ)) = 0 by linear_combination e - s)
      exact ⟨k, by rw [k.1, k.2] at s; linear_combination s⟩
    · exact absurd (by linear_combination e) s
  cases m with
  | succ n => rcases hm with hm | hm; exacts [hm (above n).1.1, hm (above n).1.2]
  | zero =>
    have e := hz 0
    simp only [carry, add_zero] at e
    have u := (above 0).2
    simp only [up, true_and, if_pos e] at u
    rcases hm with hm | hm; exacts [hm (keep_eq_zero.1 u).1, hm (keep_eq_zero.1 u).2]

/-! ### What cancels -/

/-- Where nothing cancels, closing is adding. -/
theorem close_plain {p q : Mem K} (h : ∀ n : ℕ, p.coeff n + q.coeff n = 0 → p.coeff n = 0) : close p q = p + q := by
  have hk (n : ℕ) (e : p.coeff n + q.coeff n = 0) : keep (p.coeff n) (q.coeff n) = 0 := by
    have hp := h n e
    rw [hp, zero_add] at e
    simp [keep, hp, e]
  have hu (n : ℕ) : up (fun n => p.coeff n) (fun n => q.coeff n) n = 0 := by
    unfold up; split_ifs with e
    · exact hk 0 e.2
    · rfl
  have hc (n : ℕ) : carry (fun n => p.coeff n) (fun n => q.coeff n) n = 0 := by
    cases n with
    | zero => rfl
    | succ n =>
      simp only [carry, hu, add_zero, zero_add]
      split_ifs with e
      · exact hk (n + 1) e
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
      simp only [num, on, carry, up, keep, HahnSeries.coeff_add, HahnSeries.coeff_single]
      by_cases hx : x = 0 <;> by_cases hs : x + y = 0 <;> simp_all
    | m + 2 =>
      have h1 : ((m : ℤ) + 2) ≠ 0 := by omega
      have h3 : ((m : ℤ) + 2) ≠ 1 := by omega
      have h5 : ((m : ℤ) + 1 + 1) ≠ 0 := by omega
      simp [num, on, carry, up, keep, h1, h3, h5]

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
  have hkeep (a b : K) : keep (c * a) (c * b) = c * keep a b := by
    unfold keep; simp only [mul_eq_zero, hc, false_or]; split_ifs <;> rfl
  have h2 (a b : K) : c * a + c * b = 0 ↔ a + b = 0 := by rw [← mul_add, mul_eq_zero, or_iff_right hc]
  have hu (n : ℕ) : up (fun n => (num c * p).coeff n) (fun n => (num c * q).coeff n) n =
      c * up (fun n => p.coeff n) (fun n => q.coeff n) n := by
    simp only [up, hm, h2, hkeep]; split_ifs <;> simp
  have hk (n : ℕ) : carry (fun n => (num c * p).coeff n) (fun n => (num c * q).coeff n) n =
      c * carry (fun n => p.coeff n) (fun n => q.coeff n) n := by
    cases n with
    | zero => simp [carry]
    | succ n =>
      have h (a b k : K) : c * a + c * b + c * k = 0 ↔ a + b + k = 0 := by
        rw [← mul_add, ← mul_add, mul_eq_zero, or_iff_right hc]
      simp only [carry, hu]
      simp only [hm, h, hkeep]
      split_ifs <;> ring
  ext n
  rcases lt_or_ge n 0 with hn | hn
  · rw [hm, close_below _ _ hn, close_below _ _ hn, hm, hm, mul_add]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [hm, close_coeff, close_coeff, hk, hm, hm]
    ring

/-! ### Zeros that cancel stay -/

/-- **`0 - 0` is `0`**, and so for any amount on any number of zeros above none. So the identity comes back exactly. -/
theorem zeros_stay (n : ℕ) (x : K) : close (on (n + 1) x) (on (n + 1) (-x)) = on (n + 1) x := by
  ext m
  rcases lt_or_ge m 0 with hm | hm
  · rw [close_below _ _ hm]
    simp [on, HahnSeries.coeff_single_of_ne (show m ≠ n + 1 by omega)]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [close_coeff]
    cases m with
    | zero =>
      have h : (0 : ℤ) ≠ n + 1 := by omega
      simp [on, carry, HahnSeries.coeff_single_of_ne h]
    | succ m =>
      have h0 : (0 : ℤ) ≠ n + 1 := by omega
      by_cases h : m = n
      · subst h
        by_cases hx : x = 0 <;> simp [on, carry, up, keep, HahnSeries.coeff_single_of_ne h0, hx]
      · simp [on, carry, up, keep, HahnSeries.coeff_single_of_ne h0, h]

/-- **The price**: two zeros less one is one zero too, and so is one less one. From the result and what was taken away, the two
cannot be told apart. -/
theorem zeros_merge (n : ℕ) {x : K} (hx : x ≠ 0) :
    close (on (n + 1) (x + x)) (on (n + 1) (-x)) = close (on (n + 1) x) (on (n + 1) (-x)) := by
  rw [zeros_stay, close_plain, on_add, add_neg_cancel_right]
  intro m hm
  by_cases h : (m : ℤ) = n + 1
  · rw [h] at hm; simp [on, hx] at hm
  · simp [on, h]

/-! ### There and back -/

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
      simp only [num, on, carry, up, keep, HahnSeries.coeff_add, HahnSeries.coeff_single]
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hs : x + y = 0 <;> simp_all
    | 2 =>
      simp only [num, on, carry, up, keep, HahnSeries.coeff_add, HahnSeries.coeff_single]
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hs : x + y = 0 <;> simp_all
    | m + 3 =>
      have h1 : ((m : ℤ) + 3) ≠ 0 := by omega
      have h2 : ((m : ℤ) + 2) ≠ 0 := by omega
      have h3 : ((m : ℤ) + 3) ≠ 1 := by omega
      have h4 : ((m : ℤ) + 2) ≠ 1 := by omega
      have h5 : ((m : ℤ) + 2 + 1) ≠ 0 := by omega
      simp [num, on, carry, up, keep, h1, h2, h3, h5]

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
