import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A value and what cancelled

`7/7` says two things: the value is `1`, and a `7` cancelled. So carry those two instead of the pair: a **value**, which is
an ordinary number, and a **residue**.

* **Nothing is lost.** Fractions as written are values with residues, one to one (`Quot.kept`), and so are differences as
  written (`Diff.kept`).
* **Values combine as numbers do. Residues combine too, with whatever newly cancels** (`Quot.residue_mul`,
  `Quot.residue_add`, `Diff.residue_add`).
* **With one side kept, a product can be undone** (`Quot.undo`), unless that side is `0`.
* **`^` carries one level to the other**: `n ^ (a - b) = n ^ a / n ^ b` takes the value `v` to `n ^ v` and the residue `r` to
  `n ^ r` (`power_value`, `power_residue`). So `n ^ (1 - 1)` is `n/n` and `n ^ (2 - 2)` is `n²/n²`.
* `x * 0` keeps `x` exactly when the `0` is written `1 - 1` (`Diff.times_nothing`, `Diff.times_bare`). `1 ^ n` keeps nothing of
  `n` (`one_pow_forgets`).
-/

namespace Distinctions

/-! ## Fractions as written -/

namespace Quot

/-- The value of `p/q`. -/
def value (p q : ℤ) : ℚ := p / q

/-- What cancelled. -/
def residue (p q : ℤ) : ℤ := q / (value p q).den

variable {p q p' q' : ℤ}

/-- **The pair is its lowest terms, times what cancelled.** -/
theorem parts (hq : q ≠ 0) :
    residue p q * (value p q).num = p ∧ residue p q * (value p q).den = q := by
  have hd : ((value p q).den : ℤ) ∣ q := by
    rw [value]; exact_mod_cast Rat.den_dvd p q
  have h₂ : residue p q * (value p q).den = q := Int.ediv_mul_cancel hd
  refine ⟨?_, h₂⟩
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hD : ((value p q).den : ℚ) ≠ 0 := by exact_mod_cast (value p q).den_ne_zero
  have e : (value p q).num * (q : ℚ) = p * (value p q).den := by
    have := Rat.num_div_den (value p q)
    rw [div_eq_iff hD] at this
    rw [this, value]; field_simp
  have e : (value p q).num * q = p * (value p q).den := by exact_mod_cast e
  have hD : ((value p q).den : ℤ) ≠ 0 := by exact_mod_cast (value p q).den_ne_zero
  apply mul_right_cancel₀ hD
  linear_combination e + (value p q).num * h₂

/-- A value in lowest terms, times anything but `0`, is a pair with that value and that residue. -/
theorem of_parts (x : ℚ) {r : ℤ} (hr : r ≠ 0) :
    value (r * x.num) (r * x.den) = x ∧ residue (r * x.num) (r * x.den) = r := by
  have hv : value (r * x.num) (r * x.den) = x := by
    have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr
    rw [value]; push_cast
    rw [mul_div_mul_left _ _ hr', Rat.num_div_den]
  refine ⟨hv, ?_⟩
  rw [residue, hv]
  exact Int.mul_ediv_cancel _ (by exact_mod_cast x.den_ne_zero)

theorem residue_ne (hq : q ≠ 0) : residue p q ≠ 0 := fun h => hq (by rw [← (parts (p := p) hq).2, h, zero_mul])

/-- **Nothing is lost**: a fraction as written is a value and a residue, one to one. -/
def kept : {v : ℤ × ℤ // v.2 ≠ 0} ≃ ℚ × {r : ℤ // r ≠ 0} where
  toFun v := (value v.1.1 v.1.2, ⟨residue v.1.1 v.1.2, residue_ne v.2⟩)
  invFun k := ⟨(k.2.1 * k.1.num, k.2.1 * k.1.den), mul_ne_zero k.2.2 (by exact_mod_cast k.1.den_ne_zero)⟩
  left_inv v := Subtype.ext (Prod.ext (parts v.2).1 (parts v.2).2)
  right_inv k := Prod.ext (of_parts k.1 k.2.2).1 (Subtype.ext (of_parts k.1 k.2.2).2)

/-- The same value and the same residue is the same pair. -/
theorem ext (hq : q ≠ 0) (hq' : q' ≠ 0) (hv : value p q = value p' q') (hr : residue p q = residue p' q') :
    p = p' ∧ q = q' := by
  have h := kept.injective (a₁ := ⟨(p, q), hq⟩) (a₂ := ⟨(p', q'), hq'⟩) (Prod.ext hv (Subtype.ext hr))
  simpa using h

/-- What is common to both parts goes to the residue. -/
theorem common {r : ℤ} (hr : r ≠ 0) (hq : q ≠ 0) :
    value (r * p) (r * q) = value p q ∧ residue (r * p) (r * q) = r * residue p q := by
  have h := of_parts (value p q) (mul_ne_zero hr (residue_ne (p := p) hq))
  rwa [mul_assoc, mul_assoc, (parts hq).1, (parts hq).2] at h

theorem value_mul (p q p' q' : ℤ) : value (p * p') (q * q') = value p q * value p' q' := by
  simp only [value]; push_cast; rw [div_mul_div_comm]

theorem value_add (hq : q ≠ 0) (hq' : q' ≠ 0) : value (p * q' + p' * q) (q * q') = value p q + value p' q' := by
  have h : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have h' : (q' : ℚ) ≠ 0 := by exact_mod_cast hq'
  simp only [value]; push_cast; field_simp

/-- **Residues multiply, with what newly cancels** when the two values, in lowest terms, are multiplied. -/
theorem residue_mul (hq : q ≠ 0) (hq' : q' ≠ 0) : residue (p * p') (q * q') = residue p q * residue p' q' *
    residue ((value p q).num * (value p' q').num) ((value p q).den * (value p' q').den) := by
  obtain ⟨h₁, h₂⟩ := parts (p := p) hq
  obtain ⟨h₃, h₄⟩ := parts (p := p') hq'
  rw [← (common (mul_ne_zero (residue_ne (p := p) hq) (residue_ne (p := p') hq'))
    (mul_ne_zero (by exact_mod_cast (value p q).den_ne_zero) (by exact_mod_cast (value p' q').den_ne_zero))).2]
  congr 1
  · nth_rw 1 [← h₁, ← h₃]; ring
  · nth_rw 1 [← h₂, ← h₄]; ring

/-- And the same when fractions are added. -/
theorem residue_add (hq : q ≠ 0) (hq' : q' ≠ 0) : residue (p * q' + p' * q) (q * q') = residue p q * residue p' q' *
    residue ((value p q).num * (value p' q').den + (value p' q').num * (value p q).den)
      ((value p q).den * (value p' q').den) := by
  obtain ⟨h₁, h₂⟩ := parts (p := p) hq
  obtain ⟨h₃, h₄⟩ := parts (p := p') hq'
  rw [← (common (mul_ne_zero (residue_ne (p := p) hq) (residue_ne (p := p') hq'))
    (mul_ne_zero (by exact_mod_cast (value p q).den_ne_zero) (by exact_mod_cast (value p' q').den_ne_zero))).2]
  congr 1
  · linear_combination -h₁ * q' - residue p q * (value p q).num * h₄ - h₃ * q - residue p' q' * (value p' q').num * h₂
  · nth_rw 1 [← h₂, ← h₄]; ring

/-- **A product can be undone**: its value, its residue and one side settle the other side, as it was written. -/
theorem undo {s t s' t' : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0) (ht' : t' ≠ 0)
    (hv : value (p * s) (q * t) = value (p * s') (q * t')) (hr : residue (p * s) (q * t) = residue (p * s') (q * t')) :
    s = s' ∧ t = t' := by
  obtain ⟨h₁, h₂⟩ := ext (mul_ne_zero hq ht) (mul_ne_zero hq ht') hv hr
  exact ⟨mul_left_cancel₀ hp h₁, mul_left_cancel₀ hq h₂⟩

/-- **`x/x` is `1`, and `x` is what cancelled.** -/
theorem over_self {n : ℤ} (hn : n ≠ 0) : value n n = 1 ∧ residue n n = n := by
  simpa using of_parts 1 hn

/-- `2/3 * 3/2`: `1`, and `6` cancelled. -/
theorem two_thirds : value (2 * 3) (3 * 2) = 1 ∧ residue (2 * 3) (3 * 2) = 6 := over_self (by norm_num)

end Quot

/-! ## Differences as written -/

namespace Diff

/-- The value of `a - b`. -/
def value (a b : ℕ) : ℤ := a - b

/-- What cancelled. -/
def residue (a b : ℕ) : ℕ := min a b

/-- **Nothing is lost**, here too. -/
def kept : ℕ × ℕ ≃ ℤ × ℕ where
  toFun v := (value v.1 v.2, residue v.1 v.2)
  invFun k := (k.1.toNat + k.2, (-k.1).toNat + k.2)
  left_inv v := by ext <;> simp only [value, residue] <;> omega
  right_inv k := by ext <;> simp only [value, residue] <;> omega

theorem value_add (a b c d : ℕ) : value (a + c) (b + d) = value a b + value c d := by
  simp only [value]; push_cast; ring

/-- **Residues add, with what newly cancels.** -/
theorem residue_add (a b c d : ℕ) : residue (a + c) (b + d) = residue a b + residue c d +
    residue ((value a b).toNat + (value c d).toNat) ((-value a b).toNat + (-value c d).toNat) := by
  simp only [value, residue]; omega

/-- `(a - b) * (c - d)`, as written. -/
def times (v w : ℕ × ℕ) : ℕ × ℕ := (v.1 * w.1 + v.2 * w.2, v.1 * w.2 + v.2 * w.1)

theorem value_times (v w : ℕ × ℕ) : value (times v w).1 (times v w).2 = value v.1 v.2 * value w.1 w.2 := by
  simp only [value, times]; push_cast; ring

/-- **`x * (1 - 1)` is `x - x`**: the value is `0`, and `x` is what cancelled. -/
theorem times_nothing (x : ℕ) : kept (times (x, 0) (1, 1)) = (0, x) := by
  simp [kept, times, value, residue]

/-- With a `0` that nothing cancelled in, `x` is lost. -/
theorem times_bare (x : ℕ) : kept (times (x, 0) (0, 0)) = (0, 0) := by
  simp [kept, times, value, residue]

end Diff

/-! ## One level up -/

section

variable {n : ℕ}

/-- The pair `n ^ a / n ^ b` in parts. -/
theorem power_parts (hn : n ≠ 0) (a b : ℕ) :
    Quot.value ((n : ℤ) ^ a) ((n : ℤ) ^ b) = (n : ℚ) ^ Diff.value a b ∧
      Quot.residue ((n : ℤ) ^ a) ((n : ℤ) ^ b) = (n : ℤ) ^ Diff.residue a b := by
  have hz : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  refine ⟨by simp only [Quot.value, Diff.value]; push_cast; rw [zpow_sub₀ hq]; simp, ?_⟩
  rcases le_total b a with h | h
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    have := (Quot.of_parts ((n ^ c : ℕ) : ℚ) (pow_ne_zero b hz)).2
    rw [Rat.num_natCast, Rat.den_natCast] at this
    rw [Diff.residue, min_eq_right h, pow_add]
    simpa using this
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    have hc : 0 < n ^ c := pow_pos (Nat.pos_of_ne_zero hn) c
    have := (Quot.of_parts (((n ^ c : ℕ) : ℚ)⁻¹) (pow_ne_zero a hz)).2
    rw [Rat.inv_natCast_num_of_pos hc, Rat.inv_natCast_den_of_pos hc] at this
    rw [Diff.residue, min_eq_left h, pow_add]
    simpa using this

/-- **The value goes up as a power** of the value below. -/
theorem power_value (hn : n ≠ 0) (a b : ℕ) :
    Quot.value ((n : ℤ) ^ a) ((n : ℤ) ^ b) = (n : ℚ) ^ Diff.value a b := (power_parts hn a b).1

/-- **And so does the residue.** -/
theorem power_residue (hn : n ≠ 0) (a b : ℕ) :
    Quot.residue ((n : ℤ) ^ a) ((n : ℤ) ^ b) = (n : ℤ) ^ Diff.residue a b := (power_parts hn a b).2

/-- **`n ^ 0`, with the `0` as `k - k`**: `1`, and `n ^ k` cancelled. With `k = 1` it is `n/n`. -/
theorem power_nothing (hn : n ≠ 0) (k : ℕ) :
    Quot.value ((n : ℤ) ^ k) ((n : ℤ) ^ k) = 1 ∧ Quot.residue ((n : ℤ) ^ k) ((n : ℤ) ^ k) = (n : ℤ) ^ k :=
  Quot.over_self (pow_ne_zero k (by exact_mod_cast hn))

/-- `1 ^ n` is `1` with nothing cancelled, whatever `n` is. -/
theorem one_pow_forgets (a b : ℕ) : Quot.value (1 ^ a) (1 ^ b) = 1 ∧ Quot.residue (1 ^ a) (1 ^ b) = 1 := by
  simpa using Quot.over_self one_ne_zero

end

end Distinctions
