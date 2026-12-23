import Distinctions.Residue
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Nothing, raised to `0/0`

An earlier algebra broke here. A count that takes in whatever is added to it, and a `^` that turns adding counts into
multiplying, leave one value unchanged by every power (`swallowed`): it is `0`, or every power is `1`.

Here `0/0` is not a count. It is a place where anything fits, and no count takes in the others (`no_count_swallows`). That
leaves the base.

* **As plain pairs, a base of `0` forgets.** `0 ^ (a - b)` is `0 ^ a / 0 ^ b`. Once something is taken away on both sides it
  is `0/0`, whatever the count was (`bare_open`).
* **Count the zeros that were multiplied**, and it does not. A number as written is `n * 0 ^ k`: `n` counts zeros that were added
  and `k` zeros that were multiplied. Pairs of those are a value and a residue, one to one (`kept`), and each has two parts:
  the residue of `Quot` and the residue of `Diff`. So `0 ^ (a - b)` keeps `a - b` in its value and what cancelled in its
  residue (`power_kept`), and nothing is special about `0/0` (`zeros_over_zeros`).
* **The memory is not a number.** `0 ^ 1` and `0 ^ (-1)` multiply to `1`, but no reading that takes the first to `0` can say so
  (`not_a_number`). Numbers are read off at the end (`Fits`), and reading early forgets (`read_early`).

A bare `0` below, with no zeros counted, is still left out, and there `0/0` stays open. What `+` does to these is not stated. That is where an invertible zero once gave `2 = 1`.
-/

namespace Distinctions.ZeroPower

/-- **The old collapse.** `k` is a count that nothing added to it changes. -/
theorem swallowed {A M : Type*} [Add A] [MonoidWithZero M] [IsLeftCancelMulZero M] (pow : A → M)
    (law : ∀ a b, pow (a + b) = pow a * pow b) {k : A} (hk : ∀ a, k + a = k) : pow k = 0 ∨ ∀ a, pow a = 1 := by
  refine or_iff_not_imp_left.2 fun h a => mul_left_cancel₀ h ?_
  rw [← law, hk, mul_one]

/-- No whole count does that. -/
theorem no_count_swallows : ¬ ∃ k : ℤ, ∀ a, k + a = k := fun ⟨k, h⟩ => by have := h 1; omega

/-! ### Without the memory -/

/-- `y` is `0 ^ (a - b)`, as the pair `0 ^ a / 0 ^ b`. -/
def Bare (a b : ℕ) (y : ℚ) : Prop := y * 0 ^ b = 0 ^ a

/-- Nothing on either side: `1/1`. -/
theorem bare_one {y : ℚ} : Bare 0 0 y ↔ y = 1 := by simp [Bare]

/-- `0 ^ a` is `0`. -/
theorem bare_zero {a : ℕ} {y : ℚ} (ha : a ≠ 0) : Bare a 0 y ↔ y = 0 := by simp [Bare, ha]

/-- `1 / 0 ^ b`: nothing fits. -/
theorem bare_none {b : ℕ} {y : ℚ} (hb : b ≠ 0) : ¬ Bare 0 b y := by simp [Bare, hb]

/-- **Anything fits, whatever the count was.** `0 ^ (2 - 1)` and `0 ^ (1 - 2)` say the same. -/
theorem bare_open {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (y : ℚ) : Bare a b y := by simp [Bare, ha, hb]

/-! ### With it -/

/-- A value `x * 0 ^ k`: a fraction, and how many zeros are multiplied into it. -/
abbrev Num := ℚ × Multiplicative ℤ

/-- `x * 0 ^ k`. -/
def num (x : ℚ) (k : ℤ) : Num := (x, .ofAdd k)

theorem num_mul (x y : ℚ) (j k : ℤ) : num x j * num y k = num (x * y) (j + k) := rfl

/-- A pair `(p * 0 ^ j) / (q * 0 ^ k)`, as written. -/
abbrev Written := {v : ℤ × ℤ // v.2 ≠ 0} × (ℕ × ℕ)

/-- **Nothing is lost.** What is written is a value and a residue, one to one. The residue has a scale, and a number of zeros. -/
def kept : Written ≃ Num × ({r : ℤ // r ≠ 0} × ℕ) :=
  ((Quot.kept.prodCongr (Diff.kept.trans (Multiplicative.ofAdd.prodCongr (.refl _)))).trans (.prodProdProdComm _ _ _ _))

theorem kept_apply (v : {v : ℤ × ℤ // v.2 ≠ 0}) (j k : ℕ) :
    kept (v, (j, k)) = (num (Quot.value v.1.1 v.1.2) (Diff.value j k), (Quot.kept v).2, Diff.residue j k) := rfl

/-- `0 ^ a / 0 ^ b`. -/
def zeroPow (a b : ℕ) : Written := (⟨(1, 1), one_ne_zero⟩, (a, b))

/-- **`^` hands its count over unchanged**: the value of the count to the value, and its residue to the residue. -/
theorem power_kept (a b : ℕ) : (kept (zeroPow a b)).1 = num 1 (Diff.value a b) ∧
    (kept (zeroPow a b)).2.2 = Diff.residue a b := by
  simp [zeroPow, kept_apply, Quot.value]

/-- So the count can be read back, exactly as it was written. -/
theorem zeroPow_injective {a b a' b' : ℕ} (h : kept (zeroPow a b) = kept (zeroPow a' b')) : a = a' ∧ b = b' := by
  simpa [zeroPow] using kept.injective h

/-- Adding counts is multiplying, for every count, and nothing collapses. -/
theorem law (j k : ℤ) : num 1 (j + k) = num 1 j * num 1 k := by simp [num_mul]

/-- **Zeros over zeros.** `n` zeros over `m` zeros is `n / m`, and what cancelled is one zero and the scale. -/
theorem zeros_over_zeros (n : ℤ) {m : ℤ} (hm : m ≠ 0) :
    (kept (⟨(n, m), hm⟩, (1, 1))).1 = num (n / m) 0 ∧ (kept (⟨(n, m), hm⟩, (1, 1))).2.2 = 1 := by
  simp [kept_apply, Quot.value, Diff.value, Diff.residue]

/-- `0 ^ (0/0)`, where the `0/0` is six zeros over three: it is `0 ^ 2`. -/
theorem six_over_three : (kept (⟨(6, 3), by norm_num⟩, (1, 1))).1 = num 2 0 ∧ num 1 2 = num 1 1 * num 1 1 := by
  refine ⟨?_, law 1 1⟩
  rw [(zeros_over_zeros 6 _).1]
  norm_num

/-! ### Reading a number off -/

/-- `y` fits `x * 0 ^ k`, with zeros below where `k` is below `0`. -/
def Fits (z : Num) (y : ℚ) : Prop := y * 0 ^ (-z.2.toAdd).toNat = z.1 * 0 ^ z.2.toAdd.toNat

theorem fits_zero (x : ℚ) {k : ℤ} (hk : 0 < k) (y : ℚ) : Fits (num x k) y ↔ y = 0 := by
  have h1 : (-k).toNat = 0 := by omega
  have h2 : k.toNat ≠ 0 := by omega
  simp [Fits, num, h1, h2]

theorem fits_self (x y : ℚ) : Fits (num x 0) y ↔ y = x := by simp [Fits, num]

/-- Below zero nothing fits, unless a bare `0` is on top as well. Then anything does. -/
theorem fits_none (x : ℚ) {k : ℤ} (hk : k < 0) (y : ℚ) : Fits (num x k) y ↔ x = 0 := by
  have h1 : (-k).toNat ≠ 0 := by omega
  have h2 : k.toNat = 0 := by omega
  simp [Fits, num, h1, h2, eq_comm]

/-- `x ^ 0 = x / x` for `x = 0`: with the zeros counted it is `1`, and as a bare pair anything. -/
theorem zero_to_none (y : ℚ) : (Fits (kept (zeroPow 1 1)).1 y ↔ y = 1) ∧ Bare 1 1 y :=
  ⟨by rw [(power_kept 1 1).1]; exact fits_self 1 y, bare_open one_ne_zero one_ne_zero y⟩

/-- **The memory is not a number.** In numbers, or anything like them, what `0` is multiplied by never gives `1`. -/
theorem not_a_number {M : Type*} [MonoidWithZero M] [Nontrivial M] (read : Num →* M) : read (num 1 1) ≠ 0 := by
  intro h
  have : read (num 1 1 * num 1 (-1)) = 1 := by
    rw [num_mul, one_mul, show (1 : ℤ) + -1 = 0 by norm_num]; exact map_one read
  rw [map_mul, h, zero_mul] at this
  exact zero_ne_one this

/-- Reading early forgets: `0 ^ 1` and `0 ^ 2` read the same, and are different once a zero is taken from each. -/
theorem read_early : (∀ y, Fits (num 1 1) y ↔ Fits (num 1 2) y) ∧
    ¬ ∀ y, Fits (num 1 1 * num 1 (-1)) y ↔ Fits (num 1 2 * num 1 (-1)) y := by
  refine ⟨fun y => by rw [fits_zero _ one_pos, fits_zero _ two_pos], fun h => ?_⟩
  have := h 1
  rw [num_mul, num_mul, show (1 : ℤ) + -1 = 0 by norm_num, show (2 : ℤ) + -1 = 1 by norm_num, fits_self,
    fits_zero _ one_pos] at this
  norm_num at this

/-- Within the counts that are not below `0`, numbers may be read at any time. -/
theorem fits_mul {x y a b : ℚ} {j k : ℤ} (hj : 0 ≤ j) (hk : 0 ≤ k) (ha : Fits (num x j) a) (hb : Fits (num y k) b) :
    Fits (num x j * num y k) (a * b) := by
  rw [num_mul]
  rcases hj.eq_or_lt with rfl | hj
  · rw [fits_self] at ha
    rcases hk.eq_or_lt with rfl | hk
    · rw [fits_self] at hb
      rw [add_zero, fits_self, ha, hb]
    · rw [fits_zero _ hk] at hb
      rw [fits_zero _ (by omega), hb, mul_zero]
  · rw [fits_zero _ hj] at ha
    rw [fits_zero _ (by omega), ha, zero_mul]

end Distinctions.ZeroPower
