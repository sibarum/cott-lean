import Distinctions.Kept
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Powers of negative and imaginary numbers

`(-2)^(1/2)` is asked for by a power, and the power laws do not all hold for it. Something is forgotten: `(-1)^2` is `1`, and `1` does not say that
it came by going half way round twice.

* **The laws clash** (`powers_clash`, `products_clash`), in any numbers where `1` is not `-1`.
* **Let a number keep its half turns, and every law holds** (`pow_pow`, `mul_pow`, `pow_add`, `pow_one`). Such a number is a size and a count, and nothing
  is divided out. The clash comes only from reading it as a value and forgetting the count.
* **What a value forgets is whole turns** (`same_value`), **and what goes wrong is exactly those** (`off_by_turns`). For two negative numbers the
  product law is off by one full turn, taken to the power (`product_off`).
* **It can be kept.** For exponents with a common denominator `n` one new value is enough, a loop `x^n = b`, over any numbers and for any `b` that can
  be undone (`root_kept`). For all fractions of a turn at once the complex numbers have room (`half_turns_exist`).
* **`i` is a count of one half** (`quarter_pow`, `quarter_root`), and nothing new is needed for its powers.
* **Imaginary exponents** keep every law too (`kept_laws`), but there a forgotten turn changes the size: `i^i` is a real number, and a different one for each
  count (`i_to_i`, `i_to_i_apart`).
-/

namespace Distinctions.HalfTurns

universe w

/-! ## The clash -/

/-- **A power of a power cannot be the power by the product**, for all numbers, if `b^1` is `b` and `b^2` is `b * b`. -/
theorem powers_clash {A : Type*} [CommRing A] (h : (1 : A) ≠ -1) :
    ¬ ∃ p : A → ℚ → A, (∀ b, p b 1 = b) ∧ (∀ b, p b 2 = b * b) ∧ ∀ b r s, p (p b r) s = p b (r * s) := by
  rintro ⟨p, one, two, law⟩
  have a := law 1 2 (1 / 2)
  have b := law (-1) 2 (1 / 2)
  rw [two, show (2 : ℚ) * (1 / 2) = 1 by norm_num, one] at a b
  rw [mul_one] at a
  rw [neg_mul_neg, mul_one] at b
  exact h (a.symm.trans b)

/-- **Nor can powers go through products**, if exponents add. -/
theorem products_clash {A : Type*} [CommRing A] (h : (1 : A) ≠ -1) :
    ¬ ∃ p : A → ℚ → A, (∀ b, p b 1 = b) ∧ (∀ b r s, p b (r + s) = p b r * p b s) ∧ ∀ b c r, p (b * c) r = p b r * p c r := by
  rintro ⟨p, one, add, law⟩
  have half : ∀ b, p b (1 / 2) * p b (1 / 2) = b := fun b => by rw [← add, show (1 / 2 + 1 / 2 : ℚ) = 1 by norm_num, one]
  have a := law 1 1 (1 / 2)
  have b := law (-1) (-1) (1 / 2)
  rw [half, mul_one] at a
  rw [half, neg_mul_neg, mul_one] at b
  exact h (a.symm.trans b)

/-! ## Numbers that keep their half turns -/

/-- A size above zero, and how many half turns, forward or back. The count may be a fraction. -/
@[ext]
structure Turned where
  size : ℝ
  turns : ℚ
  pos : 0 < size

namespace Turned

noncomputable instance : Mul Turned := ⟨fun x y => ⟨x.size * y.size, x.turns + y.turns, mul_pos x.pos y.pos⟩⟩

noncomputable instance : One Turned := ⟨⟨1, 0, one_pos⟩⟩

/-- A power takes the size to that power, and takes that share of the turns. -/
noncomputable instance : Pow Turned ℚ := ⟨fun x r => ⟨x.size ^ (r : ℝ), x.turns * r, Real.rpow_pos_of_pos x.pos _⟩⟩

variable (x y : Turned) (r s : ℚ)

@[simp] theorem mul_size : (x * y).size = x.size * y.size := rfl
@[simp] theorem mul_turns : (x * y).turns = x.turns + y.turns := rfl
@[simp] theorem one_size : (1 : Turned).size = 1 := rfl
@[simp] theorem one_turns : (1 : Turned).turns = 0 := rfl
@[simp] theorem pow_size : (x ^ r).size = x.size ^ (r : ℝ) := rfl
@[simp] theorem pow_turns : (x ^ r).turns = x.turns * r := rfl

/-- **Every law holds.** A power of a power is the power by the product. -/
theorem pow_pow : (x ^ r) ^ s = x ^ (r * s) := by
  ext
  · simp [Real.rpow_mul x.pos.le]
  · simp [mul_assoc]

/-- Powers go through products. -/
theorem mul_pow : (x * y) ^ r = x ^ r * y ^ r := by
  ext
  · simp [Real.mul_rpow x.pos.le y.pos.le]
  · simp [add_mul]

/-- Exponents add. -/
theorem pow_add : x ^ (r + s) = x ^ r * x ^ s := by
  ext
  · simp [Real.rpow_add x.pos]
  · simp [mul_add]

theorem pow_one : x ^ (1 : ℚ) = x := by ext <;> simp

theorem pow_zero : x ^ (0 : ℚ) = 1 := by ext <;> simp

theorem one_pow : (1 : Turned) ^ r = 1 := by ext <;> simp

/-- So everything can be undone, and every root can be taken: `x^(1/n)` is the one number whose `n`th power is `x`. -/
theorem root_iff {r : ℚ} (hr : r ≠ 0) : y ^ r = x ↔ y = x ^ r⁻¹ := by
  constructor
  · rintro rfl; rw [pow_pow, mul_inv_cancel₀ hr, pow_one]
  · rintro rfl; rw [pow_pow, inv_mul_cancel₀ hr, pow_one]

end Turned

/-! ## Reading them as values -/

/-- Powers of `-1`: exponents add, and `1` gives `-1`. -/
structure Powers {A : Type*} [CommRing A] (u : ℚ → A) : Prop where
  add : ∀ r s, u (r + s) = u r * u s
  one : u 1 = -1

namespace Powers

variable {A : Type*} [CommRing A] {u : ℚ → A} (h : Powers u)
include h

theorem zero : u 0 = 1 := by
  have a := h.add 0 1
  rw [zero_add, h.one, mul_neg, mul_one, neg_inj] at a
  exact a.symm

theorem undo (r : ℚ) : u r * u (-r) = 1 := by rw [← h.add, add_neg_cancel, h.zero]

theorem two : u 2 = 1 := by rw [show (2 : ℚ) = 1 + 1 by norm_num, h.add, h.one, neg_mul_neg, one_mul]

/-- A whole count is only told as odd or even. -/
theorem whole (n : ℤ) : u n = if Even n then 1 else -1 := by
  have full : ∀ k : ℤ, u (2 * k) = 1 := by
    intro k
    induction k using Int.induction_on with
    | zero => simp [h.zero]
    | succ k ih => push_cast at ih ⊢; rw [mul_add, h.add, ih, mul_one, h.two, one_mul]
    | pred k ih =>
      have a := h.add (2 * ((-(k : ℤ) - 1 : ℤ) : ℚ)) 2
      rw [h.two, mul_one, show 2 * ((-(k : ℤ) - 1 : ℤ) : ℚ) + 2 = 2 * ((-(k : ℤ) : ℤ) : ℚ) by push_cast; ring, ih] at a
      exact a.symm
  split_ifs with e
  · obtain ⟨k, rfl⟩ := e
    rw [← two_mul, Int.cast_mul]; exact full k
  · obtain ⟨k, rfl⟩ := Int.not_even_iff_odd.1 e
    rw [Int.cast_add, Int.cast_mul, h.add, Int.cast_one, h.one]
    have := full k
    push_cast
    rw [this, one_mul]

end Powers

section Value
variable {A : Type*} [CommRing A] [Algebra ℝ A] {u : ℚ → A}

/-- The value: the size, turned. -/
noncomputable def value (u : ℚ → A) (x : Turned) : A := u x.turns * algebraMap ℝ A x.size

theorem value_mul (h : Powers u) (x y : Turned) : value u (x * y) = value u x * value u y := by
  simp only [value, Turned.mul_size, Turned.mul_turns, h.add, map_mul]; ring

/-- With no turns it is the size, and with one half turn its negative. So every number but `0` is there. -/
theorem value_plain (h : Powers u) {a : ℝ} (ha : 0 < a) :
    value u ⟨a, 0, ha⟩ = algebraMap ℝ A a ∧ value u ⟨a, 1, ha⟩ = algebraMap ℝ A (-a) := by
  simp [value, h.zero, h.one]

/-- With no turns, powers are the ones there always were. -/
theorem value_pow_plain (h : Powers u) {a : ℝ} (ha : 0 < a) (r : ℚ) : value u ((⟨a, 0, ha⟩ : Turned) ^ r) = algebraMap ℝ A (a ^ (r : ℝ)) := by
  simp [value, h.zero]

/-- The `n`th power of a value is what multiplying it `n` times gives. -/
theorem value_pow_nat (h : Powers u) (x : Turned) (n : ℕ) : value u (x ^ (n : ℚ)) = value u x ^ n := by
  induction n with
  | zero => simp [Turned.pow_zero, value, h.zero]
  | succ n ih => rw [Nat.cast_succ, Turned.pow_add, value_mul h, ih, Turned.pow_one, pow_succ]

/-- **So every power by a fraction is a root**: `x^(m/n)`, taken `n` times, is `x^m`. -/
theorem value_root (h : Powers u) (x : Turned) (m : ℕ) {n : ℕ} (hn : n ≠ 0) : value u (x ^ (m / n : ℚ)) ^ n = value u x ^ m := by
  rw [← value_pow_nat h, Turned.pow_pow, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn), value_pow_nat h]

/-- **What a value forgets is full turns**, for whole counts of half turns. -/
theorem same_value [Nontrivial A] (h : Powers u) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m n : ℤ) :
    value u ⟨a, m, ha⟩ = value u ⟨b, n, hb⟩ ↔ a = b ∧ Even (m - n) := by
  have inj := (algebraMap ℝ A).injective
  have sign : ∀ k : ℤ, ∀ c : ℝ, u k * algebraMap ℝ A c = algebraMap ℝ A (if Even k then c else -c) := by
    intro k c
    rw [h.whole]; split_ifs <;> simp
  simp only [value, sign, inj.eq_iff, Int.even_sub]
  by_cases hm : Even m <;> by_cases hn : Even n <;> simp only [hm, hn, if_true, if_false, iff_true, iff_false, not_true, and_true,
    and_false, neg_inj]
  · linarith
  · linarith

/-- **What goes wrong is exactly the turns that were forgotten.** Count `k` full turns more, and the value is the same, but its power is turned by `k`
full turns to that power. -/
theorem off_by_turns (h : Powers u) (x : Turned) (k : ℤ) (r : ℚ) :
    value u ⟨x.size, x.turns + 2 * k, x.pos⟩ = value u x ∧
      value u ((⟨x.size, x.turns + 2 * k, x.pos⟩ : Turned) ^ r) = u (2 * k * r) * value u (x ^ r) := by
  constructor
  · have := h.whole (2 * k)
    rw [if_pos (even_two_mul k)] at this
    push_cast at this
    simp only [value, h.add, this, mul_one]
  · simp only [value, Turned.pow_turns, Turned.pow_size, add_mul, h.add]; ring

/-- The product law for two negative numbers, each counted as one half turn: it is off by one full turn to that power. So `(-1)^(1/2)` times itself
is `-1`, and `1^(1/2)` is `1`. -/
theorem product_off (h : Powers u) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : ℚ) :
    value u ((⟨a, 1, ha⟩ : Turned) ^ r) * value u ((⟨b, 1, hb⟩ : Turned) ^ r) =
      u (2 * r) * value u ((⟨a * b, 0, mul_pos ha hb⟩ : Turned) ^ r) := by
  simp only [value, Turned.pow_turns, Turned.pow_size, one_mul, zero_mul, h.zero, Real.mul_rpow ha.le hb.le, map_mul, two_mul, h.add]
  ring

/-- With only one of them negative, nothing is off. -/
theorem product_fine (h : Powers u) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : ℚ) :
    value u ((⟨a, 1, ha⟩ : Turned) ^ r) * value u ((⟨b, 0, hb⟩ : Turned) ^ r) = value u ((⟨a * b, 1, mul_pos ha hb⟩ : Turned) ^ r) := by
  rw [← value_mul h, ← Turned.mul_pow]
  congr 2
  ext <;> simp

/-- `(-2)^(1/2)`, taken twice, is `-2`. -/
theorem root_of_minus_two (h : Powers u) : value u ((⟨2, 1, two_pos⟩ : Turned) ^ (1 / 2 : ℚ)) ^ 2 = algebraMap ℝ A (-2) := by
  have := value_root h ⟨2, 1, two_pos⟩ 1 (n := 2) (by norm_num)
  push_cast at this
  rw [this, _root_.pow_one, (value_plain h two_pos).2]

end Value

/-! ## They can be kept -/

/-- **Powers of `-1` by all fractions at once can be had**, in the complex numbers. -/
theorem half_turns_exist : ∃ u : ℚ → ℂ, Powers u := by
  refine ⟨fun r => Complex.exp (r * (Real.pi * Complex.I)), fun r s => ?_, ?_⟩
  · rw [← Complex.exp_add]; congr 1; push_cast; ring
  · simp [Complex.exp_pi_mul_I]

open Polynomial in
/-- **A root of anything that can be undone can be kept**, over any numbers: a loop `x^n = b`. So it does not matter if `b` is negative, or imaginary, or
a number such as `3 + 4i` that is no fraction of a turn. The powers of `x`, forward and back, are the powers `k/n` of `b`, and one new value is
enough for all of them. The old numbers stay apart, and for `n` above `1` the value is none of them. -/
theorem root_kept {K : Type w} [CommRing K] [Nontrivial K] (b : Kˣ) {n : ℕ} (hn : 0 < n) :
    ∃ (A : Type w) (_ : CommRing A) (f : K →+* A) (x : Aˣ), Function.Injective f ∧ (x : A) ^ n = f b ∧ (1 < n → ∀ k, (x : A) ≠ f k) := by
  set g : K[X] := X ^ n - C (b : K) with hg
  have mo : g.Monic := monic_X_pow_sub_C _ hn.ne'
  have deg : g.natDegree = n := natDegree_X_pow_sub_C
  have lead : IsUnit g.leadingCoeff := by rw [mo.leadingCoeff]; exact isUnit_one
  have pow : AdjoinRoot.root g ^ n = AdjoinRoot.of g b := by
    rw [← AdjoinRoot.mk_X, ← map_pow, ← AdjoinRoot.mk_C, AdjoinRoot.mk_eq_mk]
  obtain ⟨x, hx⟩ : IsUnit (AdjoinRoot.root g) := by
    refine (isUnit_pow_iff hn.ne').1 ?_
    rw [pow]; exact b.isUnit.map _
  refine ⟨AdjoinRoot g, inferInstance, AdjoinRoot.of g, x, ?_, by rw [hx, pow], fun two k hk => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra a0
    rw [← AdjoinRoot.mk_C, AdjoinRoot.mk_eq_zero] at ha
    exact Ledger.too_small lead (C_ne_zero.2 a0) (by rwa [natDegree_C, deg]) ha
  · rw [hx, ← AdjoinRoot.mk_X, ← AdjoinRoot.mk_C, AdjoinRoot.mk_eq_mk] at hk
    exact Ledger.too_small lead (X_sub_C_ne_zero k) (by rwa [natDegree_X_sub_C, deg]) hk

/-! ## Imaginary numbers -/

/-- `i`: size `1`, and half of a half turn. -/
def quarter : Turned := ⟨1, 1 / 2, one_pos⟩

section Imaginary
variable {A : Type*} [CommRing A] [Algebra ℝ A] {u : ℚ → A}

/-- Any size with that count is imaginary: its square is a negative number. -/
theorem imaginary (h : Powers u) {a : ℝ} (ha : 0 < a) : value u ⟨a, 1 / 2, ha⟩ ^ 2 = algebraMap ℝ A (-a ^ 2) := by
  rw [value, _root_.mul_pow, pow_two (u _), ← h.add, show (1 / 2 + 1 / 2 : ℚ) = 1 by norm_num, h.one, map_neg, map_pow]; ring

/-- **A power of `i` is a turn**, by half as many half turns. -/
theorem quarter_pow (r : ℚ) : value u (quarter ^ r) = u (r / 2) := by
  simp only [value, quarter, Turned.pow_turns, Turned.pow_size, Real.one_rpow, map_one, mul_one]
  congr 1; ring

/-- `i^(1/2)`, taken twice, is `i`, and taken four times it is `-1`. -/
theorem quarter_root (h : Powers u) :
    value u (quarter ^ (1 / 2 : ℚ)) ^ 2 = value u quarter ∧ value u (quarter ^ (1 / 2 : ℚ)) ^ 4 = -1 := by
  constructor
  · rw [← value_pow_nat h, Turned.pow_pow]; norm_num [Turned.pow_one]
  · rw [← value_pow_nat h, Turned.pow_pow, quarter_pow]; norm_num [h.one]

/-- **`i^4` has the value `1` and still knows it is not `1`**: its fourth root is `i`, and the fourth root of `1` is `1`. -/
theorem quarter_four (h : Powers u) : value u (quarter ^ (4 : ℚ)) = 1 ∧ (quarter ^ (4 : ℚ)) ^ (1 / 4 : ℚ) = quarter ∧
    (1 : Turned) ^ (1 / 4 : ℚ) = 1 := by
  refine ⟨?_, ?_, Turned.one_pow _⟩
  · rw [quarter_pow, show (4 / 2 : ℚ) = 2 by norm_num, h.two]
  · rw [Turned.pow_pow]; norm_num [Turned.pow_one]

/-- Counted one full turn further, `i` is the same value, and its square root is the other one. -/
theorem quarter_other (h : Powers u) :
    value u ⟨1, 1 / 2 + 2, one_pos⟩ = value u quarter ∧
      value u ((⟨1, 1 / 2 + 2, one_pos⟩ : Turned) ^ (1 / 2 : ℚ)) = -value u (quarter ^ (1 / 2 : ℚ)) := by
  have := off_by_turns h quarter 1 (1 / 2)
  norm_num [quarter, h.one] at this ⊢
  exact this

end Imaginary

/-! ## Imaginary exponents

An imaginary exponent makes turning into size and size into turning. Fractions of a turn are not enough for that, so this part is about the complex
numbers, and `π` and `exp` appear. A number is kept as its logarithm: the size is in one part and the turning in the other. -/

open Complex in
/-- The logarithm that a size and a count give. It is one, and not one of many, because the count is kept. -/
noncomputable def kept (x : Turned) : ℂ := Real.log x.size + x.turns * (Real.pi * I)

open Complex in
/-- **Kept that way, a power is a product, so every law holds for any exponent**, imaginary ones too. It agrees with powers by fractions. -/
theorem kept_laws (x y : Turned) (r : ℚ) (c c' : ℂ) :
    kept (x * y) = kept x + kept y ∧ kept (x ^ r) = kept x * r ∧ kept x * c * c' = kept x * (c * c') ∧
      kept (x * y) * c = kept x * c + kept y * c ∧ kept x * (c + c') = kept x * c + kept x * c' := by
  have m : kept (x * y) = kept x + kept y := by
    simp only [kept, Turned.mul_size, Turned.mul_turns, Real.log_mul x.pos.ne' y.pos.ne']; push_cast; ring
  refine ⟨m, ?_, by ring, by rw [m]; ring, by ring⟩
  simp only [kept, Turned.pow_size, Turned.pow_turns, Real.log_rpow x.pos]; push_cast; ring

open Complex in
/-- **`i^i` is a real number, and which one depends on the count.** With no full turns it is `exp(-π/2)`. -/
theorem i_to_i (k : ℤ) : exp (kept ⟨1, 1 / 2 + 2 * k, one_pos⟩ * I) = (Real.exp (-(Real.pi / 2) - 2 * Real.pi * k) : ℝ) := by
  rw [ofReal_exp]
  congr 1
  simp only [kept, Real.log_one]
  push_cast
  linear_combination ((1 / 2 + 2 * k) * Real.pi : ℂ) * I_mul_I

/-- **No two counts give the same `i^i`.** With a fraction for the exponent a forgotten full turn comes round again. With an imaginary one it never does. -/
theorem i_to_i_apart : Function.Injective fun k : ℤ => Complex.exp (kept ⟨1, 1 / 2 + 2 * k, one_pos⟩ * Complex.I) := by
  intro j k e
  simp only [i_to_i] at e
  have e := Real.exp_injective (Complex.ofReal_injective e)
  have : (j : ℝ) = k := by
    have : 2 * Real.pi * (j : ℝ) = 2 * Real.pi * k := by linarith
    exact mul_left_cancel₀ (by positivity) this
  exact_mod_cast this

end Distinctions.HalfTurns
