import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# The zero layer: a free `ε`, `ω = 1/ε`, and a zero that is multiplied

Section 2 of the hypothesis (`docs/hypothesis.md`, "Zero, infinity and the indeterminate"), with one
infinitesimal. This is where the experiment departs from `CottLean`: there, `ε = 0/1` has no inverse and
`0/0` absorbs. Here `ε` is a free variable, `ω = 1/ε`, and values are rational functions in `ε` over `ℚ`,
a field (`V`).

## The one rule

Addition is the field's, and exact: `x − x` is the field's `0`, the **exact zero**. Multiplication and
division first replace an exact zero operand by `ε` (`held`), then multiply or divide in the field. So a
zero that is multiplied leaves a residual of order one, and nothing is ever divided by `0`:

```
mul x y = held x · held y        div x y = held x / held y        held 0 = ε
```

## What is proved

* The document's table: `ω + ω = 2ω`, `ω − ω = 0`, `0·ω = 1`, `ω/ω = 1`, and `ω + 1 ≠ ω`
  (`omega_table`). Associativity comes free: the arithmetic is a field's.
* The rules: `a·0 = εa`, `a/0 = aω`, `(a·0)/0 = a`, `0·0 = ε²`, `εⁿ·ωⁿ = 1`, `1/(1/0) = ε`.
* `mul` is associative and commutative, `1` is its unit on every value but the exact zero (`1·0 = ε`),
  and **every** value has an inverse, the exact zero included (its inverse is `ω`).
  Multiplication cannot tell `0` from `ε` (`mul_zero_eq_mul_eps`); only addition can.
* **Distributivity, corrected.** `a·(b − b) = εa` while `ab − ab = 0` (`residual_ne_exact`), as the
  document says. But its condition, "whenever `b + c` is not an exact zero", is not enough: with
  `b = 0` the right side gains an `εa` the left lacks, whatever `c` is
  (`distrib_fails_zero_summand`). The condition that holds is that none of `b`, `c`, `b + c` is an
  exact zero (`distrib_of_ne`).
* **The order is forgotten at a cancellation between residuals** (the document's open question): `ε² − ε²`
  is the exact zero, and it multiplies like any exact zero, as `ε`; a zero that kept its order would
  act as `ε³` (`cancel_forgets_order`).

* **0/0 is a ratio of coefficients.** Every multiplied zero is the one `ε`, so `(a·0)/(b·0) = a/b` and
  `0/0 = 1` (`div_mul_zero_mul_zero`). No further variable is needed.

## Orders

`ord x` is the power of `ε` a nonzero value starts at: `ord ε = 1`, `ord ω = −1`, `ord 1 = 0`. Values
are ranked by it, `… ω² ≫ ω ≫ 1 ≫ ε ≫ ε² ≫ …`:

* `ord_mul`: orders add under multiplication, so `1/0` and `0/1` sit at the same order with opposite
  signs, because `ε·ω = 1`. Each multiplied zero adds one order (`ord_mul_zero`).
* `ord_add_ge`: in a sum the order is at least the lower of the two, and `ord_add_of_lt`: if the
  orders differ, the lower order wins. So `ε² + ε³` has order 2 (`ord_eps_sq_add_eps_cube`).

`ε` is Mathlib's `X⁻¹` in `RatFunc ℚ`, so that `ord` is the negated degree at infinity
(`RatFunc.intDegree`).
-/

namespace AlgebraicPhysics.Zero

open RatFunc

/-- Values: rational functions in the free infinitesimal. -/
abbrev V := RatFunc ℚ

/-- The free infinitesimal. It is `X⁻¹`, so that its order is the negated degree at infinity. -/
noncomputable def ε : V := RatFunc.X⁻¹

/-- The free infinity, `1/ε`. -/
noncomputable def ω : V := ε⁻¹

theorem ε_ne_zero : ε ≠ 0 := inv_ne_zero RatFunc.X_ne_zero

theorem ω_ne_zero : ω ≠ 0 := inv_ne_zero ε_ne_zero

theorem ε_mul_ω : ε * ω = 1 := mul_inv_cancel₀ ε_ne_zero

open Classical in
/-- A multiplied exact zero is held as `ε`. -/
noncomputable def held (x : V) : V := if x = 0 then ε else x

theorem held_zero : held 0 = ε := by simp [held]

theorem held_of_ne {x : V} (h : x ≠ 0) : held x = x := by simp [held, h]

theorem held_ne_zero (x : V) : held x ≠ 0 := by
  unfold held; split_ifs with h
  · exact ε_ne_zero
  · exact h

/-- Multiplication: exact zeros held first. -/
noncomputable def mul (x y : V) : V := held x * held y

/-- Division: exact zeros held first. -/
noncomputable def div (x y : V) : V := held x / held y

/-- The inverse of a value, the exact zero included. -/
noncomputable def inv (x : V) : V := (held x)⁻¹

/-! ## The document's table -/

theorem omega_table :
    ω + ω = 2 * ω ∧ ω + ω ≠ ω ∧ ω - ω = 0 ∧ mul 0 ω = 1 ∧ div ω ω = 1 ∧ ω + 1 ≠ ω := by
  refine ⟨by ring, ?_, sub_self ω, ?_, ?_, ?_⟩
  · intro h
    apply ω_ne_zero
    linear_combination h
  · rw [mul, held_zero, held_of_ne ω_ne_zero, ε_mul_ω]
  · rw [div, held_of_ne ω_ne_zero, div_self ω_ne_zero]
  · intro h; have : (1 : V) = 0 := by linear_combination h
    exact one_ne_zero this

/-! ## The rules -/

theorem mul_zero_right {a : V} (ha : a ≠ 0) : mul a 0 = ε * a := by
  rw [mul, held_of_ne ha, held_zero, mul_comm]

theorem div_zero_right {a : V} (ha : a ≠ 0) : div a 0 = a * ω := by
  rw [div, held_of_ne ha, held_zero, ω, div_eq_mul_inv]

/-- `(a·0)/0 = a`: the residual is released. -/
theorem div_mul_zero {a : V} (ha : a ≠ 0) : div (mul a 0) 0 = a := by
  rw [mul_zero_right ha, div, held_of_ne (mul_ne_zero ε_ne_zero ha), held_zero]
  field_simp [ε_ne_zero]

/-- Each zero factor adds one order: `0·0 = ε²`. -/
theorem mul_zero_zero : mul 0 0 = ε ^ 2 := by rw [mul, held_zero, sq]

theorem eps_pow_mul_omega_pow (n : ℕ) : ε ^ n * ω ^ n = 1 := by
  rw [← mul_pow, ε_mul_ω, one_pow]

/-- The round trip returns an infinitesimal: `1/(1/0) = ε`. -/
theorem one_div_one_div_zero : div 1 (div 1 0) = ε := by
  rw [div_zero_right one_ne_zero, one_mul, div, held_of_ne one_ne_zero, held_of_ne ω_ne_zero, ω,
    one_div, inv_inv]

/-- One zero divided by itself. -/
theorem div_zero_zero : div 0 0 = 1 := by rw [div, held_zero, div_self ε_ne_zero]

/-! ## The product -/

theorem mul_comm' (x y : V) : mul x y = mul y x := by rw [mul, mul, mul_comm]

theorem mul_assoc' (x y z : V) : mul (mul x y) z = mul x (mul y z) := by
  rw [mul, mul, mul, mul, held_of_ne (mul_ne_zero (held_ne_zero x) (held_ne_zero y)),
    held_of_ne (mul_ne_zero (held_ne_zero y) (held_ne_zero z)), mul_assoc]

theorem one_mul' (x : V) : mul 1 x = held x := by rw [mul, held_of_ne one_ne_zero, one_mul]

theorem one_mul_of_ne {x : V} (hx : x ≠ 0) : mul 1 x = x := by rw [one_mul', held_of_ne hx]

/-- Every value has an inverse, the exact zero included. -/
theorem mul_inv' (x : V) : mul x (inv x) = 1 := by
  rw [mul, inv, held_of_ne (inv_ne_zero (held_ne_zero x)), mul_inv_cancel₀ (held_ne_zero x)]

theorem inv_zero' : inv 0 = ω := by rw [inv, held_zero, ω]

/-- Multiplication cannot tell the exact zero from `ε`; only addition can. -/
theorem mul_zero_eq_mul_eps (x : V) : mul 0 x = mul ε x ∧ (0 : V) + 0 ≠ ε + 0 := by
  refine ⟨by rw [mul, mul, held_zero, held_of_ne ε_ne_zero], ?_⟩
  simpa using ε_ne_zero.symm

theorem div_eq_mul_inv' (x y : V) : div x y = mul x (inv y) := by
  rw [div, mul, inv, held_of_ne (inv_ne_zero (held_ne_zero y)), div_eq_mul_inv]

/-! ## Distributivity -/

/-- `a·(b − b) = εa`, but `ab − ab = 0`. -/
theorem residual_ne_exact {a : V} (ha : a ≠ 0) (b : V) :
    mul a (b - b) = ε * a ∧ mul a b - mul a b = 0 ∧ mul a (b - b) ≠ mul a b - mul a b := by
  rw [sub_self, mul_zero_right ha, sub_self]
  exact ⟨rfl, rfl, mul_ne_zero ε_ne_zero ha⟩

/-- It holds when no exact zero is multiplied. -/
theorem distrib_of_ne (a : V) {b c : V} (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b + c ≠ 0) :
    mul a (b + c) = mul a b + mul a c := by
  rw [mul, mul, mul, held_of_ne hb, held_of_ne hc, held_of_ne hbc, mul_add]

/-- The document's condition, `b + c` not an exact zero, is not enough: an exact zero summand breaks it. -/
theorem distrib_fails_zero_summand {a : V} (ha : a ≠ 0) (c : V) :
    mul a (0 + c) ≠ mul a 0 + mul a c := by
  rw [zero_add, mul_zero_right ha]
  intro h
  have : ε * a = 0 := by linear_combination -h
  exact mul_ne_zero ε_ne_zero ha this

/-- A cancellation between residuals forgets their order: `ε² − ε²` multiplies like any exact zero,
as `ε`, so `(ε² − ε²)·ε = ε²`. A zero tagged with its order would give `ε³·ε = ε⁴`. -/
theorem cancel_forgets_order (x : V) : mul (ε ^ 2 - ε ^ 2) x = mul 0 x ∧ mul (ε ^ 2 - ε ^ 2) ε = ε ^ 2 := by
  rw [sub_self]
  exact ⟨rfl, by rw [mul, held_zero, held_of_ne ε_ne_zero, sq]⟩

/-- A ratio of zeros is the ratio of their coefficients. -/
theorem div_mul_zero_mul_zero {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) : div (mul a 0) (mul b 0) = a / b := by
  rw [mul_zero_right ha, mul_zero_right hb, div, held_of_ne (mul_ne_zero ε_ne_zero ha),
    held_of_ne (mul_ne_zero ε_ne_zero hb)]
  field_simp [ε_ne_zero]

/-! ## Orders -/

/-- The order of a value: the power of `ε` it starts at. -/
noncomputable def ord (x : V) : ℤ := -RatFunc.intDegree x

theorem ord_ε : ord ε = 1 := by
  simp [ord, ε, RatFunc.intDegree_inv, RatFunc.intDegree_X]

theorem ord_ω : ord ω = -1 := by
  simp [ord, ω, ε, RatFunc.intDegree_X]

theorem ord_one : ord 1 = 0 := by simp [ord, RatFunc.intDegree_one]

/-- Orders add under multiplication. -/
theorem ord_mul {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) : ord (x * y) = ord x + ord y := by
  simp only [ord, RatFunc.intDegree_mul hx hy]; ring

theorem ord_ε_pow (n : ℕ) : ord (ε ^ n) = n := by
  induction n with
  | zero => simp [ord_one]
  | succ n ih =>
    rw [pow_succ, ord_mul (pow_ne_zero n ε_ne_zero) ε_ne_zero, ih, ord_ε]; push_cast; ring

/-- Each multiplied zero adds one order. -/
theorem ord_mul_zero {a : V} (ha : a ≠ 0) : ord (mul a 0) = ord a + 1 := by
  rw [mul_zero_right ha, ord_mul ε_ne_zero ha, ord_ε]; ring

theorem ord_held_mul (x y : V) : ord (mul x y) = ord (held x) + ord (held y) :=
  ord_mul (held_ne_zero x) (held_ne_zero y)

/-- In a sum the order is at least the lower of the two. -/
theorem ord_add_ge {x y : V} (hy : y ≠ 0) (hxy : x + y ≠ 0) : min (ord x) (ord y) ≤ ord (x + y) := by
  have := RatFunc.intDegree_add_le hy hxy
  simp only [ord]; omega

/-- If the orders differ, the lower order wins. -/
theorem ord_add_of_lt {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (h : ord x < ord y) : ord (x + y) = ord x := by
  have hxy : x + y ≠ 0 := by
    intro h0
    have : y = -x := by linear_combination h0
    rw [this, ord, ord, RatFunc.intDegree_neg] at h
    exact lt_irrefl _ h
  have h1 := RatFunc.intDegree_add_le hy hxy
  have h2 := RatFunc.intDegree_add_le (neg_ne_zero.mpr hy) (by simpa using hx : x + y + -y ≠ 0)
  simp only [add_neg_cancel_right, RatFunc.intDegree_neg] at h2
  simp only [ord] at h ⊢; omega

/-- `ε² ≫ ε³`: their sum has the order of `ε²`. -/
theorem ord_eps_sq_add_eps_cube : ord (ε ^ 2 + ε ^ 3) = 2 := by
  rw [ord_add_of_lt (pow_ne_zero 2 ε_ne_zero) (pow_ne_zero 3 ε_ne_zero) (by rw [ord_ε_pow, ord_ε_pow]; norm_num),
    ord_ε_pow]; rfl

end AlgebraicPhysics.Zero
