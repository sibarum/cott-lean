import CottLean.T.ZeroScale
import CottLean.T.Radians

/-!
# The remainder of an unquotiented pair

`a % b = b·frac(a/b)`, and `a/b = tan(arg(b + i·a))` (`T.Unquotiented.Q_eq_tan_arg`), so

```
a % b = b · frac(tan(arg(b + i·a)))        (mod_eq_tan_arg)
```

`frac(tan θ)` reads only the direction, and passes through the ratio quotient. The `b` in front is the
pair's scale, which the ratio quotient forgets. So `%` is a reading of the pair `(a, b)` itself
(`OrderPair.mod`), not of its ratio.

## What it keeps

* **It sees the scale.** `(1, 2)` and `(2, 4)` have one ratio, and remainders `1` and `2`
  (`mod_sees_scale`). It is homogeneous of degree `1`: `(ka) % (kb) = k·(a % b)` for every `k`
  (`mod_smul`), where the ratio is of degree `0`.
* **It stays in ℤ.** `a % b = a − b·⌊a/b⌋` is floored, with `b`'s sign, and `|a % b| < |b|`
  (`natAbs_mod_lt`).
* **It walks every pair to `b = 0`.** The step `(a, b) ↦ (b, a % b)` keeps the gcd (`gcd_step`), and the
  walk (`euclid`) ends at `(±g, 0)` with `g = gcd(a, b)` (`euclid_b`, `euclid_a`): the axis of `ω = (1, 0)`,
  with the scale the ratio quotient divides out as its size. `(1, 2)` ends at `ω` and `(2, 4)` at `(2, 0)`
  (`euclid_one_two`, `euclid_two_four`).

## The ratio and the remainder together

Each loses something alone. The ratio cannot tell `(1, 2)` from `(2, 4)`, and the remainder cannot tell
`(1, 2)` from `(1, 3)` (`mod_loses`). Together they tell every pair apart, except where `b ∣ a`
(`eq_of_value_of_mod`), which is exactly where the remainder is `0` (`mod_eq_zero_iff`). There
`(2, 1)` and `(4, 2)` keep one ratio and remainder `0` (`value_mod_lose`): what both lose is the scale of
a whole-number ratio, and nothing else.

At `b = 0`, Lean's `⌊a/0⌋ = 0` gives `a % 0 = a`, which is no reading. Like `value`, every statement
asks `b ≠ 0`. There `tan` is at a quarter turn.
-/

namespace T.ZeroScale.OrderPair

open T.Unquotiented

/-- `a % b = a − b·⌊a/b⌋`, floored: it takes `b`'s sign. At `b = 0` Lean gives `a`, no reading. -/
def mod (x : OrderPair) : ℤ := x.a - x.b * ⌊x.value⌋

/-- `a % b = b·frac(a/b)`. -/
theorem mod_eq_fract (x : OrderPair) (hb : x.b ≠ 0) : (x.mod : ℚ) = x.b * Int.fract x.value := by
  have hb' : (x.b : ℚ) ≠ 0 := by exact_mod_cast hb
  rw [Int.fract, mul_sub, value, mul_div_cancel₀ _ hb', mod]
  push_cast; rfl

/-- `a % b = b·frac(tan(arg(b + i·a)))`. -/
theorem mod_eq_tan_arg (x : OrderPair) (hb : x.b ≠ 0) :
    (x.mod : ℝ) = x.b * Int.fract (Real.tan (Complex.arg (C x.a x.b))) := by
  have hv : ((x.value : ℚ) : ℝ) = Q x.a x.b := by simp [value, Q]
  rw [← Q_eq_tan_arg, ← hv, Int.fract, Rat.floor_cast, hv, Q, mul_sub,
    mul_div_cancel₀ _ (by exact_mod_cast hb : (x.b : ℝ) ≠ 0), mod]
  push_cast; rfl

/-- Homogeneous of degree `1`: `(ka) % (kb) = k·(a % b)`. -/
theorem mod_smul (k : ℤ) (x : OrderPair) : (⟨k * x.a, k * x.b⟩ : OrderPair).mod = k * x.mod := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [mod, value]
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  have hv : (⟨k * x.a, k * x.b⟩ : OrderPair).value = x.value := by
    simp only [value]; push_cast; exact mul_div_mul_left _ _ hk'
  simp only [mod, hv]; ring

/-- One ratio, two remainders: `%` reads the scale the ratio quotient forgets. -/
theorem mod_sees_scale : (⟨1, 2⟩ : OrderPair).value = (⟨2, 4⟩ : OrderPair).value ∧
    (⟨1, 2⟩ : OrderPair).mod = 1 ∧ (⟨2, 4⟩ : OrderPair).mod = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [mod, value]

/-- `|a % b| < |b|`. -/
theorem natAbs_mod_lt (x : OrderPair) (hb : x.b ≠ 0) : x.mod.natAbs < x.b.natAbs := by
  have hpos : (0 : ℚ) < |(x.b : ℚ)| := abs_pos.mpr (by exact_mod_cast hb)
  have h : |(x.mod : ℚ)| < |(x.b : ℚ)| := by
    rw [mod_eq_fract x hb, abs_mul, abs_of_nonneg (Int.fract_nonneg x.value)]
    exact mul_lt_of_lt_one_right hpos (Int.fract_lt_one _)
  rw [← Int.cast_abs, ← Int.cast_abs, Int.cast_lt] at h
  rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]; exact h

/-- The remainder is `0` exactly when `b ∣ a`. -/
theorem mod_eq_zero_iff (x : OrderPair) (hb : x.b ≠ 0) : x.mod = 0 ↔ x.b ∣ x.a := by
  constructor
  · intro h; exact ⟨⌊x.value⌋, by simp only [mod] at h; linarith⟩
  · rintro ⟨c, hc⟩
    have hb' : (x.b : ℚ) ≠ 0 := by exact_mod_cast hb
    have hv : x.value = c := by simp only [value, hc]; push_cast; field_simp
    simp [mod, hv, hc]

/-! ## The Euclidean walk -/

/-- `(a, b) ↦ (b, a % b)`. -/
def step (x : OrderPair) : OrderPair := ⟨x.b, x.mod⟩

/-- The step keeps the gcd. -/
theorem gcd_step (x : OrderPair) : Int.gcd (step x).a (step x).b = Int.gcd x.a x.b := by
  simp only [step, mod]
  rw [Int.gcd_sub_mul_left_right, Int.gcd_comm]

/-- Step until `b = 0`. -/
def euclid (x : OrderPair) : OrderPair :=
  if _h : x.b = 0 then x else euclid (step x)
termination_by x.b.natAbs
decreasing_by exact natAbs_mod_lt x _h

/-- The walk ends on the axis `b = 0`. -/
theorem euclid_b (x : OrderPair) : (euclid x).b = 0 := by
  fun_induction euclid x with
  | case1 x h => exact h
  | case2 x _ ih => exact ih

/-- And there `|a|` is the gcd: the scale the ratio quotient divides out. -/
theorem euclid_a (x : OrderPair) : (euclid x).a.natAbs = Int.gcd x.a x.b := by
  fun_induction euclid x with
  | case1 x h => simp [h]
  | case2 x _ ih => rw [ih, gcd_step]

/-- `(1, 2)` walks to `ω = (1, 0)`. -/
theorem euclid_one_two : euclid ⟨1, 2⟩ = ⟨1, 0⟩ := by
  rw [euclid, dif_neg (by decide), euclid, dif_neg (by norm_num [step, mod, value]), euclid,
    dif_pos (by norm_num [step, mod, value])]
  norm_num [step, mod, value]

/-- `(2, 4)`, of the same ratio, walks to `(2, 0)`. -/
theorem euclid_two_four : euclid ⟨2, 4⟩ = ⟨2, 0⟩ := by
  rw [euclid, dif_neg (by decide), euclid, dif_neg (by norm_num [step, mod, value]), euclid,
    dif_pos (by norm_num [step, mod, value])]
  norm_num [step, mod, value]

/-! ## The ratio and the remainder together -/

/-- Each loses something alone: the ratio `(1, 2)` against `(2, 4)`, the remainder `(1, 2)` against
`(1, 3)`. -/
theorem mod_loses : (⟨1, 2⟩ : OrderPair).mod = (⟨1, 3⟩ : OrderPair).mod ∧
    (⟨1, 2⟩ : OrderPair).value ≠ (⟨1, 3⟩ : OrderPair).value := by
  constructor <;> norm_num [mod, value]

/-- Together they tell pairs apart wherever the remainder is not `0`. -/
theorem eq_of_value_of_mod {x y : OrderPair} (hx : x.b ≠ 0) (hy : y.b ≠ 0) (hv : x.value = y.value)
    (hm : x.mod = y.mod) (h0 : x.mod ≠ 0) : x = y := by
  have hx' : (x.b : ℚ) ≠ 0 := by exact_mod_cast hx
  have hy' : (y.b : ℚ) ≠ 0 := by exact_mod_cast hy
  have ex := mod_eq_fract x hx
  have hf : Int.fract x.value ≠ 0 := by
    intro h; apply h0; exact_mod_cast (by rw [ex, h, mul_zero] : (x.mod : ℚ) = 0)
  rw [hm, mod_eq_fract y hy, ← hv] at ex
  have hb : (y.b : ℚ) = x.b := mul_right_cancel₀ hf ex
  have ha : (x.a : ℚ) = y.a := by
    rw [← div_mul_cancel₀ (x.a : ℚ) hx', ← div_mul_cancel₀ (y.a : ℚ) hy']
    change x.value * _ = y.value * _
    rw [hv, hb]
  exact OrderPair.ext (by exact_mod_cast ha) (by exact_mod_cast hb.symm)

/-- Where `b ∣ a` both lose the scale: `(2, 1)` and `(4, 2)` keep one ratio and remainder `0`. -/
theorem value_mod_lose : (⟨2, 1⟩ : OrderPair).value = (⟨4, 2⟩ : OrderPair).value ∧
    (⟨2, 1⟩ : OrderPair).mod = 0 ∧ (⟨4, 2⟩ : OrderPair).mod = 0 ∧
    (⟨2, 1⟩ : OrderPair) ≠ ⟨4, 2⟩ := by
  refine ⟨?_, ?_, ?_, by decide⟩ <;> norm_num [mod, value]

end T.ZeroScale.OrderPair
