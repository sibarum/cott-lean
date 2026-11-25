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
  (`mod_sees_scale`). It is homogeneous of degree `1`: `(ka) % (kb) = k·(a % b)` for every `k ≠ 0`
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

At `b = 0` there is no remainder, as there is no value (`mod_eq_none_iff`): the walk stops there. There
`tan` is at a quarter turn.
-/

namespace T.ZeroScale.OrderPair

open T.Unquotiented

/-- Where the order has a value `v`, `b·v = a`. -/
theorem b_mul_of_value {x : OrderPair} {v : ℚ} (hv : x.value = some v) :
    x.b ≠ 0 ∧ (x.b : ℚ) * v = x.a := by
  unfold value at hv
  split_ifs at hv with h
  obtain rfl := Option.some.inj hv
  exact ⟨h, mul_div_cancel₀ _ (by exact_mod_cast h)⟩

/-- `a % b = a − b·⌊a/b⌋`, floored: it takes `b`'s sign. At `b = 0` there is none. -/
def mod (x : OrderPair) : Option ℤ := x.value.map fun v : ℚ => x.a - x.b * ⌊v⌋

theorem mod_eq_none_iff (x : OrderPair) : x.mod = none ↔ x.b = 0 := by
  simp [mod, value_eq_none_iff]

/-- `a % b = b·frac(a/b)`, with no condition: at `b = 0` neither side has a value. -/
theorem mod_eq_fract (x : OrderPair) :
    x.mod.map (Int.cast : ℤ → ℚ) = x.value.map fun v : ℚ => (x.b : ℚ) * Int.fract v := by
  unfold mod
  rcases hv : x.value with _ | v
  · rfl
  · obtain ⟨-, h⟩ := b_mul_of_value hv
    simp only [Option.map_some, Option.some.injEq, Int.fract]; push_cast; rw [mul_sub, h]

/-- `a % b = b·frac(tan(arg(b + i·a)))`, where there is a remainder. -/
theorem mod_eq_tan_arg {x : OrderPair} {r : ℤ} (hr : x.mod = some r) :
    (r : ℝ) = x.b * Int.fract (Real.tan (Complex.arg (C x.a x.b))) := by
  simp only [mod, Option.map_eq_some_iff] at hr
  obtain ⟨v, hv, rfl⟩ := hr
  obtain ⟨hb, h⟩ := b_mul_of_value hv
  have hb' : (x.b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hR : (x.b : ℝ) * v = x.a := by exact_mod_cast h
  have hQ : ((v : ℚ) : ℝ) = Q x.a x.b := by rw [Q, eq_div_iff hb', mul_comm, hR]
  rw [← Q_eq_tan_arg, ← hQ, Int.fract, Rat.floor_cast]
  push_cast; rw [mul_sub, hR]

/-- Scaling by `k ≠ 0` keeps the value. -/
theorem value_smul {k : ℤ} (hk : k ≠ 0) (x : OrderPair) :
    (⟨k * x.a, k * x.b⟩ : OrderPair).value = x.value := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  by_cases hb : x.b = 0
  · simp [value, hb]
  · simp [value, hb, hk, mul_div_mul_left _ _ hk']

/-- Homogeneous of degree `1`: `(ka) % (kb) = k·(a % b)`. -/
theorem mod_smul {k : ℤ} (hk : k ≠ 0) (x : OrderPair) :
    (⟨k * x.a, k * x.b⟩ : OrderPair).mod = x.mod.map (k * ·) := by
  simp only [mod, value_smul hk]
  rcases x.value with _ | v
  · rfl
  · simp only [Option.map_some, Option.some.injEq]; ring

/-- One ratio, two remainders: `%` reads the scale the ratio quotient forgets. -/
theorem mod_sees_scale : (⟨1, 2⟩ : OrderPair).value = (⟨2, 4⟩ : OrderPair).value ∧
    (⟨1, 2⟩ : OrderPair).mod = some 1 ∧ (⟨2, 4⟩ : OrderPair).mod = some 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [mod, value]

/-- `|a % b| < |b|`. -/
theorem natAbs_mod_lt {x : OrderPair} {r : ℤ} (hr : x.mod = some r) : r.natAbs < x.b.natAbs := by
  have hq := mod_eq_fract x
  rw [hr] at hq
  simp only [mod, Option.map_eq_some_iff] at hr
  obtain ⟨v, hv, -⟩ := hr
  obtain ⟨hb, -⟩ := b_mul_of_value hv
  rw [hv, Option.map_some, Option.map_some, Option.some.injEq] at hq
  have hpos : (0 : ℚ) < |(x.b : ℚ)| := abs_pos.mpr (by exact_mod_cast hb)
  have h : |(r : ℚ)| < |(x.b : ℚ)| := by
    rw [hq, abs_mul, abs_of_nonneg (Int.fract_nonneg v)]
    exact mul_lt_of_lt_one_right hpos (Int.fract_lt_one _)
  rw [← Int.cast_abs, ← Int.cast_abs, Int.cast_lt] at h
  rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]; exact h

/-- The remainder is `0` exactly when `b ≠ 0` and `b ∣ a`. -/
theorem mod_eq_zero_iff (x : OrderPair) : x.mod = some 0 ↔ x.b ≠ 0 ∧ x.b ∣ x.a := by
  constructor
  · intro h
    simp only [mod, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, h0⟩ := h
    exact ⟨(b_mul_of_value hv).1, ⌊v⌋, by linarith⟩
  · rintro ⟨hb, c, hc⟩
    have hb' : (x.b : ℚ) ≠ 0 := by exact_mod_cast hb
    have hv : x.value = some (c : ℚ) := by
      rw [value_of_ne hb, hc]; push_cast; rw [mul_div_cancel_left₀ _ hb']
    simp [mod, hv, hc]

/-! ## The Euclidean walk -/

/-- `(a, b) ↦ (b, a % b)`, where there is a remainder. -/
def step (x : OrderPair) : Option OrderPair := x.mod.map fun r => ⟨x.b, r⟩

theorem step_eq_none_iff (x : OrderPair) : step x = none ↔ x.b = 0 := by
  simp [step, mod_eq_none_iff]

theorem step_lt {x y : OrderPair} (h : step x = some y) : y.b.natAbs < x.b.natAbs := by
  simp only [step, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact natAbs_mod_lt hr

/-- The step keeps the gcd. -/
theorem gcd_step {x y : OrderPair} (h : step x = some y) : Int.gcd y.a y.b = Int.gcd x.a x.b := by
  simp only [step, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  simp only [mod, Option.map_eq_some_iff] at hr
  obtain ⟨v, -, rfl⟩ := hr
  rw [Int.gcd_sub_mul_left_right, Int.gcd_comm]

/-- Step until there is no remainder, at `b = 0`. -/
def euclid (x : OrderPair) : OrderPair :=
  match _h : step x with
  | none => x
  | some y => euclid y
termination_by x.b.natAbs
decreasing_by exact step_lt _h

theorem euclid_none {x : OrderPair} (h : step x = none) : euclid x = x := by
  rw [euclid]; split <;> simp_all

theorem euclid_some {x y : OrderPair} (h : step x = some y) : euclid x = euclid y := by
  rw [euclid]; split <;> simp_all

/-- The walk ends on the axis `b = 0`. -/
theorem euclid_b (x : OrderPair) : (euclid x).b = 0 := by
  induction x using euclid.induct with
  | case1 x h => rw [euclid_none h]; exact (step_eq_none_iff x).mp h
  | case2 x y h ih => rw [euclid_some h]; exact ih

/-- And there `|a|` is the gcd: the scale the ratio quotient divides out. -/
theorem euclid_a (x : OrderPair) : (euclid x).a.natAbs = Int.gcd x.a x.b := by
  induction x using euclid.induct with
  | case1 x h => rw [euclid_none h, (step_eq_none_iff x).mp h]; simp
  | case2 x y h ih => rw [euclid_some h, ih, gcd_step h]

/-- `(1, 2)` walks to `ω = (1, 0)`. -/
theorem euclid_one_two : euclid ⟨1, 2⟩ = ⟨1, 0⟩ := by
  rw [euclid_some (y := ⟨2, 1⟩) (by norm_num [step, mod, value]),
    euclid_some (y := ⟨1, 0⟩) (by norm_num [step, mod, value]), euclid_none (by simp [step_eq_none_iff])]

/-- `(2, 4)`, of the same ratio, walks to `(2, 0)`. -/
theorem euclid_two_four : euclid ⟨2, 4⟩ = ⟨2, 0⟩ := by
  rw [euclid_some (y := ⟨4, 2⟩) (by norm_num [step, mod, value]),
    euclid_some (y := ⟨2, 0⟩) (by norm_num [step, mod, value]), euclid_none (by simp [step_eq_none_iff])]

/-! ## The ratio and the remainder together -/

/-- Each loses something alone: the ratio `(1, 2)` against `(2, 4)`, the remainder `(1, 2)` against
`(1, 3)`. -/
theorem mod_loses : (⟨1, 2⟩ : OrderPair).mod = (⟨1, 3⟩ : OrderPair).mod ∧
    (⟨1, 2⟩ : OrderPair).value ≠ (⟨1, 3⟩ : OrderPair).value := by
  constructor <;> norm_num [mod, value]

/-- Together they tell pairs apart wherever the remainder is not `0`. -/
theorem eq_of_value_of_mod {x y : OrderPair} (hb : x.b ≠ 0) (hv : x.value = y.value)
    (hm : x.mod = y.mod) (h0 : x.mod ≠ some 0) : x = y := by
  obtain ⟨v, hxv⟩ : ∃ v, x.value = some v := ⟨_, value_of_ne hb⟩
  have hyv : y.value = some v := hv ▸ hxv
  obtain ⟨-, hx⟩ := b_mul_of_value hxv
  obtain ⟨-, hy⟩ := b_mul_of_value hyv
  simp only [mod, hxv, hyv, Option.map_some, Option.some.injEq, ne_eq] at hm h0
  have hm' : (x.b : ℚ) * Int.fract v = y.b * Int.fract v := by
    have := congrArg (Int.cast : ℤ → ℚ) hm
    push_cast at this
    rw [Int.fract, mul_sub, mul_sub, hx, hy]; exact this
  have hf : Int.fract v ≠ 0 := by
    intro hf; apply h0
    have : ((x.a - x.b * ⌊v⌋ : ℤ) : ℚ) = 0 := by
      push_cast; rw [← hx, ← mul_sub, ← Int.fract, hf, mul_zero]
    exact_mod_cast this
  have hb' : (x.b : ℚ) = y.b := mul_right_cancel₀ hf hm'
  have ha : (x.a : ℚ) = y.a := by rw [← hx, ← hy, hb']
  exact OrderPair.ext (by exact_mod_cast ha) (by exact_mod_cast hb')

/-- Where `b ∣ a` both lose the scale: `(2, 1)` and `(4, 2)` keep one ratio and remainder `0`. -/
theorem value_mod_lose : (⟨2, 1⟩ : OrderPair).value = (⟨4, 2⟩ : OrderPair).value ∧
    (⟨2, 1⟩ : OrderPair).mod = some 0 ∧ (⟨4, 2⟩ : OrderPair).mod = some 0 ∧
    (⟨2, 1⟩ : OrderPair) ≠ ⟨4, 2⟩ := by
  refine ⟨?_, ?_, ?_, by decide⟩ <;> norm_num [mod, value]

end T.ZeroScale.OrderPair
