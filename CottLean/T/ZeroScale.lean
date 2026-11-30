import CottLean.T.Bases
import Mathlib.Algebra.DualNumber

/-!
# A coefficient and an order of zero

`Z(p, q) = p·0^q`. The coefficient is `p` and the order of the zero is `q`; a negative order is a power
of `ω`. So `k = Z(k, 0)`, `−1 = Z(−1, 0)`, `0 = Z(1, 1)`, `0ᵏ = Z(1, k)`, `ω = Z(1, −1)` and
`ωᵏ = Z(1, −k)`. Multiplying multiplies the coefficients and adds the orders.

## The order is an unquotiented pair

The order is a pair `(a, b)` of integers (`OrderPair`), not a ratio: nothing identifies `(2, 4)` with
`(1, 2)`, and `b` may be `0`. Orders add with fraction `+`, `(a, b) + (c, d) = (ad + cb, bd)`: `pairPlus` on
integers. A whole order is `(n, 1)` and stays one. The addition is a monoid, not a group:
`(a, b) + (−a, b) = (0, b²)`.

`0^(p, q) = Z(1, (p, q))` (`zeroPow`): the exponent pair is the order, for every pair, `ω = (1, 0)` and
`Ω = (0, 0)` included. The product law holds by `Z`'s product with no condition (`zeroPow_mul`), so
`0^ω·0^ω = 0^Ω` (`zeroPow_omega_add_omega`), and nothing reduces: `0^(1, 2)·0^(1, 2) = 0^(4, 4)`, which is
not `0^(1, 1)` (`zeroPow_half_mul_half`, `zeroPow_four_four_ne`). The reciprocal law does not hold of the
value: `0^(a, b)·0^(−a, b) = 0^(0, b²)`, which is `1` only through the ratio quotient (`zeroPow_mul_neg`,
`ratio_zeroPow_mul_neg`). A power of a coefficient-`1` monomial multiplies its order pair coordinatewise
(`monoPow`), so `0^(−1, 2) = ω^(1, 2)` as values (`zeroPow_neg_half`). On a whole order that is the
product (`monoPow_whole`); off one it is not (`monoPow_ne_mul_self`).

Two orders with `b = 0` add to `Ω` whatever they were (`OrderPair.infinite_add`), as `L`'s two infinite scales
add to `0 : 0`, and `Ω` absorbs every order. So `0^Ω` is an idempotent other than `1`, and multiplying by it is
the coefficient quotient: `0^Ω·x = 0^Ω·y` exactly when `x` and `y` have one coefficient
(`zeroPow_Omega_mul_eq_iff`), so `0`, `ω` and `1` read alike (`zeroPow_Omega_forgets`).

What `0^(p, q)` "is" otherwise is a quotient of the pair, a reading that names what it identifies:

* **ratio** (`Z.ratio`): `(a, b) ~ (ka, kb)` for `k ≠ 0`, which makes the pair a ratio, read as `a/b`; no
  reading at `b = 0`.
* **direction** (`Z.direction`): with `θ = arg(b + i·a)` and `a/b = tan θ`, only `k > 0`; the half-plane
  is the coefficient's sign, and at `b = 0` the order is dropped and the coefficient is `−sign a`.

They disagree at `0^(−1, −1)`, `0` against `−0` (`ratio_ne_direction`). The rules of `zeroPow` in
`T/Bases.lean` on the axes are the direction quotient's values (`direction_axes`, `direction_axis_iff`), and
its rotation off the axes is a third reading. Each quotient lands in its own type, `Option (ℤ × ℚ)`, and an
order with `b = 0` has no value (`OrderPair.value` is `none` there, so Lean's `a/0 = 0` is never reached).
Through the ratio quotient the product law holds with no condition, since a product has `b = 0` exactly
when a factor does (`ratio_mul`, `OrderPair.value_add`). Through the direction quotient it holds where both
orders have a value (`direction_mul`); at `b = 0` the direction quotient breaks it, the value does not
(`direction_mul_fails`).

## Why `L` cannot hold it

`Lmul` adds scales with fraction `+`, and fraction `+` is the dual-number product
(`T.toDual_plus`). On ratios, `(a : d) ↦ d + a·ε` takes `pairPlus` to `·` (`ratioDual_pairPlus`). Zero's
scale unit `−1 : 0` is `−ε` (`ratioDual_zeroScale`). So both of the exponent law's failures in `Bases` are
`ε² = 0`:

* `zeroScale_absorbs`: `(−1 : 0) + (a : 1) = (−1 : 0)`. It is `−ε·(1 + a·ε) = −ε − a·ε²`, and the
  coefficient's scale `a` sits in the `ε²` term the dual numbers drop.
* `zeroScale_sq`: `(−1 : 0) + (−1 : 0) = (0 : 0)`. It is `(−ε)² = ε² = 0`, so two zeros make `0ω`.
  Any two infinite scales do the same (`T.ZeroScale.ZT.pairPlus_infinite` in `T/ZeroPoint.lean`), so scale
  `0 : 0` is a quotient: `0·ω·(−1)` and `0²·ω³·(−1)` read alike and are different `ZT` values
  (`ZT.L_forgets_order`).

So `L`'s scale coordinate cannot hold a coefficient and an order of zero. `T/ZeroAlgebra.lean` derives `Z`'s
operations, its logarithm `E` and where traction's products hold it, and `T/Residual.lean` keeps a
coefficient `0` from ever being reached.

## What it keeps

* `zero_mul_omega`: `0·ω = 1`, where the wheel gives `0ω`.
* `negZero_ne_zero`: with the sign in the coefficient, `−0 = Z(−1, 1)` is not `0`. Traction's `−x =
  T(−p, q)` gives `−0 = 0` (`T.neg_zero_eq`), so `Z`'s minus is not traction's `−`.
* `negOne_ne_zeroPow`: `−1` is no value `Z(1, k)`, though the direction quotient reads some as `−1`.
-/

namespace T.Unquotiented

open TrivSqZeroExt DualNumber

/-! ## The scale coordinate of `L` is the dual numbers -/

/-- A ratio `a : d` as the dual number `d + a·ε`. -/
def ratioDual (x : Ratio) : DualNumber ℝ := inl x.2 + inr x.1

/-- Fraction `+` on ratios is the dual-number product. -/
theorem ratioDual_pairPlus (x y : Ratio) : ratioDual (pairPlus x y) = ratioDual x * ratioDual y := by
  ext <;> simp [ratioDual, pairPlus]; ring

theorem ratioDual_injective : Function.Injective ratioDual := by
  intro x y h
  exact Prod.ext (by simpa [ratioDual] using congrArg TrivSqZeroExt.snd h)
    (by simpa [ratioDual] using congrArg TrivSqZeroExt.fst h)

/-- Zero's scale unit `−1 : 0` is `−ε`. -/
theorem ratioDual_zeroScale : ratioDual Base.zero.scaleUnit = -ε := by
  ext <;> simp [ratioDual, Base.zero]

/-- A finite scale `a : 1` is `1 + a·ε`. -/
theorem ratioDual_finite (a : ℝ) : ratioDual (a, 1) = 1 + a • ε := by
  ext <;> simp [ratioDual]

/-- Zero's scale absorbs a finite one: the coefficient's scale is lost. -/
theorem zeroScale_absorbs (a : ℝ) : pairPlus Base.zero.scaleUnit (a, 1) = Base.zero.scaleUnit := by
  simp [pairPlus, Base.zero]

/-- Because it sits in the `ε²` term: `−ε·(1 + a·ε) = −ε`. -/
theorem zeroScale_absorbs_dual (a : ℝ) : (-ε : DualNumber ℝ) * (1 + a • ε) = -ε := by
  rw [mul_add, mul_one, mul_smul_comm, neg_mul, eps_mul_eps, neg_zero, smul_zero, add_zero]

/-- Two zeros' scales make `0 : 0`. -/
theorem zeroScale_sq : pairPlus Base.zero.scaleUnit Base.zero.scaleUnit = (0, 0) := by
  simp [pairPlus, Base.zero]

/-- Because `(−ε)² = ε² = 0`. -/
theorem zeroScale_sq_dual : (-ε : DualNumber ℝ) * -ε = 0 := by
  rw [neg_mul_neg, eps_mul_eps]

end T.Unquotiented

namespace T.ZeroScale

/-! ## An order of zero: an unquotiented pair -/

/-- An order of zero, the pair `(a, b)`, unquotiented: `(2, 4)` is not `(1, 2)`, and `b` may be `0`. It is a
ratio only through the ratio quotient. As an exponent, `ω = (1, 0)` and `Ω = (0, 0)`. -/
@[ext]
structure OrderPair where
  /-- The first coordinate, the numerator under the ratio quotient. -/
  a : ℤ
  /-- The second coordinate, the denominator under the ratio quotient; it may be `0`. -/
  b : ℤ
  deriving DecidableEq

namespace OrderPair

/-- Orders add with fraction `+`, `(a, b) + (c, d) = (ad + cb, bd)`, unquotiented: `pairPlus` on integers. -/
instance : Add OrderPair := ⟨fun x y => ⟨x.a * y.b + y.a * x.b, x.b * y.b⟩⟩
instance : Zero OrderPair := ⟨⟨0, 1⟩⟩
instance : One OrderPair := ⟨⟨1, 1⟩⟩
/-- `−(a, b) = (−a, b)`, the order of `ω^k` against `0^k`. It is no additive inverse:
`(a, b) + (−a, b) = (0, b²)`. -/
instance : Neg OrderPair := ⟨fun x => ⟨-x.a, x.b⟩⟩
/-- The whole order `n` is `(n, 1)`. -/
instance : NatCast OrderPair := ⟨fun n => ⟨n, 1⟩⟩
instance : IntCast OrderPair := ⟨fun n => ⟨n, 1⟩⟩

@[simp] theorem add_def (x y : OrderPair) : x + y = ⟨x.a * y.b + y.a * x.b, x.b * y.b⟩ := rfl
@[simp] theorem zero_def : (0 : OrderPair) = ⟨0, 1⟩ := rfl
@[simp] theorem one_def : (1 : OrderPair) = ⟨1, 1⟩ := rfl
@[simp] theorem neg_def (x : OrderPair) : -x = ⟨-x.a, x.b⟩ := rfl
@[simp] theorem natCast_def (n : ℕ) : (n : OrderPair) = ⟨n, 1⟩ := rfl
@[simp] theorem intCast_def (n : ℤ) : (n : OrderPair) = ⟨n, 1⟩ := rfl
@[simp] theorem ofNat_def (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : OrderPair) = ⟨OfNat.ofNat n, 1⟩ := rfl

instance : AddCommMonoid OrderPair where
  add_assoc x y z := by ext <;> simp only [add_def] <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp only [add_def] <;> ring
  nsmul := nsmulRec

/-- A multiple of a whole order is whole: `k·(n, 1) = (kn, 1)`. -/
theorem nsmul_whole (k : ℕ) (n : ℤ) : k • (⟨n, 1⟩ : OrderPair) = ⟨k * n, 1⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih => rw [succ_nsmul, ih]; ext <;> simp; ring

/-- The value `a/b`: the ratio quotient's reading, a different kind of value, in `ℚ`. At `b = 0` there is
none: Lean's `a/0 = 0` is no reading, and it is never reached. -/
def value (x : OrderPair) : Option ℚ := if x.b = 0 then none else some ((x.a : ℚ) / x.b)

theorem value_of_ne {x : OrderPair} (h : x.b ≠ 0) : x.value = some ((x.a : ℚ) / x.b) := if_neg h

theorem value_eq_none_iff (x : OrderPair) : x.value = none ↔ x.b = 0 := by
  unfold value; split_ifs with h <;> simp [h]

/-- The values add, with no condition: where either `b` is `0`, so is the sum's, and neither side has a
value. -/
theorem value_add (x y : OrderPair) : (x + y).value = Option.map₂ (· + ·) x.value y.value := by
  by_cases hx : x.b = 0
  · simp [value, hx]
  by_cases hy : y.b = 0
  · simp [value, hy]
  have hx' : (x.b : ℚ) ≠ 0 := by exact_mod_cast hx
  have hy' : (y.b : ℚ) ≠ 0 := by exact_mod_cast hy
  rw [value_of_ne hx, value_of_ne hy, value_of_ne (show (x + y).b ≠ 0 from mul_ne_zero hx hy)]
  simp only [Option.map₂_some_some, Option.some.injEq, add_def]; push_cast; field_simp

@[simp] theorem value_mk (a b : ℤ) :
    (⟨a, b⟩ : OrderPair).value = if b = 0 then none else some ((a : ℚ) / b) := rfl
@[simp] theorem value_intCast (n : ℤ) : (n : OrderPair).value = some n := by simp [value]
@[simp] theorem value_zero : (0 : OrderPair).value = some 0 := by simp [value]
@[simp] theorem value_one : (1 : OrderPair).value = some 1 := by simp [value]

end OrderPair

/-! ## `Z` -/

/-- `Z(p, q) = p·0^q`: a coefficient and an order of zero, the order an unquotiented pair. -/
@[ext]
structure Z where
  /-- The coefficient. -/
  p : ℤ
  /-- The order of the zero, an unquotiented pair; negative for a power of `ω`. -/
  q : OrderPair
  deriving DecidableEq

namespace Z

instance : Mul Z := ⟨fun x y => ⟨x.p * y.p, x.q + y.q⟩⟩
instance : One Z := ⟨⟨1, 0⟩⟩

@[simp] theorem mul_def (x y : Z) : x * y = ⟨x.p * y.p, x.q + y.q⟩ := rfl
@[simp] theorem one_def : (1 : Z) = ⟨1, 0⟩ := rfl

instance : CommMonoid Z where
  mul_assoc x y z := by
    ext1 <;> simp only [mul_def] <;> first | exact mul_assoc _ _ _ | exact add_assoc _ _ _
  one_mul x := by ext1 <;> simp
  mul_one x := by ext1 <;> simp
  mul_comm x y := by ext1 <;> simp [mul_comm, add_comm]

/-- The integer `k`, of order `0`. -/
def ofInt (k : ℤ) : Z := ⟨k, 0⟩
/-- `0 = Z(1, 1)`. -/
def zero : Z := ⟨1, 1⟩
/-- `ω = Z(1, −1)`. -/
def omega : Z := ⟨1, -1⟩
/-- `−0 = Z(−1, 1)`. -/
def negZero : Z := ⟨-1, 1⟩

/-- The power of a monomial multiplies its order, as a multiple under fraction `+`. -/
theorem pow_def (x : Z) (k : ℕ) : x ^ k = ⟨x.p ^ k, k • x.q⟩ := by
  induction k with
  | zero => ext1 <;> simp
  | succ k ih => rw [pow_succ, ih]; ext1 <;> simp [pow_succ, succ_nsmul]

/-- A whole order stays whole: `0^k = Z(1, (k, 1))`. -/
theorem zero_pow (k : ℕ) : zero ^ k = ⟨1, k⟩ := by
  rw [pow_def]; ext1
  · simp [zero]
  · simpa [zero] using OrderPair.nsmul_whole k 1

theorem omega_pow (k : ℕ) : omega ^ k = ⟨1, -k⟩ := by
  rw [pow_def]; ext1
  · simp [omega]
  · simpa [omega] using OrderPair.nsmul_whole k (-1)

/-- `0·ω = 1`, where the wheel gives `0ω`. -/
theorem zero_mul_omega : zero * omega = 1 := by ext <;> simp [zero, omega]

theorem ofInt_mul (a b : ℤ) : ofInt (a * b) = ofInt a * ofInt b := by ext <;> simp [ofInt]

theorem negOne_eq : ofInt (-1) = ⟨-1, 0⟩ := rfl

/-- `−0` is not `0`: the sign is in the coefficient. -/
theorem negZero_ne_zero : negZero ≠ zero := by decide

theorem negZero_eq : negZero = ofInt (-1) * zero := by ext <;> simp [negZero, ofInt, zero]

/-- Traction's own `−` fixes `0`. -/
theorem _root_.T.neg_zero_eq : -(0 : T) = 0 := by rfl

/-- `−1` is no value `Z(1, k)`, a power of zero or of `ω` at any order. The direction quotient below reads
some of them as `−1`; the values stay apart. -/
theorem negOne_ne_zeroPow (k : OrderPair) : ofInt (-1) ≠ ⟨1, k⟩ := by
  intro h; have := congrArg Z.p h; simp [ofInt] at this

end Z

/-! ## `0^(p, q)`: the exponent pair kept as written -/

/-- `0^(p, q) = Z(1, (p, q))`: coefficient `1`, and the exponent pair as the order, unquotiented. Every pair has
one, `ω = (1, 0)` and `Ω = (0, 0)` included. -/
def zeroPow (p q : ℤ) : Z := ⟨1, ⟨p, q⟩⟩

/-- The product law, by `Z`'s product: the exponent pairs add with fraction `+`, with no condition on either.
The reciprocal law holds only through the ratio quotient (`zeroPow_mul_neg`). -/
theorem zeroPow_mul (p q r s : ℤ) : zeroPow p q * zeroPow r s = zeroPow (p * s + r * q) (q * s) := by
  ext <;> simp [zeroPow]

/-- A whole exponent is the whole order: `0^(n, 1) = 0^n`. -/
theorem zeroPow_whole (n : ℕ) : zeroPow n 1 = Z.zero ^ n := by
  rw [Z.zero_pow]; rfl

/-- `0^(1, 1)` is `0`. -/
theorem zeroPow_one_one : zeroPow 1 1 = Z.zero := rfl

/-- `0^ω·0^ω = 0^Ω`: `ω + ω = Ω`, as traction's `ω + ω = 0ω`. -/
theorem zeroPow_omega_add_omega : zeroPow 1 0 * zeroPow 1 0 = zeroPow 0 0 := by decide

/-- Nothing reduces: `0^(1, 2)·0^(1, 2) = 0^(4, 4)`, and that is not `0^(1, 1)`. -/
theorem zeroPow_half_mul_half : zeroPow 1 2 * zeroPow 1 2 = zeroPow 4 4 := by decide

theorem zeroPow_four_four_ne : zeroPow 4 4 ≠ zeroPow 1 1 := by decide

/-- The reciprocal law does not hold of the value: `0^(a, b)·0^(−a, b) = 0^(0, b²)`, which is `0^(0, 1) = 1`
only where `b² = 1`. At `ω`, `0^ω·0^(−ω) = 0^Ω`. -/
theorem zeroPow_mul_neg (a b : ℤ) : zeroPow a b * zeroPow (-a) b = zeroPow 0 (b * b) := by
  ext <;> simp [zeroPow]

/-- `(0^q)^r = 0^(q·r)`: a power of a coefficient-`1` monomial multiplies its order pair by the exponent pair,
coordinatewise and unquotiented. A coefficient other than `1` is not ruled on. -/
def monoPow (q r : OrderPair) : Z := ⟨1, ⟨q.a * r.a, q.b * r.b⟩⟩

/-- So `0^(−1, 2) = ω^(1, 2)` as values, with nothing identified. -/
theorem zeroPow_neg_half : zeroPow (-1) 2 = monoPow Z.omega.q ⟨1, 2⟩ := by decide

/-- On a whole order a whole power is the product: `(0^(n, 1))^k = Z(1, (n, 1))^k`. -/
theorem monoPow_whole (n : ℤ) (k : ℕ) : monoPow ⟨n, 1⟩ k = (⟨1, ⟨n, 1⟩⟩ : Z) ^ k := by
  ext <;> simp [monoPow, Z.pow_def, OrderPair.nsmul_whole, mul_comm]

/-- Off a whole order they part: `(0^(1, 2))^(2, 1) = Z(1, (2, 2))`, while `0^(1, 2)·0^(1, 2) = Z(1, (4, 4))`.
They meet only in the ratio quotient. -/
theorem monoPow_ne_mul_self : monoPow ⟨1, 2⟩ 2 ≠ zeroPow 1 2 * zeroPow 1 2 := by decide

/-! ## Two quotients of `Z`

Each reads a value through what it identifies. Neither is the value. -/

/-- The ratio quotient: the coefficient, and the order by its value `a/b`. It identifies `(a, b)` with `(ka, kb)`
for every `k ≠ 0`, which makes the pair a ratio, and has no reading where `b = 0`. -/
def Z.ratio (x : Z) : Option (ℤ × ℚ) := x.q.value.map fun v => (x.p, v)

/-- The direction quotient, with `θ = arg(b + i·a)` and `a/b = tan θ`. It identifies `(a, b)` with `(ka, kb)` for
`k > 0` only, and keeps the half-plane in the coefficient's sign: `+` for `b > 0`, `−` for `b < 0`. At `b = 0`
the order is dropped and the coefficient takes `−sign a`. `(0, 0)` has no direction. -/
def Z.direction (x : Z) : Option (ℤ × ℚ) :=
  match x.q.value with
  | some v => some (x.p * x.q.b.sign, v)
  | none => if x.q.a ≠ 0 then some (-(x.p * x.q.a.sign), 0) else none

/-- Through the ratio quotient, where `b ≠ 0`, the reciprocal law holds: the product reads as `1`. -/
theorem ratio_zeroPow_mul_neg {a b : ℤ} (hb : b ≠ 0) :
    (zeroPow a b * zeroPow (-a) b).ratio = some (1, 0) := by
  rw [zeroPow_mul_neg]; simp [Z.ratio, zeroPow, hb]

/-- The ratio quotient forgets any non-zero multiple of the exponent. -/
theorem ratio_zeroPow_smul {k : ℤ} (hk : k ≠ 0) (p q : ℤ) :
    (zeroPow (k * p) (k * q)).ratio = (zeroPow p q).ratio := by
  by_cases hq : q = 0
  · simp [Z.ratio, zeroPow, hq]
  · have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    simp [Z.ratio, zeroPow, hq, hk, OrderPair.value, mul_div_mul_left _ _ hk']

/-- The direction quotient forgets a positive multiple. -/
theorem direction_zeroPow_smul {k : ℤ} (hk : 0 < k) (p q : ℤ) :
    (zeroPow (k * p) (k * q)).direction = (zeroPow p q).direction := by
  have hk0 : k ≠ 0 := hk.ne'
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk0
  by_cases hq : q = 0
  · by_cases hp : p = 0
    · simp [Z.direction, zeroPow, hq, hp]
    · simp [Z.direction, zeroPow, hq, hp, hk0, Int.sign_mul, Int.sign_eq_one_of_pos hk]
  · simp [Z.direction, zeroPow, hq, hk0, Int.sign_mul, Int.sign_eq_one_of_pos hk, OrderPair.value,
      mul_div_mul_left _ _ hk']

/-- `0^(−1, −1)`: the ratio quotient reads it as `0^(1, 1) = 0`, the direction quotient as `−0`. -/
theorem ratio_ne_direction :
    (zeroPow (-1) (-1)).ratio = some (1, 1) ∧ (zeroPow (-1) (-1)).direction = some (-1, 1) ∧
      (zeroPow 1 1).direction = some (1, 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Z.ratio, Z.direction, zeroPow, OrderPair.value]

/-- The axis readings, `zeroPow`'s rules in `T/Bases.lean`, are the direction quotient's values:
`0^(0, 1) = 1`, `0^(0, −1) = −1`, `0^(1, 0) = −1`, `0^(−1, 0) = 1`, and `0^Ω` has none. -/
theorem direction_axes :
    (zeroPow 0 1).direction = some (1, 0) ∧ (zeroPow 0 (-1)).direction = some (-1, 0) ∧
      (zeroPow 1 0).direction = some (-1, 0) ∧ (zeroPow (-1) 0).direction = some (1, 0) ∧
      (zeroPow 0 0).direction = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Z.direction, zeroPow, OrderPair.value]

/-- On the axes the direction quotient reads `1` exactly when `D = q − p` is positive. -/
theorem direction_axis_iff {p q : ℤ} (hax : p = 0 ∨ q = 0) (hne : ¬(p = 0 ∧ q = 0)) :
    (zeroPow p q).direction = some (1, 0) ↔ 0 < q - p := by
  rcases hax with rfl | rfl
  · have hq : q ≠ 0 := fun h => hne ⟨rfl, h⟩
    rcases lt_or_gt_of_ne hq with h | h
    · simp [Z.direction, zeroPow, hq, Int.sign_eq_neg_one_of_neg h, h.not_gt, OrderPair.value]
    · simp [Z.direction, zeroPow, hq, Int.sign_eq_one_of_pos h, h, OrderPair.value]
  · have hp : p ≠ 0 := fun h => hne ⟨h, rfl⟩
    rcases lt_or_gt_of_ne hp with h | h
    · simp [Z.direction, zeroPow, hp, Int.sign_eq_neg_one_of_neg h, h]
    · simp [Z.direction, zeroPow, hp, Int.sign_eq_one_of_pos h, h.not_gt]

/-- Through the ratio quotient the law is the classical one: coefficients multiply, values add. It holds with
no condition: where either order has `b = 0`, so does the product's, and neither side has a reading. -/
theorem ratio_mul (x y : Z) :
    (x * y).ratio = Option.map₂ (fun r s => (r.1 * s.1, r.2 + s.2)) x.ratio y.ratio := by
  simp only [Z.ratio, Z.mul_def, OrderPair.value_add]
  rcases x.q.value with _ | u <;> rcases y.q.value with _ | v <;> rfl

/-- Through the direction quotient too, where both orders have a value. -/
theorem direction_mul {x y : Z} {u v : ℚ} (hx : x.q.value = some u) (hy : y.q.value = some v) :
    (x * y).direction = some (x.p * x.q.b.sign * (y.p * y.q.b.sign), u + v) := by
  simp only [Z.direction, Z.mul_def, OrderPair.value_add, hx, hy, Option.map₂_some_some]
  rw [show (x.q + y.q).b = x.q.b * y.q.b from rfl, Int.sign_mul]
  congr 2; ring

/-- At `b = 0` the direction quotient breaks the law: `0^1·0^ω` is `0^(1, 0)`, read `−1`, while the
readings of the factors, `0` and `−1`, multiply to `−0`. The value keeps the law; the reading drops an order. -/
theorem direction_mul_fails :
    zeroPow 1 1 * zeroPow 1 0 = zeroPow 1 0 ∧ (zeroPow 1 0).direction = some (-1, 0) ∧
      (zeroPow 1 1).direction = some (1, 1) := by
  refine ⟨by decide, ?_, ?_⟩ <;> simp [Z.direction, zeroPow, OrderPair.value]

/-! ## `0^Ω`: the coefficient quotient

Orders add with `pairPlus`, so `L`'s `0 : 0` comes back one level down: two orders with `b = 0` add to
`Ω = (0, 0)` whatever they were, and `Ω` absorbs every order. So `0^Ω` is an idempotent other than `1`, and
multiplying by it keeps the coefficient and drops the order: `0^Ω·x = 0^Ω·y` exactly when `x` and `y` have one
coefficient. That is a quotient, the one that reads a value by its coefficient alone, and `0^Ω` is how `Z`'s
own product applies it. Neither the ratio nor the direction quotient reads `0^Ω`. -/

namespace OrderPair

/-- `Ω = (0, 0)`. -/
def Omega : OrderPair := ⟨0, 0⟩

/-- Two orders with `b = 0` add to `Ω`, whatever they were: `pairPlus_infinite` on orders. -/
theorem infinite_add (a c : ℤ) : (⟨a, 0⟩ : OrderPair) + ⟨c, 0⟩ = Omega := by
  ext <;> simp [Omega]

/-- `Ω` absorbs every order. -/
theorem Omega_add (x : OrderPair) : Omega + x = Omega := by
  ext <;> simp [Omega]

theorem Omega_value : Omega.value = none := by simp [Omega]

end OrderPair

/-- `0^Ω·x` keeps `x`'s coefficient and drops its order. -/
theorem zeroPow_Omega_mul (x : Z) : zeroPow 0 0 * x = ⟨x.p, OrderPair.Omega⟩ := by
  ext1
  · simp [zeroPow]
  · exact OrderPair.Omega_add x.q

/-- `0^Ω` is idempotent, and it is not `1`. -/
theorem zeroPow_Omega_idem : zeroPow 0 0 * zeroPow 0 0 = zeroPow 0 0 ∧ zeroPow 0 0 ≠ 1 := by
  decide

/-- Multiplying by `0^Ω` is the coefficient quotient: it identifies exactly the values with one coefficient.
Scaling by `0` loses nothing (`ZT.zero_mul_injective`); scaling by `0^Ω` loses the whole order. -/
theorem zeroPow_Omega_mul_eq_iff (x y : Z) : zeroPow 0 0 * x = zeroPow 0 0 * y ↔ x.p = y.p := by
  rw [zeroPow_Omega_mul, zeroPow_Omega_mul]
  constructor
  · intro h; exact (Z.mk.inj h).1
  · intro h; rw [h]

/-- So `0`, `ω` and `1` are three values that `0^Ω` reads alike. -/
theorem zeroPow_Omega_forgets :
    zeroPow 0 0 * Z.zero = zeroPow 0 0 * Z.omega ∧ zeroPow 0 0 * Z.omega = zeroPow 0 0 * 1 ∧
      Z.zero ≠ Z.omega ∧ Z.omega ≠ 1 ∧ Z.zero ≠ 1 := by
  decide

/-- Neither quotient of the order reads `0^Ω`. -/
theorem zeroPow_Omega_readings : (zeroPow 0 0).ratio = none ∧ (zeroPow 0 0).direction = none := by
  constructor <;> simp [Z.ratio, Z.direction, zeroPow, OrderPair.value]

end T.ZeroScale
