import CottLean.T.ZeroPoint
import CottLean.Nested.RatioPoint

/-!
# A coefficient of any kind and an order of zero

`ZT` in `T/ZeroPoint.lean` takes its coefficient from `T` read as a point, which over ℤ holds only the Gaussian
integers. That is an encoding choice, not a limit of the theory: `½` is the expression `1 ÷ 2`, the pair
`T(1, 2)`. Here the coefficient is generic (`ZOver C`): any commutative monoid `C`, with the order still an
unquotiented `OrderPair`. The product multiplies coefficients in `C` and adds orders, one level at a time
(`mul_levels`).

* `ZT` is `ZOver ℤ[i]`: `toGaussian` carries `⊗` to `ℤ[i]`'s product, so `ZT` maps into it multiplicatively
  and injectively (`ofZT_mul`, `ofZT_injective`).
* A coefficient that is a ratio of two Gaussian integers is `Nested`'s `TC = TOver ℤ[i]`, the pair `z/w`
  unreduced, multiplied coordinatewise. `ℤ[i]` sits inside it as `z/1` (`ofGauss_mul`).

## `p/0 · 0/q = p/q`

A literal `0` in a ratio `T(p, q)` is `Z`'s zero, `1·0¹` (`germ`): `0/q = (1/q)·0`, `p/0 = p·ω`, and
`0/0 = 0·ω = 1` (`germ_zero_zero`), as in `Float/Grade.lean`. A pair with no zero is itself at order `0`. Then
`p/0 · 0/q = p·ω · (1/q)·0 = (p/q)·0⁰` (`germ_mul_germ`), so `0/2 · 3/0 = 3/2`
(`germ_zero_two_mul_three_zero`, `val_three_halves`). Traction's `*` on the same pairs gives `0ω`
(`T.times_zero_two_three_zero`): it keeps the `0` as a coordinate and multiplies by it. A zero with another
coefficient is written as one, `k·0`, and keeps its `k`.
-/

namespace T.TOver

variable {R : Type*} [CommRing R]

instance : One (TOver R) := ⟨⟨1, 1⟩⟩

@[simp] theorem one_p : (1 : TOver R).p = 1 := rfl
@[simp] theorem one_q : (1 : TOver R).q = 1 := rfl

/-- `TOver R` under `·` is a commutative monoid: each coordinate is `R`'s product. -/
instance : CommMonoid (TOver R) where
  mul_assoc x y z := by ext <;> simp [mul_assoc]
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  mul_comm x y := by ext <;> simp [mul_comm]

end T.TOver

namespace T.ZeroScale

open T

/-- `Z(c, (a, b))`, the value `c * 0^(a/b)`, with the coefficient `c` from any `C`. -/
@[ext]
structure ZOver (C : Type*) where
  /-- The coefficient. -/
  c : C
  /-- The order of zero, unquotiented. -/
  n : OrderPair

namespace ZOver

variable {C : Type*} [CommMonoid C]

instance : Mul (ZOver C) := ⟨fun x y => ⟨x.c * y.c, x.n + y.n⟩⟩
instance : One (ZOver C) := ⟨⟨1, 0⟩⟩

@[simp] theorem mul_c (x y : ZOver C) : (x * y).c = x.c * y.c := rfl
@[simp] theorem mul_n (x y : ZOver C) : (x * y).n = x.n + y.n := rfl
@[simp] theorem one_c : (1 : ZOver C).c = 1 := rfl
@[simp] theorem one_n : (1 : ZOver C).n = 0 := rfl

/-- The levels never mix. -/
theorem mul_levels (x y : ZOver C) : (x * y).c = x.c * y.c ∧ (x * y).n = x.n + y.n := ⟨rfl, rfl⟩

instance : CommMonoid (ZOver C) where
  mul_assoc x y z := by ext1 <;> simp only [mul_c, mul_n] <;> first | exact mul_assoc _ _ _ | exact add_assoc _ _ _
  one_mul x := by ext1 <;> simp
  mul_one x := by ext1 <;> simp
  mul_comm x y := by ext1 <;> simp only [mul_c, mul_n] <;> first | exact mul_comm _ _ | exact add_comm _ _

/-- `0 = 1·0¹`. -/
def zero : ZOver C := ⟨1, 1⟩
/-- `ω = 1·0⁻¹`. -/
def omega : ZOver C := ⟨1, -1⟩

/-- `0·ω = 1`. -/
theorem zero_mul_omega : (zero : ZOver C) * omega = 1 := by
  ext1
  · simp [zero, omega]
  · simp [zero, omega]

/-- Scaling by zero keeps the coefficient and adds one to the order, and nothing is lost. -/
theorem zero_mul_injective {x y : ZOver C} (h : zero * x = zero * y) : x = y := by
  have hc := congrArg ZOver.c h
  have ha := congrArg (fun z => z.n.a) h
  have hb := congrArg (fun z => z.n.b) h
  simp only [zero, mul_c, one_mul, mul_n, OrderPair.add_def, OrderPair.one_def, mul_one, one_mul] at hc ha hb
  exact ZOver.ext hc (OrderPair.ext (by linarith) hb)

/-! ## `ZT` is `ZOver ℤ[i]` -/

/-- The point `T(p, q)` as the Gaussian integer `q + p·i`. -/
def ofZT (x : ZT) : ZOver GaussianInt := ⟨toGaussian x.c, x.n⟩

theorem ofZT_mul (x y : ZT) : ofZT (x * y) = ofZT x * ofZT y := by
  ext1
  · exact toGaussian_otimes x.c y.c
  · rfl

theorem ofZT_injective : Function.Injective ofZT := by
  intro x y h
  exact ZT.ext (toGaussian_injective (congrArg ZOver.c h)) (congrArg ZOver.n h)

/-! ## Ratio coefficients -/

/-- A Gaussian integer `z` as the ratio `z/1`. -/
def ofGauss (x : ZOver GaussianInt) : ZOver TC := ⟨⟨x.c, 1⟩, x.n⟩

theorem ofGauss_mul (x y : ZOver GaussianInt) : ofGauss (x * y) = ofGauss x * ofGauss y := by
  ext1
  · ext <;> simp [ofGauss]
  · rfl

/-- A literal `0` is `Z`'s zero, `1·0¹` (`Z.zero`): in a numerator it is `0¹`, in a denominator `0⁻¹`, and it
leaves `1` in the coefficient. So `0/q = (1/q)·0`, `p/0 = p·ω`, and `0/0 = 0·ω = 1·0⁰`, as in `Float/Grade.lean`'s
`rewrite_pq`. A pair with no zero is itself at order `0`. -/
def germ (x : T) : ZOver TC :=
  if x.p = 0 then
    if x.q = 0 then ⟨⟨1, 1⟩, 0⟩ else ⟨⟨1, x.q⟩, 1⟩
  else if x.q = 0 then ⟨⟨x.p, 1⟩, -1⟩
  else ⟨⟨x.p, x.q⟩, 0⟩

/-- `0/0 = 0·ω = 1`: the two zeros are `Z`'s zero and cancel, as `zero_mul_omega` says. -/
theorem germ_zero_zero : germ ⟨0, 0⟩ = 1 := by
  simp [germ]; rfl

/-- `p/0 · 0/q = p/q`: the `ω` and the zero carry their coefficients `p` and `1/q`, and the orders cancel. -/
theorem germ_mul_germ {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    germ ⟨p, 0⟩ * germ ⟨0, q⟩ = germ ⟨p, q⟩ := by
  simp only [germ, hp, hq, if_false, if_true]
  ext1
  · ext <;> simp
  · rfl

/-- `0/2 · 3/0 = 3/2`. -/
theorem germ_zero_two_mul_three_zero : germ ⟨0, 2⟩ * germ ⟨3, 0⟩ = ⟨⟨3, 2⟩, ⟨0, 1⟩⟩ := by
  rw [mul_comm, germ_mul_germ (by decide) (by decide)]
  simp [germ]

/-- Its coefficient is `3/2` as a complex number. -/
theorem val_three_halves : TC.val ⟨3, 2⟩ = 3 / 2 := by
  simp [TC.val, map_ofNat]

end ZOver

end T.ZeroScale
