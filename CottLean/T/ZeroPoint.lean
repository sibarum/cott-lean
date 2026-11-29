import CottLean.T.ZeroScale
import CottLean.T.Mobius
import CottLean.T.Readings
import CottLean.T.TangentAddition
import CottLean.T.Transform

/-!
# A point and an order of zero

`Z((p, q), (a, b))` is the value `(q + i*p) * 0^(a/b)`: a coefficient that is a point of the plane, traction's
`T(p, q)`, and an order of zero, an unquotiented `OrderPair` (`ZT`). It is a pair of pairs, not a triple:
every operation acts on one level at a time.

## The levels never mix

The product multiplies the points with `⊗` and adds the orders with fraction `+` (`mul_levels`), so it is a
commutative monoid level by level. `Z`'s integer coefficient is the point `T(0, k)` on the real axis, and `Z`
sits inside multiplicatively (`ofZ_mul`, `ofZ_injective`). `0·ω = 1` still holds (`zero_mul_omega`).

## Scaling by zero keeps the point

`0·x` changes only the order (`zero_mul`), and nothing is lost: `0·x = 0·y` only when `x = y`
(`zero_mul_injective`). The magnitude and the direction both stay in the point, and the order says how many
zeros are attached.

## Readings, each in its own type

* **The log reading** (`log`): `((log N(c), θ(c)), n)`. `⊗` adds the scale and the angle, and the orders add,
  so `log` turns the product into `+` at both levels with no condition (`log_mul`). The angle is taken in
  `Real.Angle`, which forgets the winding: the integer count of whole turns. The order of zero is the radial
  count of the same kind, the number of `log 0`s in the magnitude, and this reading keeps it whole.
  `0ω` has no log.
* **The polar reading of the standard part** (`polar`): the direction `θ(c)`, and the magnitude as `Bases`'
  scale ratio. At order `0` that is `log N(c) : 1`, the finite magnitude; at a positive order it is zero's
  scale unit `−1 : 0`, and at a negative one `ω`'s, `1 : 0`. So scaling by zero keeps the direction and drops
  the magnitude: `polar (0·x) = (−1 : 0, θ(x))` (`polar_zero_mul`). It is a quotient of the value: `0·1` and
  `0·2` have one polar reading and are different values (`polar_forgets`). That is `zeroScale_absorbs` of
  `T/ZeroScale.lean`, `(−1 : 0) + (a : 1) = (−1 : 0)`, seen from the value that keeps `a`.

## Scale `0 : 0` is a quotient

In `L` the scales add with `pairPlus`, and two infinite scales always give `0 : 0`, whatever they were
(`pairPlus_infinite`). So `0·ω·(−1)` and `0²·ω³·(−1)` both read scale `0 : 0`, turn `1/2`, while as `ZT` they are
the point `−1` with orders `(0, 1)` and `(−1, 1)` (`L_forgets_order`). A value read as scale `0 : 0` is held by a
point and an order; the `L` pair is its reading.

## Against traction's `*`

`T(0, 2) * T(3, 0) = 0ω`: traction's `*` loses both integers (`T.times_zero_two_three_zero`). Here the zero and
the `ω` carry their coefficients, and `(2·0)·(3·ω) = 6` (`two_zero_mul_three_omega`). Taking the coefficient
from `T` read as a point is an encoding choice: it holds the Gaussian integers. `T/ZeroOver.lean` makes the
coefficient generic, and with a ratio coefficient states `0/2 · 3/0 = 3/2` itself.
-/

namespace T

theorem norm_pos_of_ne {x : T} (hx : x ≠ «0ω») : 0 < T.norm x := by
  have h : x.p ≠ 0 ∨ x.q ≠ 0 := by
    by_contra h; simp only [not_or, not_not] at h; exact hx (T.ext h.1 h.2)
  unfold T.norm
  rcases h with h | h
  · have := pow_pos (abs_pos.mpr h) 2; nlinarith [sq_nonneg x.q, sq_abs x.p]
  · have := pow_pos (abs_pos.mpr h) 2; nlinarith [sq_nonneg x.p, sq_abs x.q]

/-- Traction's `1` as a point, `T(0, 1)`, is `⊗`'s unit. -/
theorem zero_one_otimes (x : T) : (⟨0, 1⟩ : T) ⊗ x = x := by
  ext <;> simp [otimes]

/-- `T(0, 2) * T(3, 0) = 0ω`: `*` loses both integers. -/
theorem times_zero_two_three_zero : (⟨0, 2⟩ : T) * ⟨3, 0⟩ = «0ω» := by decide

end T

namespace T.ZeroScale

open T T.Unquotiented

/-- `Z((p, q), (a, b))`, the value `(q + i*p) * 0^(a/b)`: a point and an order of zero, each a pair. -/
@[ext]
structure ZT where
  /-- The coefficient, the point `q + i*p`. -/
  c : T
  /-- The order of zero, unquotiented. -/
  n : OrderPair
  deriving DecidableEq

namespace ZT

instance : Mul ZT := ⟨fun x y => ⟨x.c ⊗ y.c, x.n + y.n⟩⟩
instance : One ZT := ⟨⟨⟨0, 1⟩, 0⟩⟩

@[simp] theorem mul_c (x y : ZT) : (x * y).c = x.c ⊗ y.c := rfl
@[simp] theorem mul_n (x y : ZT) : (x * y).n = x.n + y.n := rfl
@[simp] theorem one_c : (1 : ZT).c = ⟨0, 1⟩ := rfl
@[simp] theorem one_n : (1 : ZT).n = 0 := rfl

/-- The levels never mix: the product's point is the points' `⊗`, and its order the orders' sum. -/
theorem mul_levels (x y : ZT) : (x * y).c = x.c ⊗ y.c ∧ (x * y).n = x.n + y.n := ⟨rfl, rfl⟩

instance : CommMonoid ZT where
  mul_assoc x y z := by
    ext <;> simp only [mul_c, mul_n, otimes, OrderPair.add_def] <;> ring
  one_mul x := by ext <;> simp [otimes]
  mul_one x := by ext <;> simp [otimes]
  mul_comm x y := by
    ext <;> simp only [mul_c, mul_n, otimes, OrderPair.add_def] <;> ring

/-- `Z`'s integer coefficient `k` is the point `T(0, k)`, on the real axis. -/
def ofZ (x : Z) : ZT := ⟨complexInt x.p, x.q⟩

theorem ofZ_mul (x y : Z) : ofZ (x * y) = ofZ x * ofZ y := by
  ext1
  · exact complexInt_otimes x.p y.p
  · rfl

theorem ofZ_injective : Function.Injective ofZ := by
  intro x y h
  have hc := congrArg (fun z => z.c.q) h
  have hn := congrArg ZT.n h
  exact Z.ext hc hn

/-- `0 = 1·0¹`. -/
def zero : ZT := ⟨⟨0, 1⟩, 1⟩
/-- `ω = 1·0⁻¹`. -/
def omega : ZT := ⟨⟨0, 1⟩, -1⟩

theorem ofZ_zero : ofZ Z.zero = zero := rfl
theorem ofZ_omega : ofZ Z.omega = omega := rfl

/-- `0·ω = 1`. -/
theorem zero_mul_omega : zero * omega = 1 := by decide

/-! ## Scaling by zero -/

/-- `0·x` keeps the point and adds one to the order. -/
theorem zero_mul (x : ZT) : zero * x = ⟨x.c, 1 + x.n⟩ := by
  ext1
  · exact zero_one_otimes x.c
  · rfl

/-- Nothing is lost: `0·x = 0·y` only when `x = y`. -/
theorem zero_mul_injective {x y : ZT} (h : zero * x = zero * y) : x = y := by
  rw [zero_mul, zero_mul] at h
  have hc := congrArg ZT.c h
  have ha := congrArg (fun z => z.n.a) h
  have hb := congrArg (fun z => z.n.b) h
  simp only [OrderPair.add_def, OrderPair.one_def, one_mul, mul_one] at ha hb
  exact ZT.ext hc (OrderPair.ext (by linarith) hb)

/-- `(2·0)·(3·ω) = 6`: each zero carries its coefficient. -/
theorem two_zero_mul_three_omega : (⟨⟨0, 2⟩, 1⟩ : ZT) * ⟨⟨0, 3⟩, -1⟩ = ⟨⟨0, 6⟩, ⟨0, 1⟩⟩ := by decide

/-! ## The log reading -/

/-- `((log N(c), θ(c)), n)`: the scale and the angle of the point, and the order kept whole. `0ω` has no log.
The angle is in `Real.Angle`, which forgets the winding. -/
noncomputable def log (x : ZT) : Option ((ℝ × Real.Angle) × OrderPair) :=
  if x.c = «0ω» then none else some ((Real.log (T.norm x.c), angle x.c), x.n)

/-- `log` turns the product into `+` at both levels, with no condition. -/
theorem log_mul (x y : ZT) :
    (x * y).log =
      Option.map₂ (fun r s => ((r.1.1 + s.1.1, r.1.2 + s.1.2), r.2 + s.2)) x.log y.log := by
  by_cases hx : x.c = «0ω»
  · simp [log, hx, otimes_eq_zeroOmega_iff]
  by_cases hy : y.c = «0ω»
  · simp [log, hy, otimes_eq_zeroOmega_iff]
  have hxy : (x * y).c ≠ «0ω» := by simp [otimes_eq_zeroOmega_iff, hx, hy]
  have nx : (T.norm x.c : ℝ) ≠ 0 := by exact_mod_cast (norm_pos_of_ne hx).ne'
  have ny : (T.norm y.c : ℝ) ≠ 0 := by exact_mod_cast (norm_pos_of_ne hy).ne'
  rw [log, if_neg hxy, log, if_neg hx, log, if_neg hy, Option.map₂_some_some, mul_c, mul_n, norm_otimes,
    Int.cast_mul, Real.log_mul nx ny, angle_otimes hx hy]

/-! ## The polar reading of the standard part -/

/-- The direction, and the magnitude as `Bases`' scale ratio: `log N(c) : 1` at order `0`, zero's `−1 : 0` at a
positive order, `ω`'s `1 : 0` at a negative one. No reading for `0ω` or for an order with no value. -/
noncomputable def polar (x : ZT) : Option (Ratio × Real.Angle) :=
  if x.c = «0ω» then none else
    x.n.value.map fun v : ℚ =>
      (if v = 0 then (Base.ofPoint x.c.p x.c.q).scaleUnit
        else if 0 < v then Base.zero.scaleUnit else Base.omega.scaleUnit, angle x.c)

/-- At order `0` the polar reading keeps the magnitude. -/
theorem polar_of_n_zero {x : ZT} (hc : x.c ≠ «0ω») (hn : x.n = 0) :
    x.polar = some ((Base.ofPoint x.c.p x.c.q).scaleUnit, angle x.c) := by
  simp [polar, hc, hn]

/-- Scaling a finite value by zero keeps the direction and drops the magnitude. -/
theorem polar_zero_mul {x : ZT} (hc : x.c ≠ «0ω») (hn : x.n = 0) :
    (zero * x).polar = some (Base.zero.scaleUnit, angle x.c) := by
  rw [zero_mul, hn]
  simp [polar, hc, OrderPair.value]

/-- So the polar reading is a quotient: `0·1` and `0·2` read the same and are different values. -/
theorem polar_forgets :
    (zero * ⟨⟨0, 1⟩, 0⟩).polar = (zero * ⟨⟨0, 2⟩, 0⟩).polar ∧
      zero * ⟨⟨0, 1⟩, 0⟩ ≠ zero * ⟨⟨0, 2⟩, 0⟩ := by
  refine ⟨?_, by decide⟩
  rw [polar_zero_mul (by decide) rfl, polar_zero_mul (by decide) rfl]
  have h1 : angle (⟨0, 1⟩ : T) = 0 := by
    rw [angle, show (⟨0, 1⟩ : T) = complexInt 1 from rfl, theta_complexInt_pos one_pos]; rfl
  have h2 : angle (⟨0, 2⟩ : T) = 0 := by
    rw [angle, show (⟨0, 2⟩ : T) = complexInt 2 from rfl, theta_complexInt_pos two_pos]; rfl
  rw [h1, h2]

/-! ## Scale `0 : 0`: where `L` loses the order -/

/-- Two infinite scales always add to `0 : 0`, whatever they were: `(x : 0) + (y : 0) = (x·0 + y·0 : 0·0)`. -/
theorem pairPlus_infinite (x y : ℝ) : pairPlus (x, 0) (y, 0) = (0, 0) := by
  simp [pairPlus]

/-- `L` of zero: zero's scale unit `−1 : 0`, and no turn. -/
def Lzero : Ratio × Ratio := (Base.zero.scaleUnit, (0, 1))

/-- `L` of `ω`: `ω`'s scale unit `1 : 0`, and no turn. -/
def Lomega : Ratio × Ratio := (Base.omega.scaleUnit, (0, 1))

/-- `−1` as a point with order `0`. -/
def negOne : ZT := ⟨⟨0, -1⟩, 0⟩

/-- `0·ω·(−1)` and `0²·ω³·(−1)` both read scale `0 : 0`, turn `1/2` in `L`, and are different values: their
orders are `(0, 1)` and `(−1, 1)`. The scale `0 : 0` is a quotient, and `ZT` keeps what it forgets. -/
theorem L_forgets_order :
    Lmul (Lmul Lzero Lomega) (Lr 0 (-1)) = ((0, 0), (1 / 2, 1)) ∧
      Lmul (Lmul (Lmul Lzero Lzero) (Lmul (Lmul Lomega Lomega) Lomega)) (Lr 0 (-1)) =
        ((0, 0), (1 / 2, 1)) ∧
      zero * omega * negOne = ⟨⟨0, -1⟩, ⟨0, 1⟩⟩ ∧
      zero * zero * (omega * omega * omega) * negOne = ⟨⟨0, -1⟩, ⟨-1, 1⟩⟩ ∧
      zero * omega * negOne ≠ zero * zero * (omega * omega * omega) * negOne := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩ <;>
    simp [Lmul, Lzero, Lomega, Lr_zero_negOne, Base.zero, Base.omega, pairPlus]

end ZT

end T.ZeroScale
