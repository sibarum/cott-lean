import Distinctions.Pairs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A sum and its mirror

`+` and the parallel sum `1 / (1/x + 1/y)` in one graph, with unit and no `*`, on positive values.

* From `1` they reach every positive fraction, and one of the two joined to `1` is enough at each step.
* They build multiplication: `product` is a graph of these nodes that allows `x`, `y` and `z` exactly when
  `x * y = z`.
* With negatives and void there is a shorter graph, `productAll`, which works in every commutative ring where doubling
  loses nothing. It meets the mirror only at two values whose sum is unit, so `x ∥ -x` and `0 ∥ 0` never arise.
* Unit is needed. Without it every graph treats all sizes alike, and none multiplies.
* The mirror is needed, and it has to be the right one: `+` and unit alone never square, and with another mirror the
  same graph gives something else.
-/

namespace Distinctions

/-- **A sum times its mirror is the product**, for every power sum. -/
theorem power_mirror {k x y a b : ℝ} (hk : k ≠ 0) (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b)
    (h₁ : a ^ k = x ^ k + y ^ k) (h₂ : b ^ (-k) = x ^ (-k) + y ^ (-k)) : a * b = x * y := by
  have hxk := Real.rpow_pos_of_pos hx k
  have hyk := Real.rpow_pos_of_pos hy k
  have hbk := Real.rpow_pos_of_pos hb k
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le, Real.rpow_neg hb.le] at h₂
  refine (Real.rpow_left_inj (mul_pos ha hb).le (mul_pos hx hy).le hk).1 ?_
  rw [Real.mul_rpow ha.le hb.le, Real.mul_rpow hx.le hy.le, h₁]
  field_simp at h₂
  linear_combination -h₂

/-- The greater times the lesser is the product as well. -/
theorem greater_mirror {K : Type*} [CommRing K] [LinearOrder K] (x y : K) : max x y * min x y = x * y :=
  max_mul_min x y

/-! ## Every positive fraction -/

/-- What `+` and its mirror arrive at from `1`, joining only to `1`. -/
inductive Grown : ℚ → Prop
  | one : Grown 1
  | plus {x : ℚ} : Grown x → Grown (x + 1)
  | mirror {x : ℚ} : Grown x → Grown (x * 1 / (x + 1))

/-- **Every positive fraction is reached**, and nothing else is. -/
theorem grown_iff (x : ℚ) : Grown x ↔ 0 < x := by
  constructor
  · intro h
    induction h with
    | one => norm_num
    | plus _ ih => linarith
    | mirror _ ih => positivity
  · have key : ∀ n p q : ℕ, p + q ≤ n → 0 < p → 0 < q → Grown ((p : ℚ) / q) := by
      intro n
      induction n with
      | zero => intro p q h hp; omega
      | succ n ih =>
        intro p q h hp hq
        have hp' : (0 : ℚ) < p := by exact_mod_cast hp
        have hq' : (0 : ℚ) < q := by exact_mod_cast hq
        rcases lt_trichotomy p q with hlt | rfl | hlt
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
          have := (ih p (d + 1) (by omega) hp (by omega)).mirror
          convert this using 1
          push_cast; field_simp; ring
        · rw [div_self hp'.ne']; exact .one
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
          have := (ih (d + 1) q (by omega) (by omega) hq).plus
          convert this using 1
          push_cast; field_simp; ring
    intro hx
    have := key _ x.num.toNat x.den le_rfl (by have := Rat.num_pos.2 hx; omega) x.den_pos
    have hn : ((x.num.toNat : ℕ) : ℚ) = x.num := by
      exact_mod_cast congrArg (Int.cast (R := ℚ)) (Int.toNat_of_nonneg (Rat.num_pos.2 hx).le)
    rwa [hn, Rat.num_div_den] at this

/-! ## Multiplication as a graph -/

namespace Wiring

/-- `u` less `v`: what joins with `v` by `+` to give `u`. -/
def minus : Wiring (.both .line .line) .line :=
  ((((plus.back).beside (straight .line)).seq (regroup _ _ _)).seq ((straight .line).beside (branch.back.seq drop))).seq
    (pad _).back

/-- What joins with `v` to give unit. -/
def fromUnit : Wiring .line .line :=
  (((pad _).seq (swap _ _)).seq (unit.beside (straight _))).seq minus

/-- Join to unit. -/
def withUnit (o : Op) : Wiring .line .line :=
  ((pad _).seq ((straight _).beside unit)).seq (node o)

/-- One over a value. -/
def over : Wiring .line .line := ((withUnit .polarize).seq fromUnit).seq (withUnit .polarize).back

/-- `x` times `x + 1`. -/
def oblong : Wiring .line .line :=
  ((branch.seq (over.beside ((withUnit .split).seq over))).seq minus).seq over

/-- `x` times itself. -/
def squared : Wiring .line .line := (branch.seq (oblong.beside (straight _))).seq minus

/-- Use both lines twice. -/
def twice : Wiring (.both .line .line) (.both (.both .line .line) (.both .line .line)) :=
  (branch.beside branch).seq cross

/-- From a graph for squares, one for products: half of what the square of the sum has over the sum of the squares. -/
def polar (sq : Wiring .line .line) : Wiring (.both .line .line) .line :=
  ((twice.seq ((plus.seq sq).beside ((sq.beside sq).seq plus))).seq minus).seq (branch.seq plus).back

/-- `x` times `y`, on positive values. -/
def product : Wiring (.both .line .line) .line := polar squared

section Any

variable {K : Type*} (N : Nodes K)

theorem runs_twice (x : (Ends.both .line .line).Val K) (y : (Ends.both (.both .line .line) (.both .line .line)).Val K) :
    twice.Runs N x y ↔ y = (x, x) := by
  obtain ⟨a, b⟩ := x
  constructor
  · rintro ⟨⟨⟨_, _⟩, _, _⟩, ⟨⟨h₁, h₂⟩, h₃, h₄⟩, h⟩
    dsimp only at h₁ h₂ h₃ h₄
    subst h₁ h₂ h₃ h₄
    exact (runs_cross N _ _ _ _ _).1 h
  · intro h; exact ⟨((a, a), (b, b)), ⟨⟨rfl, rfl⟩, rfl, rfl⟩, (runs_cross N _ _ _ _ _).2 h⟩

theorem runs_minus (x : (Ends.both .line .line).Val K) (w : K) : minus.Runs N x w ↔ N.plus w x.2 x.1 := by
  obtain ⟨u, v⟩ := x
  simp only [minus, Runs, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, ⟨_, _, _, ⟨_, _, _, ⟨h, rfl⟩, rfl, rfl, rfl⟩, rfl, _, ⟨rfl, h'⟩, _⟩, rfl⟩
    rw [h']; exact h
  · intro h
    exact ⟨w, PUnit.unit, ⟨w, v, v, ⟨w, v, v, ⟨h, rfl⟩, rfl, rfl, rfl⟩, rfl, v, ⟨rfl, rfl⟩, trivial⟩, rfl⟩

theorem runs_fromUnit (v w : K) : fromUnit.Runs N v w ↔ ∃ u, N.unit u ∧ N.plus w v u := by
  simp only [fromUnit, Runs, Prod.exists, runs_minus, Prod.mk.injEq]
  constructor
  · rintro ⟨u, _, ⟨_, _, ⟨_, _, rfl, _, rfl⟩, h, rfl⟩, h'⟩; exact ⟨u, h, h'⟩
  · rintro ⟨u, h, h'⟩; exact ⟨u, v, ⟨PUnit.unit, v, ⟨v, PUnit.unit, rfl, trivial, rfl⟩, h, rfl⟩, h'⟩

theorem runs_withUnit (o : Op) (x y : K) : (withUnit o).Runs N x y ↔ ∃ u, N.unit u ∧ N.join o x u y := by
  cases o <;>
  · simp only [withUnit, node, Runs, Prod.exists, Nodes.join]
    constructor
    · rintro ⟨_, u, ⟨_, _, rfl, rfl, h⟩, h'⟩; exact ⟨u, h, h'⟩
    · rintro ⟨u, h, h'⟩; exact ⟨x, u, ⟨x, PUnit.unit, rfl, rfl, h⟩, h'⟩

end Any

end Wiring

open Wiring

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `+` with its mirror in the place of `*`, on positive values. There is no void: nothing cancels here. -/
def mirrored (K : Type*) [Field K] [LinearOrder K] : Nodes {x : K // 0 < x} where
  plus a b c := (a : K) + b = c
  times a b c := (a : K) * b / (a + b) = c
  void _ := False
  unit c := (c : K) = 1

omit [IsStrictOrderedRing K] in
theorem mirrored_minus (x : (Ends.both .line .line).Val {x : K // 0 < x}) (w : {x : K // 0 < x}) :
    minus.Runs (mirrored K) x w ↔ (w : K) + (x.2 : {x : K // 0 < x}) = (x.1 : {x : K // 0 < x}) :=
  runs_minus _ _ _

theorem mirrored_over (x z : {x : K // 0 < x}) : over.Runs (mirrored K) x z ↔ (x : K) * z = 1 := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨z, hz⟩ := z
  simp only [over, Runs, runs_withUnit, runs_fromUnit, Nodes.join, mirrored, Subtype.exists]
  constructor
  · rintro ⟨q, hq, ⟨p, hp, ⟨_, _, rfl, h₁⟩, _, _, rfl, h₂⟩, _, _, rfl, h₃⟩
    field_simp at h₁ h₃
    linear_combination (z + 1) * (x + 1) * h₂ + (z + 1) * h₁ + (x + 1) * h₃
  · intro h
    have hx1 : (0 : K) < x + 1 := by linarith
    have hz1 : (0 : K) < z + 1 := by linarith
    refine ⟨1 / (x + 1), by positivity, ⟨x / (x + 1), by positivity, ⟨1, one_pos, rfl, by rw [mul_one]⟩, 1, one_pos,
      rfl, by field_simp; ring⟩, 1, one_pos, rfl, ?_⟩
    field_simp
    linear_combination h

theorem mirrored_oblong (x y : {x : K // 0 < x}) : oblong.Runs (mirrored K) x y ↔ (y : K) = x * (x + 1) := by
  have h : oblong.Runs (mirrored K) x y ↔ ∃ d r t s : {x : K // 0 < x}, (x : K) * r = 1 ∧ (x : K) + 1 = s ∧
      (s : K) * t = 1 ∧ (d : K) + t = r ∧ (d : K) * y = 1 := by
    simp only [oblong, Runs, Prod.exists, mirrored_over, mirrored_minus, runs_withUnit]
    constructor
    · rintro ⟨d, ⟨r, t, ⟨_, _, ⟨rfl, rfl⟩, h₁, s, ⟨u, hu, h₂⟩, h₃⟩, h₄⟩, h₅⟩
      exact ⟨d, r, t, s, h₁, by rw [← show (u : K) = 1 from hu]; exact h₂, h₃, h₄, h₅⟩
    · rintro ⟨d, r, t, s, h₁, h₂, h₃, h₄, h₅⟩
      exact ⟨d, ⟨r, t, ⟨x, x, ⟨rfl, rfl⟩, h₁, s, ⟨⟨1, one_pos⟩, rfl, h₂⟩, h₃⟩, h₄⟩, h₅⟩
  rw [h]
  have hx := x.2
  constructor
  · rintro ⟨d, r, t, s, h₁, h₂, h₃, h₄, h₅⟩
    rw [← h₂] at h₃
    have : (d : K) * (x * (x + 1)) = 1 := by
      linear_combination (x : K) * (x + 1) * h₄ + ((x : K) + 1) * h₁ - x * h₃
    exact mul_left_cancel₀ d.2.ne' (h₅.trans this.symm)
  · intro hy
    have hx1 : (0 : K) < x + 1 := by linarith
    refine ⟨⟨1 / (x * (x + 1)), by positivity⟩, ⟨1 / x, by positivity⟩, ⟨1 / (x + 1), by positivity⟩, ⟨x + 1, hx1⟩,
      ?_, rfl, ?_, ?_, ?_⟩
    · simp only []; field_simp
    · simp only []; field_simp
    · simp only []; field_simp; ring
    · simp only [hy]; field_simp

theorem mirrored_squared (x y : {x : K // 0 < x}) : squared.Runs (mirrored K) x y ↔ (y : K) = x * x := by
  simp only [squared, Runs, Prod.exists, mirrored_minus, mirrored_oblong]
  constructor
  · rintro ⟨e, _, ⟨_, _, ⟨rfl, rfl⟩, h₁, rfl⟩, h₂⟩
    linear_combination h₂ + h₁
  · intro h
    have hx := x.2
    exact ⟨⟨x * (x + 1), by positivity⟩, x, ⟨x, x, ⟨rfl, rfl⟩, rfl, rfl⟩, by simp only [h]; ring⟩

/-- **`+`, its mirror and unit build multiplication.** No `*` node is used, and distributivity is not assumed. -/
theorem mirrored_product (x y z : {x : K // 0 < x}) :
    product.Runs (mirrored K) (x, y) z ↔ (x : K) * y = z := by
  have h : product.Runs (mirrored K) (x, y) z ↔ ∃ w s t s' a b : {x : K // 0 < x}, (x : K) + y = s ∧ (s' : K) = s * s ∧
      (a : K) = x * x ∧ (b : K) = y * y ∧ (a : K) + b = t ∧ (w : K) + t = s' ∧ (z : K) + z = w := by
    simp only [product, polar, Runs, runs_twice, exists_eq_left, mirrored_minus, mirrored_squared]
    constructor
    · rintro ⟨w, ⟨⟨s', t⟩, ⟨⟨s, h₁, h₂⟩, ⟨a, b⟩, ⟨h₃, h₄⟩, h₅⟩, h₆⟩, ⟨_, _⟩, ⟨h₈, h₉⟩, h₇⟩
      dsimp only at h₈ h₉
      subst h₈ h₉
      exact ⟨w, s, t, s', a, b, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    · rintro ⟨w, s, t, s', a, b, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
      exact ⟨w, ⟨(s', t), ⟨⟨s, h₁, h₂⟩, (a, b), ⟨h₃, h₄⟩, h₅⟩, h₆⟩, (z, z), ⟨rfl, rfl⟩, h₇⟩
  rw [h]
  have hx := x.2
  have hy := y.2
  constructor
  · rintro ⟨w, s, t, s', a, b, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    have : (2 : K) * (x * y) = 2 * z := by
      rw [← h₁] at h₂; linear_combination h₃ + h₄ - h₂ - h₅ - h₆ - h₇
    exact mul_left_cancel₀ two_ne_zero this
  · intro hz
    refine ⟨⟨2 * (x * y), by positivity⟩, ⟨x + y, by positivity⟩, ⟨x * x + y * y, by positivity⟩,
      ⟨(x + y) * (x + y), by positivity⟩, ⟨x * x, by positivity⟩, ⟨y * y, by positivity⟩, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp only []; ring
    · simp only [← hz]; ring

/-- The same nodes with no unit. -/
def unitless (K : Type*) [Field K] [LinearOrder K] : Nodes {x : K // 0 < x} :=
  { mirrored K with unit := fun _ => False }

/-- Without unit all sizes are alike: multiplying everything by one number changes nothing. -/
theorem unitless_scale (c : {x : K // 0 < x}) :
    Carries (fun x : {x : K // 0 < x} => (⟨c * x, mul_pos c.2 x.2⟩ : {x : K // 0 < x})) (unitless K) (unitless K) where
  plus a b d := by
    change (a : K) + b = d ↔ (c : K) * a + c * b = c * d
    rw [← mul_add]; exact (mul_right_inj' c.2.ne').symm
  times a b d := by
    have hc := c.2
    have hab := add_pos a.2 b.2
    change (a : K) * b / (a + b) = d ↔ (c : K) * a * (c * b) / (c * a + c * b) = c * d
    rw [← mul_right_inj' c.2.ne', ← mul_add, show (c : K) * a * (c * b) / (c * (a + b)) = c * (a * b / (a + b)) by
      field_simp]
  void _ := Iff.rfl
  unit _ := Iff.rfl

/-- **Without unit no graph multiplies**, however large it is. -/
theorem unitless_no_product (w : Wiring (.both .line .line) .line) :
    ¬ ∀ x y z : {x : K // 0 < x}, w.Runs (unitless K) (x, y) z ↔ (x : K) * y = z := by
  intro h
  have h₁ := (h ⟨1, one_pos⟩ ⟨1, one_pos⟩ ⟨1, one_pos⟩).2 (mul_one 1)
  have h₂ := (h _ _ _).1 (runs_push (unitless_scale ⟨2, two_pos⟩) w h₁)
  change (2 : K) * 1 * (2 * 1) = 2 * 1 at h₂
  norm_num at h₂

/-! ## With negatives and void -/

namespace Wiring

/-- `x` times itself: `x` less the mirror sum of `x` and what is left of unit. -/
def squareAll : Wiring .line .line :=
  (branch.seq ((straight _).beside ((branch.seq ((straight _).beside fromUnit)).seq times))).seq minus

/-- `x` times `y`, negatives and void included. -/
def productAll : Wiring (.both .line .line) .line := polar squareAll

end Wiring

section All

variable {R : Type*} [CommRing R]

/-- Nodes whose `+` and unit are the ordinary ones. The `*` node may do anything. -/
structure Adds (N : Nodes R) : Prop where
  plus : ∀ a b c, N.plus a b c ↔ a + b = c
  unit : ∀ c, N.unit c ↔ c = 1

/-- **The graph asks its `*` node only about two values whose sum is unit.** -/
theorem Adds.squareAll {N : Nodes R} (h : Adds N) (x y : R) :
    squareAll.Runs N x y ↔ N.times x (1 - x) (x - y) := by
  simp only [Wiring.squareAll, Runs, Prod.exists, runs_minus, runs_fromUnit, h.plus, h.unit]
  constructor
  · rintro ⟨_, c, ⟨_, _, ⟨rfl, rfl⟩, rfl, _, b, ⟨_, _, ⟨rfl, rfl⟩, rfl, _, rfl, hb⟩, ht⟩, hy⟩
    rwa [eq_sub_of_add_eq hb, eq_sub_of_add_eq' hy] at ht
  · intro ht
    exact ⟨x, x - y, ⟨x, x, ⟨rfl, rfl⟩, rfl, x, 1 - x, ⟨x, x, ⟨rfl, rfl⟩, rfl, 1, rfl, by ring⟩, ht⟩, by ring⟩

theorem Adds.polar {N : Nodes R} (h : Adds N) {sq : Wiring .line .line} {f : R → R}
    (hf : ∀ x y, sq.Runs N x y ↔ y = f x) (x y z : R) :
    (polar sq).Runs N (x, y) z ↔ z + z + (f x + f y) = f (x + y) := by
  simp only [Wiring.polar, Runs, runs_twice, exists_eq_left, runs_minus, h.plus, hf]
  constructor
  · rintro ⟨w, ⟨⟨s, t⟩, ⟨⟨_, rfl, h₁⟩, ⟨a, b⟩, ⟨h₂, h₃⟩, h₄⟩, h₅⟩, ⟨c, d⟩, ⟨h₆, h₇⟩, h₈⟩
    dsimp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    subst h₁ h₂ h₃ h₄ h₆ h₇ h₈
    exact h₅
  · intro e
    exact ⟨z + z, ⟨(f (x + y), f x + f y), ⟨⟨x + y, rfl, rfl⟩, (f x, f y), ⟨rfl, rfl⟩, rfl⟩, e⟩, (z, z), ⟨rfl, rfl⟩, rfl⟩

/-- `+` with its mirror, negatives and void included: `c` is the mirror sum of `a` and `b` when `a * b = c * (a + b)`. -/
def mirroredAll (R : Type*) [CommRing R] : Nodes R where
  plus a b c := a + b = c
  times a b c := a * b = c * (a + b)
  void c := c = 0
  unit c := c = 1

/-- A value and its negative have no mirror sum, unless both are `0`. -/
theorem mirror_opposite [NoZeroDivisors R] (x : R) : (∃ c, (mirroredAll R).times x (-x) c) ↔ x = 0 := by
  simp [mirroredAll]

/-- The mirror sum of void with itself is not settled: nothing is ruled out. -/
theorem mirror_void (c : R) : (mirroredAll R).times 0 0 c := by simp [mirroredAll]

/-- **Any mirror will do that is the product where the sum is unit.** What it does elsewhere, `x` with `-x` and void with
void included, makes no difference. -/
theorem product_of_unit_sums {N : Nodes R} (h : Adds N) (h2 : ∀ x : R, x + x = 0 → x = 0)
    (hm : ∀ a b c, a + b = 1 → (N.times a b c ↔ c = a * b)) (x y z : R) :
    productAll.Runs N (x, y) z ↔ x * y = z := by
  have hsq : ∀ x y, squareAll.Runs N x y ↔ y = x * x := by
    intro x y
    rw [h.squareAll, hm _ _ _ (by ring)]
    constructor <;> intro e <;> linear_combination -e
  rw [productAll, h.polar hsq]
  constructor
  · intro e
    exact sub_eq_zero.1 (h2 _ (by linear_combination -e))
  · rintro rfl; ring

/-- **`+`, its mirror and unit build multiplication, negatives and void included**, in every commutative ring where
doubling loses nothing: the integers, the Gaussian integers, the reals. -/
theorem mirroredAll_product (h2 : ∀ x : R, x + x = 0 → x = 0) (x y z : R) :
    productAll.Runs (mirroredAll R) (x, y) z ↔ x * y = z := by
  refine product_of_unit_sums ⟨fun _ _ _ => Iff.rfl, fun _ => Iff.rfl⟩ h2 (fun a b c h => ?_) x y z
  change a * b = c * (a + b) ↔ _
  rw [h, mul_one, eq_comm]

/-- The integers are one case. -/
theorem int_product (x y z : ℤ) : productAll.Runs (mirroredAll ℤ) (x, y) z ↔ x * y = z :=
  mirroredAll_product (fun _ h => by omega) x y z

/-! ## What it relies on -/

/-- The same nodes with no unit. Void stays. -/
def unitlessAll (R : Type*) [CommRing R] : Nodes R := { mirroredAll R with unit := fun _ => False }

/-- **Unit is still needed**: void and negatives do not replace it. -/
theorem unitlessAll_no_product {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (w : Wiring (.both .line .line) .line) :
    ¬ ∀ x y z : K, w.Runs (unitlessAll K) (x, y) z ↔ x * y = z := by
  intro h
  have hc : Carries (fun x : K => 2 * x) (unitlessAll K) (unitlessAll K) := by
    refine ⟨fun a b c => ?_, fun a b c => ?_, fun c => ?_, fun _ => Iff.rfl⟩
    · change a + b = c ↔ 2 * a + 2 * b = 2 * c
      rw [← mul_add]; exact (mul_right_inj' h2).symm
    · change a * b = c * (a + b) ↔ 2 * a * (2 * b) = 2 * c * (2 * a + 2 * b)
      rw [← mul_right_inj' h2, ← mul_right_inj' h2]
      constructor <;> intro e <;> linear_combination e
    · change c = 0 ↔ 2 * c = 0
      simp [h2]
  have h₁ := (h _ _ _).1 (runs_push hc w ((h 1 1 1).2 (mul_one 1)))
  change (2 : K) * 1 * (2 * 1) = 2 * 1 at h₁
  exact h2 (by linear_combination h₁)

/-- `+`, void and unit, and nothing at the `*` node. -/
def sumOnly (R : Type*) [CommRing R] : Nodes R := { mirroredAll R with times := fun _ _ _ => False }

/-- Go from `y` through `x` and as far again, on every line. -/
def reflect : (s : Ends) → s.Val R → s.Val R → s.Val R
  | .none => fun _ _ => PUnit.unit
  | .line => fun x y => x + x - y
  | .both s t => fun x y => (reflect s x.1 y.1, reflect t x.2 y.2)

theorem sumOnly_reflect {s t : Ends} (w : Wiring s t) {x x' : s.Val R} {y y' : t.Val R}
    (h : w.Runs (sumOnly R) x y) (h' : w.Runs (sumOnly R) x' y') :
    w.Runs (sumOnly R) (reflect s x x') (reflect t y y') := by
  induction w with
  | plus =>
    change x.1 + x.2 = y at h
    change x'.1 + x'.2 = y' at h'
    change x.1 + x.1 - x'.1 + (x.2 + x.2 - x'.2) = y + y - y'
    rw [← h, ← h']; ring
  | times => exact h.elim
  | branch =>
    obtain ⟨h₁, h₂⟩ := h
    obtain ⟨h₃, h₄⟩ := h'
    exact ⟨by simp only [reflect, h₁, h₃], by simp only [reflect, h₂, h₄]⟩
  | drop => trivial
  | void =>
    change y = 0 at h
    change y' = 0 at h'
    change y + y - y' = 0
    rw [h, h']; ring
  | unit =>
    change y = 1 at h
    change y' = 1 at h'
    change y + y - y' = 1
    rw [h, h']; ring
  | seq f g hf hg =>
    obtain ⟨z, h₁, h₂⟩ := h
    obtain ⟨z', h₃, h₄⟩ := h'
    exact ⟨_, hf h₁ h₃, hg h₂ h₄⟩
  | beside f g hf hg => exact ⟨hf h.1 h'.1, hg h.2 h'.2⟩
  | back f hf => exact hf h h'
  | straight s => obtain rfl := h; obtain rfl := h'; rfl
  | swap s t => obtain rfl := h; obtain rfl := h'; rfl
  | regroup s t u => obtain rfl := h; obtain rfl := h'; rfl
  | pad s => obtain rfl := h; obtain rfl := h'; rfl

/-- **`+`, void and unit alone never square**, however large the graph. So the mirror adds something. -/
theorem sumOnly_no_square (h2 : (2 : R) ≠ 0) (w : Wiring .line .line) :
    ¬ ∀ x y : R, w.Runs (sumOnly R) x y ↔ y = x * x := by
  intro h
  have h₁ := (h _ _).1 (sumOnly_reflect w ((h 1 1).2 (mul_one 1).symm) ((h 0 0).2 (mul_zero 0).symm))
  change (1 : R) + 1 - 0 = (1 + 1 - 0) * (1 + 1 - 0) at h₁
  exact h2 (by linear_combination -h₁)

/-- The mirror taken through the negative and not the reciprocal: `-(-a + -b)`, which is `+` again. -/
def negMirrored (R : Type*) [CommRing R] : Nodes R := { mirroredAll R with times := fun a b c => -(-a + -b) = c }

/-- **The wrong mirror does not multiply.** Through the negative, the same graph gives one half whatever goes in. So
which mirror it is carries everything that `*` did. -/
theorem negMirrored_product (x y z : R) : productAll.Runs (negMirrored R) (x, y) z ↔ z + z = 1 := by
  have h : Adds (negMirrored R) := ⟨fun _ _ _ => Iff.rfl, fun _ => Iff.rfl⟩
  have hsq : ∀ x y, squareAll.Runs (negMirrored R) x y ↔ y = x - 1 := by
    intro x y
    rw [h.squareAll]
    change -(-x + -(1 - x)) = x - y ↔ _
    constructor <;> intro e <;> linear_combination e
  rw [productAll, h.polar hsq]
  constructor <;> intro e <;> linear_combination e

end All

end Distinctions
