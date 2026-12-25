import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Debts in a graph of `+` and `*`

Every place has a value, guessed or held, and a closing that does not hold has a debt: what its sides come to, less what they
should. Changing the places moves the debts. This is `DebtGraph` in `cott-ledger`.

* What a change brings to a closing is what goes along its links and, at `*`, a corner: one change times the other
  (`lands`). At `+` there is no corner.
* A root is a debt that shrinks and never clears (`round_debt`, `round_shrinks`, `never_clears`).
-/

namespace Distinctions.DebtGraph

/-- The two operations. -/
inductive Op | add | mul

/-- `a op b = total`, between places. -/
structure Closing (P : Type*) where
  op : Op
  a : P
  b : P
  total : P

variable {P K : Type*} [CommRing K]

/-- What a closing has to spare; below zero it is owed. -/
def debt (c : Closing P) (v : P → K) : K :=
  match c.op with
  | .add => v c.a + v c.b - v c.total
  | .mul => v c.a * v c.b - v c.total

/-- What changes `m` bring along the links: each times what the other side is now. -/
def along (c : Closing P) (v m : P → K) : K :=
  match c.op with
  | .add => m c.a + m c.b - m c.total
  | .mul => v c.b * m c.a + v c.a * m c.b - m c.total

/-- One change times the other, where both sides of a `*` change. -/
def corner (c : Closing P) (m : P → K) : K :=
  match c.op with
  | .add => 0
  | .mul => m c.a * m c.b

/-- **What lands** at a closing is what comes along the links, and the corner, and nothing else. -/
theorem lands (c : Closing P) (v m : P → K) : debt c (v + m) = debt c v + along c v m + corner c m := by
  rcases c with ⟨_ | _, a, b, t⟩ <;> simp only [debt, along, corner, Pi.add_apply] <;> ring

/-- So a round that clears what goes along the links **leaves only the corner**. -/
theorem leaves_corner {c : Closing P} {v m : P → K} (h : debt c v + along c v m = 0) : debt c (v + m) = corner c m := by
  rw [lands, h, zero_add]

/-- **One after the other there is no corner**, but the second change finds the link changed, by exactly the corner. The total
does not depend on the order. -/
theorem one_then_other (a b x y : K) : (a + x) * b - a * b = x * b ∧ (a + x) * (b + y) - (a + x) * b = a * y + x * y ∧
    (a + x) * (b + y) - a * b = x * b + a * y + x * y := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-! ## A root as a debt -/

section Root
variable {F : Type*} [Field F]

/-- The new value after one round at `x * x = a`. -/
def round (a x : F) : F := x + (a - x * x) / (2 * x)

/-- The round clears all that goes along the links, so **its debt is its own corner**. -/
theorem round_debt [CharZero F] (a : F) {x : F} (hx : x ≠ 0) :
    round a x * round a x - a = ((a - x * x) / (2 * x)) * ((a - x * x) / (2 * x)) := by
  unfold round
  field_simp
  ring

/-- `x * x = 2` from `1`: `3/2`, `17/12`, `577/408`. -/
theorem round_two : round (2 : ℚ) 1 = 3/2 ∧ round (2 : ℚ) (3/2) = 17/12 ∧ round (2 : ℚ) (17/12) = 577/408 := by
  norm_num [round]

/-- After the first round the debt is always to spare, and **each round leaves less than a quarter of it**. -/
theorem round_shrinks [LinearOrder F] [IsStrictOrderedRing F] {a x : F} (ha : 0 < a) (hx : 0 < x) (h : a < x * x) :
    0 < round a x ∧ a < round a x * round a x ∧ round a x * round a x - a < (x * x - a) / 4 := by
  have hd := round_debt a hx.ne'
  have ne : a - x * x ≠ 0 := by linarith
  have hsq : ((a - x * x) / (2 * x)) * ((a - x * x) / (2 * x)) = (x * x - a) * (x * x - a) / (4 * (x * x)) := by
    field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have : round a x = (a + x * x) / (2 * x) := by unfold round; field_simp; ring
    rw [this]; positivity
  · have : 0 < ((a - x * x) / (2 * x)) * ((a - x * x) / (2 * x)) := mul_self_pos.2 (div_ne_zero ne (by positivity))
    linarith
  · rw [hd, hsq, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_pos (sub_pos.2 h) ha]

/-- **It never clears**: no fraction has the square `2`. -/
theorem never_clears (x : ℚ) : x * x - 2 ≠ 0 := by
  intro h
  refine irrational_sqrt_two ⟨|x|, ?_⟩
  have : ((|x| : ℚ) : ℝ) ^ 2 = 2 := by
    push_cast
    rw [sq_abs]
    exact_mod_cast (by linear_combination h : x ^ 2 = 2)
  rw [← this, Real.sqrt_sq (by positivity)]

/-- **The foundation never settles where values have an order**: at `x * x = -1` the debt is always at least `1`. From
`1` one round goes to `0`, where it is `1` and no small change helps, since both links are by `0`. -/
theorem foundation_stuck [LinearOrder F] [IsStrictOrderedRing F] (x : F) :
    1 ≤ x * x - -1 ∧ round (-1 : F) 1 = 0 ∧ ∀ m : F, 0 * m + 0 * m = 0 := by
  refine ⟨by linarith [mul_self_nonneg x], by norm_num [round], by simp⟩

end Root

end Distinctions.DebtGraph
