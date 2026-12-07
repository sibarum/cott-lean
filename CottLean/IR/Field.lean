import CottLean.IR.Reduce

/-!
# The field level, and the pipeline

The field `ℚ` carries the division out, and this is the first and only place a zero denominator is an
error: `num ÷ 0` has no value in a field, so `toRat` refuses it with `divByZero`.

```
solve = toQ, then toRat
```

## What is proved about the solver

* `ok_toRat_iff`: the field refuses exactly a zero denominator.
* `toRat_add`, `toRat_mul`: where the field has values, it agrees with `Q`'s operations. Lowering
  before an operation or after it gives one answer.
* `toRat_reduce`: reduction never changes an answer. The ratio quotient is one the field already makes.
* `ok_solve_iff`: `solve e` refuses exactly when `e` uses `i` or `j`, or when its `Q` pair, the whole
  expression with every `÷` deferred, has a zero denominator. No intermediate division refuses on its
  own: `1 ÷ (1 ÷ 0)` solves to `0`, and `0 · (1 ÷ 0)` does not solve, because its pair is `0 ÷ 0`.
-/

namespace Cott.IR

open Expr

/-- Carry the division out, in `ℚ`. Refuses a zero denominator. -/
def toRat (x : Q) : Except Err ℚ :=
  if x.den = 0 then .error .divByZero else .ok ((x.num : ℚ) / x.den)

/-- The field refuses exactly a zero denominator. -/
theorem ok_toRat_iff (x : Q) : OK (toRat x) ↔ x.den ≠ 0 := by
  unfold toRat OK; split_ifs with h <;> simp [h]

theorem toRat_of_den_ne_zero {x : Q} (h : x.den ≠ 0) : toRat x = .ok ((x.num : ℚ) / x.den) := by
  simp [toRat, h]

/-- The field agrees with `Q`'s `add`. -/
theorem toRat_add {x y : Q} {a b : ℚ} (hx : toRat x = .ok a) (hy : toRat y = .ok b) :
    toRat (Q.add x y) = .ok (a + b) := by
  unfold toRat at hx hy
  split_ifs at hx hy with h1 h2
  simp only [Except.ok.injEq] at hx hy
  subst hx hy
  rw [toRat_of_den_ne_zero (by simp [Q.add, h1, h2])]
  congr 1
  simp only [Q.add]; push_cast; field_simp

/-- The field agrees with `Q`'s `mul`. -/
theorem toRat_mul {x y : Q} {a b : ℚ} (hx : toRat x = .ok a) (hy : toRat y = .ok b) :
    toRat (Q.mul x y) = .ok (a * b) := by
  unfold toRat at hx hy
  split_ifs at hx hy with h1 h2
  simp only [Except.ok.injEq] at hx hy
  subst hx hy
  rw [toRat_of_den_ne_zero (by simp [Q.mul, h1, h2])]
  congr 1
  simp only [Q.mul]; push_cast; field_simp

/-- A positive scale does not change the answer. -/
theorem toRat_scale (k : ℕ) (hk : 0 < k) (x : Q) : toRat (Q.scale k x) = toRat x := by
  have hk' : k ≠ 0 := hk.ne'
  by_cases h : x.den = 0
  · simp [toRat, Q.scale, h]
  · rw [toRat_of_den_ne_zero h, toRat_of_den_ne_zero (by simp [Q.scale, h, hk'])]
    congr 1
    simp only [Q.scale]; push_cast
    have : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp

/-- Reduction never changes the answer. -/
theorem toRat_reduce (x : Q) : toRat (reduce x).ray = toRat x := by
  by_cases h : x = ⟨0, 0⟩
  · subst h; rfl
  · have hpos : 0 < Int.gcd x.num x.den := by
      rw [Int.gcd_pos_iff]; by_contra h'; push Not at h'; exact h (Q.ext h'.1 h'.2)
    conv_rhs => rw [← lift_reduce x]
    exact (toRat_scale _ hpos _).symm

/-! ## The pipeline -/

/-- The whole pipeline: lower into `Q`, deferring every `÷`, then carry the division out. -/
def solve (e : Expr) : Except Err ℚ := (toQ e).bind toRat

/-- `solve` refuses exactly when the expression uses `i` or `j`, or its deferred pair has a zero
denominator. -/
theorem ok_solve_iff (e : Expr) :
    OK (solve e) ↔ ∃ x, toQ e = .ok x ∧ x.den ≠ 0 := by
  unfold solve
  cases h : toQ e with
  | error err => simp [Except.bind, OK]
  | ok x =>
    simp only [Except.bind, Except.ok.injEq, exists_eq_left']
    exact ok_toRat_iff x

/-- `1 ÷ 2 + 1 ÷ 3 = 5 ÷ 6`. -/
example : solve (add (div (int 1) (int 2)) (div (int 1) (int 3))) = .ok (5 / 6) := by
  simp [solve, toQ, Q.add, Q.div, Q.mul, Q.recip, Except.bind, toRat]

/-- `1 ÷ 0` does not solve. -/
example : solve (div (int 1) (int 0)) = .error .divByZero := rfl

/-- `1 ÷ (1 ÷ 0)` solves to `0`: the inner division by zero is deferred, not refused. -/
example : solve (div (int 1) (div (int 1) (int 0))) = .ok 0 := by
  simp [solve, toQ, Q.div, Q.mul, Q.recip, Except.bind, toRat]

/-- `0 · (1 ÷ 0)` does not solve: its pair is `0 ÷ 0`. -/
example : solve (mul (int 0) (div (int 1) (int 0))) = .error .divByZero := rfl

/-- `i` does not solve: `Q` has no `i`. -/
example : solve i = .error (.noUnit "i" "Q") := rfl

end Cott.IR
