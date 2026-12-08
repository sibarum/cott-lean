import CottLean.IR.Powers
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The turn model: a reading in ℂ where `1` carries its turn

The laws of `Interp.Fractions` and `Interp.Powers` are not empty: this reading satisfies all of them.

A power is read through a chosen logarithm of its base, `x^e = exp(e · L x)`, and `log_x y = L y / L x`.
`L` is the principal logarithm except at two points:

* `L 1 = 2πi`: `1` is read as the full turn, not as the point where nothing turned. Then `1^t` is a
  rotation by `t` turns, and `log_1(−1) = (πi)/(2πi) = 1/2`.
* `L 0 = 1`: any nonzero choice keeps the logarithm defined; `0^e = exp(e)` then has no meaning as a
  size, which is why `int-pow` never evaluates a power of `0` beyond the `0`-th.

With the principal `L 1 = 0`, `1^t` would be `1` for every `t`, and `1^b = −1` would force `1 = −1`:
that reading has no `b`. The power laws hold for any choice of `L` that is a logarithm away from `0`;
which one is chosen is itself a quotient, and the syntax does not choose.

## What it says about the generators

* `turn_i`: `(−1)^(1/2) = i`.
* `turn_j`: `1^(1/2) = −1`, a half turn. Under the principal reading it would be `1`. Neither is
  forced: `j` stays `1^(1/2)` until a model is chosen.
* `turn_b`: `log_1(−1) = 1/2`.
* `turn_c_cube`: `(0^(1/3))³` reads as `0^1 = exp 1`, not `0`, in this model.
-/

namespace Cott.IR

open Complex
open scoped Real

/-- The chosen logarithm: principal, except `L 1 = 2πi` (the full turn) and `L 0 = 1`. -/
noncomputable def turnLog (z : ℂ) : ℂ :=
  if z = 0 then 1 else if z = 1 then 2 * π * I else Complex.log z

theorem exp_turnLog {z : ℂ} (hz : z ≠ 0) : exp (turnLog z) = z := by
  unfold turnLog
  split_ifs with h0 h1
  · exact absurd h0 hz
  · rw [h1, exp_two_pi_mul_I]
  · exact exp_log hz

theorem turnLog_ne_zero (z : ℂ) : turnLog z ≠ 0 := by
  unfold turnLog
  split_ifs with h0 h1
  · exact one_ne_zero
  · exact two_pi_I_ne_zero
  · intro h
    apply h1
    rw [← exp_log h0, h, exp_zero]

/-- The turn model, with the given variables and user functions. -/
noncomputable def turn (var : String → ℂ) (fn : String → ℂ → ℂ) : Interp ℂ where
  var := var
  fn := fn
  div a b := if b = 0 then none else some (a / b)
  pow x e := exp (e * turnLog x)
  log x y := turnLog y / turnLog x

variable (var : String → ℂ) (fn : String → ℂ → ℂ)

theorem turn_fractions : (turn var fn).Fractions where
  div_one a := by simp [turn]
  div_add a b c d hb hd := by
    have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    simp only [turn, Int.cast_eq_zero, hb, hd, mul_eq_zero, or_self, if_false, op2_some,
      Option.some.injEq]
    push_cast
    field_simp
  div_scale a b k hk := by
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    simp only [turn, Int.cast_mul, mul_eq_zero, Int.cast_eq_zero, hk, or_false]
    split_ifs
    · rfl
    · congr 1; field_simp
  div_int_isSome x k hk := by simp [turn, hk]
  mul_div x k q h := by
    simp only [turn, Int.cast_eq_zero] at h
    split_ifs at h with hk
    simp only [Option.some.injEq] at h
    rw [← h]; field_simp

theorem turn_powers : (turn var fn).Powers where
  same_base x p q := by simp only [turn]; rw [← exp_add]; ring_nf
  pow_int x n h := by
    simp only [turn]
    rcases h with hx | rfl
    · have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
      push_cast
      rw [exp_nat_mul, exp_turnLog hx']
    · simp
  pow_log x y hy := by
    have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
    simp only [turn]
    rw [div_mul_cancel₀ _ (turnLog_ne_zero _), exp_turnLog hy']

/-- `simplify` keeps the value in the turn model. -/
theorem eval_turn_simplify (t : Term) :
    eval (turn var fn) (simplify t).1 = eval (turn var fn) t :=
  eval_simplify _ (turn_fractions var fn) (turn_powers var fn) t

private theorem half : eval (turn var fn) (Term.frac 1 2) = some (1 / 2) := by
  simp [Term.frac, eval, turn]

theorem turn_i : eval (turn var fn) Term.i = some I := by
  simp only [Term.i, eval, half]
  simp only [op2_some, turn, Option.some.injEq]
  have : turnLog (((-1 : ℤ)) : ℂ) = π * I := by
    norm_num [turnLog, log_neg_one]
  rw [this, show (1 / 2 : ℂ) * (π * I) = π / 2 * I by ring]
  exact exp_pi_div_two_mul_I

theorem turn_j : eval (turn var fn) Term.j = some (-1) := by
  simp only [Term.j, eval, half]
  simp only [op2_some, turn, Option.some.injEq]
  have : turnLog (((1 : ℤ)) : ℂ) = 2 * π * I := by simp [turnLog]
  rw [this, show (1 / 2 : ℂ) * (2 * π * I) = π * I by ring]
  exact exp_pi_mul_I

theorem turn_b : eval (turn var fn) b = some (1 / 2) := by
  simp only [b, eval, op2_some, turn, Option.some.injEq]
  have h1 : turnLog (((1 : ℤ)) : ℂ) = 2 * π * I := by simp [turnLog]
  have h2 : turnLog (((-1 : ℤ)) : ℂ) = π * I := by norm_num [turnLog, log_neg_one]
  rw [h1, h2]
  have : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  field_simp

theorem turn_c_cube :
    eval (turn var fn) (Term.mul (Term.mul c c) c) = some (exp 1) := by
  rw [← eval_turn_simplify]
  have : (simplify (Term.mul (Term.mul c c) c)).1 = Term.pow (Term.int 0) (Term.int 1) := by
    decide +kernel
  rw [this]
  simp [eval, turn, turnLog]

end Cott.IR
