import AlgebraicPhysics.Zero
import AlgebraicPhysics.MotionClass
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The derivative layer: the `ε` coefficient is the derivative

Section 5 of the hypothesis (`docs/hypothesis.md`, "The ε layer as differential"), for polynomials over `ℚ`, with the
free `ε` of `Zero.lean`. Nothing is truncated: `ε²` is not `0`, and every order is kept.

## One step

* `taylor_ε`: `f(x + ε)` is the polynomial in `ε` whose coefficients are the Taylor coefficients of `f` at `x`.
  Its coefficient at `ε⁰` is `f(x)` and at `ε¹` is `f′(x)` (`coeff_zero`, `coeff_one`), and `n!` times the one at `εⁿ`
  is the `n`th derivative (`coeff_factorial`).
* The coefficients are determined by the value, because `ε` satisfies no polynomial equation (`aeval_ε_injective`).

## Many steps

`Near z a b` says `z = a + b·ε + ε²·(a polynomial in ε)`: the value `a`, moving at rate `b`. Both are determined by `z`
(`Near.unique`), and sums, products and polynomials carry them by the sum, product and chain rules (`Near.add`,
`Near.mul`, `Near.aeval`). So a step applied to `x + ε` again and again carries its own derivative:

* on a line, `n` steps of `f` have the rate `∏ f′(xᵢ)` over the points visited (`orbit_near`);
* in the plane, for the kicked step `p′ = p + f(θ)`, `θ′ = θ + p′`, the rates are the product of the steps' Jacobians
  applied to the starting rates (`kick_orbit_near`), and that product has determinant `1` (`tangent_det`), so the step
  keeps area. With `f(θ) = θ` the Jacobian is the cat map (`kickJ_cat`).

## The held zero is not a derivative

`Zero.lean` multiplies an exact zero as `ε`. That is harmless here: `f(x + ε)` is an exact zero only for `f = 0`
(`value_ne_zero`), so at `x + ε` its product is the field's (`mul_eq`). It is no substitute for writing `x + ε`, though.
At a root the held zero always moves at rate `+1`, whatever the factor's slope: `a·(1 − x)` at `x = 1` becomes `+aε`,
while its derivative is `−a` (`held_wrong_rate`).

## Square roots, truncated

Under `ε² = 0` (Mathlib's `DualNumber`), `(a + bε)² = k` forces `b = 0` when neither `2` nor `k` divides zero
(`sq_root_no_ε`), and `k + cε` has the root `m + (c/2m)·ε` (`sq_root_near`). The tessarines over `ℂ`, split as
`(z₊, z₋)` with `k = (i, −i)`, are a case where such roots exist (`tess_root`).
-/

namespace AlgebraicPhysics.Derivative

open Polynomial _root_.AlgebraicPhysics.Zero

/-! ## `ε` satisfies no equation -/

theorem transcendental_ε : Transcendental ℚ ε := by
  intro h
  have h' := h.inv
  rw [ε, inv_inv] at h'
  apply RatFunc.transcendental_X (K := ℚ)
  convert h'
  exact Subsingleton.elim _ _

/-- A polynomial in `ε` is determined by its value. -/
theorem aeval_ε_injective : Function.Injective (aeval ε : ℚ[X] →ₐ[ℚ] V) :=
  transcendental_iff_injective.mp transcendental_ε

/-- The point `x`, moved by `ε`. -/
noncomputable def shift (x : ℚ) : V := algebraMap ℚ V x + ε

/-! ## One step: Taylor's expansion -/

theorem taylor_ε (f : ℚ[X]) (x : ℚ) : aeval (shift x) f = aeval ε (taylor x f) := by
  rw [taylor_apply, aeval_comp, shift]
  simp [add_comm]

/-- Any polynomial in `ε` equal to `f(x + ε)` has Taylor's coefficients. -/
theorem taylor_unique {f g : ℚ[X]} {x : ℚ} (h : aeval (shift x) f = aeval ε g) : g = taylor x f :=
  aeval_ε_injective (h.symm.trans (taylor_ε f x))

theorem coeff_zero (f : ℚ[X]) (x : ℚ) : (taylor x f).coeff 0 = f.eval x := taylor_coeff_zero x f

/-- The `ε` coefficient of `f(x + ε)` is `f′(x)`. -/
theorem coeff_one (f : ℚ[X]) (x : ℚ) : (taylor x f).coeff 1 = f.derivative.eval x := taylor_coeff_one x f

/-- The `εⁿ` coefficient, times `n!`, is the `n`th derivative. -/
theorem coeff_factorial (f : ℚ[X]) (x : ℚ) (n : ℕ) :
    (n.factorial : ℚ) * (taylor x f).coeff n = (derivative^[n] f).eval x := by
  rw [taylor_coeff, ← factorial_smul_hasseDeriv]
  simp

/-! ## A value and its rate -/

/-- `z` is `a`, moving at rate `b`, up to order `ε²`. -/
def Near (z : V) (a b : ℚ) : Prop :=
  ∃ r : ℚ[X], z = algebraMap ℚ V a + algebraMap ℚ V b * ε + ε ^ 2 * aeval ε r

theorem near_const (a : ℚ) : Near (algebraMap ℚ V a) a 0 := ⟨0, by simp⟩

theorem near_line (a b : ℚ) : Near (algebraMap ℚ V a + algebraMap ℚ V b * ε) a b := ⟨0, by simp⟩

theorem near_shift (x : ℚ) : Near (shift x) x 1 := ⟨0, by simp [shift]⟩

/-- The value and the rate are determined. -/
theorem Near.unique {z : V} {a b a' b' : ℚ} (h : Near z a b) (h' : Near z a' b') : a = a' ∧ b = b' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := h'
  have key : C a + C b * X + X ^ 2 * r = C a' + C b' * X + X ^ 2 * s := by
    apply aeval_ε_injective
    simpa using hr.symm.trans hs
  constructor
  · simpa [coeff_X_pow_mul'] using congrArg (fun p => p.coeff 0) key
  · simpa [coeff_X_pow_mul', coeff_C] using congrArg (fun p => p.coeff 1) key

theorem Near.add {z w : V} {a b c d : ℚ} (h : Near z a b) (h' : Near w c d) : Near (z + w) (a + c) (b + d) := by
  obtain ⟨r, rfl⟩ := h
  obtain ⟨s, rfl⟩ := h'
  exact ⟨r + s, by simp only [map_add]; ring⟩

/-- The product rule. -/
theorem Near.mul {z w : V} {a b c d : ℚ} (h : Near z a b) (h' : Near w c d) :
    Near (z * w) (a * c) (a * d + b * c) := by
  obtain ⟨r, rfl⟩ := h
  obtain ⟨s, rfl⟩ := h'
  refine ⟨C (b * d) + C a * s + C c * r + X * (C b * s + C d * r) + X ^ 2 * (r * s), ?_⟩
  simp only [map_add, map_mul, map_pow, aeval_C, aeval_X]
  ring

/-- The chain rule. -/
theorem Near.aeval {z : V} {a b : ℚ} (h : Near z a b) (f : ℚ[X]) :
    Near (aeval z f) (f.eval a) (f.derivative.eval a * b) := by
  induction f using Polynomial.induction_on with
  | C c => simpa using near_const c
  | add p q hp hq =>
    have := hp.add hq
    simpa [add_mul] using this
  | monomial n c ih =>
    have := ih.mul h
    convert this using 1
    · simp [pow_succ, mul_assoc]
    · simp [pow_succ, mul_assoc]
    · simp only [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X]
      cases n with
      | zero => simp
      | succ n => simp only [Nat.add_sub_cancel]; push_cast; ring

/-- `f(x + ε) = f(x) + f′(x)·ε`, up to order `ε²`. -/
theorem derivative_rule (f : ℚ[X]) (x : ℚ) : Near (aeval (shift x) f) (f.eval x) (f.derivative.eval x) := by
  simpa using (near_shift x).aeval f

/-! ## Many steps on a line -/

/-- `n` steps of `f` from `x + ε` reach the `n`th point, moving at the product of the slopes passed. -/
theorem orbit_near (f : ℚ[X]) (x : ℚ) (n : ℕ) :
    Near ((fun z : V => aeval z f)^[n] (shift x)) ((fun y => f.eval y)^[n] x)
      (∏ i ∈ Finset.range n, f.derivative.eval ((fun y => f.eval y)^[i] x)) := by
  induction n with
  | zero => simpa using near_shift x
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Finset.prod_range_succ, mul_comm]
    exact ih.aeval f

/-! ## Many steps in the plane -/

/-- The kicked step on `(θ, p)`: `p′ = p + f(θ)`, then `θ′ = θ + p′`. -/
noncomputable def kick {A : Type*} [CommRing A] [Algebra ℚ A] (f : ℚ[X]) (s : A × A) : A × A :=
  (s.1 + (s.2 + aeval s.1 f), s.2 + aeval s.1 f)

/-- The step's Jacobian where the kick has slope `m`. -/
def kickJ (m : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![1 + m, 1; m, 1]

theorem kickJ_det (m : ℚ) : (kickJ m).det = 1 := by simp [kickJ, Matrix.det_fin_two]

theorem kickJ_trace (m : ℚ) : (kickJ m).trace = 2 + m := by
  simp [kickJ, Matrix.trace_fin_two]; ring

/-- The Jacobian of `n` steps from `s`: the product of the Jacobians at the points passed. -/
noncomputable def tangent (f : ℚ[X]) (s : ℚ × ℚ) : ℕ → Matrix (Fin 2) (Fin 2) ℚ
  | 0 => 1
  | n + 1 => kickJ (f.derivative.eval ((kick f)^[n] s).1) * tangent f s n

/-- Every number of steps keeps area. -/
theorem tangent_det (f : ℚ[X]) (s : ℚ × ℚ) (n : ℕ) : (tangent f s n).det = 1 := by
  induction n with
  | zero => simp [tangent]
  | succ n ih => rw [tangent, Matrix.det_mul, kickJ_det, ih, one_mul]

/-- One step carries the rates by its Jacobian. -/
theorem kick_near (f : ℚ[X]) {z : V × V} {s : ℚ × ℚ} {v : Fin 2 → ℚ} (h₁ : Near z.1 s.1 (v 0))
    (h₂ : Near z.2 s.2 (v 1)) :
    Near (kick f z).1 (kick f s).1 ((kickJ (f.derivative.eval s.1)).mulVec v 0) ∧
      Near (kick f z).2 (kick f s).2 ((kickJ (f.derivative.eval s.1)).mulVec v 1) := by
  have hp := h₂.add (h₁.aeval f)
  constructor
  · have e : (kickJ (f.derivative.eval s.1)).mulVec v 0 = v 0 + (v 1 + f.derivative.eval s.1 * v 0) := by
      simp [kickJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have e' : (kick f s).1 = s.1 + (s.2 + f.eval s.1) := by simp [kick]
    rw [e, e']
    exact h₁.add hp
  · have e : (kickJ (f.derivative.eval s.1)).mulVec v 1 = v 1 + f.derivative.eval s.1 * v 0 := by
      simp [kickJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have e' : (kick f s).2 = s.2 + f.eval s.1 := by simp [kick]
    rw [e, e']
    exact hp

/-- Started at `s` with rates `v`, the state after `n` steps is the orbit's point, with the rates `tangent · v`. -/
theorem kick_orbit_near (f : ℚ[X]) (s : ℚ × ℚ) (v : Fin 2 → ℚ) (n : ℕ) :
    let z : V × V := (algebraMap ℚ V s.1 + algebraMap ℚ V (v 0) * ε, algebraMap ℚ V s.2 + algebraMap ℚ V (v 1) * ε)
    Near ((kick f)^[n] z).1 ((kick f)^[n] s).1 ((tangent f s n).mulVec v 0) ∧
      Near ((kick f)^[n] z).2 ((kick f)^[n] s).2 ((tangent f s n).mulVec v 1) := by
  intro z
  induction n with
  | zero =>
    rw [tangent, Matrix.one_mulVec]
    exact ⟨near_line s.1 (v 0), near_line s.2 (v 1)⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', tangent, ← Matrix.mulVec_mulVec]
    exact kick_near f ih.1 ih.2

/-- The kick `f(θ) = θ` is the cat map of `MotionClass.lean`. -/
theorem kickJ_cat : (kickJ 1).map (algebraMap ℚ ℂ) = Motion.cat.map GaussianInt.toComplex := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [kickJ, Motion.cat]; try norm_num [GaussianInt.toComplex_def])

/-! ## The held zero -/

/-- At `x + ε` only the polynomial `0` is an exact zero. -/
theorem value_ne_zero {f : ℚ[X]} (hf : f ≠ 0) (x : ℚ) : aeval (shift x) f ≠ 0 := by
  rw [taylor_ε]
  intro h
  apply hf
  apply taylor_injective x
  apply aeval_ε_injective
  simpa using h

/-- So there the product of `Zero.lean` is the field's, and it carries derivatives. -/
theorem mul_eq {f g : ℚ[X]} (hf : f ≠ 0) (hg : g ≠ 0) (x : ℚ) :
    Zero.mul (aeval (shift x) f) (aeval (shift x) g) = aeval (shift x) (f * g) := by
  rw [Zero.mul, held_of_ne (value_ne_zero hf x), held_of_ne (value_ne_zero hg x), map_mul]

/-- `a·(1 − x)` at `x = 1`: the held zero moves at rate `a`, the derivative is `−a`. -/
theorem held_wrong_rate {a : ℚ} (ha : a ≠ 0) :
    Near (Zero.mul (algebraMap ℚ V a) (aeval (algebraMap ℚ V 1) (1 - X : ℚ[X]))) 0 a ∧
      Near (aeval (shift 1) (C a * (1 - X) : ℚ[X])) 0 (-a) := by
  constructor
  · have h0 : aeval (algebraMap ℚ V 1) (1 - X : ℚ[X]) = 0 := by simp
    have ha' : algebraMap ℚ V a ≠ 0 := by simpa using ha
    rw [h0, mul_zero_right ha']
    exact ⟨0, by simp [mul_comm]⟩
  · have h := derivative_rule (C a * (1 - X)) 1
    have e₀ : (C a * (1 - X) : ℚ[X]).eval 1 = 0 := by simp
    have e₁ : (derivative (C a * (1 - X) : ℚ[X])).eval 1 = -a := by simp
    rwa [e₀, e₁] at h

/-! ## Square roots, truncated -/

section Roots

variable {R : Type*} [CommRing R]

/-- `(a + bε)² = k` forces `b = 0`. -/
theorem sq_root_no_ε {a b k : R} (h2 : ∀ x : R, 2 * x = 0 → x = 0) (hk : ∀ x : R, k * x = 0 → x = 0)
    (h : (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b : DualNumber R) ^ 2 = TrivSqZeroExt.inl k) :
    a ^ 2 = k ∧ b = 0 := by
  have h₁ := congrArg TrivSqZeroExt.fst h
  have h₂ := congrArg TrivSqZeroExt.snd h
  simp only [sq, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, add_zero, zero_add,
    smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h₁ h₂
  refine ⟨by rw [sq, h₁], hk b ?_⟩
  have : a * b = 0 := h2 _ (by linear_combination h₂)
  linear_combination a * this - b * h₁

/-- `k + cε` has the root `m + (c/2m)·ε`, with `u = 1/2m`. -/
theorem sq_root_near {m u k : R} (c : R) (hm : m ^ 2 = k) (hu : 2 * m * u = 1) :
    (TrivSqZeroExt.inl m + TrivSqZeroExt.inr (u * c) : DualNumber R) ^ 2 =
      TrivSqZeroExt.inl k + TrivSqZeroExt.inr c := by
  ext
  · simp [sq, ← hm]
  · simp [sq]; linear_combination c * hu

end Roots

/-- The tessarine `k` over `ℂ`, split as `(z₊, z₋)`, has a square root, and none of its roots has an `ε` part. -/
theorem tess_root :
    (∃ m : ℂ × ℂ, m ^ 2 = (Complex.I, -Complex.I)) ∧
      ∀ a b : ℂ × ℂ, (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b : DualNumber (ℂ × ℂ)) ^ 2 =
        TrivSqZeroExt.inl (Complex.I, -Complex.I) → b = 0 := by
  constructor
  · obtain ⟨p, hp⟩ := IsAlgClosed.exists_pow_nat_eq Complex.I (n := 2) (by norm_num)
    obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (-Complex.I) (n := 2) (by norm_num)
    exact ⟨(p, q), by ext1 <;> simp [hp, hq]⟩
  · intro a b h
    refine (sq_root_no_ε ?_ ?_ h).2
    · rintro ⟨x, y⟩ h
      simpa [Prod.ext_iff] using h
    · rintro ⟨x, y⟩ h
      simpa [Prod.ext_iff] using h

end AlgebraicPhysics.Derivative
