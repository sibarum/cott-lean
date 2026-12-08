import CottLean.IR.Consolidate

/-!
# Fractions and powers: units as unevaluated powers

Two passes after consolidation, each with its own laws on the `Interp`, and `simplify`, which runs all
three.

## Fractions (`Interp.Fractions`)

Exponent arithmetic. A quotient of two integer literals is a numeral; numerals add exactly, landing on
lowest terms with a positive denominator.

| combine | rewrite |
|---|---|
| `fraction` | `a/b + c/d ↦ (a·d + c·b)/(b·d)`, reduced; an integer counts as `a/1` |
| `cancel` | `k · (x/k) ↦ x`, for an integer `k ≠ 0` |

## Powers (`Interp.Powers`)

| rule | rewrite |
|---|---|
| `same-base` (a combine) | `x^p · x^q ↦ x^(p + q)` |
| `int-pow` | `m^n ↦ mⁿ`, for integers with `n ≥ 0`, where `m ≠ 0` or `n = 0` |
| `pow-log` | `m^(log_m n) ↦ n`, for integers with `n ≠ 0` |

That is all. The rules a power algebra usually assumes, `(x^p)^q = x^(p·q)` and `x^p · y^p = (x·y)^p`,
are not among them: they fail across branches (`((−1)²)^(1/2) = 1`, not `−1`), so each would be a
quotient of its own. `0^1` is not evaluated either: whether a zero of order one is the absorbing `0` is
a quotient too.

## What follows

* `i = (−1)^(1/2)` squares to `−1`, by `same-base`, `fraction` and `int-pow`. `i² = −1` is derived, not
  decreed.
* `j = 1^(1/2)` squares to `1`, and is never evaluated to `±1`.
* `0^(1/3)` cubed is `0^1`, and stays so.
* `b = log_1(−1)` is the exponent that takes `1` to `−1`: `1^b ↦ −1`, and `1^(b/2)` squares to `−1`
  as well, by `like-terms` and `cancel`. It is not `i`: they meet only under `(x^p)^q = x^(p·q)`.

`eval_simplify` proves all of it keeps the value, in every reading with the three sets of laws.
`Cott.IR.turn` (in `Model`) is one such reading.
-/

set_option linter.hashCommand false

namespace Cott.IR

open Term

/-! ## Fractions -/

/-- A numeral as `(numerator, denominator)`, with the denominator nonzero. -/
def ratio : Term → Option (ℤ × ℤ)
  | int a => some (a, 1)
  | div (int a) (int b) => if b = 0 then none else some (a, b)
  | _ => none

/-- The common factor `mkFrac` divides out: the gcd, signed like the denominator. -/
def sgnGcd (n d : ℤ) : ℤ := if d < 0 then -(Int.gcd n d : ℤ) else (Int.gcd n d : ℤ)

/-- `n ÷ d` in lowest terms with a positive denominator; an integer when that denominator is `1`. -/
def mkFrac (n d : ℤ) : Term :=
  if d / sgnGcd n d = 1 then int (n / sgnGcd n d) else frac (n / sgnGcd n d) (d / sgnGcd n d)

theorem weight_mkFrac (n d : ℤ) : (mkFrac n d).weight ≤ 3 := by
  unfold mkFrac; split <;> simp [weight, frac]

/-- `a/b + c/d ↦ (a·d + c·b)/(b·d)`, in lowest terms. -/
def fraction : Combine where
  name := "fraction"
  op := .add
  apply u v := match ratio u, ratio v with
    | some (a, b), some (c, d) => some (mkFrac (a * d + c * b) (b * d))
    | _, _ => none

/-- `k · (x/k) ↦ x`. -/
def cancel : Combine where
  name := "cancel"
  op := .mul
  apply
    | int k, div x (int k') => if k = k' ∧ k ≠ 0 then some x else none
    | _, _ => none

/-- The fraction pass. -/
def fractions : List Rule := Combine.allRules [fraction, cancel]


theorem fractions_shrinks : Shrinks fractions := by
  apply Combine.allRules_shrink
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> intro u v w h
  · simp only [fraction] at h
    split at h
    · next a b c d _ _ =>
      simp only [Option.some.injEq] at h; subst h
      have := weight_mkFrac (a * d + c * b) (b * d)
      have := one_le_weight u; have := one_le_weight v
      simp only [Op.cost, fraction]; omega
    · cases h
  · simp only [cancel] at h
    split at h
    · split_ifs at h; simp only [Option.some.injEq] at h; subst h
      simp only [weight, Op.cost, cancel]; omega
    · cases h

section Fractions

variable {R : Type*} [Add R] [Mul R] [IntCast R] [Consolidation R] {I : Interp R}

omit [Consolidation R] in
theorem eval_ratio (hI : I.Fractions) {t : Term} {a b : ℤ} (h : ratio t = some (a, b)) :
    b ≠ 0 ∧ eval I t = I.div a b := by
  unfold ratio at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨one_ne_zero, by simp [eval, hI.div_one]⟩
  · split_ifs at h with hb
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hb, by simp [eval]⟩
  · cases h

omit [Consolidation R] in
theorem eval_mkFrac (hI : I.Fractions) {n d : ℤ} (hd : d ≠ 0) :
    eval I (mkFrac n d) = I.div n d := by
  have hg0 : (Int.gcd n d : ℤ) ≠ 0 := by
    have : Int.gcd n d ≠ 0 := fun h => hd (Int.gcd_eq_zero_iff.1 h).2
    exact_mod_cast this
  have hgne : sgnGcd n d ≠ 0 := by
    unfold sgnGcd; split_ifs
    · exact neg_ne_zero.mpr hg0
    · exact hg0
  have hgn : sgnGcd n d ∣ n := by
    unfold sgnGcd; split_ifs
    · exact (Int.neg_dvd).2 (Int.gcd_dvd_left n d)
    · exact Int.gcd_dvd_left n d
  have hgd : sgnGcd n d ∣ d := by
    unfold sgnGcd; split_ifs
    · exact (Int.neg_dvd).2 (Int.gcd_dvd_right n d)
    · exact Int.gcd_dvd_right n d
  unfold mkFrac
  generalize sgnGcd n d = g at hgne hgn hgd ⊢
  obtain ⟨n', rfl⟩ := hgn
  obtain ⟨d', rfl⟩ := hgd
  rw [Int.mul_ediv_cancel_left _ hgne, Int.mul_ediv_cancel_left _ hgne]
  have hs : ∀ a : ℤ, g * a = a * g := fun a => mul_comm _ _
  split_ifs with h1
  · subst h1; simp only [eval]
    rw [hs n', hs 1, hI.div_scale _ _ _ hgne, hI.div_one]
  · simp only [eval, frac, bind2_some]
    rw [hs n', hs d', hI.div_scale _ _ _ hgne]

theorem fractions_sound (hI : I.Fractions) : Sound I fractions := by
  apply Combine.allRules_sound
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> intro u v w h
  · simp only [fraction] at h
    split at h
    · next a b c d hu hv =>
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨hb, hu'⟩ := eval_ratio hI hu
      obtain ⟨hd, hv'⟩ := eval_ratio hI hv
      simp only [fraction, Op.fn]
      rw [hu', hv', eval_mkFrac hI (mul_ne_zero hb hd)]
      exact hI.div_add a b c d hb hd
    · cases h
  · simp only [cancel] at h
    split at h
    · next k x k' =>
      split_ifs at h with hk
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨rfl, hk0⟩ := hk
      simp only [cancel, Op.fn, eval]
      cases hx : eval I x with
      | none => simp
      | some y =>
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (hI.div_int_isSome y k hk0)
        simp only [bind2_some, hq, op2_some, Option.some.injEq]
        exact hI.mul_div y k q hq
    · cases h

end Fractions

/-! ## Powers -/

/-- `x^p · x^q ↦ x^(p + q)`. -/
def sameBase : Combine where
  name := "same-base"
  op := .mul
  apply
    | pow x p, pow y q => if x = y then some (pow x (add p q)) else none
    | _, _ => none

/-- `m^n ↦ mⁿ`. -/
def intPow : Rule where
  name := "int-pow"
  apply
    | pow (int m) (int n) => if 0 ≤ n ∧ (m ≠ 0 ∨ n = 0) then some (int (m ^ n.toNat)) else none
    | _ => none

/-- `m^(log_m n) ↦ n`. -/
def powLog : Rule where
  name := "pow-log"
  apply
    | pow (int m) (log (int m') (int n)) => if m = m' ∧ n ≠ 0 then some (int n) else none
    | _ => none

/-- The power pass. -/
def powers : List Rule := sameBase.rules ++ [intPow, powLog]

theorem powers_shrinks : Shrinks powers := by
  apply Shrinks.append
  · apply sameBase.rules_shrink
    intro u v w h
    simp only [sameBase] at h
    split at h
    · next x p y q =>
      split_ifs at h with hxy; simp only [Option.some.injEq] at h; subst h hxy
      have := one_le_weight x
      simp only [weight, Op.cost, sameBase]; omega
    · cases h
  · intro r hr t t' h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp only [intPow] at h; split at h
      · split_ifs at h; simp only [Option.some.injEq] at h; subst h; simp [weight]
      · cases h
    · simp only [powLog] at h; split at h
      · split_ifs at h; simp only [Option.some.injEq] at h; subst h; simp [weight]
      · cases h

section Powers

variable {R : Type*} [Add R] [Mul R] [IntCast R] [Consolidation R] {I : Interp R}

theorem powers_sound (hI : I.Powers) : Sound I powers := by
  apply Sound.append
  · apply sameBase.rules_sound
    intro u v w h
    simp only [sameBase] at h
    split at h
    · next x p y q =>
      split_ifs at h with hxy; simp only [Option.some.injEq] at h; subst h hxy
      simp only [sameBase, Op.fn, eval]
      cases eval I x <;> cases eval I p <;> cases eval I q <;> simp [hI.same_base]
    · cases h
  · intro r hr t t' h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp only [intPow] at h; split at h
      · next m n =>
        split_ifs at h with hmn; simp only [Option.some.injEq] at h; subst h
        obtain ⟨hn, hm⟩ := hmn
        have hn' : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn
        have := hI.pow_int m n.toNat (hm.imp id (fun h => by omega))
        rw [hn'] at this
        simp [eval, this]
      · cases h
    · simp only [powLog] at h; split at h
      · next m m' n =>
        split_ifs at h with hmn; simp only [Option.some.injEq] at h; subst h
        obtain ⟨rfl, hn⟩ := hmn
        simp [eval, hI.pow_log m n hn]
      · cases h

end Powers

/-! ## Simplify: all three passes -/

/-- Consolidation, then fractions, then powers, tried in that order at each position. -/
def simplification : List Rule := consolidation ++ fractions ++ powers

theorem simplification_shrinks : Shrinks simplification :=
  (consolidation_shrinks.append fractions_shrinks).append powers_shrinks

/-- Run every pass to the end: the final term, and the log of every step. -/
def simplify (t : Term) : Term × List Step := run simplification simplification_shrinks t

/-- When `simplify` stops, no rule of any pass applies anywhere. -/
theorem simplify_normal (t : Term) : steps simplification (simplify t).1 = [] :=
  run_normal _ _ t

/-- `simplify` keeps the value in every reading with the consolidation, fraction and power laws. -/
theorem eval_simplify {R : Type*} [Add R] [Mul R] [IntCast R] [Consolidation R] (I : Interp R)
    (hF : I.Fractions) (hP : I.Powers) (t : Term) : eval I (simplify t).1 = eval I t :=
  eval_run I simplification_shrinks
    (((consolidation_sound I).append (fractions_sound hF)).append (powers_sound hP)) t

/-! ## Checked -/

/-- `b = log_1(−1)`. -/
def b : Term := log (int 1) (int (-1))

/-- `0^(1/3)`. -/
def c : Term := pow (int 0) (frac 1 3)

-- `i² = −1`, derived: same base, then `1/2 + 1/2 = 1`, then `(−1)^1 = −1`.
#guard (simplify (mul i i)).1 == int (-1)
#guard (simplify (mul i i)).2.map (·.rule) == ["same-base", "fraction", "int-pow"]
#guard replay simplification (mul i i) (simplify (mul i i)).2 == some (int (-1))

-- `i³ = −i`: the same-base rule finds `i` across the product.
#guard (simplify (mul (mul i i) i)).1 == mul (int (-1)) i

-- `j² = 1`, and `j` itself stays `1^(1/2)`.
#guard (simplify (mul j j)).1 == int 1
#guard (simplify j).1 == j

-- `k² = 0^1`: a zero of order one, kept.
#guard (simplify (mul k k)).1 == pow (int 0) (int 1)

-- `c³ = 0^1`, and `c²` is `0^(2/3)`.
#guard (simplify (mul (mul c c) c)).1 == pow (int 0) (int 1)
#guard (simplify (mul c c)).1 == pow (int 0) (frac 2 3)

-- `1^b = −1`, and `1^(b/2)` squares to `−1`; it is not `i`.
#guard (simplify (pow (int 1) b)).1 == int (-1)
#guard (simplify (mul (pow (int 1) (div b (int 2))) (pow (int 1) (div b (int 2))))).1 == int (-1)
#guard (simplify (mul (pow (int 1) (div b (int 2))) i)).1 == mul (pow (int 1) (div b (int 2))) i

-- `i·c` and `c·i` stay apart: no rule assumes `·` commutes.
#guard (simplify (add (mul i c) (mul c i))).1 == add (mul i c) (mul c i)

-- `3·i + 2 + i·4 = 2 + 7·i`.
#guard (simplify (add (add (mul (int 3) i) (int 2)) (mul i (int 4)))).1 == add (int 2) (mul (int 7) i)

end Cott.IR
