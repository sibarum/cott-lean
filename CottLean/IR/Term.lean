import Mathlib.Tactic

/-!
# The atom IR

The most permissive level: atoms, and the operations that join them, exactly as written. Nothing is
combined and nothing fails.

* **Atoms:** an integer, `ω`, a variable.
* **Operations:** `add`, `mul`, `div`, a power `x ^ e`, a logarithm `log_x y`, and a user function of
  one argument.

There are no imaginary units. A unit is a power that is not evaluated: `i` is `(−1)^(1/2)`, `j` is
`1^(1/2)`, `k` is `0^(1/2)`, and any base with any exponent is a generator. What a unit squares to is
not decreed; it is derived from the power laws (`Interp.Powers`), so `i² = −1` is a theorem of
`x^p · x^q = x^(p+q)`, and `0^(1/2)` squares to `0^1`, which stays written unless a quotient says
otherwise.

## What a term means

A term is read in an algebra `R` through an `Interp`: the values of the variables and user functions,
a division that may have no value, and a power and a logarithm. Exponents are read in `R` too. `eval`
gives the term's value, or `none` where it has none: `ω` never has one, and a quotient has one only
where the `Interp` divides.

## The quotient consolidation applies

`Consolidation R` states it, as axioms on `R` and nothing more:

| law | statement |
|---|---|
| `+` is associative | `(a + b) + c = a + (b + c)` |
| `+` commutes | `a + b = b + a` |
| `·` is associative | `(a·b)·c = a·(b·c)` |
| integers commute with everything | `n·a = a·n` |
| integers act as scalars | `m·a + n·a = (m + n)·a` |
| integer arithmetic is `R`'s | `↑(m + n) = ↑m + ↑n`, `↑(m·n) = ↑m·↑n` |
| `0` and `1` are units | `0 + a = a`, `1·a = a` |

Not assumed: `·` commutes, and `·` distributes over `+` beyond integer scalars. Every ring satisfies all
of it (`Consolidation.ofRing`). The laws of quotients and powers are separate, on the `Interp`:
`Interp.Fractions` and `Interp.Powers`.
-/

namespace Cott.IR

/-- A term of the atom IR. -/
inductive Term where
  /-- An integer. -/
  | int (n : ℤ)
  /-- `ω = 1 ÷ 0`. -/
  | omega
  /-- A variable. -/
  | var (name : String)
  /-- A user function, applied. -/
  | app (f : String) (a : Term)
  /-- A sum. -/
  | add (a b : Term)
  /-- A product. -/
  | mul (a b : Term)
  /-- A quotient, written and not carried out. -/
  | div (a b : Term)
  /-- A power `x ^ e`, written and not carried out. -/
  | pow (x e : Term)
  /-- A logarithm `log_x y`: the exponent that takes `x` to `y`. -/
  | log (x y : Term)
  deriving DecidableEq, Repr, Inhabited

namespace Term

/-- The weight a pass must shrink: every atom weighs `1`, a sum `2` more than its operands, every other
node `1` more than its children. A sum weighs more so that `x + x ↦ 2·x` makes progress. -/
def weight : Term → ℕ
  | app _ a => a.weight + 1
  | add a b => a.weight + b.weight + 2
  | mul a b | div a b | pow a b | log a b => a.weight + b.weight + 1
  | _ => 1

theorem one_le_weight (t : Term) : 1 ≤ t.weight := by
  cases t <;> simp [weight]

/-- `n ÷ d`, for integers. -/
def frac (n d : ℤ) : Term := div (int n) (int d)

/-- `(−1)^(1/2)`. -/
def i : Term := pow (int (-1)) (frac 1 2)

/-- `1^(1/2)`. -/
def j : Term := pow (int 1) (frac 1 2)

/-- `0^(1/2)`. -/
def k : Term := pow (int 0) (frac 1 2)

/-- An atom, an application or a logarithm prints without parentheses as an operand. -/
def atomic : Term → Bool
  | int _ => true
  | omega | var _ | app _ _ | log _ _ => true
  | _ => false

private def wrap (s : String) : String := "(" ++ s ++ ")"

/-- How a term prints: operands that are not atoms are parenthesized. -/
protected def toString : Term → String
  | int n => if n < 0 then wrap (toString n) else toString n
  | omega => "ω"
  | var x => x
  | app f a => f ++ wrap a.toString
  | add a b => op a a.toString ++ " + " ++ op b b.toString
  | mul a b => op a a.toString ++ "·" ++ op b b.toString
  | div a b => op a a.toString ++ "/" ++ op b b.toString
  | pow x e => op x x.toString ++ "^" ++ op e e.toString
  | log x y => "log_" ++ op x x.toString ++ wrap y.toString
where
  /-- An operand, parenthesized unless it is atomic. -/
  op (t : Term) (s : String) : String := if t.atomic then s else wrap s

instance : ToString Term := ⟨Term.toString⟩

end Term

/-- The quotient consolidation applies, as laws on `R`. -/
class Consolidation (R : Type*) [Add R] [Mul R] [IntCast R] : Prop where
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  cast_comm : ∀ (n : ℤ) (a : R), (n : R) * a = a * n
  cast_add_mul : ∀ (m n : ℤ) (a : R), (m : R) * a + (n : R) * a = ((m + n : ℤ) : R) * a
  cast_add : ∀ m n : ℤ, ((m + n : ℤ) : R) = (m : R) + n
  cast_mul : ∀ m n : ℤ, ((m * n : ℤ) : R) = (m : R) * n
  zero_add : ∀ a : R, ((0 : ℤ) : R) + a = a
  one_mul : ∀ a : R, ((1 : ℤ) : R) * a = a

/-- Every ring satisfies the consolidation laws. -/
instance Consolidation.ofRing (R : Type*) [Ring R] : Consolidation R where
  add_assoc := _root_.add_assoc
  add_comm := _root_.add_comm
  mul_assoc := _root_.mul_assoc
  cast_comm := Int.cast_comm
  cast_add_mul m n a := by rw [Int.cast_add, add_mul]
  cast_add := Int.cast_add
  cast_mul := Int.cast_mul
  zero_add a := by simp
  one_mul a := by simp

/-- What the variables, user functions, quotients, powers and logarithms are in `R`. -/
structure Interp (R : Type*) where
  /-- Each variable's value. -/
  var : String → R
  /-- Each user function. -/
  fn : String → R → R
  /-- A quotient, or `none` where `R` has none. -/
  div : R → R → Option R
  /-- `x ^ e`. -/
  pow : R → R → R
  /-- `log_x y`. -/
  log : R → R → R

/-- A binary operation on values that may be missing. -/
def op2 {R : Type*} (f : R → R → R) : Option R → Option R → Option R
  | some x, some y => some (f x y)
  | _, _ => none

@[simp] theorem op2_some {R : Type*} (f : R → R → R) (x y : R) :
    op2 f (some x) (some y) = some (f x y) := rfl
@[simp] theorem op2_none_left {R : Type*} (f : R → R → R) (y : Option R) :
    op2 f none y = none := rfl
@[simp] theorem op2_none_right {R : Type*} (f : R → R → R) (x : Option R) :
    op2 f x none = none := by cases x <;> rfl

/-- A partial binary operation on values that may be missing. -/
def bind2 {R : Type*} (f : R → R → Option R) : Option R → Option R → Option R
  | some x, some y => f x y
  | _, _ => none

@[simp] theorem bind2_some {R : Type*} (f : R → R → Option R) (x y : R) :
    bind2 f (some x) (some y) = f x y := rfl
@[simp] theorem bind2_none_left {R : Type*} (f : R → R → Option R) (y : Option R) :
    bind2 f none y = none := rfl
@[simp] theorem bind2_none_right {R : Type*} (f : R → R → Option R) (x : Option R) :
    bind2 f x none = none := by cases x <;> rfl

/-- A term's value in `R`, or `none` where it has none. -/
def eval {R : Type*} [Add R] [Mul R] [IntCast R] (I : Interp R) : Term → Option R
  | .int n => some n
  | .omega => none
  | .var x => some (I.var x)
  | .app f a => (eval I a).map (I.fn f)
  | .add a b => op2 (· + ·) (eval I a) (eval I b)
  | .mul a b => op2 (· * ·) (eval I a) (eval I b)
  | .div a b => bind2 I.div (eval I a) (eval I b)
  | .pow x e => op2 I.pow (eval I x) (eval I e)
  | .log x y => op2 I.log (eval I x) (eval I y)

/-- The laws of integer quotients: the ones exponent arithmetic uses. -/
structure Interp.Fractions {R : Type*} [Add R] [Mul R] [IntCast R] (I : Interp R) : Prop where
  /-- Dividing by `1` changes nothing. -/
  div_one : ∀ a : ℤ, I.div a ((1 : ℤ) : R) = some (a : R)
  /-- Fractions add by the usual rule. -/
  div_add : ∀ a b c d : ℤ, b ≠ 0 → d ≠ 0 →
    op2 (· + ·) (I.div a b) (I.div c d) = I.div ((a * d + c * b : ℤ) : R) ((b * d : ℤ) : R)
  /-- A common nonzero factor cancels. -/
  div_scale : ∀ a b k : ℤ, k ≠ 0 → I.div ((a * k : ℤ) : R) ((b * k : ℤ) : R) = I.div a b
  /-- Anything divides by a nonzero integer. -/
  div_int_isSome : ∀ (x : R) (k : ℤ), k ≠ 0 → (I.div x k).isSome
  /-- Multiplying back by the divisor undoes the quotient. -/
  mul_div : ∀ (x : R) (k : ℤ) (q : R), I.div x k = some q → (k : R) * q = x

/-- The power laws every rule of the power pass uses. -/
structure Interp.Powers {R : Type*} [Add R] [Mul R] [IntCast R] (I : Interp R) : Prop where
  /-- Same base: `x^p · x^q = x^(p+q)`. -/
  same_base : ∀ x p q : R, I.pow x p * I.pow x q = I.pow x (p + q)
  /-- An integer power of a nonzero integer, or the `0`-th power of any integer, is evaluated. -/
  pow_int : ∀ (x : ℤ) (n : ℕ), x ≠ 0 ∨ n = 0 →
    I.pow (x : R) ((n : ℤ) : R) = ((x ^ n : ℤ) : R)
  /-- The logarithm's defining law, for a nonzero integer: `x ^ (log_x y) = y`. -/
  pow_log : ∀ x y : ℤ, y ≠ 0 → I.pow (x : R) (I.log x y) = (y : R)

end Cott.IR
