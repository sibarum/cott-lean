import Mathlib.Tactic

/-!
# The atom IR

The most permissive level: atoms, and the operations that join them, exactly as written. Nothing is
combined and nothing fails.

* **Atoms:** an integer, a unit (`i` or `j`), `ω`, a variable, and the consolidated structures `C(re, im)`
  and `SD(re, hy)` that the consolidation pass builds.
* **Operations:** the builtins `add`, `mul` and `div`, and a user function of one argument.

## What a term means

A term is read in any algebra `R` that has `+`, `·` and the integers, through an `Interp`: what the
units, the variables and the user functions are in `R`. `eval` gives the term's value, or `none` where
`R` has none: `ω` and `÷` have no value in an algebra without division, and whatever contains them has
none either. `C(re, im)` means `re + im·i` and `SD(re, hy)` means `re + hy·j`, read in `R` as written:
neither `i² = −1` nor `j² = 1` is assumed here. Those are later quotients.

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

Not assumed: `·` commutes (`i·j` and `j·i` stay apart), and `·` distributes over `+` beyond integer
scalars. Every ring satisfies all of it (`Consolidation.ofRing`).
-/

namespace Cott.IR

/-- A named unit. -/
inductive Basis where
  /-- `i`. -/
  | i
  /-- `j`. -/
  | j
  deriving DecidableEq, Repr

/-- A term of the atom IR. -/
inductive Term where
  /-- An integer. -/
  | int (n : ℤ)
  /-- A unit. -/
  | basis (b : Basis)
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
  /-- `re + im·i`, as consolidation builds it. -/
  | c (re im : ℤ)
  /-- `re + hy·j`, as consolidation builds it. -/
  | sd (re hy : ℤ)
  deriving DecidableEq, Repr

namespace Term

/-- The weight a pass must shrink: a unit weighs `2`, every other atom `1`, every node `1` more than its
children. -/
def weight : Term → ℕ
  | basis _ => 2
  | app _ a => a.weight + 1
  | add a b | mul a b | div a b => a.weight + b.weight + 1
  | _ => 1

theorem one_le_weight (t : Term) : 1 ≤ t.weight := by
  cases t <;> simp [weight]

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

/-- What the units, variables and user functions are in `R`. -/
structure Interp (R : Type*) where
  /-- Each unit's value. -/
  basis : Basis → R
  /-- Each variable's value. -/
  var : String → R
  /-- Each user function. -/
  fn : String → R → R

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

/-- A term's value in `R`, or `none` where `R` has none. -/
def eval {R : Type*} [Add R] [Mul R] [IntCast R] (I : Interp R) : Term → Option R
  | .int n => some n
  | .basis b => some (I.basis b)
  | .omega => none
  | .var x => some (I.var x)
  | .app f a => (eval I a).map (I.fn f)
  | .add a b => op2 (· + ·) (eval I a) (eval I b)
  | .mul a b => op2 (· * ·) (eval I a) (eval I b)
  | .div _ _ => none
  | .c re im => some ((re : R) + (im : R) * I.basis .i)
  | .sd re hy => some ((re : R) + (hy : R) * I.basis .j)

end Cott.IR
