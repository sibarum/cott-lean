import Mathlib.Tactic

/-!
# The syntax level

The top of the pipeline: an expression exactly as written. Every construction is kept, so two
expressions with different histories are different here even when every lower level identifies them,
and nothing at this level can fail: `1 ÷ 0` is an expression like any other.

Each level below is reached by a lowering, and each lowering applies one quotient. A lowering whose
target has no value for its input refuses with an `Err` that says why. That refusal belongs to the
target, not to the expression.

## The lowering helpers

A lowering is built node by node: a binary node lowers its two children, then applies the target's own
operation. `lift2` is that step, and `ok_lift2` says the node is accepted exactly when both children are.
So every lowering in `Cott.IR` respects the operations by construction, and its refusals can be read off
the expression by induction.
-/

namespace Cott.IR

/-- An expression as written. -/
inductive Expr where
  /-- An integer. -/
  | int (n : ℤ)
  /-- The unit `i`, with `i² = −1` in the dialects that have it. -/
  | i
  /-- The unit `j`, with `j² = 1` in the dialects that have it. -/
  | j
  /-- A sum. -/
  | add (a b : Expr)
  /-- A product. -/
  | mul (a b : Expr)
  /-- A quotient, `a ÷ b`, written but not carried out. -/
  | div (a b : Expr)
  deriving DecidableEq, Repr

/-- Why a lowering refused. -/
inductive Err where
  /-- The target dialect has no such unit. -/
  | noUnit (unit dialect : String)
  /-- The target dialect has no division. -/
  | noDiv (dialect : String)
  /-- The field has no value for a zero denominator. -/
  | divByZero
  deriving DecidableEq, Repr

namespace Expr

/-- The expression uses `i`. -/
def hasI : Expr → Bool
  | i => true
  | add a b | mul a b | div a b => a.hasI || b.hasI
  | _ => false

/-- The expression uses `j`. -/
def hasJ : Expr → Bool
  | j => true
  | add a b | mul a b | div a b => a.hasJ || b.hasJ
  | _ => false

/-- The expression uses `÷`. -/
def hasDiv : Expr → Bool
  | div _ _ => true
  | add a b | mul a b => a.hasDiv || b.hasDiv
  | _ => false

end Expr

/-- A lowering accepted its input. -/
def OK {α : Type*} (x : Except Err α) : Prop := ∃ a, x = .ok a

/-- One node of a lowering: lower both children, then apply the target's operation. The first refusal
is passed on. -/
def lift2 {α : Type*} (f : α → α → α) : Except Err α → Except Err α → Except Err α
  | .ok x, .ok y => .ok (f x y)
  | .error e, _ => .error e
  | .ok _, .error e => .error e

/-- A node is accepted exactly when both its children are. -/
theorem ok_lift2 {α : Type*} (f : α → α → α) (x y : Except Err α) :
    OK (lift2 f x y) ↔ OK x ∧ OK y := by
  cases x <;> cases y <;> simp [lift2, OK]

@[simp] theorem lift2_ok {α : Type*} (f : α → α → α) (a b : α) :
    lift2 f (.ok a) (.ok b) = .ok (f a b) := rfl

end Cott.IR
