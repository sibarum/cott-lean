import CottLean.IR.Syntax
import CottLean.T.CottType

/-!
# The dialect level: `C`, `SD` and `Q`

Lowering into a dialect applies that dialect's one rule and identifies every construction history that
lands on one value: `1 + 2` and `3` lower to the same pair. Each dialect takes what it has and refuses
the rest:

| dialect | rule applied | accepts | refuses |
|---|---|---|---|
| `C` | `i² = −1` | integers, `i`, `+`, `·` | `j` (`noUnit`), `÷` (`noDiv`) |
| `SD` | `j² = 1` | integers, `j`, `+`, `·` | `i` (`noUnit`), `÷` (`noDiv`) |
| `Q` | `a ÷ b` kept as the pair `num ÷ den` | integers, `+`, `·`, `÷` | `i`, `j` (`noUnit`) |

`Q` never refuses a division: `1 ÷ 0` lowers to `Q.ω`, a value like any other. Whether it has a value
in a field is the field level's question, not this one's.

## What is proved

* Each lowering respects the operations: a node lowers to the target's operation on its lowered
  children (`toC_add`, …, by construction).
* Each lowering refuses exactly what the table says (`ok_toC_iff`, `ok_toSD_iff`, `ok_toQ_iff`).
-/

namespace Cott.IR

open Expr

/-! ## `C` -/

/-- Lower into `C`, applying `i² = −1`. -/
def toC : Expr → Except Err C
  | int n => .ok ⟨n, 0⟩
  | i => .ok C.i
  | j => .error (.noUnit "j" "C")
  | add a b => lift2 C.add (toC a) (toC b)
  | mul a b => lift2 C.mul (toC a) (toC b)
  | div _ _ => .error (.noDiv "C")

theorem toC_add (a b : Expr) : toC (add a b) = lift2 C.add (toC a) (toC b) := rfl
theorem toC_mul (a b : Expr) : toC (mul a b) = lift2 C.mul (toC a) (toC b) := rfl

/-- `C` accepts exactly the expressions without `j` and without `÷`. -/
theorem ok_toC_iff (e : Expr) : OK (toC e) ↔ e.hasJ = false ∧ e.hasDiv = false := by
  induction e with
  | int n => simp [toC, OK, hasJ, hasDiv]
  | i => simp [toC, OK, hasJ, hasDiv]
  | j => simp [toC, OK, hasJ]
  | add a b iha ihb =>
    simp only [toC, ok_lift2, iha, ihb, hasJ, hasDiv, Bool.or_eq_false_iff]; tauto
  | mul a b iha ihb =>
    simp only [toC, ok_lift2, iha, ihb, hasJ, hasDiv, Bool.or_eq_false_iff]; tauto
  | div a b _ _ => simp [toC, OK, hasDiv]

/-- `i · i` lowers to `C`'s `−1`. -/
example : toC (mul i i) = .ok (C.neg C.one) := rfl

/-! ## `SD` -/

/-- Lower into `SD`, applying `j² = 1`. -/
def toSD : Expr → Except Err SD
  | int n => .ok ⟨n, 0⟩
  | i => .error (.noUnit "i" "SD")
  | j => .ok SD.j
  | add a b => lift2 SD.add (toSD a) (toSD b)
  | mul a b => lift2 SD.mul (toSD a) (toSD b)
  | div _ _ => .error (.noDiv "SD")

theorem toSD_add (a b : Expr) : toSD (add a b) = lift2 SD.add (toSD a) (toSD b) := rfl
theorem toSD_mul (a b : Expr) : toSD (mul a b) = lift2 SD.mul (toSD a) (toSD b) := rfl

/-- `SD` accepts exactly the expressions without `i` and without `÷`. -/
theorem ok_toSD_iff (e : Expr) : OK (toSD e) ↔ e.hasI = false ∧ e.hasDiv = false := by
  induction e with
  | int n => simp [toSD, OK, hasI, hasDiv]
  | i => simp [toSD, OK, hasI]
  | j => simp [toSD, OK, hasI, hasDiv]
  | add a b iha ihb =>
    simp only [toSD, ok_lift2, iha, ihb, hasI, hasDiv, Bool.or_eq_false_iff]; tauto
  | mul a b iha ihb =>
    simp only [toSD, ok_lift2, iha, ihb, hasI, hasDiv, Bool.or_eq_false_iff]; tauto
  | div a b _ _ => simp [toSD, OK, hasDiv]

/-- `j · j` lowers to `SD`'s `1`. -/
example : toSD (mul j j) = .ok SD.one := rfl

/-! ## `Q` -/

/-- `Q`'s division, kept as a pair: `x ÷ y = x · recip y`. Total. -/
def _root_.Cott.Q.div (x y : Q) : Q := Q.mul x (Q.recip y)

/-- Lower into `Q`, keeping every `÷` as the pair `num ÷ den`. -/
def toQ : Expr → Except Err Q
  | int n => .ok ⟨n, 1⟩
  | i => .error (.noUnit "i" "Q")
  | j => .error (.noUnit "j" "Q")
  | add a b => lift2 Q.add (toQ a) (toQ b)
  | mul a b => lift2 Q.mul (toQ a) (toQ b)
  | div a b => lift2 Q.div (toQ a) (toQ b)

theorem toQ_add (a b : Expr) : toQ (add a b) = lift2 Q.add (toQ a) (toQ b) := rfl
theorem toQ_mul (a b : Expr) : toQ (mul a b) = lift2 Q.mul (toQ a) (toQ b) := rfl
theorem toQ_div (a b : Expr) : toQ (div a b) = lift2 Q.div (toQ a) (toQ b) := rfl

/-- `Q` accepts exactly the expressions without `i` and `j`. Division never makes it refuse. -/
theorem ok_toQ_iff (e : Expr) : OK (toQ e) ↔ e.hasI = false ∧ e.hasJ = false := by
  induction e with
  | int n => simp [toQ, OK, hasI, hasJ]
  | i => simp [toQ, OK, hasI]
  | j => simp [toQ, OK, hasI, hasJ]
  | add a b iha ihb =>
    simp only [toQ, ok_lift2, iha, ihb, hasI, hasJ, Bool.or_eq_false_iff]; tauto
  | mul a b iha ihb =>
    simp only [toQ, ok_lift2, iha, ihb, hasI, hasJ, Bool.or_eq_false_iff]; tauto
  | div a b iha ihb =>
    simp only [toQ, ok_lift2, iha, ihb, hasI, hasJ, Bool.or_eq_false_iff]; tauto

/-- `1 ÷ 0` lowers to `Q.ω`, not to a refusal. -/
example : toQ (div (int 1) (int 0)) = .ok Q.ω := rfl

end Cott.IR
