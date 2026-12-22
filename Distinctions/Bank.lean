import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# The bank: what one account sees, cannot see, and can be sure of

A transaction moves money and makes none, so its entries over all accounts add to nothing. An account sees
its own entry. That entry fixes the total of everyone else's, as its negative, and nothing more.
-/

namespace Distinctions.Bank
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- What a transaction does to each account. Money is only moved. -/
structure Entries (I : Type*) [Fintype I] where
  entry : I → ℤ
  closed : ∑ i, entry i = 0

/-- `m` goes from `x` to `y`. -/
def transfer (x y : I) (m : ℤ) : Entries I where
  entry i := (if i = y then m else 0) - (if i = x then m else 0)
  closed := by simp [Finset.sum_sub_distrib]

/-- What everyone but `x` gains, together. -/
def Entries.rest (e : Entries I) (x : I) : ℤ := ∑ i ∈ Finset.univ.erase x, e.entry i

/-- `x` knows a fact if any two transactions that look the same from `x` agree on it. -/
def Knows {α : Type*} (x : I) (f : Entries I → α) : Prop :=
  ∀ e e' : Entries I, e.entry x = e'.entry x → f e = f e'

/-- **What landed here left somewhere else**: the rest is the negative of what `x` sees. -/
theorem rest_eq_neg (e : Entries I) (x : I) : e.rest x = -e.entry x := by
  have h := Finset.add_sum_erase Finset.univ e.entry (Finset.mem_univ x)
  rw [e.closed] at h
  unfold Entries.rest
  linarith

/-- So `x` knows the total of the hidden side, without seeing any of it. -/
theorem knows_rest (x : I) : Knows x (fun e => e.rest x) := by
  intro e e' h
  simp only [rest_eq_neg, h]

omit [DecidableEq I] in
/-- **The amount is certain and the account is not.** With a third account, `x` does not know what any
one other account's entry is. -/
theorem not_knows_other {x y z : I} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ Knows x (fun e => e.entry y) := by
  classical
  intro h
  have := h (transfer z y 1) (transfer z y 0) (by simp [transfer, hxy, hxz])
  simp [transfer, hyz] at this

/-- Being paid `m` looks the same whoever paid. -/
theorem payer_hidden {x y z : I} (hxy : x ≠ y) (hxz : x ≠ z) (m : ℤ) :
    (transfer y x m).entry x = (transfer z x m).entry x := by
  simp [transfer, hxy, hxz]

/-- One transaction, two sides: `m` here is `-m` there. -/
theorem two_sides {x y : I} (h : x ≠ y) (m : ℤ) :
    (transfer x y m).entry y = m ∧ (transfer x y m).entry x = -m := by
  simp [transfer, h, h.symm]

/-- **"Negative" depends on the side.** Paying `m` one way and `-m` the other way are the same event. -/
theorem transfer_reverse (x y : I) (m : ℤ) : transfer x y m = transfer y x (-m) := by
  simp only [transfer, Entries.mk.injEq]
  funext i
  split_ifs <;> simp

end Distinctions.Bank
