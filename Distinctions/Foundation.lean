import Distinctions.Graph

/-!
# The foundation: one pair that cancels whichever way it is read

`a + b = void` and `a * b = unit` are one statement, `∀ o, join o a b = neutral o`. From it alone:
the four opening rules, that `a` and `b` are neither neutral, and the recursion of `split` that counts.
-/

namespace Distinctions
variable {V : Type*}

/-- Two distinct values that cancel under both operations. -/
structure Foundation (A : Reading V) (a b : V) : Prop where
  distinct : a ≠ b
  cancel : ∀ o, A.join o a b = A.neutral o

namespace Foundation
variable {A : Reading V} {a b : V}

/-- The foundation does not depend on which operation is called `split`. -/
theorem swap (h : Foundation A a b) : Foundation A.swap a b :=
  ⟨h.distinct, fun o => h.cancel o.other⟩

/-- Nor on which side is called `a`. -/
theorem symm (h : Foundation A a b) : Foundation A b a :=
  ⟨h.distinct.symm, fun o => by rw [A.join_comm, h.cancel]⟩

/-- Neither side is void or unit. So `{-1, 1}` is not a foundation pair in a perspective where its `1`
is the unit: the side opposite `-1` and the unit need different names. -/
theorem ne_neutral (h : Foundation A a b) (o : Op) : a ≠ A.neutral o := by
  intro ha
  apply h.distinct
  have := h.cancel o
  rw [ha, A.neutral_join] at this
  rw [ha, this]

/-- The four rules: `split(void) = polarize(unit) = {a, b}` and `split(unit) = polarize(void) =
{void, unit}`. The second pair of rules needs only the neutral values. -/
theorem four_rules (h : Foundation A a b) :
    A.join .split a b = A.void ∧ A.join .polarize a b = A.unit ∧
    A.join .split A.void A.unit = A.unit ∧ A.join .polarize A.void A.unit = A.void :=
  ⟨h.cancel _, h.cancel _, A.neutral_join _ _, A.join_neutral _ _⟩

end Foundation

/-- Any value opens, either way, into itself and that way's neutral. -/
def neutralOpening (A : Reading V) (o : Op) (x : V) : Labelled V :=
  .part o x (.leaf (A.neutral o)) (.leaf x)

theorem neutralOpening_consistent (A : Reading V) (o : Op) (x : V) :
    (neutralOpening A o x).Consistent A := ⟨A.neutral_join o x, trivial, trivial⟩

/-- **The first distinction that can be seen.** The neutral opening of `x` shows two different values
unless `x` is that way's neutral. There, and only there, a perspective sees nothing happen, and the
foundation supplies the opening that shows (`Foundation.cancel`, `Foundation.distinct`). -/
theorem neutralOpening_visible_iff (A : Reading V) (o : Op) (x : V) :
    (neutralOpening A o x).leaves.Nodup ↔ x ≠ A.neutral o := by
  simp [neutralOpening, Labelled.leaves, eq_comm]

/-- `n` rounds of recursing `split` from void: `void → {a, b}`, `b → {void, b}`, and that void again. -/
def rounds (A : Reading V) (a b : V) : ℕ → Labelled V
  | 0 => .leaf A.void
  | n + 1 => .part .split A.void (.leaf a) (.part .split b (rounds A a b n) (.leaf b))

@[simp] theorem rounds_value (A : Reading V) (a b : V) (n : ℕ) : (rounds A a b n).value = A.void := by
  cases n <;> rfl

/-- However many rounds, the whole is still void. -/
theorem rounds_consistent {A : Reading V} {a b : V} (h : Foundation A a b) (n : ℕ) :
    (rounds A a b n).Consistent A := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨h.cancel .split, trivial, ?_, ih, trivial⟩
    rw [rounds_value]
    exact A.neutral_join _ _

/-- **A number counts rounds.** After `n` rounds there are `n` copies of `a` and `n` of `b`, each at its
own position in the graph; `n` is what is left when the positions are forgotten. -/
theorem rounds_count [DecidableEq V] {A : Reading V} {a b : V} (h : Foundation A a b) (n : ℕ) :
    (rounds A a b n).leaves.count a = n ∧ (rounds A a b n).leaves.count b = n := by
  have ha : A.void ≠ a := (h.ne_neutral .split).symm
  have hb : A.void ≠ b := (h.symm.ne_neutral .split).symm
  induction n with
  | zero => simp [rounds, Labelled.leaves, ha, hb]
  | succ n ih =>
    simp [rounds, Labelled.leaves, ih, h.distinct, h.distinct.symm]

end Distinctions
