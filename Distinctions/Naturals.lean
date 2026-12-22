import Distinctions.Foundation
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Ring

/-!
# Natural numbers as bare graphs

A number is a graph: void, or one more round of `split` with a number at its inner void. There are no labels and
no `ℕ` in the definitions. Adding continues one number's rounds where the other's stop. Multiplying puts a
copy of one number in place of each round of the other. The Peano axioms and the laws of arithmetic follow.

What is borrowed is that a `Graph` is finitely built, which is where induction comes from.
-/

namespace Distinctions

/-- One round: void opens into two sides, and the far side opens into a void (where `g` goes) and itself. -/
def Graph.round (g : Graph) : Graph := .part .leaf (.part g .leaf)

/-- The graphs made of rounds. -/
inductive Graph.IsCount : Graph → Prop
  | void : IsCount .leaf
  | round {g : Graph} : IsCount g → IsCount g.round

/-- Put `h` at the innermost void of a run of rounds. -/
def Graph.graft (h : Graph) : Graph → Graph
  | .part l (.part g r) => .part l (.part (Graph.graft h g) r)
  | .leaf => h
  | g => g

/-- Put a copy of `m` in place of each round. -/
def Graph.copies (m : Graph) : Graph → Graph
  | .part _ (.part g _) => Graph.graft (Graph.copies m g) m
  | g => g

theorem Graph.IsCount.graft {g h : Graph} (hg : g.IsCount) (hh : h.IsCount) : (Graph.graft h g).IsCount := by
  induction hg with
  | void => exact hh
  | round _ ih => exact ih.round

theorem Graph.IsCount.copies {g m : Graph} (hg : g.IsCount) (hm : m.IsCount) :
    (Graph.copies m g).IsCount := by
  induction hg with
  | void => exact .void
  | round _ ih => exact hm.graft ih

/-- The numbered rounds of `Foundation.lean` are these graphs, once their labels are forgotten. -/
theorem rounds_isCount {V : Type*} (A : Reading V) (a b : V) (n : ℕ) :
    (rounds A a b n).forget.IsCount := by
  induction n with
  | zero => exact .void
  | succ n ih => exact ih.round

/-- A natural number: a graph made of rounds. -/
def Count : Type := {g : Graph // g.IsCount}

namespace Count

instance : Zero Count := ⟨⟨.leaf, .void⟩⟩

/-- One more round. -/
def succ (a : Count) : Count := ⟨a.1.round, a.2.round⟩

instance : One Count := ⟨succ 0⟩
instance : Add Count := ⟨fun a b => ⟨Graph.graft b.1 a.1, a.2.graft b.2⟩⟩
instance : Mul Count := ⟨fun a b => ⟨Graph.copies b.1 a.1, a.2.copies b.2⟩⟩

/-! ## The Peano axioms -/

theorem succ_ne_zero (a : Count) : succ a ≠ 0 := fun h => by
  have := congrArg Subtype.val h
  exact Graph.noConfusion this

theorem succ_injective : Function.Injective succ := fun a b h => by
  have h1 : a.1.round = b.1.round := congrArg Subtype.val h
  simp only [Graph.round, Graph.part.injEq, and_true, true_and] at h1
  exact Subtype.ext h1

@[elab_as_elim]
theorem ind {P : Count → Prop} (zero : P 0) (succ : ∀ a, P a → P (succ a)) (a : Count) : P a := by
  obtain ⟨g, hg⟩ := a
  induction hg with
  | void => exact zero
  | round h ih => exact succ ⟨_, h⟩ ih

theorem zero_add' (b : Count) : 0 + b = b := rfl
theorem succ_add' (a b : Count) : succ a + b = succ (a + b) := rfl
theorem zero_mul' (b : Count) : 0 * b = 0 := rfl
theorem succ_mul' (a b : Count) : succ a * b = b + a * b := rfl

/-! ## The laws of arithmetic -/

theorem add_zero' (a : Count) : a + 0 = a := by
  induction a using ind with
  | zero => rfl
  | succ a ih => rw [succ_add', ih]

theorem add_succ' (a b : Count) : a + succ b = succ (a + b) := by
  induction a using ind with
  | zero => rfl
  | succ a ih => rw [succ_add', ih, succ_add']

theorem add_comm' (a b : Count) : a + b = b + a := by
  induction a using ind with
  | zero => rw [zero_add', add_zero']
  | succ a ih => rw [succ_add', ih, add_succ']

theorem add_assoc' (a b c : Count) : a + b + c = a + (b + c) := by
  induction a using ind with
  | zero => rfl
  | succ a ih => rw [succ_add', succ_add', ih, succ_add']

/-- **Distributivity is a theorem here**: copying `c` for each round of `a` and then of `b` is copying it for
each round of `a + b`. -/
theorem add_mul' (a b c : Count) : (a + b) * c = a * c + b * c := by
  induction a using ind with
  | zero => rfl
  | succ a ih => rw [succ_add', succ_mul', ih, succ_mul', add_assoc']

theorem mul_zero' (a : Count) : a * 0 = 0 := by
  induction a using ind with
  | zero => rfl
  | succ a ih => rw [succ_mul', ih, zero_add']

theorem mul_succ' (a b : Count) : a * succ b = a + a * b := by
  induction a using ind with
  | zero => rfl
  | succ a ih => rw [succ_mul', ih, succ_mul', succ_add', succ_add', ← add_assoc', ← add_assoc', add_comm' b a]

theorem mul_comm' (a b : Count) : a * b = b * a := by
  induction a using ind with
  | zero => rw [zero_mul', mul_zero']
  | succ a ih => rw [succ_mul', ih, mul_succ']

theorem mul_assoc' (a b c : Count) : a * b * c = a * (b * c) := by
  induction a using ind with
  | zero => rfl
  | succ a ih => rw [succ_mul', add_mul', ih, succ_mul']

theorem one_mul' (a : Count) : 1 * a = a := add_zero' a

instance : CommSemiring Count where
  add_assoc := add_assoc'
  zero_add := zero_add'
  add_zero := add_zero'
  add_comm := add_comm'
  nsmul := nsmulRec
  left_distrib a b c := by rw [mul_comm', add_mul', mul_comm' b, mul_comm' c]
  right_distrib := add_mul'
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one a := by rw [mul_comm', one_mul']
  mul_comm := mul_comm'

theorem succ_eq (a : Count) : succ a = 1 + a := rfl

theorem add_left_cancel' {a b c : Count} (h : a + b = a + c) : b = c := by
  induction a using ind with
  | zero => exact h
  | succ a ih => exact ih (succ_injective h)

/-- Of two numbers, one continues the other. -/
theorem total (a b : Count) : (∃ r, a = b + r) ∨ ∃ r, b = a + r := by
  induction a using ind with
  | zero => exact .inr ⟨b, rfl⟩
  | succ a ih =>
    rcases ih with ⟨r, h⟩ | ⟨r, h⟩
    · exact .inl ⟨succ r, by rw [h, add_succ']⟩
    · induction r using ind with
      | zero => exact .inl ⟨1, by rw [h, succ_eq]; ring⟩
      | succ r _ => exact .inr ⟨r, by rw [h, add_succ', succ_add']⟩

theorem eq_zero_or_of_mul {a b : Count} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  induction a using ind with
  | zero => exact .inl rfl
  | succ a _ =>
    induction b using ind with
    | zero => exact .inr rfl
    | succ b _ => exact absurd (show succ (b + a * succ b) = 0 from h) (succ_ne_zero _)

/-! ## Is this multiplication forced? -/

/-- **Distributivity and copying are the same thing.** Any operation on numbers that distributes over adding,
and for which one round changes nothing, is copying. -/
theorem eq_mul_of_distrib (f : Count → Count → Count) (hd : ∀ a b c, f (a + b) c = f a c + f b c)
    (h1 : ∀ c, f 1 c = c) (a c : Count) : f a c = a * c := by
  induction a using ind with
  | zero =>
    have h := hd 0 0 c
    have h' : f 0 c + 0 = f 0 c + f 0 c := by rw [add_zero, ← h, add_zero]
    rw [zero_mul]
    exact (add_left_cancel' h').symm
  | succ a ih => rw [succ_eq, hd, h1, ih]; ring

noncomputable section
open Classical in
/-- Exchange void with one round, and leave every other number alone. -/
def flip (a : Count) : Count := if a = 0 then 1 else if a = 1 then 0 else a

theorem one_ne_zero' : (1 : Count) ≠ 0 := succ_ne_zero 0

theorem flip_flip (a : Count) : flip (flip a) = a := by
  by_cases h0 : a = 0
  · simp [flip, h0, one_ne_zero']
  · by_cases h1 : a = 1
    · simp [flip, h1, one_ne_zero']
    · simp [flip, h0, h1]

theorem flip_of_ne {a : Count} (h0 : a ≠ 0) (h1 : a ≠ 1) : flip a = a := by simp [flip, h0, h1]

/-- Ordinary adding, with a `polarize` that is adding seen through `flip`. -/
def twisted : Reading Count where
  join
    | .split => fun a b => a + b
    | .polarize => fun a b => flip (flip a + flip b)
  neutral
    | .split => 0
    | .polarize => 1
  join_comm o a b := by cases o <;> simp [add_comm]
  neutral_join o a := by
    cases o
    · exact zero_add a
    · have : flip 1 = 0 := by simp [flip, one_ne_zero']
      simp [this, flip_flip]

/-- **Copying is a choice.** Counting by `split` leaves `polarize` open: `twisted` has the same numbers, the
same adding, the same void and unit, and does not distribute. -/
theorem twisted_not_distrib : ¬ ∀ a b c, twisted.join .polarize (a + b) c =
    twisted.join .polarize a c + twisted.join .polarize b c := by
  intro h
  have e := eq_mul_of_distrib (twisted.join .polarize) h (twisted.neutral_join .polarize)
    (succ 1) (succ (succ 1))
  have n2 : succ 1 ≠ 1 := fun h => succ_ne_zero 0 (succ_injective h)
  have n3 : succ (succ 1) ≠ 1 := fun h => succ_ne_zero 1 (succ_injective h)
  have n5 : succ 1 + succ (succ 1) ≠ 1 := fun h => succ_ne_zero _ (succ_injective h)
  have n0 : succ 1 + succ (succ 1) ≠ 0 := succ_ne_zero (1 + succ (succ 1))
  have e' : flip (flip (succ 1) + flip (succ (succ 1))) = succ 1 * succ (succ 1) := e
  rw [flip_of_ne (succ_ne_zero _) n2, flip_of_ne (succ_ne_zero _) n3, flip_of_ne n0 n5] at e'
  -- five rounds against six
  change succ (succ (succ (succ (succ 0)))) = succ (succ (succ (succ (succ (succ 0))))) at e'
  exact succ_ne_zero 0 (succ_injective (succ_injective (succ_injective (succ_injective
    (succ_injective e'))))).symm

end

/-! ## Compared with `ℕ`, after the fact -/

/-- These are the natural numbers. Nothing above uses this. -/
theorem natCast_bijective : Function.Bijective (Nat.cast : ℕ → Count) := by
  have hs : ∀ n : ℕ, ((n + 1 : ℕ) : Count) = succ n := fun n => by
    rw [Nat.cast_succ, succ_eq, add_comm]
  constructor
  · intro m
    induction m with
    | zero =>
      intro n h
      cases n with
      | zero => rfl
      | succ n => rw [hs, Nat.cast_zero] at h; exact absurd h.symm (succ_ne_zero _)
    | succ m ih =>
      intro n h
      cases n with
      | zero => rw [hs, Nat.cast_zero] at h; exact absurd h (succ_ne_zero _)
      | succ n => rw [hs, hs] at h; rw [ih (succ_injective h)]
  · intro a
    induction a using ind with
    | zero => exact ⟨0, Nat.cast_zero⟩
    | succ a ih => obtain ⟨n, rfl⟩ := ih; exact ⟨n + 1, hs n⟩

instance : CharZero Count := ⟨natCast_bijective.1⟩

end Count

end Distinctions
