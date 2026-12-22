import Distinctions.Graph

/-!
# The foundation: two sides that cancel whichever way they are read

A distinction has two sides, `here` and `there`. A reading labels them, and the labels may depend on the
operation. The foundation is that the two sides cancel under both: `a + b = void` and `a * b = unit`, where
`a` and `b` are the *sides*. If the labels are the same values in both readings it is a `ValuePair`, a special
case.
-/

namespace Distinctions
variable {V : Type*}

/-- The two sides of a distinction. Which is called `here` is a choice of where to stand. -/
inductive Side
  | here
  | there
  deriving DecidableEq

/-- The other side. -/
def Side.across : Side → Side
  | .here => .there
  | .there => .here

/-- **The foundation.** The two sides cancel, whichever way they are read. -/
def Foundation (A : Reading V) (l : Op → Side → V) : Prop :=
  ∀ o, A.join o (l o .here) (l o .there) = A.neutral o

/-- An operation sees the distinction if it labels the sides differently. -/
def Sees (l : Op → Side → V) (o : Op) : Prop := l o .here ≠ l o .there

namespace Foundation
variable {A : Reading V} {l : Op → Side → V}

/-- The foundation does not depend on which operation is called `split`. -/
theorem swap (h : Foundation A l) : Foundation A.swap (fun o => l o.other) := fun o => h o.other

/-- Nor on which side one stands. -/
theorem across (h : Foundation A l) : Foundation A (fun o s => l o s.across) := fun o => by
  simpa only [Side.across, A.join_comm o (l o .there)] using h o

/-- An operation that sees the distinction labels neither side with its neutral. -/
theorem ne_neutral (h : Foundation A l) {o : Op} (hs : Sees l o) (s : Side) : l o s ≠ A.neutral o := by
  intro e
  have := h o
  cases s
  · rw [e, A.neutral_join] at this
    exact hs (e.trans this.symm)
  · rw [e, A.join_neutral] at this
    exact hs (this.trans e.symm)

/-- The four opening rules. The first two are the foundation, with each pair labelled in its own reading. -/
theorem four_rules (h : Foundation A l) :
    A.join .split (l .split .here) (l .split .there) = A.void ∧
    A.join .polarize (l .polarize .here) (l .polarize .there) = A.unit ∧
    A.join .split A.void A.unit = A.unit ∧ A.join .polarize A.void A.unit = A.void :=
  ⟨h _, h _, A.neutral_join _ _, A.join_neutral _ _⟩

end Foundation

/-! ## The special case of one pair of values -/

/-- Two distinct values that cancel under both operations. -/
structure ValuePair (A : Reading V) (a b : V) : Prop where
  distinct : a ≠ b
  cancel : ∀ o, A.join o a b = A.neutral o

/-- Labels that do not depend on the operation. -/
def sameLabels (a b : V) : Op → Side → V
  | _, .here => a
  | _, .there => b

/-- A value pair is exactly a foundation whose labels are the same in both readings, and seen. -/
theorem valuePair_iff {A : Reading V} {a b : V} :
    ValuePair A a b ↔ Foundation A (sameLabels a b) ∧ ∀ o, Sees (sameLabels a b) o :=
  ⟨fun h => ⟨h.cancel, fun _ => h.distinct⟩, fun h => ⟨h.2 .split, h.1⟩⟩

namespace ValuePair
variable {A : Reading V} {a b : V}

theorem symm (h : ValuePair A a b) : ValuePair A b a :=
  ⟨h.distinct.symm, fun o => by rw [A.join_comm, h.cancel]⟩

/-- Neither value is void or unit. So `{-1, 1}` is not a value pair where its `1` is the unit. -/
theorem ne_neutral (h : ValuePair A a b) (o : Op) : a ≠ A.neutral o :=
  (valuePair_iff.mp h).1.ne_neutral ((valuePair_iff.mp h).2 o) .here

end ValuePair

/-! ## Openings and rounds -/

/-- Any value opens, either way, into itself and that way's neutral. -/
def neutralOpening (A : Reading V) (o : Op) (x : V) : Labelled V :=
  .part o x (.leaf (A.neutral o)) (.leaf x)

theorem neutralOpening_consistent (A : Reading V) (o : Op) (x : V) :
    (neutralOpening A o x).Consistent A := ⟨A.neutral_join o x, trivial, trivial⟩

/-- **The first distinction that can be seen.** The neutral opening of `x` shows two different values
unless `x` is that way's neutral. There, and only there, a perspective sees nothing happen, and the
foundation supplies the opening that can show. -/
theorem neutralOpening_visible_iff (A : Reading V) (o : Op) (x : V) :
    (neutralOpening A o x).leaves.Nodup ↔ x ≠ A.neutral o := by
  simp [neutralOpening, Labelled.leaves, eq_comm]

/-- `n` rounds of recursing `split` from void: `void → {a, b}`, `b → {void, b}`, and that void again. -/
def rounds (A : Reading V) (a b : V) : ℕ → Labelled V
  | 0 => .leaf A.void
  | n + 1 => .part .split A.void (.leaf a) (.part .split b (rounds A a b n) (.leaf b))

@[simp] theorem rounds_value (A : Reading V) (a b : V) (n : ℕ) : (rounds A a b n).value = A.void := by
  cases n <;> rfl

/-- However many rounds, the whole is still void. Only the `split` labels are used. -/
theorem rounds_consistent {A : Reading V} {l : Op → Side → V} (h : Foundation A l) (n : ℕ) :
    (rounds A (l .split .here) (l .split .there) n).Consistent A := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨h .split, trivial, ?_, ih, trivial⟩
    rw [rounds_value]
    exact A.neutral_join _ _

/-- **A number counts rounds**, if `split` sees the distinction. After `n` rounds there are `n` copies of each
label, each at its own position in the graph; `n` is what is left when the positions are forgotten. -/
theorem rounds_count [DecidableEq V] {A : Reading V} {l : Op → Side → V} (h : Foundation A l)
    (hs : Sees l .split) (n : ℕ) (s : Side) :
    (rounds A (l .split .here) (l .split .there) n).leaves.count (l .split s) = n := by
  have h0 : ∀ s, A.void ≠ l .split s := fun s => (h.ne_neutral hs s).symm
  have hs' : l .split .here ≠ l .split .there := hs
  induction n with
  | zero => simp [rounds, Labelled.leaves, h0]
  | succ n ih => cases s <;> simp_all [rounds, Labelled.leaves, hs'.symm]

end Distinctions
