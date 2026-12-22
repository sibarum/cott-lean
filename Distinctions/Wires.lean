import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Graphs of `+`, `*` and branch

A line joins exactly two places. To use a value twice, the graph has a `branch`: a node whose three legs carry the
same value. So nothing is copied and nothing is shared out of sight. A graph is a constraint on the values at its
ends, and `back` reads it the other way round.

What the `*` node does is left open: it is an arbitrary `m`, and the question is what forces it to be
multiplication. This is close to what is known as graphical linear algebra.
-/

namespace Distinctions

/-- The lines at one end of a graph. -/
inductive Ends
  | none
  | line
  | both (s t : Ends)

/-- A value on every line. -/
@[reducible] def Ends.Val (K : Type*) : Ends → Type _
  | .none => PUnit
  | .line => K
  | .both s t => s.Val K × t.Val K

open Ends in
/-- Graphs from one set of ends to another. -/
inductive Wiring : Ends → Ends → Type
  /-- `a + b = x`. -/
  | plus : Wiring (both line line) line
  /-- The `*` node. -/
  | times : Wiring (both line line) line
  /-- `a = b = x`. -/
  | branch : Wiring line (both line line)
  /-- A line that stops: any value will do. -/
  | drop : Wiring line none
  | void : Wiring none line
  | unit : Wiring none line
  /-- One after another, joined end to end. -/
  | seq {s t u : Ends} : Wiring s t → Wiring t u → Wiring s u
  /-- Side by side. -/
  | beside {s t s' t' : Ends} : Wiring s t → Wiring s' t' → Wiring (both s s') (both t t')
  /-- The same graph read from the other end. -/
  | back {s t : Ends} : Wiring s t → Wiring t s
  /-- Lines that go straight on or change places. -/
  | straight (s : Ends) : Wiring s s
  | swap (s t : Ends) : Wiring (both s t) (both t s)
  | regroup (s t u : Ends) : Wiring (both (both s t) u) (both s (both t u))
  | pad (s : Ends) : Wiring s (both s none)

namespace Wiring

variable {K : Type*}

/-- The values a graph allows at its two ends, if its `*` node does `m`. -/
def Allows [CommRing K] (m : K → K → K) : {s t : Ends} → Wiring s t → s.Val K → t.Val K → Prop
  | _, _, plus => fun x y => x.1 + x.2 = y
  | _, _, times => fun x y => m x.1 x.2 = y
  | _, _, branch => fun x y => y.1 = x ∧ y.2 = x
  | _, _, drop => fun _ _ => True
  | _, _, void => fun _ y => y = 0
  | _, _, unit => fun _ y => y = 1
  | _, _, seq f g => fun x z => ∃ y, f.Allows m x y ∧ g.Allows m y z
  | _, _, beside f g => fun x y => f.Allows m x.1 y.1 ∧ g.Allows m x.2 y.2
  | _, _, back f => fun x y => f.Allows m y x
  | _, _, straight _ => fun x y => y = x
  | _, _, swap _ _ => fun x y => y = (x.2, x.1)
  | _, _, regroup _ _ _ => fun x y => y = (x.1.1, x.1.2, x.2)
  | _, _, pad _ => fun x y => y.1 = x

/-- Only `+`, branch, void and lines: no `*` node and no unit. -/
def Plain : {s t : Ends} → Wiring s t → Prop
  | _, _, times => False
  | _, _, unit => False
  | _, _, seq f g => f.Plain ∧ g.Plain
  | _, _, beside f g => f.Plain ∧ g.Plain
  | _, _, back f => f.Plain
  | _, _, _ => True

section Ring

variable [CommRing K] (m : K → K → K)

/-! ## Numbers are graphs of `+` and branch -/

/-- `n` times: branch once per round and add up. -/
def count : ℕ → Wiring .line .line
  | 0 => drop.seq void
  | n + 1 => (branch.seq ((count n).beside (straight _))).seq plus

theorem count_plain (n : ℕ) : (count n).Plain := by
  induction n with
  | zero => simp [count, Plain]
  | succ n ih => simp [count, Plain, ih]

theorem count_allows (n : ℕ) (x y : K) : (count n).Allows m x y ↔ y = n * x := by
  induction n generalizing x y with
  | zero => simp [count, Allows]
  | succ n ih =>
    simp only [count, Allows, ih, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨c, d, ⟨h₁, h₂⟩, h₃, h₄⟩, h₅⟩
      subst h₁ h₂ h₃ h₄ h₅
      push_cast; ring
    · rintro rfl
      exact ⟨n * x, x, ⟨x, x, ⟨rfl, rfl⟩, rfl, rfl⟩, by push_cast; ring⟩

/-- **Multiplying is joining end to end**: `a` times and then `b` times is `a * b` times. -/
theorem count_seq (a b : ℕ) (x y : K) :
    ((count a).seq (count b)).Allows m x y ↔ (count (a * b)).Allows m x y := by
  simp only [Allows, count_allows, exists_eq_left]
  push_cast
  rw [show (b : K) * (a * x) = a * b * x by ring]

/-- Swap the middle two of four lines. -/
def cross : Wiring (.both (.both .line .line) (.both .line .line)) (.both (.both .line .line) (.both .line .line)) :=
  (regroup _ _ _).seq (((straight _).beside
    (((regroup _ _ _).back.seq ((swap _ _).beside (straight _))).seq (regroup _ _ _))).seq (regroup _ _ _).back)

theorem cross_allows (a b c d : K) (y : (Ends.both (.both .line .line) (.both .line .line)).Val K) :
    cross.Allows m ((a, b), (c, d)) y ↔ y = ((a, c), (b, d)) := by
  obtain ⟨⟨e, f⟩, g, h⟩ := y
  constructor
  · simp only [cross, Allows, Prod.exists, Prod.mk.injEq]
    rintro ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, _, _, _, _, ⟨h₁, _, _, _, ⟨_, _, _, h₂, h₃, h₄⟩, h₅⟩, h₆⟩
    simp_all
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
    exact ⟨(e, g, f, h), rfl, (e, f, g, h), ⟨rfl, ((f, g), h), ⟨((g, f), h), rfl, rfl, rfl⟩, rfl⟩, rfl⟩

/-- **Order does not matter between `+` and branch**: adding and then branching is branching and then adding. -/
theorem plus_branch (a b : K) (y : K × K) :
    (plus.seq branch).Allows m (a, b) y ↔
      (((branch.beside branch).seq cross).seq (plus.beside plus)).Allows m (a, b) y := by
  obtain ⟨c, d⟩ := y
  simp only [Allows, Prod.exists]
  constructor
  · rintro ⟨_, rfl, rfl, rfl⟩
    exact ⟨a, b, a, b, ⟨a, a, b, b, ⟨⟨rfl, rfl⟩, rfl, rfl⟩, (cross_allows m _ _ _ _ _).2 rfl⟩, rfl, rfl⟩
  · rintro ⟨_, _, _, _, ⟨_, _, _, _, ⟨⟨h₁, h₂⟩, h₃, h₄⟩, h₅⟩, h₆, h₇⟩
    rw [cross_allows] at h₅
    simp_all

/-! ## Read backwards: completing -/

/-- `p` times forward, then `q` times backward. -/
def ratio (p q : ℕ) : Wiring .line .line := (count p).seq (count q).back

theorem ratio_allows (p q : ℕ) (x y : K) : (ratio p q).Allows m x y ↔ p * x = q * y := by
  simp [ratio, Allows, count_allows]

/-- What completes a line to void by `+`. -/
def negate : Wiring .line .line :=
  ((((pad _).seq ((straight _).beside (drop.back.seq branch))).seq (regroup _ _ _).back).seq
    ((plus.seq void.back).beside (straight _))).seq ((swap _ _).seq (pad _).back)

theorem negate_allows (x y : K) : negate.Allows m x y ↔ y = -x := by
  constructor
  · simp only [negate, Allows, Prod.exists, Prod.mk.injEq]
    rintro ⟨_, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, h₁, h₂, _, _, h₃, h₄⟩, h₅⟩, ⟨_, h₆, h₇⟩, h₈⟩, _, _, h₉, h₁₀⟩
    simp_all
    linear_combination h₆ - h₅.2.2 + h₅.2.1
  · rintro rfl
    exact ⟨(PUnit.unit, -x), ⟨((x, -x), -x), ⟨(x, -x, -x), ⟨(x, PUnit.unit), rfl, rfl, -x, trivial, rfl, rfl⟩, rfl⟩,
      ⟨0, add_neg_cancel x, rfl⟩, rfl⟩, (-x, PUnit.unit), rfl, rfl⟩

/-! ## What `+` and branch cannot do -/

/-- Every value multiplied by `c`. -/
def scale (c : K) : (s : Ends) → s.Val K → s.Val K
  | .none, x => x
  | .line, x => c * x
  | .both s t, x => (scale c s x.1, scale c t x.2)

/-- **Plain graphs keep proportion**: whatever values they allow, they allow all multiplied by the same number. -/
theorem plain_scale (c : K) {s t : Ends} (w : Wiring s t) (hw : w.Plain) {x : s.Val K} {y : t.Val K}
    (h : w.Allows m x y) : w.Allows m (scale c s x) (scale c t y) := by
  induction w with
  | plus => simp only [Allows, scale] at *; rw [← h]; ring
  | times => exact hw.elim
  | branch => simp only [Allows, scale] at *; rw [h.1, h.2]; exact ⟨rfl, rfl⟩
  | drop => trivial
  | void => simp only [Allows, scale] at *; rw [h, mul_zero]
  | unit => exact hw.elim
  | seq f g hf hg =>
    obtain ⟨z, h₁, h₂⟩ := h
    exact ⟨_, hf hw.1 h₁, hg hw.2 h₂⟩
  | beside f g hf hg => exact ⟨hf hw.1 h.1, hg hw.2 h.2⟩
  | back f hf => exact hf hw h
  | straight => simp only [Allows] at *; rw [h]
  | swap => simp only [Allows] at *; rw [h]; rfl
  | regroup => simp only [Allows] at *; rw [h]; rfl
  | pad => simp only [Allows, scale] at *; rw [h]

/-- **So no plain graph multiplies a value by itself**, however large it is. -/
theorem no_plain_square [CharZero K] (w : Wiring .line .line) (hw : w.Plain) :
    ¬ ∀ x y : K, w.Allows m x y ↔ y = x * x := by
  intro h
  have h₁ : w.Allows m (1 : K) (1 : K) := (h 1 1).2 (by ring)
  have h₂ : (2 * 1 : K) = 2 * 1 * (2 * 1) := (h _ _).1 (plain_scale m 2 w hw h₁)
  have h₃ : ((2 : ℕ) : K) = ((4 : ℕ) : K) := by push_cast; linear_combination h₂
  exact absurd (Nat.cast_injective h₃) (by decide)

/-- With a `*` node that multiplies, it takes a branch and one node. -/
theorem square (x y : K) : (branch.seq times).Allows (· * ·) x y ↔ y = x * x := by
  simp only [Allows, Prod.exists]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, rfl⟩; rfl
  · rintro rfl; exact ⟨x, x, ⟨rfl, rfl⟩, rfl⟩

/-! ## The `*` node against the graphs -/

/-- A line and the number `n`, both going into the `*` node. The number is `n` rounds of unit. -/
def fed (n : ℕ) : Wiring .line .line :=
  ((pad _).seq ((straight _).beside (unit.seq (count n)))).seq times

theorem fed_allows (n : ℕ) (x y : K) : (fed n).Allows m x y ↔ y = m x n := by
  simp only [fed, Allows, count_allows, Prod.exists]
  constructor
  · rintro ⟨_, _, ⟨_, _, h₁, h₂, _, h₃, h₄⟩, h₅⟩
    simp_all
  · rintro rfl
    exact ⟨x, n, ⟨x, PUnit.unit, rfl, rfl, 1, rfl, by simp⟩, rfl⟩

/-- Add, then `*`. -/
def addFirst : Wiring (.both .line (.both .line .line)) .line := ((straight _).beside plus).seq times

/-- Branch the other side, `*` twice, then add. -/
def addLast : Wiring (.both .line (.both .line .line)) .line :=
  (((branch.beside (straight _)).seq cross).seq (times.beside times)).seq plus

/-- **The linking rule**: it does not matter whether one closes by `+` or by `*` first. The second graph needs a
branch, which is what joins the two operations. -/
def Linked : Prop := ∀ x (y : K), addFirst.Allows m x y ↔ addLast.Allows m x y

theorem linked_iff : Linked m ↔ ∀ a b c, m a (b + c) = m a b + m a c := by
  have h₁ : ∀ a b c y, addFirst.Allows m (a, b, c) y ↔ y = m a (b + c) := by
    intro a b c y
    simp only [addFirst, Allows, Prod.exists]
    constructor
    · rintro ⟨_, _, ⟨rfl, rfl⟩, rfl⟩; rfl
    · rintro rfl; exact ⟨a, b + c, ⟨rfl, rfl⟩, rfl⟩
  have h₂ : ∀ a b c y, addLast.Allows m (a, b, c) y ↔ y = m a b + m a c := by
    intro a b c y
    simp only [addLast, Allows, Prod.exists]
    constructor
    · rintro ⟨_, _, ⟨_, _, _, _, ⟨_, _, _, _, ⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅, h₆⟩, h₇⟩
      rw [cross_allows] at h₄
      simp_all
    · rintro rfl
      exact ⟨_, _, ⟨a, b, a, c, ⟨a, a, b, c, ⟨⟨rfl, rfl⟩, rfl⟩, (cross_allows m _ _ _ _ _).2 rfl⟩, rfl, rfl⟩, rfl⟩
  constructor
  · intro h a b c
    exact (h₂ a b c _).1 ((h (a, b, c) _).1 ((h₁ a b c _).2 rfl))
  · rintro h ⟨a, b, c⟩ y
    rw [h₁, h₂, h]

/-- **The two kinds of multiplication are one.** If the `*` node is linked to `+` and unit changes nothing, then
feeding it a number is the same as the graph of `+` and branch for that number. -/
theorem fed_eq_count (hm : Linked m) (h1 : ∀ a, m a 1 = a) (n : ℕ) (x y : K) :
    (fed n).Allows m x y ↔ (count n).Allows m x y := by
  rw [fed_allows, count_allows]
  have hl := (linked_iff m).1 hm
  have : m x n = n * x := by
    induction n with
    | zero =>
      have := hl x 0 0
      rw [add_zero] at this
      simpa using this
    | succ n ih => rw [Nat.cast_succ, hl, ih, h1]; ring
  rw [this]

/-- **The linking rule is needed.** `a + b - 1` ignores order and grouping, and unit changes nothing, but fed the
number two it does not double. -/
theorem unlinked [CharZero K] : let m : K → K → K := fun a b => a + b - 1
    (∀ a b, m a b = m b a) ∧ (∀ a b c, m (m a b) c = m a (m b c)) ∧ (∀ a, m a 1 = a) ∧
      ¬ ∀ x y, (fed 2).Allows m x y ↔ (count 2).Allows m x y := by
  refine ⟨fun a b => by ring, fun a b c => by ring, fun a => by ring, fun h => ?_⟩
  have := (h 0 _).1 ((fed_allows _ 2 0 _).2 rfl)
  rw [count_allows] at this
  have : (1 : K) = 0 := by push_cast at this; linear_combination this
  exact one_ne_zero this

/-! ## Turns on two lines, with no `*` node -/

/-- Change places and negate one: `(x, y)` goes to `(-y, x)`. -/
def turn : Wiring (.both .line .line) (.both .line .line) := (swap _ _).seq (negate.beside (straight _))

/-- Change places and double one: `(x, y)` goes to `(2y, x)`. -/
def halfDouble : Wiring (.both .line .line) (.both .line .line) := (swap _ _).seq ((count 2).beside (straight _))

theorem turn_allows (x y : K × K) : turn.Allows m x y ↔ y = (-x.2, x.1) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp [turn, Allows, negate_allows]

theorem halfDouble_allows (x y : K × K) : halfDouble.Allows m x y ↔ y = (2 * x.2, x.1) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp [halfDouble, Allows, count_allows]

/-- **Twice a turn is minus one**, on both lines: this is `i`, built with no `*` node. -/
theorem turn_turn (x y : K × K) : (turn.seq turn).Allows m x y ↔ (negate.beside negate).Allows m x y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp [Allows, turn_allows, negate_allows]

/-- **Twice this is two**, on both lines: a square root of `2`, built with no `*` node. -/
theorem halfDouble_twice (x y : K × K) :
    (halfDouble.seq halfDouble).Allows m x y ↔ ((count 2).beside (count 2)).Allows m x y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp [Allows, halfDouble_allows, count_allows]

theorem turns_plain : turn.Plain ∧ halfDouble.Plain := by
  simp [turn, halfDouble, negate, Plain, count_plain]

end Ring

/-! ## Fractions, and the two that arithmetic leaves out -/

section Field

variable [Field K] (m : K → K → K)

/-- **`p` forward and `q` backward is the fraction `p / q`.** -/
theorem ratio_eq [CharZero K] (p : ℕ) {q : ℕ} (hq : q ≠ 0) (x y : K) : (ratio p q).Allows m x y ↔ y = p / q * x := by
  have : (q : K) ≠ 0 := Nat.cast_ne_zero.2 hq
  rw [ratio_allows, div_mul_eq_mul_div, eq_div_iff this, eq_comm, mul_comm y]

/-- `1 / 0` is a good graph: it holds one end at void and says nothing of the other. -/
theorem one_over_zero (x y : K) : (ratio 1 0).Allows m x y ↔ x = 0 := by
  simp [ratio_allows]

/-- `0 / 0` is a good graph too: it says nothing at all. -/
theorem zero_over_zero (x y : K) : (ratio 0 0).Allows m x y := by
  simp [ratio_allows]

end Field

end Wiring

end Distinctions
