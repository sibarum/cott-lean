import Distinctions.Models
import Mathlib.Data.Sym.Sym2

/-!
# Graphs with shared nodes, and the foundation as a shape

In `Graph` every node has one parent. Here an opening relates a node to an unordered pair of nodes, so two
nodes can open into the *same* pair, and a node can lie inside its own opening. The foundation is then a
graph, `foundationNet`: two nodes that share both of their openings.
-/

namespace Distinctions

/-- A graph of partitions with shared nodes. `opens x p`: the node `x` is partitioned into the pair `p`. -/
structure Net (N : Type*) where
  opens : N → Sym2 N → Prop
  /-- The two sides of a partition are two nodes. -/
  distinct : ∀ x p, opens x p → ¬ p.IsDiag

/-- `join` on an unordered pair. -/
def Reading.joinPair {V : Type*} (A : Reading V) (o : Op) : Sym2 V → V :=
  Sym2.lift ⟨A.join o, A.join_comm o⟩

@[simp] theorem Reading.joinPair_mk {V : Type*} (A : Reading V) (o : Op) (x y : V) :
    A.joinPair o s(x, y) = A.join o x y := rfl

/-- A perspective: a value on every node and an operation on every opening. -/
structure Perspective {N V : Type*} (G : Net N) (A : Reading V) where
  val : N → V
  way : N → Sym2 N → Op
  /-- Each opening joins back to the value of its node. -/
  joins : ∀ x p, G.opens x p → A.joinPair (way x p) (p.map val) = val x
  /-- Two openings of one node are opposite. -/
  opposite : ∀ x p q, G.opens x p → G.opens x q → p ≠ q → way x q = (way x p).other

theorem Op.eq_other_of_ne {o o' : Op} (h : o ≠ o') : o' = o.other := by
  cases o <;> cases o' <;> simp_all [Op.other]

namespace Perspective
variable {N V : Type*} {G : Net N} {A : Reading V}

/-- **Sharing a pair links two nodes.** If two nodes open into the same pair and a perspective tells them
apart, it reads the two openings opposite ways. -/
theorem way_of_shared (P : Perspective G A) {x y : N} {p : Sym2 N} (hx : G.opens x p)
    (hy : G.opens y p) (hne : P.val x ≠ P.val y) : P.way y p = (P.way x p).other := by
  apply Op.eq_other_of_ne
  intro h
  apply hne
  rw [← P.joins x p hx, ← P.joins y p hy, h]

/-- **Three nodes that open into one pair: each perspective collapses two of them.** Which two can differ from
one perspective to the next, so this limits a perspective and not the graph (`Meaningful.lean`). -/
theorem collapse_of_three (P : Perspective G A) {x y z : N} {p : Sym2 N} (hx : G.opens x p)
    (hy : G.opens y p) (hz : G.opens z p) :
    P.val x = P.val y ∨ P.val x = P.val z ∨ P.val y = P.val z := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := P.way_of_shared hx hy h1
  have e2 := P.way_of_shared hx hz h2
  have e3 := P.way_of_shared hy hz h3
  exact Op.other_ne (P.way y p) (e3.symm.trans (e2.trans e1.symm))

end Perspective

/-! ## The foundation -/

/-- The four nodes. The names are for reading only: see `foundationNet_symm`. -/
inductive Node
  | void
  | unit
  | a
  | b
  deriving DecidableEq

/-- Void and unit each open into `{a, b}` and into `{void, unit}`. -/
def foundationNet : Net Node where
  opens x p := (x = .void ∨ x = .unit) ∧ (p = s(.a, .b) ∨ p = s(.void, .unit))
  distinct := by rintro x p ⟨-, rfl | rfl⟩ <;> simp

/-- Exchange void with unit. -/
def Node.flip : Node → Node
  | .void => .unit
  | .unit => .void
  | x => x

/-- Exchange `a` with `b`. -/
def Node.turn : Node → Node
  | .a => .b
  | .b => .a
  | x => x

/-- **The shape does not say which node is void**, nor which side is `a`. -/
theorem foundationNet_symm (x : Node) (p : Sym2 Node) (h : foundationNet.opens x p) :
    foundationNet.opens x.flip (p.map Node.flip) ∧ foundationNet.opens x.turn (p.map Node.turn) := by
  obtain ⟨rfl | rfl, rfl | rfl⟩ := h <;> simp [foundationNet, Node.flip, Node.turn, Sym2.eq_swap]

private theorem opens_iff (x : Node) (p : Sym2 Node) : foundationNet.opens x p ↔
    (x = .void ∨ x = .unit) ∧ (p = s(.a, .b) ∨ p = s(.void, .unit)) := Iff.rfl

/-- The operation names on the foundation: void splits into `{a, b}`, and the rest follow. -/
def foundationWay (x : Node) (p : Sym2 Node) : Op :=
  if x = .void then (if p = s(.a, .b) then .split else .polarize)
  else (if p = s(.a, .b) then .polarize else .split)

/-- Four values that satisfy the four rules give a perspective on the foundation's shape. -/
def foundationPerspective {V : Type*} (A : Reading V) (v u a b : V) (h1 : A.join .split a b = v)
    (h2 : A.join .polarize a b = u) (h3 : A.join .split v u = u) (h4 : A.join .polarize v u = v) :
    Perspective foundationNet A where
  val
    | .void => v
    | .unit => u
    | .a => a
    | .b => b
  way := foundationWay
  joins := by
    rintro x p ⟨rfl | rfl, rfl | rfl⟩ <;> simp [foundationWay, h1, h2, h3, h4]
  opposite := by
    rintro x p q ⟨rfl | rfl, rfl | rfl⟩ ⟨-, rfl | rfl⟩ <;> simp [foundationWay, Op.other]

/-- A value pair is a perspective on the foundation's shape. -/
def ValuePair.perspective {V : Type*} {A : Reading V} {a b : V} (h : ValuePair A a b) :
    Perspective foundationNet A :=
  foundationPerspective A A.void A.unit a b (h.cancel _) (h.cancel _) (A.neutral_join _ _)
    (A.join_neutral _ _)

/-- Either operation can be undone. -/
def Cancellative {V : Type*} (A : Reading V) : Prop :=
  ∀ o x y z, A.join o x z = A.join o y z → x = y

/-- **The shape forces a value pair**, when either operation can be undone. A perspective that tells the
two shared-pair nodes apart reads them as the two neutral values, and one that tells `a` from `b` as well has
a value pair. `foundation_of_shape` in `Sides.lean` is the general form. Nothing about void, unit or cancelling was put in the graph. -/
theorem valuePair_of_shape {V : Type*} {A : Reading V} (hA : Cancellative A)
    (P : Perspective foundationNet A) (hvu : P.val .void ≠ P.val .unit) (hab : P.val .a ≠ P.val .b) :
    ∃ o : Op, P.val .void = A.neutral o ∧ P.val .unit = A.neutral o.other ∧
      ValuePair A (P.val .a) (P.val .b) := by
  have va : foundationNet.opens .void s(.a, .b) := by simp [opens_iff]
  have ua : foundationNet.opens .unit s(.a, .b) := by simp [opens_iff]
  have vv : foundationNet.opens .void s(.void, .unit) := by simp [opens_iff]
  have uv : foundationNet.opens .unit s(.void, .unit) := by simp [opens_iff]
  have hne : (s(.a, .b) : Sym2 Node) ≠ s(.void, .unit) := by decide
  have w1 := P.way_of_shared va ua hvu
  have w2 := P.opposite _ _ _ va vv hne
  have w3 := P.opposite _ _ _ ua uv hne
  have j1 := P.joins _ _ va
  have j2 := P.joins _ _ ua
  have j3 := P.joins _ _ vv
  have j4 := P.joins _ _ uv
  generalize P.way .void s(.a, .b) = o at *
  rw [w1] at j2 w3
  rw [w2] at j3
  rw [w3, Op.other_other] at j4
  simp only [Sym2.map_mk, Reading.joinPair_mk] at j1 j2 j3 j4
  have hv : P.val .void = A.neutral o := hA o _ _ _ (j4.trans (A.neutral_join o _).symm)
  have hu : P.val .unit = A.neutral o.other := by
    rw [A.join_comm] at j3
    exact hA o.other _ _ _ (j3.trans (A.neutral_join o.other _).symm)
  refine ⟨o, hv, hu, hab, fun o' => ?_⟩
  by_cases h : o = o'
  · subst h; exact j1.trans hv
  · rw [Op.eq_other_of_ne h]; exact j2.trans hu

/-! ## In the models -/

theorem clock_cancellative : Cancellative clock := by
  intro o; cases o <;> decide

/-- **In ordinary arithmetic the shape is looser.** Any `a` gives a perspective on it, with void `0`, the pair
`{a, -a}` and unit read as `-(a * a)`, because `0 * u = 0` for every `u`. -/
def ringPerspective {R : Type*} [CommRing R] (a : R) : Perspective foundationNet (ring R) :=
  foundationPerspective (ring R) 0 (-(a * a)) a (-a) (by simp [ring]) (by simp [ring])
    (by simp [ring]) (by simp [ring])

/-- `{2, -2}` shows all four nodes as different integers, with `-4` where unit would be. -/
theorem int_two_injective : Function.Injective (ringPerspective (2 : ℤ)).val := by
  intro x y h
  cases x <;> cases y <;> first | rfl | (exfalso; revert h; decide)

/-- `{-1, 1} = 0` is a perspective on the foundation's shape, one that collapses unit with `-1`. -/
theorem int_one_collapses : (ringPerspective (1 : ℤ)).val .void = 0 ∧
    (ringPerspective (1 : ℤ)).val .unit = (ringPerspective (1 : ℤ)).val .b := by decide

/-- So ordinary integers can be undone under `+` but not under `*`: that is what loosens the shape. -/
theorem int_not_cancellative : ¬ Cancellative (ring ℤ) := by
  intro h
  exact absurd (h .polarize 1 2 0 (by simp [ring])) (by decide)

end Distinctions
