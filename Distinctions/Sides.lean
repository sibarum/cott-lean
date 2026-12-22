import Distinctions.Exchange
import Distinctions.Shared

/-!
# The earlier results, for sides

What was proved for one pair of values, asked again with labels that depend on the reading.
-/

namespace Distinctions

/-! ## The integers -/

/-- The integers do have foundations, though no value pair: `-1 + 1 = 0` and `1 * 1 = 1`. -/
theorem int_foundation : Foundation (ring ℤ)
    (fun | .split, .here => -1 | .split, .there => 1 | .polarize, _ => 1) := by
  intro o; cases o <;> simp [ring]

/-- **But in the integers `polarize` never sees the distinction.** Its two labels are always equal. Seeing
it takes fractions. -/
theorem int_polarize_blind {l : Op → Side → ℤ} (h : Foundation (ring ℤ) l) : ¬ Sees l .polarize := by
  have h1 : l .polarize .here * l .polarize .there = 1 := h .polarize
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [Sees, a, b]

/-! ## `a * a = -1` -/

/-- **With sides, `a * a = -1` is gone even where multiplication distributes.** Every trade is a foundation
in ordinary arithmetic, and no label of any trade has this property. It needs the same values in both
readings (`ring_square`). -/
theorem trade_not_square (t : Exchange.Trade) (o : Op) (s : Side) :
    ¬ SquareIsMinusUnit (ring ℚ) (t.label o s) := by
  intro h
  have h1 : t.label o s * t.label o s + 1 = 0 := h
  nlinarith [mul_self_nonneg (t.label o s)]

/-! ## The shape -/

/-- A perspective whose values depend on the reading: every node has a label under each operation, and an
opening joins back in the labels of the operation it is read by. -/
structure SidedPerspective {N V : Type*} (G : Net N) (A : Reading V) where
  val : Op → N → V
  way : N → Sym2 N → Op
  joins : ∀ x p, G.opens x p → A.joinPair (way x p) (p.map (val (way x p))) = val (way x p) x
  opposite : ∀ x p q, G.opens x p → G.opens x q → p ≠ q → way x q = (way x p).other

/-- The labels a perspective puts on the two sides of the foundation's pair. -/
def SidedPerspective.sides {V : Type*} {A : Reading V} (P : SidedPerspective foundationNet A) :
    Op → Side → V
  | o, .here => P.val o .a
  | o, .there => P.val o .b

/-- **The shape still forces the foundation**, when either operation can be undone. If a perspective reads
the shared pair oppositely from void and from unit, each of those two is the neutral of the way it reads
the pair, and the two sides cancel both ways. -/
theorem foundation_of_shape {V : Type*} {A : Reading V} (hA : Cancellative A)
    (P : SidedPerspective foundationNet A)
    (hopp : P.way .unit s(.a, .b) = (P.way .void s(.a, .b)).other) :
    ∃ o : Op, P.val o .void = A.neutral o ∧ P.val o.other .unit = A.neutral o.other ∧
      Foundation A P.sides := by
  have va : foundationNet.opens .void s(.a, .b) := by simp [foundationNet]
  have ua : foundationNet.opens .unit s(.a, .b) := by simp [foundationNet]
  have vv : foundationNet.opens .void s(.void, .unit) := by simp [foundationNet]
  have uv : foundationNet.opens .unit s(.void, .unit) := by simp [foundationNet]
  have hne : (s(.a, .b) : Sym2 Node) ≠ s(.void, .unit) := by decide
  have w2 := P.opposite _ _ _ va vv hne
  have w3 := P.opposite _ _ _ ua uv hne
  have j1 := P.joins _ _ va
  have j2 := P.joins _ _ ua
  have j3 := P.joins _ _ vv
  have j4 := P.joins _ _ uv
  generalize P.way .void s(.a, .b) = o at *
  rw [hopp] at j2 w3
  rw [w2] at j3
  rw [w3, Op.other_other] at j4
  simp only [Sym2.map_mk, Reading.joinPair_mk] at j1 j2 j3 j4
  have hv : P.val o .void = A.neutral o := hA o _ _ _ (j4.trans (A.neutral_join o _).symm)
  have hu : P.val o.other .unit = A.neutral o.other := by
    rw [A.join_comm] at j3
    exact hA o.other _ _ _ (j3.trans (A.neutral_join o.other _).symm)
  refine ⟨o, hv, hu, fun o' => ?_⟩
  by_cases h : o = o'
  · subst h; exact j1.trans hv
  · rw [Op.eq_other_of_ne h]; exact j2.trans hu

/-- **Sharing still links**: two nodes that open into one pair, and differ in the reading used on the first,
are read opposite ways. -/
theorem SidedPerspective.way_of_shared {N V : Type*} {G : Net N} {A : Reading V}
    (P : SidedPerspective G A) {x y : N} {p : Sym2 N} (hx : G.opens x p) (hy : G.opens y p)
    (hne : P.val (P.way x p) x ≠ P.val (P.way x p) y) : P.way y p = (P.way x p).other := by
  apply Op.eq_other_of_ne
  intro h
  apply hne
  have jy := P.joins y p hy
  rw [← h] at jy
  exact (P.joins x p hx).symm.trans jy

end Distinctions
