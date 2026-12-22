import Distinctions.Models
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Currency exchange: one pair of sides that cancels both ways

A trade of dollars for euros has two sides. Read as movement (`split`), the dollars are `-d` here and `d` there.
Read as a rate (`polarize`), what each side gets for what it gives is `e / d` here and `d / e` there. The first
two add to void and the second two multiply to unit. So the pair that cancels both ways is the pair of *sides*,
and the numbers on them depend on the reading.
-/

namespace Distinctions.Exchange

/-- A trade: `here` gives dollars and gets euros. -/
structure Trade where
  dollars : ℚ
  euros : ℚ
  dollars_pos : 0 < dollars
  euros_pos : 0 < euros

namespace Trade

/-- What a side is labelled, under each reading. -/
def label (t : Trade) : Op → Side → ℚ
  | .split, .here => -t.dollars
  | .split, .there => t.dollars
  | .polarize, .here => t.euros / t.dollars
  | .polarize, .there => t.dollars / t.euros

/-- **The same two sides cancel whichever way they are read**: to void as movement, to unit as rates. So every trade is
a `Foundation`. -/
theorem foundation (t : Trade) : Foundation (ring ℚ) t.label := by
  intro o
  have hd := t.dollars_pos.ne'
  have he := t.euros_pos.ne'
  cases o
  · simp [ring, label]
  · simp only [ring, label]
    field_simp

/-- **Each side knows the other's label**, in whichever reading it uses. -/
theorem knows_other (t t' : Trade) (o : Op) (h : t.label o .here = t'.label o .here) :
    t.label o .there = t'.label o .there := by
  cases o
  · simpa [label] using h
  · have := congrArg (·⁻¹) h
    simpa [label] using this

/-- The same trade, `k` times as large. -/
def scale (t : Trade) (k : ℚ) (hk : 0 < k) : Trade :=
  ⟨k * t.dollars, k * t.euros, mul_pos hk t.dollars_pos, mul_pos hk t.euros_pos⟩

/-- **How the two readings differ**: movement grows with the size of the trade... -/
theorem scale_split (t : Trade) (k : ℚ) (hk : 0 < k) (s : Side) :
    (t.scale k hk).label .split s = k * t.label .split s := by
  cases s <;> simp [label, scale]

/-- ...and a rate does not see the size at all. -/
theorem scale_polarize (t : Trade) (k : ℚ) (hk : 0 < k) (s : Side) :
    (t.scale k hk).label .polarize s = t.label .polarize s := by
  cases s <;> simp only [label, scale] <;> exact mul_div_mul_left _ _ hk.ne'

/-- The rate does not tell the size. -/
theorem rate_hides_size : ∃ t t' : Trade,
    t.label .polarize = t'.label .polarize ∧ t.label .split ≠ t'.label .split := by
  refine ⟨⟨1, 1, by norm_num, by norm_num⟩, ⟨2, 2, by norm_num, by norm_num⟩, ?_, fun h => ?_⟩
  · funext s; cases s <;> norm_num [label]
  · have := congrFun h .there
    norm_num [label] at this

/-- The size does not tell the rate. -/
theorem size_hides_rate : ∃ t t' : Trade,
    t.label .split = t'.label .split ∧ t.label .polarize ≠ t'.label .polarize := by
  refine ⟨⟨1, 1, by norm_num, by norm_num⟩, ⟨1, 2, by norm_num, by norm_num⟩, ?_, fun h => ?_⟩
  · funext s; cases s <;> norm_num [label]
  · have := congrFun h .here
    norm_num [label] at this

/-- The two readings together give the whole trade, from one side alone. -/
theorem both_determine (t t' : Trade) (h : ∀ o, t.label o .here = t'.label o .here) :
    t.dollars = t'.dollars ∧ t.euros = t'.euros := by
  have h1 : t.dollars = t'.dollars := by simpa [label] using h .split
  have h2 := h .polarize
  simp only [label, h1] at h2
  exact ⟨h1, (div_left_inj' t'.dollars_pos.ne').mp h2⟩

/-- **No trade has the same numbers in both readings.** The sides are shared and their labels are not. -/
theorem labels_differ (t : Trade) : t.label .split .here ≠ t.label .polarize .here := by
  have h1 := t.dollars_pos
  have h2 := div_pos t.euros_pos t.dollars_pos
  simp only [label]
  linarith

/-- A trade is always seen as movement. -/
theorem sees_split (t : Trade) : Sees t.label .split := by
  have := t.dollars_pos
  simp only [Sees, label]
  linarith

/-- **At an even rate the trade is invisible as a rate**, though the money still moves. -/
theorem sees_polarize_iff (t : Trade) : Sees t.label .polarize ↔ t.dollars ≠ t.euros := by
  have hd := t.dollars_pos
  have he := t.euros_pos
  simp only [Sees, label, ne_eq, div_eq_div_iff hd.ne' he.ne', not_iff_not]
  constructor <;> intro h <;> nlinarith

end Trade

end Distinctions.Exchange
