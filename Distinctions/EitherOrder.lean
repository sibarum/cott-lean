import Distinctions.Undoing

/-!
# Why nothing done at the near end reaches the far end

`Undoing.lean` assumes that a step at the near end which can be undone leaves the far end as it was (`Quiet`). Here that is derived from two plainer statements.

* **Which end is asked first is not a fact.** The two ends do not touch, so their questions can be taken in either order.
* **Exactly one of a value and its opposite occurs** at each port.

Ask the far end first. It gives `v` as often as it does when nothing else is asked, because nothing else has happened. Then the step is made at the near end, and each port there gives a
value or its opposite. So adding up what the near end can give returns what the far end gave alone (`asked_of_order`). Asked the other way round, the odds are the same, so the far end is
as it was (`quiet_of_order`), and the squared rule follows (`squared_rule_of_order`).

**That the step can be undone is not what keeps the far end as it was.** It is what lets the two orders agree: for the graph of `TwoAnswers.lean` they agree exactly when it is made of
steps that can be undone (`order_iff`).

What is assumed (`Order`, `EitherWay`): the two statements above, that a value found at a port acts as a port that holds it, that what the graph settles never occurs, and that the steps of
`Undoing.lean` can be carried out. The squared rule meets it (`born_either`).

This is the usual reason in physics for sending no messages: questions about separate things can be exchanged. But it is hardly a plainer one: given the rest, it says the same as
`Quiet` (`either_iff_quiet` in `Histories.lean`). `Histories.lean` gives a reason for it.
-/

namespace Distinctions.EitherOrder

open Matrix Real Distinctions.Joining Distinctions.Chains Distinctions.TwoAnswers Distinctions.Undoing

/-- Both orders of asking the two ends, for the graph `G`. The far end first: it gives `v` as often as `A v`, and after that the first port of the near end gives `y` as often as
`P y v`, and both its ports `y` and `z` as often as `Q y z v`. -/
structure Order (D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ) (A : (Fin 2 → ℝ) → ℝ) (G : Tree ℝ Three)
    (P : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (Q : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) : Prop where
  /-- Whatever the far end gave, the first port gives exactly one of a value and its opposite. -/
  one_first : ∀ y v, y ≠ 0 → v ≠ 0 → P y v + P (opp y) v = 1
  /-- After either, so does the second. -/
  one_second : ∀ y z v, y ≠ 0 → z ≠ 0 → v ≠ 0 → Q y z v + Q y (opp z) v = P y v
  /-- What the graph settles never occurs. -/
  never : ∀ y z v, y ≠ 0 → z ≠ 0 → v ≠ 0 → left G y z v → Q y z v = 0
  /-- **The near end first gives the same odds.** It gives `y` and `z` with some frequency `t`, and then the far end is behind a graph that holds them. -/
  same : ∀ y z, y ≠ 0 → z ≠ 0 → (∃ u, u ≠ 0 ∧ ¬ left G y z u) → ∃ t, 0 ≤ t ∧ ∀ v, v ≠ 0 → A v * Q y z v = t * D (left G y z) v

section
variable {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ}

/-- **What is asked at the near end does not reach the far end.** That was assumed in `Asked`, and here it is a sum over the answers of the near end. -/
theorem asked_of_order {G : Tree ℝ Three} {P Q} (h : Order D A G P Q) : Asked D A G (fun y v => A v * P y v) (fun y z v => A v * Q y z v) where
  one_first y v hy hv := by rw [← mul_add, h.one_first y v hy hv, mul_one]
  one_second y z v hy hz hv := by rw [← mul_add, h.one_second y z v hy hz hv]
  never y z v hy hz hv l := by rw [h.never y z v hy hz hv l, mul_zero]
  found := h.same

/-- The other way round, when the far end alone gives every value sometimes. -/
theorem order_of_asked (A0 : ∀ v, v ≠ 0 → A v ≠ 0) {G : Tree ℝ Three} {K J} (h : Asked D A G K J) :
    Order D A G (fun y v => K y v / A v) (fun y z v => J y z v / A v) where
  one_first y v hy hv := by rw [← add_div, h.one_first y v hy hv, div_self (A0 v hv)]
  one_second y z v hy hz hv := by rw [← add_div, h.one_second y z v hy hz hv]
  never y z v hy hz hv l := by simp only [h.never y z v hy hz hv l, zero_div]
  same y z hy hz hu := by
    obtain ⟨t, t0, ht⟩ := h.found y z hy hz hu
    exact ⟨t, t0, fun v hv => by rw [← ht v hv, mul_div_cancel₀ _ (A0 v hv)]⟩

/-- **The steps can be carried out at the near end, and which end is asked first is not a fact.** -/
def EitherWay (D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ) (A : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ f, Steps f → ∀ G : Tree ℝ Three, (∀ y z v, y ≠ 0 → z ≠ 0 → v ≠ 0 → (left G y z v ↔ reads y z (f (near v)) = 0)) → ∃ P Q, Order D A G P Q

/-- **A step at the near end leaves the far end as it was**, because the far end could have been asked first. -/
theorem quiet_of_order (H : EitherWay D A) : Quiet D A := fun f Sf G hG => by
  obtain ⟨P, Q, h⟩ := H f Sf G hG
  exact ⟨_, _, asked_of_order h⟩

/-- The squared rule meets it. -/
theorem born_either : EitherWay born fun _ => 1 / 2 := fun f Sf G hG => by
  obtain ⟨K, J, h⟩ := born_quiet f Sf G hG
  exact ⟨_, _, order_of_asked (fun _ _ => by norm_num) h⟩

variable (O : Odds D A)
include O

/-- **The squared rule, from questions that can be asked in either order.** -/
theorem squared_rule_of_order (H : EitherWay D A) {t : Tree ℝ Unit} {w : Fin 2 → ℝ} (w0 : w ≠ 0) (h : ∀ v, t.says v ↔ Same w v) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    D t.says v = (w 0 * v 1 - w 1 * v 0) ^ 2 / ((w 0 ^ 2 + w 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) :=
  squared_rule_of_undoing O (quiet_of_order H) w0 h hv

/-- **The two orders agree exactly when the graph is made of steps that can be undone.** -/
theorem order_iff (H : Asks D A) {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) : (∃ P Q, Order D A (fork r s) P Q) ↔
    ∃ f, Steps f ∧ ∀ y z v, reads y z (f (near v)) = (s * y 1 * z 0 + r * y 0 * z 1) * v 0 - y 0 * z 0 * v 1 := by
  rw [← quiet_iff O H hr hs]
  constructor
  · rintro ⟨P, Q, h⟩
    exact ⟨_, _, asked_of_order h⟩
  · rintro ⟨K, J, h⟩
    exact ⟨_, _, order_of_asked (fun v hv => by rw [half O hv]; norm_num) h⟩
end

end Distinctions.EitherOrder
