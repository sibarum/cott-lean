import Distinctions.EitherOrder

/-!
# Which end was asked first

`EitherOrder.lean` derives that nothing done at the near end reaches the far end from "which end is asked first is not a fact". That is not much of a reason: the two say the same
(`either_iff_quiet`). Here the order is put into the graph, and taken out again.

A port that is asked gets a recorder, one more piece of graph that holds the same value (`wire`). Asking the near end first or the far end first are two ways to build one graph
(`nearFirst`, `farFirst`). **Both say the same** (`same_graph`), because it does not matter which of two separate joints is made first. Then two statements are enough
(`quiet_of_written`):

* **What is written is not changed by what comes later.** If the far end was asked first, what it gave is as often as when nothing else is ever done.
* **The odds belong to what the graph says**, and not to how it was built.

The first speaks only about the far end asked *first*, and the second says nothing about messages. Neither is enough alone. For a graph with a wrong `s`, each order can be given odds of its own that are
in order by themselves (`near_first_alone`, `far_first_alone`). They differ, and then the near end does reach the far end (`tilted`).

What is still assumed is in `Written`: these two, exactly one of a value and its opposite at each port, a value found acts as a port that holds it, what the graph settles never occurs, and
the steps of `Undoing.lean` can be carried out. The squared rule meets it (`born_written`).

CHSH follows from the same list: `2 √2` (`chsh_of_written`).
-/

namespace Distinctions.Histories

open Matrix Real Distinctions.Joining Distinctions.Chains Distinctions.TwoAnswers Distinctions.Undoing Distinctions.EitherOrder
open Distinctions.Filter (Both)

/-- **"The order is not a fact" and "the far end stays as it was" say the same.** -/
theorem either_iff_quiet {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ} (O : Odds D A) : EitherWay D A ↔ Quiet D A :=
  ⟨quiet_of_order, fun H f Sf G hG => by
    obtain ⟨K, J, h⟩ := H f Sf G hG
    exact ⟨_, _, order_of_asked (fun v hv => by rw [half O hv]; norm_num) h⟩⟩

/-! ## Two ways to build one graph -/

/-- Two ports with the same value: `a + 0 = c`. -/
noncomputable def wire : Tree ℝ (Option Unit) := feed (crossed .plus) (num 0)

theorem wire_fits (y u : Fin 2 → ℝ) : wire.fits (at_ y fun _ => u) ↔ Same y u := by
  rw [wire, feed_settled (num_settles 0) _ (fun l y hl => tree_scale _ hl y _), crossed_fits]
  simp [Tree.fits, at_, Same]

/-- Reaching a port through something that holds the same value changes nothing. -/
theorem through_same {ι : Type} {S : Tree ℝ (Option Unit)} (hS : ∀ y u : Fin 2 → ℝ, y ≠ 0 → u ≠ 0 → (S.fits (at_ y fun _ => u) ↔ Same y u))
    (T : Tree ℝ (Option ι)) {u : Fin 2 → ℝ} (hu : u ≠ 0) (x : ι → Fin 2 → ℝ) : (through S T).fits (at_ u x) ↔ T.fits (at_ u x) := by
  rw [through_fits]
  constructor
  · rintro ⟨y, y0, hT, h⟩
    obtain ⟨l, hl, rfl⟩ := same_smul y0 hu ((hS y u y0 hu).1 h)
    exact (tree_scale T hl y x).2 hT
  · exact fun h => ⟨u, hu, h, (hS u u hu hu).2 (by simp [Same]; ring)⟩

/-- The near end first: what is done there, `G`, is joined to the shared port, and then the far end gets its recorder. -/
noncomputable def nearFirst (G : Tree ℝ Three) : Tree ℝ Three := turned (through wire (through wire (turned G)))

/-- The far end first: the shared port gets its recorder there, and then `G` is joined. -/
noncomputable def farFirst (G : Tree ℝ Three) : Tree ℝ Three := turned (through (through wire wire) (turned G))

theorem nearFirst_says (G : Tree ℝ Three) (y z : Fin 2 → ℝ) {v : Fin 2 → ℝ} (hv : v ≠ 0) : left (nearFirst G) y z v ↔ left G y z v := by
  have w := fun (y u : Fin 2 → ℝ) (_ : y ≠ 0) (_ : u ≠ 0) => wire_fits y u
  rw [left, nearFirst, turned_fits, through_same w _ hv, through_same w _ hv, turned_fits, left]

theorem farFirst_says (G : Tree ℝ Three) (y z : Fin 2 → ℝ) {v : Fin 2 → ℝ} (hv : v ≠ 0) : left (farFirst G) y z v ↔ left G y z v := by
  have w := fun (y u : Fin 2 → ℝ) (_ : y ≠ 0) (_ : u ≠ 0) => wire_fits y u
  rw [left, farFirst, turned_fits, through_same (fun y u y0 _ => ?_) _ hv, turned_fits, left]
  rw [through_same w _ y0, wire_fits]

/-- Two graphs say the same. -/
def Agree (T T' : Tree ℝ Three) : Prop := ∀ y z v, y ≠ 0 → z ≠ 0 → v ≠ 0 → (left T y z v ↔ left T' y z v)

/-- **Whichever end is asked first, the finished graph says the same.** -/
theorem same_graph (G : Tree ℝ Three) : Agree (nearFirst G) (farFirst G) := fun y z _ _ _ hv =>
  (nearFirst_says G y z hv).trans (farFirst_says G y z hv).symm

/-! ## Two statements about odds -/

/-- The odds of what the records say, `K T y v` and `J T y z v`, for a graph `T` built in some way. -/
structure Written (D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ) (A : (Fin 2 → ℝ) → ℝ)
    (K : Tree ℝ Three → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (J : Tree ℝ Three → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) : Prop where
  /-- **What is written is not changed by what comes later**: the far end was asked first, and then a step was made at the near end. -/
  later : ∀ f, Steps f → ∀ G : Tree ℝ Three, (∀ y z v, y ≠ 0 → z ≠ 0 → v ≠ 0 → (left G y z v ↔ reads y z (f (near v)) = 0)) →
    ∀ y v, y ≠ 0 → v ≠ 0 → K (farFirst G) y v + K (farFirst G) (opp y) v = A v
  /-- **The odds belong to what the graph says**, not to how it was built. -/
  says_first : ∀ T T', Agree T T' → ∀ y v, y ≠ 0 → v ≠ 0 → K T y v = K T' y v
  says_both : ∀ T T', Agree T T' → ∀ y z v, y ≠ 0 → z ≠ 0 → v ≠ 0 → J T y z v = J T' y z v
  /-- The second port of the near end gives exactly one of a value and its opposite. -/
  one : ∀ f, Steps f → ∀ G : Tree ℝ Three, (∀ y z v, y ≠ 0 → z ≠ 0 → v ≠ 0 → (left G y z v ↔ reads y z (f (near v)) = 0)) →
    ∀ y z v, y ≠ 0 → z ≠ 0 → v ≠ 0 → J (nearFirst G) y z v + J (nearFirst G) y (opp z) v = K (nearFirst G) y v
  /-- What the graph settles never occurs. -/
  never : ∀ T y z v, y ≠ 0 → z ≠ 0 → v ≠ 0 → left T y z v → J T y z v = 0
  /-- The near end was asked first: what was found there acts as ports that hold it. -/
  found : ∀ G y z, y ≠ 0 → z ≠ 0 → (∃ u, u ≠ 0 ∧ ¬ left G y z u) → ∃ t, 0 ≤ t ∧ ∀ v, v ≠ 0 → J (nearFirst G) y z v = t * D (left G y z) v

section
variable {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ}

/-- **Nothing done at the near end reaches the far end**, also when the near end was asked first. -/
theorem quiet_of_written {K J} (W : Written D A K J) : Quiet D A := fun f Sf G hG => ⟨K (nearFirst G), J (nearFirst G),
  { one_first := fun y v hy hv => by
      rw [W.says_first _ _ (same_graph G) y v hy hv, W.says_first _ _ (same_graph G) (opp y) v (Polarizers.opp_ne hy) hv]
      exact W.later f Sf G hG y v hy hv
    one_second := W.one f Sf G hG
    never := fun y z v hy hz hv l => W.never _ y z v hy hz hv ((nearFirst_says G y z hv).2 l)
    found := W.found G }⟩

/-- **The squared rule**, from records that stay and odds that belong to what the graph says. -/
theorem squared_rule_of_written (O : Odds D A) {K J} (W : Written D A K J) {t : Tree ℝ Unit} {w : Fin 2 → ℝ} (w0 : w ≠ 0) (h : ∀ v, t.says v ↔ Same w v)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) : D t.says v = (w 0 * v 1 - w 1 * v 0) ^ 2 / ((w 0 ^ 2 + w 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) :=
  squared_rule_of_undoing O (quiet_of_written W) w0 h hv
end

/-! ## Neither statement is enough alone -/

/-- The size of the graph's table at the far end, for any `r` and `s`. -/
noncomputable def tilt (r s : ℝ) (v : Fin 2 → ℝ) : ℝ := ((r ^ 2 + s ^ 2) * v 0 ^ 2 + v 1 ^ 2) / ((r ^ 2 + s ^ 2 + 1) * (v 0 ^ 2 + v 1 ^ 2))

/-- Odds for the near end asked first. -/
noncomputable def oddsNear (r s : ℝ) (y z v : Fin 2 → ℝ) : ℝ := 2 / (r ^ 2 + s ^ 2 + 1) * shareJ r s y z v

/-- Odds for the far end asked first. -/
noncomputable def oddsFar (r s : ℝ) (y z v : Fin 2 → ℝ) : ℝ := oddsNear r s y z v / tilt r s v / 2

theorem near_sum {r s : ℝ} {y z v : Fin 2 → ℝ} (hy : y ≠ 0) (hz : z ≠ 0) (hv : v ≠ 0) :
    oddsNear r s y z v + oddsNear r s y (opp z) v + (oddsNear r s (opp y) z v + oddsNear r s (opp y) (opp z) v) = tilt r s v := by
  have a := (sq_pos hy).ne'
  have b := (sq_pos hv).ne'
  have d := (sq_pos hz).ne'
  have c : ∀ y : Fin 2 → ℝ, (opp y) 0 ^ 2 + (opp y) 1 ^ 2 = y 0 ^ 2 + y 1 ^ 2 := fun y => by simp [opp]; ring
  have q : r ^ 2 + s ^ 2 + 1 ≠ 0 := by positivity
  simp only [oddsNear, shareJ, tilt, c]
  simp only [opp, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- **The near end first, by itself, is in order for every `r` and `s`**: the odds are never negative, what the graph settles never occurs, and they add to `1` over all answers at both ends. -/
theorem near_first_alone {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) {y z v : Fin 2 → ℝ} (hy : y ≠ 0) (hz : z ≠ 0) (hv : v ≠ 0) :
    0 ≤ oddsNear r s y z v ∧ (left (fork r s) y z v → oddsNear r s y z v = 0) ∧ tilt r s v + tilt r s (opp v) = 1 := by
  refine ⟨by unfold oddsNear shareJ; positivity, fun l => ?_, ?_⟩
  · rw [oddsNear, shareJ, (fork_fits hr hs hy hz hv).1 l]; simp
  · have b := (sq_pos hv).ne'
    have q : r ^ 2 + s ^ 2 + 1 ≠ 0 := by positivity
    have c : (opp v) 0 ^ 2 + (opp v) 1 ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by simp [opp]; ring
    rw [tilt, tilt, c]
    simp only [opp, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring

/-- What was found at the near end acts as ports that hold it, also with a wrong `s`. -/
theorem near_first_found {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) {y z : Fin 2 → ℝ} (hy : y ≠ 0) (hz : z ≠ 0) (hu : ∃ u, u ≠ 0 ∧ ¬ left (fork r s) y z u) :
    ∃ t, 0 ≤ t ∧ ∀ v, v ≠ 0 → oddsNear r s y z v = t * born (left (fork r s) y z) v := by
  obtain ⟨u, u0, hu⟩ := hu
  rw [left, fork_fits hr hs hy hz u0] at hu
  set w : Fin 2 → ℝ := ![y 0 * z 0, s * y 1 * z 0 + r * y 0 * z 1] with hw
  have w0 : w ≠ 0 := fun e => hu (by
    have a := congrFun e 0
    have b := congrFun e 1
    simp only [hw, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at a b
    rw [a, b]; ring)
  have L : left (fork r s) y z = (Tree.holds w w0 : Tree ℝ Unit).says := left_eq hy hz fun v hv => by
    rw [left, fork_fits hr hs hy hz hv]
    change _ ↔ w 0 * v 1 - w 1 * v 0 = 0
    simp only [hw, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> intro h <;> linear_combination -h
  have a := sq_pos hy
  have d := sq_pos hz
  have q := sq_pos w0
  refine ⟨2 / (r ^ 2 + s ^ 2 + 1) * ((w 0 ^ 2 + w 1 ^ 2) / (2 * ((y 0 ^ 2 + y 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2)))), by positivity, fun v hv => ?_⟩
  have b := sq_pos hv
  rw [L, born_eq (R := (Tree.holds w w0 : Tree ℝ Unit).says) w0 (fun _ => Iff.rfl), share, oddsNear, shareJ]
  field_simp
  simp only [hw, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **So is the far end first**: it gives every value half the time, whatever is done later. -/
theorem far_first_alone {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) {y z v : Fin 2 → ℝ} (hy : y ≠ 0) (hz : z ≠ 0) (hv : v ≠ 0) :
    0 ≤ oddsFar r s y z v ∧ (left (fork r s) y z v → oddsFar r s y z v = 0) ∧
      oddsFar r s y z v + oddsFar r s y (opp z) v + (oddsFar r s (opp y) z v + oddsFar r s (opp y) (opp z) v) = 1 / 2 := by
  have t0 : 0 < tilt r s v := by
    have q : 0 < r ^ 2 + s ^ 2 := by positivity
    have b := sq_pos hv
    refine div_pos ?_ (by positivity)
    rcases (sq_nonneg (v 0)).lt_or_eq with h | h
    · nlinarith [mul_pos q h, sq_nonneg (v 1)]
    · rw [← h] at b ⊢; linarith
  obtain ⟨a, b, -⟩ := near_first_alone hr hs hy hz hv
  refine ⟨div_nonneg (div_nonneg a t0.le) (by norm_num), fun l => by rw [oddsFar, b l]; simp, ?_⟩
  have S := near_sum (r := r) (s := s) hy hz hv
  simp only [oddsFar]
  rw [← add_div, ← add_div, ← add_div, ← add_div, ← add_div, ← add_div, S, div_self t0.ne']

/-- **With a wrong `s` the two orders differ at the far end**: asked second, it is tilted. -/
theorem tilted {r s : ℝ} : tilt r s ![1, 0] = 1 / 2 ↔ r ^ 2 + s ^ 2 = 1 := by
  have q : r ^ 2 + s ^ 2 + 1 ≠ 0 := by positivity
  simp [tilt]
  rw [inv_eq_one_div, div_eq_div_iff q two_ne_zero]
  constructor <;> intro h <;> linarith

/-! ## The assumptions do not contradict each other -/

/-- The steps whose table a graph says. -/
def Leaves (T : Tree ℝ Three) (f : Both → Both) : Prop := Steps f ∧ ∀ y z v, y ≠ 0 → z ≠ 0 → v ≠ 0 → (left T y z v ↔ reads y z (f (near v)) = 0)

theorem leaves_agree {T T' : Tree ℝ Three} (h : Agree T T') : Leaves T = Leaves T' := funext fun f => propext
  ⟨fun a => ⟨a.1, fun y z v hy hz hv => (h y z v hy hz hv).symm.trans (a.2 y z v hy hz hv)⟩,
    fun a => ⟨a.1, fun y z v hy hz hv => (h y z v hy hz hv).trans (a.2 y z v hy hz hv)⟩⟩

open Classical in
/-- The squared rule for a graph that says what some steps leave, and nothing for others. -/
noncomputable def oddsK (L : (Both → Both) → Prop) (y v : Fin 2 → ℝ) : ℝ := if h : ∃ f, L f then stepK h.choose y v else 0

open Classical in
noncomputable def oddsJ (L : (Both → Both) → Prop) (y z v : Fin 2 → ℝ) : ℝ := if h : ∃ f, L f then stepJ h.choose y z v else 0

theorem odds_asked (T : Tree ℝ Three) (h : ∃ f, Leaves T f) : Asked born (fun _ => 1 / 2) T (oddsK (Leaves T)) (oddsJ (Leaves T)) := by
  have a : oddsK (Leaves T) = stepK h.choose := by funext y v; rw [oddsK, dif_pos h]
  have b : oddsJ (Leaves T) = stepJ h.choose := by funext y z v; rw [oddsJ, dif_pos h]
  rw [a, b]
  exact born_steps h.choose_spec.1 h.choose_spec.2

/-- **The squared rule meets all of it.** -/
theorem born_written : Written born (fun _ => 1 / 2) (fun T => oddsK (Leaves T)) (fun T => oddsJ (Leaves T)) where
  later f Sf G hG y v hy hv := (odds_asked (farFirst G) ⟨f, Sf, fun y z v hy hz hv => (farFirst_says G y z hv).trans (hG y z v hy hz hv)⟩).one_first y v hy hv
  says_first T T' h y v _ _ := by simp only [leaves_agree h]
  says_both T T' h y z v _ _ _ := by simp only [leaves_agree h]
  one f Sf G hG := (odds_asked (nearFirst G) ⟨f, Sf, fun y z v hy hz hv => (nearFirst_says G y z hv).trans (hG y z v hy hz hv)⟩).one_second
  never T y z v hy hz hv l := by
    by_cases h : ∃ f, Leaves T f
    · exact (odds_asked T h).never y z v hy hz hv l
    · simp only [oddsJ, dif_neg h]
  found G y z hy hz hu := by
    by_cases h : ∃ f, Leaves (nearFirst G) f
    · obtain ⟨u, u0, hu⟩ := hu
      obtain ⟨t, t0, ht⟩ := (odds_asked _ h).found y z hy hz ⟨u, u0, fun l => hu ((nearFirst_says G y z u0).1 l)⟩
      refine ⟨t, t0, fun v hv => ?_⟩
      have e : left (nearFirst G) y z = left G y z := by
        rw [← left_says G hy hz]
        exact left_eq hy hz fun x hx => by rw [left_says]; exact nearFirst_says G y z hx
      rw [ht v hv, e]
    · exact ⟨0, le_rfl, fun v _ => by simp only [oddsJ, dif_neg h, zero_mul]⟩

/-! ## CHSH, from the same list -/

/-- **CHSH comes out at `2 √2`**, from records that stay and odds that belong to what the graph says. No squared rule is among the assumptions. -/
theorem chsh_of_written {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ} (O : Odds D A) {K J} (W : Written D A K J) :
    (1 - 2 * Polarizers.pair D 0 (π / 8)) + (1 - 2 * Polarizers.pair D (π / 4) (π / 8)) + (1 - 2 * Polarizers.pair D (π / 4) (3 * π / 8))
      - (1 - 2 * Polarizers.pair D 0 (3 * π / 8)) = 2 * √2 :=
  Polarizers.chsh_check O (asks_of_forks (forks_of_quiet (quiet_of_written W)))

end Distinctions.Histories
