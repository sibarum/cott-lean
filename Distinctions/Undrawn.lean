import Distinctions.Models
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# A paradox is an undrawn distinction

A graph is a family of closings: the sides `a` and `b` are joined, and that is the value of the place `door`. Give every
place a value, any at all, and some closings will not hold. `2 + 2 = 5` is one.

Where a closing does not hold, two values meet at one place. `draw` takes them for two places: what the sides do close to
(`got`) is one side of a new distinction that closes to `door`, and its other side (`missing`) is new.

* **Drawing those closings makes every closing hold, and changes no value** (`undrawn`). None of them can be left
  out: a set of closings is enough to draw exactly when it has every one that does not hold (`drawn_iff`).
* If completing has one answer, what is missing is settled (`drawn_unique`), and it is nothing exactly where nothing was
  wrong (`missing_iff`).
* All it needs is that a pair can always be completed the way the new distinction closes (`undrawn_iff_completes`), and no law of either operation. Addition
  can. Multiplication cannot, because of `0` (`not_completes_polarize`).
* Two closings missing opposite amounts at one door do not cancel (`dipole`).
* A loop that holds for no value has one missing too, the same whatever the value (`drift`).
-/

namespace Distinctions

universe u

/-! The two operations are any two functions `J`, with no law asked of either. Where a neutral value `e` is needed it is named. -/

/-- The pair `{a, b}` closes to `door` the way `op`. Places may be the same. -/
structure Closing (N : Type*) where
  op : Op
  a : N
  b : N
  door : N

/-- What the sides close to is the value of the place. -/
def Closing.Holds {N V : Type*} (J : Op → V → V → V) (v : N → V) (c : Closing N) : Prop :=
  J c.op (v c.a) (v c.b) = v c.door

/-- The places of a graph once the closings in `S` are drawn: the old ones, and two new ones for each. -/
inductive Drawn (N : Type*) {I : Type*} (S : Set I)
  | old (n : N)
  /-- What the sides do close to. -/
  | got (i : S)
  /-- The rest. -/
  | missing (i : S)

section

variable {N I V : Type*} {J : Op → V → V → V} {G : I → Closing N} {S : Set I} {o : Op}

open Classical in
/-- Draw the closings in `S`. Each now closes to a place of its own, and `{got, missing}` closes to the old door the way
`o`. The rest are as they were. -/
noncomputable def draw (o : Op) (G : I → Closing N) (S : Set I) : I ⊕ S → Closing (Drawn N S)
  | .inl i => ⟨(G i).op, .old (G i).a, .old (G i).b, if h : i ∈ S then .got ⟨i, h⟩ else .old (G i).door⟩
  | .inr i => ⟨o, .got i, .missing i, .old (G i).door⟩

/-- A pair can always be completed: whatever one side and the closing are, there is another side. -/
def Completes (J : Op → V → V → V) (o : Op) : Prop := ∀ x y, ∃ m, J o x m = y

/-- And the other side is settled. -/
def Settles (J : Op → V → V → V) (o : Op) : Prop := ∀ x m n, J o x m = J o x n → m = n

/-- What it takes for every closing of the drawn graph to hold. -/
theorem draw_holds_iff {w : Drawn N S → V} :
    (∀ j, (draw o G S j).Holds J w) ↔
      (∀ i ∉ S, (G i).Holds J (w ∘ .old)) ∧
      ∀ i : S, w (.got i) = J (G i).op (w (.old (G i).a)) (w (.old (G i).b)) ∧
        J o (w (.got i)) (w (.missing i)) = w (.old (G i).door) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i => ⟨?_, h (.inr i)⟩⟩
    · simpa [draw, Closing.Holds, hi] using h (.inl i)
    · simpa [draw, Closing.Holds, eq_comm] using h (.inl i)
  · rintro ⟨h₁, h₂⟩ (i | i)
    · by_cases hi : i ∈ S
      · simpa [draw, Closing.Holds, hi] using (h₂ ⟨i, hi⟩).1.symm
      · simpa [draw, Closing.Holds, hi] using h₁ i hi
    · exact (h₂ i).2

/-- **Which closings have to be drawn**: a set will do exactly when it has every one that does not hold. The values of the old
places are kept. -/
theorem drawn_iff (hA : Completes J o) (v : N → V) :
    (∃ w : Drawn N S → V, w ∘ .old = v ∧ ∀ j, (draw o G S j).Holds J w) ↔ ∀ i, ¬ (G i).Holds J v → i ∈ S := by
  constructor
  · rintro ⟨w, rfl, h⟩ i hi
    by_contra hS
    exact hi ((draw_holds_iff.1 h).1 i hS)
  · intro h
    choose m hm using hA
    exact ⟨fun
      | .old n => v n
      | .got i => J (G i).op (v (G i).a) (v (G i).b)
      | .missing i => m (J (G i).op (v (G i).a) (v (G i).b)) (v (G i).door), rfl,
      draw_holds_iff.2 ⟨fun i hi => by_contra fun hn => hi (h i hn), fun i => ⟨rfl, hm _ _⟩⟩⟩

/-- There is no choice in what the new places are. -/
theorem drawn_unique (hA : Settles J o) {w w' : Drawn N S → V} (hw : ∀ j, (draw o G S j).Holds J w)
    (hw' : ∀ j, (draw o G S j).Holds J w') (h : w ∘ .old = w' ∘ .old) : w = w' := by
  have h (n : N) : w (.old n) = w' (.old n) := congrFun h n
  have g (i : S) : w (.got i) = w' (.got i) := by
    rw [((draw_holds_iff.1 hw).2 i).1, ((draw_holds_iff.1 hw').2 i).1, h, h]
  funext p
  cases p with
  | old n => exact h n
  | got i => exact g i
  | missing i =>
    apply hA (w (.got i))
    rw [((draw_holds_iff.1 hw).2 i).2, g, ((draw_holds_iff.1 hw').2 i).2, h]

/-- **A paradox is an undrawn distinction.** Whatever values the places have, draw the closings that do not hold, and every
closing holds, with no value changed. -/
theorem undrawn (hA : Completes J o) (G : I → Closing N) (v : N → V) :
    ∃ w : Drawn N {i | ¬ (G i).Holds J v} → V, w ∘ .old = v ∧ ∀ j, (draw o G _ j).Holds J w :=
  (drawn_iff hA v).2 fun _ h => h

/-- With nothing drawn there is nothing new to hold: a graph needs none exactly when it holds as it is. -/
theorem none_drawn_iff (hA : Completes J o) (v : N → V) :
    (∃ w : Drawn N (∅ : Set I) → V, w ∘ .old = v ∧ ∀ j, (draw o G ∅ j).Holds J w) ↔ ∀ i, (G i).Holds J v := by
  rw [drawn_iff hA]
  exact forall_congr' fun i => by simp

/-- **What is missing is nothing exactly where nothing was wrong.** -/
theorem missing_iff (hA : Settles J o) {e : V} (he : ∀ x, J o x e = x) {w : Drawn N S → V} (hw : ∀ j, (draw o G S j).Holds J w) (i : S) :
    w (.missing i) = e ↔ (G i).Holds J (w ∘ .old) := by
  obtain ⟨h₁, h₂⟩ := (draw_holds_iff.1 hw).2 i
  change _ ↔ J (G i).op (w (.old (G i).a)) (w (.old (G i).b)) = w (.old (G i).door)
  rw [← h₁]
  constructor
  · intro h
    rw [← h₂, h, he]
  · intro h
    exact hA _ _ _ (by rw [h₂, he, h])

end

/-- **Completing is all it takes, and it does take that.** What is missing can be drawn, whatever the graph and the values,
exactly when a pair can always be completed the way the new distinction closes. Nothing is asked of the other operation, and
of this one only that some value does nothing. -/
theorem undrawn_iff_completes {V : Type u} {J : Op → V → V → V} {o : Op} {e : V} (he : ∀ x, J o x e = x) :
    (∀ (N I : Type u) (G : I → Closing N) (v : N → V),
      ∃ w : Drawn N {i | ¬ (G i).Holds J v} → V, w ∘ .old = v ∧ ∀ j, (draw o G _ j).Holds J w) ↔ Completes J o := by
  refine ⟨fun h x y => ?_, fun h N I G v => undrawn h G v⟩
  by_cases hxy : x = y
  · exact ⟨e, by rw [he, hxy]⟩
  · -- One closing: `x` joined with nothing, said to be `y`.
    obtain ⟨w, hv, hw⟩ := h V PUnit (fun _ => ⟨o, x, e, y⟩) id
    have hv (n : V) : w (.old n) = n := congrFun hv n
    obtain ⟨h₁, h₂⟩ := (draw_holds_iff.1 hw).2 ⟨⟨⟩, by simpa [Closing.Holds, he] using hxy⟩
    rw [h₁] at h₂
    simp only [hv, he] at h₂
    exact ⟨_, h₂⟩

/-! ## In arithmetic -/

section Ring

variable {K : Type*} [CommRing K]

theorem completes_split : Completes (ring K).join .split := fun x y => ⟨y - x, add_sub_cancel x y⟩

theorem settles_split : Settles (ring K).join .split := fun _ _ _ h => add_left_cancel h

/-- The new distinction cannot close by `*`: nothing multiplies `0` into `1`. -/
theorem not_completes_polarize [Nontrivial K] : ¬ Completes (ring K).join .polarize := fun h => by
  obtain ⟨m, hm⟩ := h 0 1
  change 0 * m = 1 at hm
  exact zero_ne_one ((zero_mul m).symm.trans hm)

variable {N I : Type*} {G : I → Closing N} {S : Set I}

/-- What is missing is the difference. -/
theorem missing_eq {w : Drawn N S → K} (hw : ∀ j, (draw .split G S j).Holds (ring K).join w) (i : S) :
    w (.missing i) = w (.old (G i).door) - w (.got i) := by
  have h : w (.got i) + w (.missing i) = w (.old (G i).door) := ((draw_holds_iff.1 hw).2 i).2
  linear_combination h

/-- **A dipole.** Where two closings share a door, the gap between what they are missing is the gap between what they close
to. The value of the door is not in it. -/
theorem dipole {w : Drawn N S → K} (hw : ∀ j, (draw .split G S j).Holds (ring K).join w) (i j : S)
    (h : (G i).door = (G j).door) : w (.missing i) - w (.missing j) = w (.got j) - w (.got i) := by
  rw [missing_eq hw, missing_eq hw, h]
  ring

/-- `{x, c}` closing to `x`: the places are `x`, which is `false`, and `c`, which is `true`. -/
def drifting : Unit → Closing Bool := fun _ => ⟨.split, false, true, false⟩

/-- `x + c = x` holds for no `x`, unless `c` is `0`. -/
theorem drifting_holds (v : Bool → K) : (drifting ()).Holds (ring K).join v ↔ v true = 0 := by
  change v false + v true = v false ↔ _
  exact add_eq_left

/-- **A loop that holds for no value is missing the same whatever the value**, and once that is drawn the value can be
anything. -/
theorem drift (c m : K) (x : K) :
    (∃ w : Drawn Bool Set.univ → K, w (.old false) = x ∧ w (.old true) = c ∧ w (.missing ⟨(), trivial⟩) = m ∧
      ∀ j, (draw .split drifting Set.univ j).Holds (ring K).join w) ↔ m = -c := by
  constructor
  · rintro ⟨w, rfl, rfl, rfl, hw⟩
    have h : w (.got _) = w (.old false) + w (.old true) := ((draw_holds_iff.1 hw).2 ⟨(), trivial⟩).1
    rw [missing_eq hw, h]
    change w (.old false) - _ = _
    ring
  · rintro rfl
    obtain ⟨w, hv, hw⟩ := (drawn_iff (S := Set.univ) (G := drifting) completes_split
      (fun b => cond b c x)).2 fun _ _ => trivial
    have hv (b : Bool) : w (.old b) = cond b c x := congrFun hv b
    have h : w (.got _) = w (.old false) + w (.old true) := ((draw_holds_iff.1 hw).2 ⟨(), trivial⟩).1
    refine ⟨w, hv false, hv true, ?_, hw⟩
    rw [missing_eq hw, h]
    change w (.old false) - _ = _
    rw [hv false, hv true]
    simp

end Ring

/-- `2 + 2 = 5 = 3 + 3`: the places are the numbers themselves. -/
def twosAndThrees : Bool → Closing ℤ
  | false => ⟨.split, 2, 2, 5⟩
  | true => ⟨.split, 3, 3, 5⟩

/-- The twos are missing `1`, and the threes `-1`. -/
theorem twosAndThrees_missing {w : Drawn ℤ Set.univ → ℤ} (h : w ∘ .old = id)
    (hw : ∀ j, (draw .split twosAndThrees Set.univ j).Holds (Distinctions.ring ℤ).join w) :
    w (.missing ⟨false, trivial⟩) = 1 ∧ w (.missing ⟨true, trivial⟩) = -1 := by
  have h (n : ℤ) : w (.old n) = n := congrFun h n
  have g₁ : w (.got ⟨false, trivial⟩) = w (.old 2) + w (.old 2) := ((draw_holds_iff.1 hw).2 ⟨false, trivial⟩).1
  have g₂ : w (.got ⟨true, trivial⟩) = w (.old 3) + w (.old 3) := ((draw_holds_iff.1 hw).2 ⟨true, trivial⟩).1
  rw [missing_eq hw, missing_eq hw, g₁, g₂]
  change w (.old 5) - _ = _ ∧ w (.old 5) - _ = _
  simp only [h]
  norm_num

end Distinctions
