import Distinctions.Undrawn

/-!
# A law that fails is an undrawn distinction

Nothing here is simplified, so nothing here needs a law. The two operations are any two functions.

* **The grid can always be followed.** Take every expression as a place, and close every pair of them both ways. Whatever
  the operations do, there is exactly one way to give the places values, from any values at the start (`follow_iff`).
* **A law is one more closing**: it says that two routes arrive at one place. That closing is the only one that can fail
  (`only_the_meeting`).
* **Where it fails, a distinction is missing, and with it drawn every closing holds** (`law_drawn`). What is missing is
  nothing, everywhere, exactly when the law is true (`law_iff`).

So a law is a loop that comes home, and what is missing says by how much one does not. For subtraction, grouping is missing
`2c` and order `2(b - a)` (`sub_grouping`, `sub_order`).
-/

namespace Distinctions

/-- A way to put values together: start somewhere, or close two routes one way. No two routes are the same because of a
law. -/
inductive Route (N : Type*)
  | start (n : N)
  | close (o : Op) (l r : Route N)

namespace Route

variable {N V : Type*} (J : Op → V → V → V)

/-- Where a route arrives. -/
def arrive (ρ : N → V) : Route N → V
  | start n => ρ n
  | close o l r => J o (arrive ρ l) (arrive ρ r)

/-- The grid: every two routes closed, both ways, each to a place of its own. -/
def grid : Op × Route N × Route N → Closing (Route N) := fun i => ⟨i.1, i.2.1, i.2.2, .close i.1 i.2.1 i.2.2⟩

variable {J}

/-- **You can follow the grid no matter what**: every closing of it holds exactly when the places have the values their
routes arrive at. -/
theorem follow_iff (v : Route N → V) : (∀ i, (grid i).Holds J v) ↔ v = arrive J (v ∘ start) := by
  constructor
  · intro h
    funext r
    induction r with
    | start n => rfl
    | close o l r hl hr =>
      have h : J o (v l) (v r) = v (.close o l r) := h (o, l, r)
      rw [← h, arrive, ← hl, ← hr]
  · intro h i
    change J i.1 (v i.2.1) (v i.2.2) = v (.close i.1 i.2.1 i.2.2)
    rw [h]; rfl

/-- The grid with one more closing, which says that `l` and `r` closed by `o` arrive where `t` does. -/
def meeting (o : Op) (l r t : Route N) : Option (Op × Route N × Route N) → Closing (Route N)
  | none => ⟨o, l, r, t⟩
  | some i => grid i

variable {o o' : Op} {l r t : Route N}

/-- **Only the law can fail**, and it does where the two routes arrive at different values. -/
theorem only_the_meeting (ρ : N → V) (i) :
    ¬ (meeting o l r t i).Holds J (arrive J ρ) ↔ i = none ∧ arrive J ρ (.close o l r) ≠ arrive J ρ t := by
  cases i with
  | none => simp [meeting, Closing.Holds, arrive]
  | some i => simp [meeting, grid, Closing.Holds, arrive]

/-- **A law that fails is an undrawn distinction.** Draw it where the routes meet, and the whole grid holds, with every
route arriving where it did. -/
theorem law_drawn (h : Completes J o') (ρ : N → V) :
    ∃ w : Drawn (Route N) {none} → V, w ∘ .old = arrive J ρ ∧ ∀ j, (draw o' (meeting o l r t) {none} j).Holds J w :=
  (drawn_iff h _).2 fun i hi => ((only_the_meeting ρ i).1 hi).1

/-- What is drawn joins where the one route arrives to where the other does. -/
theorem missing_joins {w : Drawn (Route N) {none} → V}
    (hw : ∀ j, (draw o' (meeting o l r t) {none} j).Holds J w) {ρ : N → V} (h : w ∘ .old = arrive J ρ) :
    J o' (arrive J ρ (.close o l r)) (w (.missing ⟨none, rfl⟩)) = arrive J ρ t := by
  obtain ⟨h₁, h₂⟩ := (draw_holds_iff.1 hw).2 ⟨none, rfl⟩
  have h (s : Route N) : w (.old s) = arrive J ρ s := congrFun h s
  change w (.got _) = J o (w (.old l)) (w (.old r)) at h₁
  change J o' _ _ = w (.old t) at h₂
  rw [h₁, h, h, h] at h₂
  exact h₂

/-- **A law is true exactly when nothing is ever missing.** -/
theorem law_iff (hc : Completes J o') (hs : Settles J o') {e : V} (he : ∀ x, J o' x e = x) :
    (∀ ρ : N → V, arrive J ρ (.close o l r) = arrive J ρ t) ↔
      ∀ (ρ : N → V) (w : Drawn (Route N) {none} → V), w ∘ .old = arrive J ρ →
        (∀ j, (draw o' (meeting o l r t) {none} j).Holds J w) → w (.missing ⟨none, rfl⟩) = e := by
  constructor
  · intro h ρ w hv hw
    exact hs _ _ _ (by rw [missing_joins hw hv, he, h])
  · intro h ρ
    obtain ⟨w, hv, hw⟩ := law_drawn (o := o) (l := l) (r := r) (t := t) hc ρ
    rw [← missing_joins hw hv, h ρ w hv hw, he]

/-! ## Subtraction, which has neither law -/

/-- `+`, and `-` in the place of `*`. -/
def minus : Op → ℤ → ℤ → ℤ
  | .split => fun x y => x + y
  | .polarize => fun x y => x - y

variable {ρ : N → ℤ} {a b c : Route N} {w : Drawn (Route N) {none} → ℤ}

/-- `(a - b) - c` is `2c` short of `a - (b - c)`. -/
theorem sub_grouping (hv : w ∘ .old = arrive minus ρ) (hw : ∀ j, (draw .split
    (meeting .polarize (.close .polarize a b) c (.close .polarize a (.close .polarize b c))) {none} j).Holds minus w) :
    w (.missing ⟨none, rfl⟩) = 2 * arrive minus ρ c := by
  have h := missing_joins hw hv
  simp only [arrive, minus] at h
  linear_combination h

/-- `a - b` is `2(b - a)` short of `b - a`. -/
theorem sub_order (hv : w ∘ .old = arrive minus ρ) (hw : ∀ j, (draw .split
    (meeting .polarize a b (.close .polarize b a)) {none} j).Holds minus w) :
    w (.missing ⟨none, rfl⟩) = 2 * (arrive minus ρ b - arrive minus ρ a) := by
  have h := missing_joins hw hv
  simp only [arrive, minus] at h
  linear_combination h

end Route

end Distinctions
