import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Ticks.Character

/-!
# When another plane is needed

`far` is any relation read as "half a turn apart".

* **How many planes it takes** (`fits_iff`): places can be given turns in `k` planes, so that all that must be half a turn apart
  are, exactly when they can be sorted into `2 ^ k` sorts with no two of one sort apart. A plane is one yes or no.
* **A triangle does not fit in one plane** (`triangle_needs_two`), and fits in two (`triangle_fits`), as four mutually apart do.
  Five need a third (`five_need_three`).
* **The planes are orthogonal and real** (`half_turns`): in space, half turns about two axes at right angles are half a turn from
  each other too, about the third axis. So with no turn at all, they are four places each half a turn from the rest.
* **There is no preferred way round** (`mirror`): with every turn reversed, exactly the same constraints hold.
-/

namespace Ticks

/-- A side of each plane: whether the number of whole half turns is even. -/
def side (v : Coordinate) (k : ℕ) : Bool := decide (Even ⌊2 * v.turns.at_ k⌋)

theorem side_ne {a b : Coordinate} {k : ℕ} (h : a.gap b k = 1 / 2) : side a k ≠ side b k := by
  unfold Coordinate.gap at h
  unfold side
  rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1 / 2) |>.mp h with h | h
  · have : 2 * a.turns.at_ k = 2 * b.turns.at_ k + 1 := by linarith
    rw [this, Int.floor_add_one, Ne, decide_eq_decide, Int.even_add_one]
    tauto
  · have : 2 * b.turns.at_ k = 2 * a.turns.at_ k + 1 := by linarith
    rw [this, Int.floor_add_one, Ne, decide_eq_decide, Int.even_add_one]
    tauto

/-- Turns in at most `k` planes that hold everything in `far` half a turn apart. -/
def Fits {P : Type*} (far : P → P → Prop) (k : ℕ) : Prop :=
  ∃ v : P → Coordinate, (∀ p, (v p).turns.length ≤ k) ∧ ∀ p q, far p q → Rel.anti.Holds (v p) (v q)

/-- **How many planes it takes.** -/
theorem fits_iff {P : Type*} (far : P → P → Prop) (k : ℕ) :
    Fits far k ↔ ∃ sort : P → Fin k → Bool, ∀ p q, far p q → sort p ≠ sort q := by
  constructor
  · rintro ⟨v, short, h⟩
    refine ⟨fun p i ↦ side (v p) i, fun p q hpq e ↦ ?_⟩
    obtain ⟨_, i, hi, hg⟩ := h p q hpq
    have : i < k := lt_of_lt_of_le (List.mem_range.mp hi) (max_le (short p) (short q))
    exact side_ne hg (congrFun e ⟨i, this⟩)
  · rintro ⟨sort, h⟩
    refine ⟨fun p ↦ ⟨0, List.ofFn fun i ↦ if sort p i then 1 / 2 else 0⟩, fun p ↦ by simp, fun p q hpq ↦ ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (h p q hpq)
    simp only [Rel.Holds, List.length_ofFn, max_self, List.mem_range, Coordinate.gap, Turns.at_]
    refine ⟨fun j hj ↦ ?_, i, i.2, ?_⟩
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, dite_true, Option.getD_some]
      split <;> split <;> norm_num
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.2, dite_true, Option.getD_some, Fin.eta]
      cases hp : sort p i <;> cases hq : sort q i <;> simp_all

/-- So `m` places that are all half a turn apart fit in `k` planes exactly when `m ≤ 2 ^ k`. -/
theorem all_apart_iff (m k : ℕ) : Fits (fun p q : Fin m ↦ p ≠ q) k ↔ m ≤ 2 ^ k := by
  rw [fits_iff]
  have card : Fintype.card (Fin k → Bool) = 2 ^ k := by simp
  constructor
  · rintro ⟨s, h⟩
    have := Fintype.card_le_of_injective s fun p q e ↦ by_contra fun n ↦ h p q n e
    simpa using this
  · intro h
    obtain ⟨f⟩ : Nonempty (Fin m ↪ (Fin k → Bool)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
    exact ⟨f, fun p q n e ↦ n (f.injective e)⟩

theorem triangle_needs_two : ¬ Fits (fun p q : Fin 3 ↦ p ≠ q) 1 := by rw [all_apart_iff]; norm_num
theorem triangle_fits : Fits (fun p q : Fin 3 ↦ p ≠ q) 2 := by rw [all_apart_iff]; norm_num
theorem five_need_three : ¬ Fits (fun p q : Fin 5 ↦ p ≠ q) 2 := by rw [all_apart_iff]; norm_num

/-- A half turn of space about an axis, by the sign it gives each axis. -/
def half (axis : Fin 3) (i : Fin 3) : ℤ := if i = axis then 1 else -1

/-- **Half turns about two axes at right angles differ by the half turn about the third.** -/
theorem half_turns : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c → ∀ i, half a i * half b i = half c i := by decide

/-- Every turn reversed. -/
def Coordinate.mirror (v : Coordinate) : Coordinate := ⟨v.scalar, v.turns.map (- ·)⟩

/-- **There is no preferred way round.** -/
theorem mirror (r : Rel) (a b : Coordinate) : r.Holds a.mirror b.mirror ↔ r.Holds a b := by
  have at_neg : ∀ (t : Turns) (k : ℕ), Turns.at_ (t.map (- ·)) k = -Turns.at_ t k := by
    intro t k
    simp only [Turns.at_, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases t[k]? <;> simp
  have gap : ∀ k, a.mirror.gap b.mirror k = a.gap b k := by
    intro k
    simp only [Coordinate.gap, Coordinate.mirror, at_neg]
    rw [← abs_neg]; congr 1; ring
  cases r <;> simp [Rel.Holds, gap] <;> simp [Coordinate.mirror]

end Ticks
