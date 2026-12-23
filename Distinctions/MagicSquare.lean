import Distinctions.Couplings

/-!
# Nine steps that cannot all have values

Take two coupled systems side by side: `a`, `b` in one and `c`, `d` in the other, where everything in one commutes with
everything in the other. Nine steps made from them stand in a square:

|       |       |                 |
|-------|-------|-----------------|
| `a`   | `c`   | `a * c`         |
| `d`   | `b`   | `b * d`         |
| `a * d` | `b * c` | `a * d * (b * c)` |

* In each row and each column the three steps commute, so there is no question of order (`commute`).
* Each row multiplies to `1`, and so do two columns. The last column multiplies to `-1` (`lines`).
* No nine numbers do the same (`no_values`), since the rows and the columns use the same nine.

So each line can be read by itself and all six cannot be read at once. With one pair this cannot happen, because steps
that all commute are already values. This is the square of Mermin and Peres.
-/

namespace Distinctions

namespace MagicSquare

variable {A : Type*} [Ring A] {a b c d : A}

/-- Two systems of quarter turns, each step of one commuting with each of the other. -/
structure Beside (a b c d : A) : Prop where
  left : Coupled 0 1 0 1 0 a b
  right : Coupled 0 1 0 1 0 c d
  ac : a * c = c * a
  ad : a * d = d * a
  bc : b * c = c * b
  bd : b * d = d * b

/-- The nine steps. -/
def square (a b c d : A) : Fin 3 → Fin 3 → A :=
  ![![a, c, a * c], ![d, b, b * d], ![a * d, b * c, a * d * (b * c)]]

/-- Two such systems exist: quaternions multiplied from the left, and from the right. -/
theorem exists_beside : Beside (A := Matrix (Fin 4) (Fin 4) ℤ)
    !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0] !![0, 0, -1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, -1, 0, 0]
    !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0] !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] := by
  constructor
  · constructor <;> decide
  · constructor <;> decide
  all_goals decide

-- One set of rules sorts every product, and no single line needs them all.
set_option linter.unusedSimpArgs false in
/-- What each line multiplies to: `1` for each row and for the first two columns, and `-1` for the last. -/
theorem lines (h : Beside a b c d) :
    (∀ i, square a b c d i 0 * square a b c d i 1 * square a b c d i 2 = 1) ∧
      square a b c d 0 0 * square a b c d 1 0 * square a b c d 2 0 = 1 ∧
      square a b c d 0 1 * square a b c d 1 1 * square a b c d 2 1 = 1 ∧
      square a b c d 0 2 * square a b c d 1 2 * square a b c d 2 2 = -1 := by
  obtain ⟨ha, hb, hab⟩ := Coupled.quaternion_anticommute h.left
  obtain ⟨hc, hd, hcd⟩ := Coupled.quaternion_anticommute h.right
  have hac := h.ac
  have had := h.ad
  have hbc := h.bc
  have hbd := h.bd
  have hba : b * a = -(a * b) := by rw [hab, neg_neg]
  have hdc : d * c = -(c * d) := by rw [hcd, neg_neg]
  have l : ∀ {x y : A}, x * y = -1 → ∀ z, x * (y * z) = -z := fun h z => by rw [← mul_assoc, h, neg_one_mul]
  have s : ∀ {x y : A}, x * y = y * x → ∀ z, y * (x * z) = x * (y * z) := fun h z => by
    rw [← mul_assoc, ← h, mul_assoc]
  have n : ∀ {x y : A}, y * x = -(x * y) → ∀ z, y * (x * z) = -(x * (y * z)) := fun h z => by
    rw [← mul_assoc, h, neg_mul, mul_assoc]
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · fin_cases i <;>
      simp [square, mul_assoc, ha, hb, hc, hd, hba, hdc, ← hac, ← had, ← hbc, ← hbd, l ha, l hb, l hc, l hd, s hac, s had,
        s hbc, s hbd, n hba, n hdc]
  all_goals
    simp [square, mul_assoc, ha, hb, hc, hd, hba, hdc, ← hac, ← had, ← hbc, ← hbd, l ha, l hb, l hc, l hd, s hac, s had,
      s hbc, s hbd, n hba, n hdc]

set_option linter.unusedSimpArgs false in
/-- **In each line the steps commute.** -/
theorem commute (h : Beside a b c d) (i j k : Fin 3) :
    square a b c d i j * square a b c d i k = square a b c d i k * square a b c d i j ∧
      square a b c d j i * square a b c d k i = square a b c d k i * square a b c d j i := by
  obtain ⟨ha, hb, hab⟩ := Coupled.quaternion_anticommute h.left
  obtain ⟨hc, hd, hcd⟩ := Coupled.quaternion_anticommute h.right
  have hac := h.ac
  have had := h.ad
  have hbc := h.bc
  have hbd := h.bd
  have hba : b * a = -(a * b) := by rw [hab, neg_neg]
  have hdc : d * c = -(c * d) := by rw [hcd, neg_neg]
  have l : ∀ {x y : A}, x * y = -1 → ∀ z, x * (y * z) = -z := fun h z => by rw [← mul_assoc, h, neg_one_mul]
  have s : ∀ {x y : A}, x * y = y * x → ∀ z, y * (x * z) = x * (y * z) := fun h z => by
    rw [← mul_assoc, ← h, mul_assoc]
  have n : ∀ {x y : A}, y * x = -(x * y) → ∀ z, y * (x * z) = -(x * (y * z)) := fun h z => by
    rw [← mul_assoc, h, neg_mul, mul_assoc]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [square, mul_assoc, ha, hb, hc, hd, hba, hdc, ← hac, ← had, ← hbc, ← hbd, l ha, l hb, l hc, l hd, s hac, s had,
      s hbc, s hbd, n hba, n hdc]

/-- **No nine values multiply the same way**, in any numbers that commute and where `1` is not `-1`. Nothing is asked of
the values themselves. -/
theorem no_values {K : Type*} [CommRing K] (h : (1 : K) ≠ -1) :
    ¬ ∃ v : Fin 3 → Fin 3 → K, (∀ i, v i 0 * v i 1 * v i 2 = 1) ∧ v 0 0 * v 1 0 * v 2 0 = 1 ∧
      v 0 1 * v 1 1 * v 2 1 = 1 ∧ v 0 2 * v 1 2 * v 2 2 = -1 := by
  rintro ⟨v, hr, h₀, h₁, h₂⟩
  apply h
  calc (1 : K) = (v 0 0 * v 0 1 * v 0 2) * (v 1 0 * v 1 1 * v 1 2) * (v 2 0 * v 2 1 * v 2 2) := by
        rw [hr, hr, hr]; ring
    _ = (v 0 0 * v 1 0 * v 2 0) * (v 0 1 * v 1 1 * v 2 1) * (v 0 2 * v 1 2 * v 2 2) := by ring
    _ = -1 := by rw [h₀, h₁, h₂]; ring

end MagicSquare

end Distinctions
