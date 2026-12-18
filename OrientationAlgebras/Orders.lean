import OrientationAlgebras.Exact

/-!
# The maximal orders and their units

The integer quadruples of `Twisted.lean` are not the largest ring of integers either algebra has. Each has a
*maximal order*, which allows certain halves:

* **Hurwitz** (in Hamilton's algebra): `(w + x·i + y·j + z·k)/2` with `w, x, y, z` all of one parity.
* **Eisenstein** (in `(−3, −1)`): `u + v·j` with `u, v` in `ℤ[ω]`, `ω = (1 + i)/2`, `ω⁶ = 1`. In coordinates,
  `(w + x·i + y·j + z·k)/2` with `w ≡ x` and `y ≡ z` mod 2.

That these two are maximal is established (each has the discriminant of its algebra, 2 and 3), and is not
formalized here.

Nothing is divided: an element is stored *doubled*, `D = 2q`. A unit is `N(q) = 1`, so `N(D) = 4`, and a product
of units is `D·E = 2·F` with `F` again doubled. Every turn is unchanged by the doubling, since the cosine is
the ratio `c/N` and both scale by 4.

## What is proved

| | Hurwitz | Eisenstein |
|---|---|---|
| units | 24 (`hurwitz_card`) | 12 (`eisenstein_card`) |
| units with no halves | 8 (`hurwitz_whole`) | 4 (`eisenstein_whole`) |
| distinct turns | 12 (`hurwitz_turns`) | 6 (`eisenstein_turns`) |
| identity, halves, thirds | 1, 3, 8 (`hurwitz_kinds`) | 1, 3, 2 (`eisenstein_kinds`) |
| group of turns | tetrahedral, `A₄` | dihedral, `D₃` |

* The lists are complete: every element of the order with norm 1 is on its list (`hurwitz_complete`,
  `eisenstein_complete`), and the units are closed under the product (`hurwitz_closed`, `eisenstein_closed`).
* Two units give the same turn exactly when they are equal or opposite (`hurwitz_turn_iff`,
  `eisenstein_turn_iff`). So the turns are half the units.
* Neither order has a unit that is a quarter or a sixth turn: the counts of each kind add up to all the units.
  Hamilton's quarter turn `1 + k` and the Eisenstein sixth turn `3 + i` are exact, but they have norm 2 and 12.
  They are turns with a scale, not units.
-/

namespace OrientationAlgebras

open Quat

variable {a b : ℤ}

/-- Coordinates from `−2` to `2`. -/
def range5 : List ℤ := [-2, -1, 0, 1, 2]

/-- Every quadruple with coordinates from `−2` to `2`. -/
def box : List (Quat a b) :=
  range5.flatMap fun w => range5.flatMap fun x => range5.flatMap fun y => range5.map fun z => ⟨w, x, y, z⟩

theorem mem_box {D : Quat a b} (hw : -2 ≤ D.w ∧ D.w ≤ 2) (hx : -2 ≤ D.x ∧ D.x ≤ 2)
    (hy : -2 ≤ D.y ∧ D.y ≤ 2) (hz : -2 ≤ D.z ∧ D.z ≤ 2) : D ∈ box := by
  obtain ⟨w, x, y, z⟩ := D
  dsimp only at hw hx hy hz
  simp only [box, range5, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨w, by omega, x, by omega, y, by omega, z, by omega, rfl⟩

/-- In a definite member, a doubled unit has every coordinate between `−2` and `2`. -/
theorem unit_bounds (ha : a < 0) (hb : b < 0) {D : Quat a b} (h : nrm D = 4) :
    (-2 ≤ D.w ∧ D.w ≤ 2) ∧ (-2 ≤ D.x ∧ D.x ≤ 2) ∧ (-2 ≤ D.y ∧ D.y ≤ 2) ∧ (-2 ≤ D.z ∧ D.z ≤ 2) := by
  simp only [nrm] at h
  have hx : 0 ≤ (-a - 1) * D.x ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
  have hy : 0 ≤ (-b - 1) * D.y ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
  have hab : 1 ≤ a * b := by nlinarith
  have hz : 0 ≤ (a * b - 1) * D.z ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
  have hw2 := sq_nonneg D.w
  have hx2 := sq_nonneg D.x
  have hy2 := sq_nonneg D.y
  have hz2 := sq_nonneg D.z
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- Half of each coordinate. -/
def halve (D : Quat a b) : Quat a b := ⟨D.w / 2, D.x / 2, D.y / 2, D.z / 2⟩

/-- The turn of a doubled element on `i`, `j` and `k`. -/
def turns (D : Quat a b) : Quat a b × Quat a b × Quat a b :=
  (turn D ⟨0, 1, 0, 0⟩, turn D ⟨0, 0, 1, 0⟩, turn D ⟨0, 0, 0, 1⟩)

/-- The opposite. -/
def neg (D : Quat a b) : Quat a b := ⟨-D.w, -D.x, -D.y, -D.z⟩

/-- No halves: every coordinate of the doubled element is even. -/
abbrev IsWhole (D : Quat a b) : Prop := D.w % 2 = 0 ∧ D.x % 2 = 0 ∧ D.y % 2 = 0 ∧ D.z % 2 = 0

/-! ## Hurwitz -/

/-- The Hurwitz order, doubled: all four coordinates of one parity. -/
abbrev IsHurwitz (D : Hamilton) : Prop := D.w % 2 = D.x % 2 ∧ D.x % 2 = D.y % 2 ∧ D.y % 2 = D.z % 2

/-- The Hurwitz units, doubled. -/
def hurwitzUnits : List Hamilton := box.filter fun D => decide (IsHurwitz D ∧ nrm D = 4)

theorem hurwitz_card : hurwitzUnits.length = 24 := by decide

theorem hurwitz_whole : (hurwitzUnits.filter fun D => decide (IsWhole D)).length = 8 := by decide

/-- **Every Hurwitz element of norm 1 is on the list.** -/
theorem hurwitz_complete {D : Hamilton} (h : IsHurwitz D) (hn : nrm D = 4) : D ∈ hurwitzUnits := by
  obtain ⟨hw, hx, hy, hz⟩ := unit_bounds (by norm_num) (by norm_num) hn
  simp only [hurwitzUnits, List.mem_filter, decide_eq_true_eq]
  exact ⟨mem_box hw hx hy hz, h, hn⟩

/-- **The units are closed under the product.** -/
theorem hurwitz_closed : ∀ D ∈ hurwitzUnits, ∀ E ∈ hurwitzUnits,
    mul D E = smul 2 (halve (mul D E)) ∧ halve (mul D E) ∈ hurwitzUnits := by decide

/-- **Two units turn alike exactly when they are equal or opposite.** -/
theorem hurwitz_turn_iff : ∀ D ∈ hurwitzUnits, ∀ E ∈ hurwitzUnits,
    (turns D = turns E ↔ D = E ∨ D = neg E) := by decide

theorem hurwitz_turns : (hurwitzUnits.map turns).dedup.length = 12 := by decide

/-- One identity, three half turns and eight thirds, in pairs of units: the tetrahedral group. -/
theorem hurwitz_kinds :
    (hurwitzUnits.filter fun D => decide (cosNum D = nrm D)).length = 2 ∧
    (hurwitzUnits.filter fun D => decide (IsHalf D)).length = 6 ∧
    (hurwitzUnits.filter fun D => decide (IsThird D)).length = 16 := by decide

/-! ## Eisenstein -/

/-- The Eisenstein order, doubled: `w ≡ x` and `y ≡ z` mod 2. -/
abbrev IsEisensteinOrder (D : Eisenstein) : Prop := D.w % 2 = D.x % 2 ∧ D.y % 2 = D.z % 2

/-- The units of the Eisenstein order, doubled. -/
def eisensteinUnits : List Eisenstein := box.filter fun D => decide (IsEisensteinOrder D ∧ nrm D = 4)

theorem eisenstein_card : eisensteinUnits.length = 12 := by decide

theorem eisenstein_whole : (eisensteinUnits.filter fun D => decide (IsWhole D)).length = 4 := by decide

/-- **Every element of the Eisenstein order with norm 1 is on the list.** -/
theorem eisenstein_complete {D : Eisenstein} (h : IsEisensteinOrder D) (hn : nrm D = 4) :
    D ∈ eisensteinUnits := by
  obtain ⟨hw, hx, hy, hz⟩ := unit_bounds (by norm_num) (by norm_num) hn
  simp only [eisensteinUnits, List.mem_filter, decide_eq_true_eq]
  exact ⟨mem_box hw hx hy hz, h, hn⟩

theorem eisenstein_closed : ∀ D ∈ eisensteinUnits, ∀ E ∈ eisensteinUnits,
    mul D E = smul 2 (halve (mul D E)) ∧ halve (mul D E) ∈ eisensteinUnits := by decide

theorem eisenstein_turn_iff : ∀ D ∈ eisensteinUnits, ∀ E ∈ eisensteinUnits,
    (turns D = turns E ↔ D = E ∨ D = neg E) := by decide

theorem eisenstein_turns : (eisensteinUnits.map turns).dedup.length = 6 := by decide

/-- One identity, three half turns and two thirds, in pairs of units: the dihedral group `D₃`. -/
theorem eisenstein_kinds :
    (eisensteinUnits.filter fun D => decide (cosNum D = nrm D)).length = 2 ∧
    (eisensteinUnits.filter fun D => decide (IsHalf D)).length = 6 ∧
    (eisensteinUnits.filter fun D => decide (IsThird D)).length = 4 := by decide

end OrientationAlgebras
