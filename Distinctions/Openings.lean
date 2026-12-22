import Distinctions.Graph
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The smallest recipes: opening one pair

A pair closes twice, by `+` to `s` and by `*` to `p`. Here that is run upward: given `s` and `p`, open a new
pair closing to them. The recipe is the two closings, and the result is everything reached from the pair by
adding and multiplying. Ordinary arithmetic is borrowed.

From `0` and `1` alone there are four recipes. All four are listed, and then all sixty-four with a second
opening, whose closings may also use the first pair.
-/

namespace Distinctions

/-- What a new pair with sum `s` and product `p` generates over `R`. -/
abbrev Opening (R : Type*) [CommRing R] (s p : R) := QuadraticAlgebra R (-p) s

namespace Opening

variable {R : Type*} [CommRing R] {s p : R}

/-- One side of the new pair. -/
def here (s p : R) : Opening R s p := ⟨0, 1⟩

/-- The other side. -/
def there (s p : R) : Opening R s p := ⟨s, -1⟩

theorem closes_add (s p : R) : here s p + there s p = algebraMap R _ s := by
  ext <;> simp [here, there, QuadraticAlgebra.algebraMap_eq]

theorem closes_mul (s p : R) : here s p * there s p = algebraMap R _ p := by
  ext <;> simp [here, there, QuadraticAlgebra.algebraMap_eq]

/-- **The size of a point.** Multiplying `x + y a` by its mirror image `x + y b` leaves `x² + s x y + p y²`. -/
theorem size (x y : R) :
    (algebraMap R (Opening R s p) x + algebraMap R _ y * here s p) *
      (algebraMap R _ x + algebraMap R _ y * there s p) =
      algebraMap R _ (x ^ 2 + s * x * y + p * y ^ 2) := by
  ext <;> simp [here, there, QuadraticAlgebra.algebraMap_eq] <;> ring

/-- The gap between the two sides squares to `s² - 4p`. Its sign says which kind of plane this is. -/
theorem gap_sq (s p : R) :
    (here s p - there s p) ^ 2 = algebraMap R _ (s ^ 2 - 4 * p) := by
  rw [pow_two]
  ext <;> simp [here, there, QuadraticAlgebra.algebraMap_eq] <;> ring

/-! ## The four recipes from `0` and `1` -/

/-- Sum `0`, product `1`: a quarter turn. The Gaussian integers. -/
theorem quarter_turn : here (0 : ℤ) 1 ^ 2 = -1 := by decide

/-- Sum `1`, product `1`: a sixth of a turn. The Eisenstein integers. -/
theorem sixth_turn : here (1 : ℤ) 1 ^ 3 = -1 := by decide

/-- Sum `1`, product `0`: two separate worlds, neither side `0` or `1`. The split numbers. -/
theorem separate : here (1 : ℤ) 0 * there 1 0 = 0 ∧ here (1 : ℤ) 0 ^ 2 = here 1 0 := by decide

/-- Sum `0`, product `0`: something that is not `0` and squares to `0`. The dual numbers. -/
theorem null : here (0 : ℤ) 0 ^ 2 = 0 ∧ here (0 : ℤ) 0 ≠ 0 := by decide

/-- **The two turns together make a twelfth of a turn**, whose third power is the one and whose second power is
the other. So the recipes `(0, 1)` and `(1, 1)` together generate the `ℤ[ζ₁₂]` lattice. -/
theorem twelfth_turn {A : Type*} [CommRing A] {i u : A} (hi : i ^ 2 = -1) (hu : u ^ 2 = u - 1) :
    (i * (1 - u)) ^ 4 - (i * (1 - u)) ^ 2 + 1 = 0 ∧ (i * (1 - u)) ^ 3 = i ∧ (i * (1 - u)) ^ 2 = u := by
  have h2 : (i * (1 - u)) ^ 2 = u := by linear_combination (1 - u) ^ 2 * hi - hu
  refine ⟨?_, ?_, h2⟩
  · rw [show (i * (1 - u)) ^ 4 = ((i * (1 - u)) ^ 2) ^ 2 by ring, h2]
    linear_combination hu
  · rw [show (i * (1 - u)) ^ 3 = (i * (1 - u)) ^ 2 * (i * (1 - u)) by ring, h2]
    linear_combination -i * hu

/-! ## Two openings: all sixty-four

Names are for the result over the real numbers. A plane is `turning` (`ℂ`), `split` (`ℝ × ℝ`) or `null`
(`ℝ[ε]`) as `s² - 4p` is negative, positive or zero. A second opening over a `split` plane is one over each half. -/

/-- The kinds of plane. -/
inductive Plane | turning | split | null
  deriving DecidableEq, Repr

/-- The plane with this `s² - 4p`. -/
def Plane.of (d : ℤ) : Plane := if d < 0 then .turning else if d = 0 then .null else .split

/-- What two openings make. -/
inductive Double
  /-- `ℂ × ℂ`: the tessarines. -/
  | tessarine
  /-- `ℂ[ε]`. -/
  | turningNull
  /-- Two planes side by side, not both turning. -/
  | beside (x y : Plane)
  /-- `ℝ[t]/t⁴`. -/
  | deepNull
  /-- `ℝ[x, y]/(x², y²)`. -/
  | twoNulls
  deriving DecidableEq, Repr

/-- The real form of the opening with `s² - 4p = x + y a` over the opening `(s, p)`, `s` and `p` in `{0, 1}`. -/
def Double.of (s p : ℤ) (d : Opening ℤ s p) : Double :=
  match Plane.of (s ^ 2 - 4 * p) with
  | .turning => if d = 0 then .turningNull else .tessarine
  | .split =>
    -- the first pair is `{0, 1}` in one half and `{1, 0}` in the other
    match Plane.of d.re, Plane.of (d.re + d.im) with
    | .turning, .turning => .tessarine
    | x, y => .beside x y
  | .null =>
    if d.re < 0 then .turningNull
    else if 0 < d.re then .beside .null .null
    else if d.im = 0 then .twoNulls else .deepNull

/-- The four values available for the second pair's closings: `0`, `1` and the two sides of the first. -/
def available (s p : ℤ) : List (Opening ℤ s p) := [0, 1, here s p, there s p]

/-- Every recipe of two openings, by its result. -/
def doubles : List Double :=
  [((0 : ℤ), (0 : ℤ)), (0, 1), (1, 0), (1, 1)].flatMap fun c =>
    (available c.1 c.2).flatMap fun s => (available c.1 c.2).map fun p =>
      Double.of c.1 c.2 (s * s - (p + p + p + p))

set_option maxRecDepth 4000 in
/-- **Tessarines are the commonest result of two openings**: 34 of 64. -/
theorem doubles_count : doubles.length = 64 ∧ doubles.count .tessarine = 34 ∧
    doubles.count .turningNull = 6 ∧ doubles.count .deepNull = 6 ∧ doubles.count .twoNulls = 3 ∧
    doubles.count (.beside .split .split) = 1 := by decide

end Opening

end Distinctions
