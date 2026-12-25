import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Ticks.Character

/-!
# Distance, when every step is as long as every other

`x`, `y`, `z` count the steps `a`, `b` and `c` between two places. A squared length is a quadratic form in them, six numbers, and nothing
in the constraints says which. Say one thing more: **every step is one long**.

* In the **face-centred cubic** lattice that settles it (`fcc_length`). It has six steps, each with its reverse, and they fix all six numbers. The angles come with it.
* What it settles on is ordinary distance in space (`fcc_is_space`).
* In the **cubic** lattice it does not (`cubic_open`): three steps leave the three angles between them unsaid.
-/

namespace Ticks

/-- Any squared length: a quadratic form in the counts of three steps. -/
structure Form where
  xx : ℚ
  yy : ℚ
  zz : ℚ
  xy : ℚ
  yz : ℚ
  zx : ℚ

def Form.at_ (q : Form) (x y z : ℚ) : ℚ :=
  q.xx * x ^ 2 + q.yy * y ^ 2 + q.zz * z ^ 2 + q.xy * (x * y) + q.yz * (y * z) + q.zx * (z * x)

/-- The squared length in a face-centred cubic lattice, in steps. -/
def fccLength (x y z : ℚ) : ℚ := x ^ 2 + y ^ 2 + z ^ 2 + x * y + y * z + z * x

/-- **Equal steps are enough**: if the six steps are one long, every length is settled. -/
theorem fcc_length (q : Form) (a : q.at_ 1 0 0 = 1) (b : q.at_ 0 1 0 = 1) (c : q.at_ 0 0 1 = 1)
    (ab : q.at_ (-1) 1 0 = 1) (ac : q.at_ (-1) 0 1 = 1) (bc : q.at_ 0 (-1) 1 = 1) (x y z : ℚ) :
    q.at_ x y z = fccLength x y z := by
  simp only [Form.at_] at *
  have h1 : q.xx = 1 := by linarith
  have h2 : q.yy = 1 := by linarith
  have h3 : q.zz = 1 := by linarith
  have h4 : q.xy = 1 := by linarith
  have h5 : q.zx = 1 := by linarith
  have h6 : q.yz = 1 := by linarith
  rw [h1, h2, h3, h4, h5, h6, fccLength]; ring

/-- **It is ordinary distance.** With `a = (1, 1, 0)`, `b = (1, 0, 1)` and `c = (0, 1, 1)` in space, whose own length squared is 2, it is
Pythagoras. -/
theorem fcc_is_space (x y z : ℚ) : 2 * fccLength x y z = (x + y) ^ 2 + (x + z) ^ 2 + (y + z) ^ 2 := by
  unfold fccLength; ring

/-- **In a cubic lattice equal steps are not enough**: two lengths agree on every step, and not on a diagonal. -/
theorem cubic_open : ∃ q r : Form,
    (q.at_ 1 0 0 = 1 ∧ q.at_ 0 1 0 = 1 ∧ q.at_ 0 0 1 = 1) ∧ (r.at_ 1 0 0 = 1 ∧ r.at_ 0 1 0 = 1 ∧ r.at_ 0 0 1 = 1) ∧
      q.at_ 1 1 0 ≠ r.at_ 1 1 0 :=
  ⟨⟨1, 1, 1, 0, 0, 0⟩, ⟨1, 1, 1, 1, 0, 0⟩, by norm_num [Form.at_]⟩

namespace Character

/-- What a step changes, for this character: the scalar, and then each plane. -/
def change (c : Character) (step : ℕ) : Option (List ℚ) := do
  let l ← c.links.find? (·.step = step)
  return ((c.read l.dst).scalar - (c.read l.src).scalar : ℤ) :: ((c.read l.dst).turns.less (c.read l.src).turns)

def det (u v w : ℚ × ℚ × ℚ) : ℚ :=
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) - u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) + u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

/-- **The squared distance between two places in a face-centred cubic lattice, in steps, from their coordinates alone** and what this character
finds the first three steps to change. How many of each step apart they are is what gives that difference in the scalar and two planes. -/
def distance2 (c : Character) (p q : Obs) : Option ℚ := do
  let a ← c.change 0
  let b ← c.change 1
  let d ← c.change 2
  let far : List ℚ := ((c.read q).scalar - (c.read p).scalar : ℤ) :: ((c.read q).turns.less (c.read p).turns)
  let n := c.planes + 1
  let rows := (List.range n).flatMap fun j ↦ (List.range j).filterMap fun i ↦ if i = 0 then none else some (i, j)
  let at3 (u : List ℚ) (r : ℕ × ℕ) : ℚ × ℚ × ℚ := (u.getD 0 0, u.getD r.1 0, u.getD r.2 0)
  let r ← rows.find? fun r ↦ det (at3 a r) (at3 b r) (at3 d r) ≠ 0
  let whole := det (at3 a r) (at3 b r) (at3 d r)
  return fccLength (det (at3 far r) (at3 b r) (at3 d r) / whole) (det (at3 a r) (at3 far r) (at3 d r) / whole)
    (det (at3 a r) (at3 b r) (at3 far r) / whole)

end Character

end Ticks
