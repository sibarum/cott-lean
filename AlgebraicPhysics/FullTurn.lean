import CottLean.T.Spin
import CottLean.T.Fraction
import AlgebraicPhysics.SpinSign

/-!
# A full turn on pairs: `+1` under the vector law, `−1` under the spinor law

H1 Step 1 of the algebraic physics engine document, with Step 2 on the shared-pairs reading.

A pair `r` stands for the physical rotation `rot r` it squares to (`Spin.lean`): `rot r` turns by
twice `r`'s angle. The pair carries no fixed reading. What differs is how a quantity transforms:

* **spinor law**, `x ↦ r ⊗ x`: the quantity turns with `r` itself, by half the physical angle;
* **vector law**, `v ↦ (r ⊗ r) ⊗ v`: the quantity turns with the square, by the whole angle.

Neither law divides out a norm, so both keep a scale as a residual. For the four Gaussian units
the scale is 1; for other pairs it is `N(r)` under the spinor law and `N(r)²` under the vector law.

## What is proved

* `halfTurn = ω`: its rotation is `−1`, the physical half turn. Two of them make `fullTurn`, whose
  rotation is the identity (`rot_fullTurn`) and which is the pair `_0 = T(0, −1)`.
* `vectorAct_fullTurn`: under the vector law the full turn is the identity on pairs.
* `spinorAct_fullTurn`, `spinorAct_fullTurn_ne`: under the spinor law it is `x ↦ −x`
  (`oplusInverse`), which moves every pair but `0ω`.
* `spinorAct_fullTurn_same_point`: on points (lines through the origin, `det = 0`) it is the
  identity. The bit it flips lives only in the pair.
* `doubleTurn`: two full turns are the identity under either law.
* The same with four quarter turns (`«1» = T(1,1)` squares to the quarter turn): the pair
  `T(0, −4)`, so `−4·x` under the spinor law and `16·v` under the vector law. The sign is the
  same; the scale is the residual the norm leaves.
* In general (`spinorAct_of_rot_eq_one`, `vectorAct_of_rot_eq_one`): any `r` whose rotation is the
  identity acts by the scale `r.q` under the spinor law and `r.q²` under the vector law. The vector
  law can only ever give a positive scale; the spinor law's sign is what the rotation forgets.

**Step 2, on the shared-pairs reading.** `−1` is one map in every product channel
(`qtimes_negOne`): every `qtimes a b` sends `(_0, x)` to `−x`. So the Eisenstein cube
`1³ = _0` (`one_sq_cube`) is not only the same symbol as `fullTurn` but the same map on
pairs (`eis_cube_acts_as_fullTurn`). This fixes one embedding, separate channels `⊗` and `eis`
on the same pairs; the tessarine and `ℤ[ζ₁₂]` embeddings are not treated. It is automatic, not
evidence: `−1` is the only nontrivial scalar unit, so any channel's `−1` would agree.
-/

namespace AlgebraicPhysics

open T

/-! ## The two laws -/

/-- The spinor law: the quantity turns with `r`. -/
def spinorAct (r x : T) : T := r ⊗ x

/-- The vector law: the quantity turns with `r`'s square. -/
def vectorAct (r v : T) : T := doubleAngle r ⊗ v

theorem otimes_zero_left (x : T) : «0» ⊗ x = x := by
  ext <;> simp [otimes, «0»]

/-! ## The full turn as two half turns -/

/-- The pair of the physical half turn. -/
def halfTurn : T := «ω»

theorem rot_halfTurn : rot halfTurn = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [halfTurn, rot, rotCos_eq, rotSin_eq, «ω»]

/-- The pair of the physical full turn. -/
def fullTurn : T := halfTurn ⊗ halfTurn

theorem fullTurn_eq : fullTurn = «_0» := by decide

theorem rot_fullTurn : rot fullTurn = 1 := by
  rw [fullTurn, rot_otimes, rot_halfTurn]; simp

/-- Under the vector law a full turn does nothing, on pairs. -/
theorem vectorAct_fullTurn (v : T) : vectorAct fullTurn v = v := by
  ext <;> simp [vectorAct, doubleAngle, fullTurn, halfTurn, otimes, «ω»]

/-- Under the spinor law a full turn is `x ↦ −x`. -/
theorem spinorAct_fullTurn (x : T) : spinorAct fullTurn x = oplusInverse x := by
  ext <;> simp [spinorAct, fullTurn, halfTurn, otimes, oplusInverse, «ω»]

/-- It moves every pair but `0ω`. -/
theorem spinorAct_fullTurn_ne {x : T} (hx : x ≠ «0ω») : spinorAct fullTurn x ≠ x := by
  rw [spinorAct_fullTurn]
  intro h
  apply hx
  have hp := congrArg T.p h; have hq := congrArg T.q h
  simp only [oplusInverse] at hp hq
  ext <;> simp [«0ω»] <;> omega

/-- On points it is the identity: `x` and `−x` lie on one line. -/
theorem spinorAct_fullTurn_same_point (x : T) : det (spinorAct fullTurn x) x = 0 := by
  rw [spinorAct_fullTurn]; simp [det, oplusInverse]; ring

/-- Two full turns are the identity under either law. -/
theorem doubleTurn (x : T) :
    spinorAct (fullTurn ⊗ fullTurn) x = x ∧ vectorAct (fullTurn ⊗ fullTurn) x = x := by
  constructor <;> ext <;>
    simp [spinorAct, vectorAct, doubleAngle, fullTurn, halfTurn, otimes, «ω»]

/-! ## The full turn as four quarter turns -/

/-- `«1» = T(1,1)` squares to the quarter turn. -/
theorem rot_one_quarter : rot «1» = !![0, -1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot, rotCos_eq, rotSin_eq, «1»] <;> norm_num

/-- Four quarter turns, as a pair. -/
def fourQuarters : T := otimesPowNat «1» 4

theorem fourQuarters_eq : fourQuarters = ⟨0, -4⟩ := by decide

theorem rot_fourQuarters : rot fourQuarters = 1 := by
  rw [fourQuarters_eq, ← rot_zero, ← rot_scale (k := -4) (by decide) 0]
  rfl

theorem spinorAct_fourQuarters (x : T) : spinorAct fourQuarters x = scale (-4) x := by
  rw [fourQuarters_eq]; ext <;> simp [spinorAct, otimes, scale]; ring

theorem vectorAct_fourQuarters (v : T) : vectorAct fourQuarters v = scale 16 v := by
  rw [fourQuarters_eq]; ext <;> simp [vectorAct, doubleAngle, otimes, scale]; ring

/-! ## Any pair whose rotation is the identity -/

theorem spinorAct_of_rot_eq_one {r : T} (hr : r ≠ «0ω») (h : rot r = 1) (x : T) :
    spinorAct r x = scale r.q x := by
  have hp := (rot_eq_one_iff hr).mp h
  ext <;> simp [spinorAct, otimes, scale, hp]; ring

theorem vectorAct_of_rot_eq_one {r : T} (hr : r ≠ «0ω») (h : rot r = 1) (v : T) :
    vectorAct r v = scale (r.q ^ 2) v := by
  have hp := (rot_eq_one_iff hr).mp h
  ext <;> simp only [vectorAct, doubleAngle, otimes, scale, hp] <;> ring

/-- The vector law's scale is always positive; the spinor law's has the sign of `r.q`. -/
theorem vectorScale_pos {r : T} (hr : r ≠ «0ω») (h : rot r = 1) : 0 < r.q ^ 2 := by
  have hp := (rot_eq_one_iff hr).mp h
  have hq : r.q ≠ 0 := by
    intro hq; apply hr; ext <;> simp [«0ω», hp, hq]
  positivity

/-! ## Step 2: the Eisenstein cube is the same map -/

/-- `_0` acts as `−x` in every product channel. -/
theorem qtimes_negOne (a b : ℤ) (x : T) : qtimes a b «_0» x = oplusInverse x := by
  ext <;> simp [qtimes, «_0», oplusInverse]

theorem eis_cube_eq_fullTurn : eisPow «1» 3 = fullTurn := by decide

/-- Multiplying by the Eisenstein cube, in the Eisenstein channel, is the spinor full turn. -/
theorem eis_cube_acts_as_fullTurn (x : T) : eis (eisPow «1» 3) x = spinorAct fullTurn x := by
  rw [eis_cube_eq_fullTurn, fullTurn_eq, eis, qtimes_negOne, ← fullTurn_eq, spinorAct_fullTurn]

end AlgebraicPhysics
