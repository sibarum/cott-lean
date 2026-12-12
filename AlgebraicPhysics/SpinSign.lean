import AlgebraicPhysics.Center

/-!
# The ℤ₂ of the Eisenstein ℤ₆ as fermion parity, through 3(B − L)

`Center.lean` reads the sign of a field's unit `1^(6Y)` as SU(2)'s center. This file tests a
different reading (hypothesis H1′ of the algebraic physics engine document): the unit
`1^(3(B − L))`, whose square part is color triality and whose sign is fermion parity, the `−1`
a full rotation gives under the spinor law.

**What is input, not result.** Every column of the table is taken from the Standard Model.
The theorems check that the readings are consistent on every field; they derive nothing, and
where `3(B − L)` comes from in the pairs is still open.

The results:
* the isospin sign is not fermion parity: `u_R` (and every right-handed fermion) and the Higgs
  break it, so the ℤ₂ cannot be both SU(2)'s center and the spinor sign;
* `3(B − L)` passes: mod 3 it is triality and mod 2 fermion parity on every field, `ν_R` included;
* the same as a statement about the pairs: the field's unit squared is `ω^t`, and cubed is `_0`
  for a fermion and `0` for a boson.
-/

namespace AlgebraicPhysics

open T

/-- A field with the `Center.lean` columns (`6Y`, doublet-ness `d`, triality `t`), plus
`3(B − L)` and fermion parity `f` (1 = fermion). -/
structure FieldBL where
  name : String
  y6 : ℤ
  d : ℤ
  t : ℤ
  bl3 : ℤ
  f : ℤ

/-- The Standard Model's fields, with `ν_R` and the gauge bosons, which `Center.sm` leaves out. -/
def smBL : List FieldBL :=
  [⟨"Q_L", 1, 1, 1, 1, 1⟩, ⟨"u_R", 4, 0, 1, 1, 1⟩, ⟨"d_R", -2, 0, 1, 1, 1⟩,
   ⟨"L_L", -3, 1, 0, -3, 1⟩, ⟨"e_R", -6, 0, 0, -3, 1⟩, ⟨"ν_R", 0, 0, 0, -3, 1⟩,
   ⟨"H", 3, 1, 0, 0, 0⟩, ⟨"G", 0, 0, 0, 0, 0⟩, ⟨"W", 0, 0, 0, 0, 0⟩, ⟨"B", 0, 0, 0, 0, 0⟩]

/-- The columns shared with `Center.sm` agree with it, field by field. -/
theorem smBL_extends_sm :
    sm.map (fun f => (f.name, f.y6, f.d, f.t)) =
      (smBL.filter (fun f => f.name ∈ sm.map Field.name)).map (fun f => (f.name, f.y6, f.d, f.t)) := by
  decide

/-- `Center.lean`'s reading still holds on the larger table. -/
theorem smBL_center_consistent : ∀ f ∈ smBL, f.y6 % 2 = f.d ∧ f.y6 % 3 = f.t := by decide

/-- Pre-Lean check 1 fails: the isospin sign is not fermion parity. -/
theorem isospin_ne_parity : ∃ f ∈ smBL, f.d ≠ f.f := by decide

/-- Both kinds of counterexample: a right-handed fermion is a singlet, and the Higgs is a boson
in a doublet. -/
theorem isospin_ne_parity_witnesses :
    (smBL.filter (fun f => f.d ≠ f.f)).map FieldBL.name = ["u_R", "d_R", "e_R", "ν_R", "H"] := by
  decide

/-- H1′ on the table: `3(B − L)` is triality mod 3 and fermion parity mod 2, on every field. -/
theorem h1' : ∀ f ∈ smBL, f.bl3 % 3 = f.t ∧ f.bl3 % 2 = f.f := by decide

/-- A field's unit, `1^(3(B − L))` under the Eisenstein product. -/
def unitBL (f : FieldBL) : T := eisPow «1» (f.bl3 % 6).toNat

/-- H1′ on the pairs: the unit's square is `ω^t` (color) and its cube is `_0` exactly for the
fermions, `0` (the identity) for the bosons. -/
theorem h1'_units :
    ∀ f ∈ smBL, eisPow (unitBL f) 2 = eisPow «ω» f.t.toNat ∧
      eisPow (unitBL f) 3 = (if f.f = 1 then «_0» else «0») := by
  decide

/-- The mod-(1 − ω) reduction of the unit reads fermion parity as a sign. -/
theorem tri_unitBL : ∀ f ∈ smBL, tri (unitBL f) = (if f.f = 1 then -1 else 1) := by decide

end AlgebraicPhysics
