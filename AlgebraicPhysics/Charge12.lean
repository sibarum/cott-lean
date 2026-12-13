import AlgebraicPhysics.SpinSign
import AlgebraicPhysics.Gauge

/-!
# Charges over ℤ₁₂

`Gauge.lean` gauges the Gaussian `Z4`, the vector phase `i`. `SpinSign.lean` reads the Eisenstein `Z6` as
triality and fermion parity through `3(B − L)`. The two meet in `ℤ[ζ₁₂]`, the smallest ring holding both
`i` and `ζ₃`, whose roots of unity are a cyclic `Z12 = Z4 × Z3` with the `Z2 = {±1}` shared.

## The ring

`ℤ[ζ₁₂]` is written as the Eisenstein integers over the Gaussian ones: `a + b·ω` with `a b : ℤ[i]` and
`ω² = −1 − ω`, the product `eis` of `Triality.lean` with Gaussian coefficients. The Gaussian integers sit
inside as `b = 0` (`gauss`), and the pairs `T` under `eis` as `T(p, q) ↦ q + p·ω` (`ofT`); both are
multiplicative. `ζ = −i·ω` has order 12, with

* `ζ² = 1 + ω = T(1, 1)`, the Eisenstein unit of H1′;
* `ζ³ = i`, the vector phase of `Gauge.lean`;
* `ζ⁴ = ω`, color's center;
* `ζ⁶ = −1`, the spinor sign.

The Gaussian `Z4` and the Eisenstein `Z6` meet in `{1, −1}` and together give all twelve roots.

## The charges

A `Z12` charge is an integer `q` per field acting as `ζ^q`. Which ones do the Standard Model's own charges
give? Among all `α·3(B − L) + β·6Y` mod 12, ask for

* fermion parity: `ζ^(6q) = (−1)^F`, the sixth power is the spinor sign;
* triality: `ζ^(4q) = ω^t`, the fourth power is color's center;

and one of two ways the `Z4` part `ζ^(3q)` acts on a Dirac fermion's halves:

* **vector-like**, the same on the left- and right-handed fields (as `i` acts on both halves): the only
  charge is `3(B − L)` mod 12, up to the choice of `i` or `−i` (`z12_vector`);
* **axial**, `i` on left-handed and `−i` on right-handed fermions (as the tessarine `k` acts on the
  halves): the only charge is `X = 5(B − L) − 4Y`, the `Z4` of the Spin-`Z4` structure of the Standard Model,
  with the Higgs at `ζ⁶` (`z12_axial`).

Each is unique, and the uniqueness is checked over all 144 combinations, not assumed. Both square to the
spinor sign: `i² = k² = −1` on every fermion.

**What is input, not result.** The table of `6Y`, `3(B − L)`, triality, fermion parity and chirality is the
Standard Model's, as in `SpinSign.lean`, and the search runs over the span of `3(B − L)` and `6Y`, so
`B − L` is put in as a candidate. What is derived is that, inside that span, the conditions leave exactly
one vector-like and one axial `Z12` charge. Where `3(B − L)` comes from in the pairs stays open.

On the pairs (`unit12_*`): the field's vector-like unit `ζ^(3(B − L))` squares to its H1′ unit
`(1 + ζ₃)^(3(B − L))`, cubes to the Gaussian `i^(3(B − L))`, the phase `Gauge.lean` gauges, has fourth
power `ω^t` and sixth power `−1` exactly on fermions. The Gaussian phase is `i` on every fermion and `1` on
every boson (`unit12_cube_fermion`): `3(B − L)` is `1` mod 4 on quarks and on leptons alike.
-/

namespace AlgebraicPhysics.Charge12

open T Motion Gauge

/-! ## ℤ[ζ₁₂] as Eisenstein integers over the Gaussian ones -/

/-- `a + b·ω` with Gaussian `a`, `b` and `ω² = −1 − ω`. -/
@[ext] structure Z12 where
  a : GaussianInt
  b : GaussianInt
  deriving DecidableEq

instance : Mul Z12 := ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩⟩
instance : One Z12 := ⟨⟨1, 0⟩⟩

theorem mul_def (x y : Z12) : x * y = ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩ := rfl

/-- Powers. -/
def zpow (x : Z12) : ℕ → Z12
  | 0 => 1
  | n + 1 => zpow x n * x

/-- The Gaussian integers inside, `b = 0`. -/
def gauss (c : GaussianInt) : Z12 := ⟨c, 0⟩

/-- The pairs under `eis` inside, `T(p, q) ↦ q + p·ω`. -/
def ofT (x : T) : Z12 := ⟨x.q, x.p⟩

theorem gauss_mul (c d : GaussianInt) : gauss (c * d) = gauss c * gauss d := by
  ext <;> simp [gauss, mul_def]

/-- `ofT` carries the Eisenstein product of `Triality.lean` to the product here. -/
theorem ofT_eis (x y : T) : ofT (eis x y) = ofT x * ofT y := by
  ext <;> simp only [ofT, eis, qtimes, mul_def] <;> push_cast <;> ring_nf

theorem ofT_zero : ofT «0» = 1 := by decide

theorem ofT_eisPow (x : T) (n : ℕ) : ofT (eisPow x n) = zpow (ofT x) n := by
  induction n with
  | zero => exact ofT_zero
  | succ n ih => rw [eisPow, zpow, ofT_eis, ih]

/-- `ζ₁₂ = −i·ω`. -/
def zeta : Z12 := ⟨0, -gi⟩

/-- **`ζ` has order 12**: its first twelve powers are distinct, and the twelfth is `1`. -/
theorem zeta_order : ((List.range 12).map (zpow zeta)).Nodup ∧ zpow zeta 12 = 1 := by decide

/-- **The powers that matter**: `ζ²` is the Eisenstein unit `T(1, 1)`, `ζ³` the vector phase `i`, `ζ⁴` the
color center `ω`, `ζ⁶` the spinor sign `−1`, the same as `T(1, 1)³ = _0`. -/
theorem zeta_powers :
    zpow zeta 2 = ofT «1» ∧ zpow zeta 3 = gauss gi ∧ zpow zeta 4 = ofT «ω» ∧
      zpow zeta 6 = gauss (-1) ∧ zpow zeta 6 = ofT «_0» := by decide

/-- The Gaussian units. -/
def units4 : List GaussianInt := [1, gi, -1, -gi]

/-- **The Gaussian `Z4` and the Eisenstein `Z6` meet in `±1`.** -/
theorem z4_inter_z6 : (units4.map gauss).filter (· ∈ units6.map ofT) = [1, gauss (-1)] := by decide

/-- **Together they give all twelve roots**: every power of `ζ` is a Gaussian unit times an Eisenstein one. -/
theorem z12_eq_z4_mul_z6 :
    (List.range 12).all fun n => units4.any fun u => units6.any fun v => zpow zeta n == gauss u * ofT v := by
  decide

/-! ## Which `Z12` charges the Standard Model gives -/

/-- Chirality: `1` for a left-handed fermion, `−1` for a right-handed one, `0` for a boson. -/
def chirality (f : FieldBL) : ℤ :=
  if f.f = 0 then 0 else if f.name = "Q_L" ∨ f.name = "L_L" then 1 else -1

theorem chirality_table :
    smBL.map chirality = [1, -1, -1, 1, -1, -1, 0, 0, 0, 0] := by decide

/-- The Dirac partners, the left- and right-handed fields a mass term pairs. -/
def partners : List (String × String) :=
  [("Q_L", "u_R"), ("Q_L", "d_R"), ("L_L", "e_R"), ("L_L", "ν_R")]

def field (n : String) : FieldBL := (smBL.find? (·.name = n)).getD ⟨n, 0, 0, 0, 0, 0⟩

/-- The charge `α·3(B − L) + β·6Y`, mod `N`. -/
def charge (N α β : ℤ) (f : FieldBL) : ℤ := (α * f.bl3 + β * f.y6) % N

/-- The `Z4` part is the same on both halves of every Dirac fermion. -/
def vectorLike (N α β : ℤ) : Bool :=
  partners.all fun (l, r) => charge N α β (field l) == charge N α β (field r)

/-- The `Z4` part is `i` on left-handed and `−i` on right-handed fermions. -/
def axial (N α β : ℤ) : Bool :=
  smBL.all fun f => f.f == 0 || (charge N α β f - chirality f) % 4 == 0

/-- The `Z2` part is fermion parity. -/
def parity (N α β : ℤ) : Bool := smBL.all fun f => charge N α β f % 2 == f.f

/-- The `Z3` part is triality. -/
def triality (N α β : ℤ) : Bool := smBL.all fun f => charge N α β f % 3 == f.t

/-- All `(α, β)` mod `N`. -/
def grid (N : ℕ) : List (ℤ × ℤ) :=
  (List.range N).flatMap fun a => (List.range N).map fun b => ((a : ℤ), (b : ℤ))

/-- **`Z4`, vector-like**: with fermion parity, only `±3(B − L)`. -/
theorem z4_vector : (grid 4).filter (fun (a, b) => vectorLike 4 a b && parity 4 a b) = [(1, 0), (3, 0)] := by
  decide

/-- **`Z4`, axial**: only `3·3(B − L) + 2·6Y`, which is `X = 5(B − L) − 4Y` mod 4. -/
theorem z4_axial : (grid 4).filter (fun (a, b) => axial 4 a b && parity 4 a b) = [(3, 2)] := by
  decide

/-- The vector-like solutions mod 12. -/
def vectorSolutions : List (ℤ × ℤ) :=
  (grid 12).filter fun (a, b) => vectorLike 12 a b && parity 12 a b && triality 12 a b

/-- The axial solutions mod 12. -/
def axialSolutions : List (ℤ × ℤ) :=
  (grid 12).filter fun (a, b) => axial 12 a b && parity 12 a b && triality 12 a b

theorem vectorSolutions_eq :
    vectorSolutions = [(1, 0), (3, 4), (5, 8), (7, 0), (9, 4), (11, 8)] := by decide

theorem axialSolutions_eq : axialSolutions = [(3, 10), (7, 6), (11, 2)] := by decide

/-- The charges a solution gives, field by field. -/
def charges (s : ℤ × ℤ) : List ℤ := smBL.map (charge 12 s.1 s.2)

/-- **The vector-like `Z12` charge is `3(B − L)`**: the six solutions give only `3(B − L)` and `7·3(B − L)`
mod 12. `ζ⁷ = −ζ` is the other generator with the same `ζ⁴ = ω` and cube `−i`, so the two are one charge
up to the choice of `i` or `−i`. -/
theorem z12_vector :
    (vectorSolutions.map charges).dedup =
      [smBL.map (fun f => f.bl3 % 12), smBL.map (fun f => 7 * f.bl3 % 12)] ∧
      smBL.map (fun f => f.bl3 % 12) = [1, 1, 1, 9, 9, 9, 0, 0, 0, 0] := by
  decide

/-- **The axial `Z12` charge is `X`**: the three solutions give one charge, `7·3(B − L) + 6·6Y` mod 12,
which is `X = 5(B − L) − 4Y` mod 4 and triality mod 3. Left-handed fermions get `ζ` or `ζ⁹`, right-handed
`ζ⁷` or `ζ³`, the Higgs `ζ⁶`. -/
theorem z12_axial :
    (axialSolutions.map charges).dedup = [charges (7, 6)] ∧
      charges (7, 6) = [1, 7, 7, 9, 3, 3, 6, 0, 0, 0] ∧
      smBL.all (fun f => (5 * f.bl3 - 2 * f.y6) % 3 == 0 &&
        (charge 12 7 6 f - (5 * f.bl3 - 2 * f.y6) / 3) % 4 == 0) := by
  decide

/-- **The axial charge is neutral on every Yukawa coupling** `ψ̄_L H ψ_R`, with `H` or its conjugate, which carry
the same charge, since `ζ⁶ = ζ⁻⁶`: the mass term moves the axial charge by `2` mod 4, and the Higgs carries it
back. -/
theorem z12_axial_yukawa :
    partners.all fun (l, r) =>
      (charge 12 7 6 (field r) - charge 12 7 6 (field l) + charge 12 7 6 (field "H")) % 12 == 0 := by
  decide

/-! ## The vector-like charge on the pairs -/

/-- A field's `Z12` unit, `ζ^(3(B − L))`. -/
def unit12 (f : FieldBL) : Z12 := zpow zeta (f.bl3 % 12).toNat

/-- **Its square is the H1′ unit** `(1 + ζ₃)^(3(B − L))` of `SpinSign.lean`. -/
theorem unit12_sq : ∀ f ∈ smBL, zpow (unit12 f) 2 = ofT (unitBL f) := by decide

/-- **Its cube is the vector phase** `i^(3(B − L))`, the phase `Gauge.lean` gauges. -/
theorem unit12_cube : ∀ f ∈ smBL, zpow (unit12 f) 3 = gauss (ipow f.bl3) := by decide

/-- That phase is `i` on every fermion and `1` on every boson. -/
theorem unit12_cube_fermion :
    ∀ f ∈ smBL, zpow (unit12 f) 3 = (if f.f = 1 then gauss gi else 1) := by decide

/-- **Its fourth power is triality**, `ω^t`, and **its sixth is the spinor sign** exactly on fermions. -/
theorem unit12_four_six :
    ∀ f ∈ smBL, zpow (unit12 f) 4 = ofT (eisPow «ω» f.t.toNat) ∧
      zpow (unit12 f) 6 = (if f.f = 1 then gauss (-1) else 1) := by decide

end AlgebraicPhysics.Charge12
