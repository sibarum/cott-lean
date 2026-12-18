import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Perm.Basic

/-!
# Occupancy: what a site holds, tested against hydrogen

`docs/particles.md` §4 proposed that a site holds a type value with balanced ternary components, empty as zero, and
that two particles meeting on a site combine when the sums stay in range, reflect when they would not, and
annihilate when the sum is zero. The test that could kill it (`docs/particle-probes.md`, probe 6): `e⁺e⁻` must
annihilate, and a proton and an electron must not, because hydrogen is stable.

A fermion's type is written in five components: three color slots, whose sum is `3(B − L)` (a quark fills one slot,
a lepton all three with `−1`, as in probe 11), then the pair `(T_L, T_R) = (0, −s)`. An antiparticle is the negative.
Then `6Q = 3(B − L) − 3T_R` (`q6`).

* **Rule A, on `(T_L, T_R)` alone, fails at once**: it is not injective on types. An electron and an up quark sum to
  zero and annihilate (`electron_up_annihilate`), though their charges `−6` and `4` (`6Q`) do not cancel
  (`electron_up_charge`); so do an electron and a neutrino (`electron_neutrino_annihilate`).
* **Rule A on the full type passes the elementary meetings**: two elementary fermions sum to zero exactly when they
  are conjugates (`zero_iff_conj`), so `e⁺e⁻` annihilates (`positronium`); an electron reflects off a down quark and
  combines with an up quark into the type of `d + ν`, electron capture's (`capture_type`).
* **But it fails on hydrogen**: combining builds the proton on one site (`proton_builds`), and every component of the
  full type sums to zero over hydrogen (`hydrogen_neutral`), so the proton and the electron annihilate
  (`hydrogen_annihilates`). No rule that sums additive charges can avoid this: hydrogen is neutral in `3(B − L)`, in
  `T`, in `Q` and in color, and baryon and lepton number apart are not in the anomaly-free lattice.
* **Rule B keeps the constituents unquotiented**: a site holds the list of its fermions, not their sum. A meeting
  annihilates when the merged list pairs off into conjugates (`annihilatesB`), and reflects when it would hold one
  type twice (`reflectsB`). Then `e⁺e⁻` and `p p̄` annihilate (`positroniumB`, `proton_antiprotonB`), hydrogen does
  not (`hydrogen_stableB`) and may share a site (`hydrogen_combinesB`), and two electrons reflect (`electronsB`).
  The sum is the quotient: what rule A read.
* **Rule B with spin**: each fermion carries its clock's sense, a sign (opposite spins are opposite clocks,
  `Particles.clock_opposite`). The exclusion compares type and sense (`reflectsS`); annihilation pairs off types
  alone (`annihilatesS`). Two electrons with opposite clocks share a site (`opposite_combineS`), a third always
  reflects (`third_reflectsS`), `e⁺e⁻` annihilates with either relative spin (`positroniumS`), and hydrogen is stable
  with every spin assignment (`hydrogen_stableS`).
-/

namespace AlgebraicPhysics.Occupancy

/-- An elementary fermion of one generation: up and down quarks in three colors, the neutrino and the electron;
`anti` marks the antiparticle. -/
inductive Fermion
  | u (c : Fin 3) (anti : Bool)
  | d (c : Fin 3) (anti : Bool)
  | nu (anti : Bool)
  | e (anti : Bool)
  deriving DecidableEq, Fintype, Repr

/-- A site's type value: three color slots, then `(T_L, T_R)`. -/
abbrev Val := ℤ × ℤ × ℤ × ℤ × ℤ

/-- The slot `i` of color `c`. -/
def col (c i : Fin 3) : ℤ := if c = i then 1 else 0

/-- The particle's type. -/
def base : Fermion → Val
  | .u c _ => (col c 0, col c 1, col c 2, 0, -1)
  | .d c _ => (col c 0, col c 1, col c 2, 0, 1)
  | .nu _ => (-1, -1, -1, 0, -1)
  | .e _ => (-1, -1, -1, 0, 1)

/-- Whether it is the antiparticle. -/
def isAnti : Fermion → Bool
  | .u _ a | .d _ a | .nu a | .e a => a

/-- The type, negated for an antiparticle. -/
def val (f : Fermion) : Val := if isAnti f then -base f else base f

/-- Charge conjugation. -/
def conj : Fermion → Fermion
  | .u c a => .u c !a
  | .d c a => .d c !a
  | .nu a => .nu !a
  | .e a => .e !a

/-- `6Q = 3(B − L) − 3T_R`. -/
def q6 (v : Val) : ℤ := v.1 + v.2.1 + v.2.2.1 - 3 * v.2.2.2.2

/-- The table's charges come out: `6Q` is `4` for up, `−2` for down, `0` for the neutrino, `−6` for the electron. -/
theorem charges :
    (∀ c, q6 (val (.u c false)) = 4) ∧ (∀ c, q6 (val (.d c false)) = -2) ∧
      q6 (val (.nu false)) = 0 ∧ q6 (val (.e false)) = -6 := by decide

/-- What a meeting does. -/
inductive Outcome
  | annihilate
  | combine
  | reflect
  deriving DecidableEq, Repr

/-- Balanced ternary. -/
def tern (x : ℤ) : Bool := decide (-1 ≤ x ∧ x ≤ 1)

/-- Every component balanced ternary. -/
def inRange (v : Val) : Bool := tern v.1 && tern v.2.1 && tern v.2.2.1 && tern v.2.2.2.1 && tern v.2.2.2.2

/-- **Rule A**: sum the values; zero annihilates, in range combines, out of range reflects. -/
def meet (v w : Val) : Outcome :=
  if v + w = 0 then .annihilate else if inRange (v + w) then .combine else .reflect

/-- The pair `(T_L, T_R)` alone, the proposal as §4 first wrote it. -/
def tPair (v : Val) : Val := (0, 0, 0, v.2.2.2.1, v.2.2.2.2)

/-! ## Rule A on `(T_L, T_R)` alone -/

theorem positronium_tPair : meet (tPair (val (.e false))) (tPair (val (.e true))) = .annihilate := by decide

/-- **An electron and an up quark annihilate** on the `T` pair alone. -/
theorem electron_up_annihilate : meet (tPair (val (.e false))) (tPair (val (.u 0 false))) = .annihilate := by decide

/-- ...though their charges do not cancel. -/
theorem electron_up_charge : q6 (val (.e false)) + q6 (val (.u 0 false)) = -2 := by decide

/-- **So do an electron and a neutrino.** -/
theorem electron_neutrino_annihilate : meet (tPair (val (.e false))) (tPair (val (.nu false))) = .annihilate := by
  decide

/-! ## Rule A on the full type -/

/-- **Two elementary fermions sum to zero exactly when they are conjugates.** -/
theorem zero_iff_conj : ∀ f g : Fermion, val f + val g = 0 ↔ g = conj f := by decide +kernel

theorem positronium : meet (val (.e false)) (val (.e true)) = .annihilate := by decide

theorem electron_down : meet (val (.e false)) (val (.d 0 false)) = .reflect := by decide

/-- An electron and an up quark combine, into exactly the type of a down quark and a neutrino: electron capture's,
`e⁻ u → d ν`. -/
theorem capture_type :
    meet (val (.e false)) (val (.u 0 false)) = .combine ∧
      val (.e false) + val (.u 0 false) = val (.d 0 false) + val (.nu false) := by decide

/-- Two electrons, or two up quarks of one color, reflect: exclusion from the range. -/
theorem exclusion : meet (val (.e false)) (val (.e false)) = .reflect ∧
    meet (val (.u 0 false)) (val (.u 0 false)) = .reflect := by decide

/-- The proton's value: `u` red, `d` green, `u` blue. -/
def proton : Val := val (.u 0 false) + val (.d 1 false) + val (.u 2 false)

/-- **Combining builds the proton on one site**: `u + d` combines, and so does the pair with the second `u`. -/
theorem proton_builds :
    meet (val (.u 0 false)) (val (.d 1 false)) = .combine ∧
      meet (val (.u 0 false) + val (.d 1 false)) (val (.u 2 false)) = .combine := by decide

/-- **Hydrogen is neutral in every component**, so in every additive charge built from them. -/
theorem hydrogen_neutral : proton + val (.e false) = 0 := by decide

/-- **So rule A annihilates hydrogen.** -/
theorem hydrogen_annihilates : meet proton (val (.e false)) = .annihilate := by decide

/-! ## Rule B: the constituents, unquotiented -/

/-- A merged site annihilates when its fermions pair off into conjugates. -/
def annihilatesB (l : List Fermion) : Bool := l.isPerm (l.map conj)

/-- A merged site reflects when it would hold one type twice. -/
def reflectsB (l : List Fermion) : Bool := !decide l.Nodup

/-- The proton's constituents. -/
def protonB : List Fermion := [.u 0 false, .d 1 false, .u 2 false]

/-- What rule A read is this rule's quotient: the sum of the values. -/
def sumB (l : List Fermion) : Val := (l.map val).sum

theorem positroniumB : annihilatesB [.e false, .e true] = true := by decide

theorem proton_antiprotonB : annihilatesB (protonB ++ protonB.map conj) = true := by decide

/-- **Hydrogen is stable**, though its sum is zero. -/
theorem hydrogen_stableB : annihilatesB (protonB ++ [.e false]) = false ∧ sumB (protonB ++ [.e false]) = 0 := by
  decide

theorem hydrogen_combinesB : reflectsB (protonB ++ [.e false]) = false := by decide

theorem electronsB : reflectsB [.e false, .e false] = true := by decide

/-! ## Rule B with spin: the clock's sense

Each fermion carries its clock's sense about its spin axis, a sign (`Particles.clock_opposite`: opposite spins are
opposite clocks). The exclusion compares type and sense; annihilation pairs off types alone, since a particle meets
its antiparticle with either relative spin (both para- and ortho-positronium annihilate, established).
-/

/-- A fermion with its clock's sense (`true`: `u`, `false`: `ū`). -/
abbrev Spun := Fermion × Bool

/-- A merged site annihilates when its fermions pair off into conjugates, whatever their spins. -/
def annihilatesS (l : List Spun) : Bool := annihilatesB (l.map Prod.fst)

/-- A merged site reflects when it would hold one type with one sense twice. -/
def reflectsS (l : List Spun) : Bool := !decide l.Nodup

/-- **Two electrons with opposite clocks share a site.** -/
theorem opposite_combineS : reflectsS [(.e false, true), (.e false, false)] = false := by decide

/-- Two electrons with the same clock reflect. -/
theorem same_reflectS (s : Bool) : reflectsS [(.e false, s), (.e false, s)] = true := by cases s <;> decide

/-- **A third electron always reflects**: whatever the senses, two of three match. Two per type per site. -/
theorem third_reflectsS : ∀ s₁ s₂ s₃ : Bool, reflectsS [(.e false, s₁), (.e false, s₂), (.e false, s₃)] = true := by
  decide

/-- **`e⁺e⁻` annihilates with either relative spin.** -/
theorem positroniumS : ∀ s₁ s₂ : Bool, annihilatesS [(.e false, s₁), (.e true, s₂)] = true := by decide

/-- **Hydrogen is stable with every spin assignment**, and its fermions always share a site. -/
theorem hydrogen_stableS : ∀ s₁ s₂ s₃ s₄ : Bool,
    annihilatesS [(.u 0 false, s₁), (.d 1 false, s₂), (.u 2 false, s₃), (.e false, s₄)] = false ∧
      reflectsS [(.u 0 false, s₁), (.d 1 false, s₂), (.u 2 false, s₃), (.e false, s₄)] = false := by decide

/-- The same holds for quarks: two up quarks of one color share a site only with opposite clocks. -/
theorem same_color_quarksS : reflectsS [(.u 0 false, true), (.u 0 false, false)] = false ∧
    reflectsS [(.u 0 false, true), (.u 0 false, true)] = true := by decide

end AlgebraicPhysics.Occupancy
