import AlgebraicPhysics.Current

/-!
# Coupling the Dirac equation: a lattice gauge field with Gaussian link phases

The hypothesis document's "Next step: coupling the Dirac equation" asks for a lattice Dirac operator with
`Z4` or `Z6` link phases that is exactly gauge invariant, with the plaquette residual as its field
strength. This file does it for `Z4`, the Gaussian units `1, i, −1, −i`, the units of the vector phase.

## The lattice

Sites are integer points `x : ℤ⁴`, `e μ` the unit step along axis `μ`. A field puts a tessarine spinor at
every site; a link field puts a Gaussian phase `U x μ` on the link from `x` to `x + e μ`. A Gaussian
scalar acts on a spinor as the vector phase of `Dirac.lean`, the same on both halves (`cs`).

The lattice Dirac operator, with the gammas of `Clifford.lean` and doubled so that it stays integral, is

```
(D_U ψ)(x) = Σ_μ γ^μ (U_μ(x)·ψ(x + e_μ) − U_μ(x − e_μ)*·ψ(x − e_μ))
```

the naive symmetric difference with each neighbour carried across its link.

## What is proved

* `gamma_cs`: every `γ^μ` commutes with the vector phase. This is why the phase can be gauged.
* `gauge_covariant`: **exact gauge invariance**. For any unit `g(x)` at every site, `ψ ↦ g·ψ` together with
  `U_μ(x) ↦ g(x)·U_μ(x)·g(x + e_μ)*` gives `D_{U'}(ψ') = g·D_U(ψ)`, site by site. With a mass term the
  same holds, since the mass is a scalar at each site (`dirac_gauge`).
* `plaquette_gauge`: the product of the link phases around a unit square is gauge invariant. It is the
  field strength: the residual of the smallest round trip, as Stage 2's round trips were.
* `landau_plaquette`: a uniform magnetic field in integers. With `U₂(x) = i^(x₁)` and all other links `1`,
  every plaquette in the `(1, 2)` plane is `i`: a quarter turn of phase per square.
* `landau_not_pure_gauge`: that field is no gauge transform of the empty one, whose plaquettes are all
  `1`. The field is physical, not a choice of gauge.

Not here: `Z6` (it needs the Eisenstein integers, a different scalar ring), the continuum limit, and the
doublers of the naive operator.
-/

open Matrix

namespace AlgebraicPhysics.Gauge

open Motion Spinor TwoAxes Spacetime Dirac Clifford

/-! ## The vector phase on spinors -/

/-- A Gaussian scalar acting on a tessarine spinor, the same on both halves. -/
def cs (c : GaussianInt) (ψ : DSpinor) : DSpinor := fun a => ⟨c * (ψ a).u, c * (ψ a).v⟩

theorem left_cs (c : GaussianInt) (ψ : DSpinor) : left (cs c ψ) = c • left ψ := by
  funext a; simp only [left, cs, plus, Pi.smul_apply, smul_eq_mul]; ring

theorem right_cs (c : GaussianInt) (ψ : DSpinor) : right (cs c ψ) = c • right ψ := by
  funext a; simp only [right, cs, minus, Pi.smul_apply, smul_eq_mul]; ring

theorem cs_cs (a b : GaussianInt) (ψ : DSpinor) : cs a (cs b ψ) = cs (a * b) ψ := by
  funext x; ext <;> simp only [cs] <;> ring_nf

theorem cs_one (ψ : DSpinor) : cs 1 ψ = ψ := by
  funext x; ext <;> simp [cs]

theorem cs_dadd (c : GaussianInt) (ψ φ : DSpinor) : cs c (dadd ψ φ) = dadd (cs c ψ) (cs c φ) := by
  funext x; ext <;> simp only [cs, dadd, tadd] <;> ring_nf

/-- **Every gamma commutes with the vector phase.** -/
theorem gamma_cs (μ : Fin 4) (c : GaussianInt) (ψ : DSpinor) : gamma μ (cs c ψ) = cs c (gamma μ ψ) := by
  apply halves_inj
  · rw [gamma, gammaM_left, right_cs, left_cs, gammaM_left, mulVec_smul]
  · rw [gamma, gammaM_right, left_cs, right_cs, gammaM_right, mulVec_smul, smul_neg]

/-! ## The lattice -/

abbrev Site := Fin 4 → ℤ

/-- The unit step along axis `μ`. -/
def e (μ : Fin 4) : Site := Pi.single μ 1

/-- Link phases: `U x μ` sits on the link from `x` to `x + e μ`. -/
abbrev Links := Site → Fin 4 → GaussianInt

abbrev Field := Site → DSpinor

/-- The covariant symmetric difference along `μ`. -/
def hop (U : Links) (ψ : Field) (x : Site) (μ : Fin 4) : DSpinor :=
  dadd (cs (U x μ) (ψ (x + e μ))) (cs (-star (U (x - e μ) μ)) (ψ (x - e μ)))

/-- The lattice Dirac operator `Σ_μ γ^μ · hop_μ`. -/
def D (U : Links) (ψ : Field) (x : Site) : DSpinor :=
  dadd (dadd (gamma 0 (hop U ψ x 0)) (gamma 1 (hop U ψ x 1)))
    (dadd (gamma 2 (hop U ψ x 2)) (gamma 3 (hop U ψ x 3)))

/-- The gauge transformation of a field. -/
def gauge (g : Site → GaussianInt) (ψ : Field) : Field := fun x => cs (g x) (ψ x)

/-- The gauge transformation of the links. -/
def gaugeU (g : Site → GaussianInt) (U : Links) : Links := fun x μ => g x * U x μ * star (g (x + e μ))

/-- A gauge function takes unit values. -/
def IsUnitGauge (g : Site → GaussianInt) : Prop := ∀ x, star (g x) * g x = 1

theorem hop_gauge (g : Site → GaussianInt) (hg : IsUnitGauge g) (U : Links) (ψ : Field) (x : Site)
    (μ : Fin 4) : hop (gaugeU g U) (gauge g ψ) x μ = cs (g x) (hop U ψ x μ) := by
  have h1 : g x * U x μ * star (g (x + e μ)) * g (x + e μ) = g x * U x μ := by
    rw [mul_assoc, hg, mul_one]
  have h2 : -star (g (x - e μ) * U (x - e μ) μ * star (g (x - e μ + e μ))) * g (x - e μ) =
      g x * -star (U (x - e μ) μ) := by
    rw [sub_add_cancel, star_mul', star_mul', star_star]
    linear_combination (-(star (U (x - e μ) μ)) * g x) * hg (x - e μ)
  simp only [hop, gaugeU, gauge, cs_cs, cs_dadd, h1, h2]

/-- **Exact gauge invariance**: `D_{U'}(ψ') = g·D_U(ψ)` at every site. -/
theorem gauge_covariant (g : Site → GaussianInt) (hg : IsUnitGauge g) (U : Links) (ψ : Field) (x : Site) :
    D (gaugeU g U) (gauge g ψ) x = cs (g x) (D U ψ x) := by
  simp only [D, hop_gauge g hg, gamma_cs, cs_dadd]

/-- The massive operator `D_U ψ − m ψ`, written with `zsmul` as `D_U ψ + (−m) ψ`. -/
def Dm (m : ℤ) (U : Links) (ψ : Field) (x : Site) : DSpinor := dadd (D U ψ x) (zsmul (-m) (ψ x))

theorem cs_zsmul (c : GaussianInt) (m : ℤ) (ψ : DSpinor) : cs c (zsmul m ψ) = zsmul m (cs c ψ) := by
  funext x; ext <;> simp only [cs, zsmul] <;> ring_nf

/-- With a mass term, gauge invariance still holds exactly. -/
theorem dirac_gauge (m : ℤ) (g : Site → GaussianInt) (hg : IsUnitGauge g) (U : Links) (ψ : Field)
    (x : Site) : Dm m (gaugeU g U) (gauge g ψ) x = cs (g x) (Dm m U ψ x) := by
  rw [Dm, Dm, gauge_covariant g hg, cs_dadd, cs_zsmul]; rfl

/-! ## The field strength -/

/-- The product of the link phases around the unit square in the `(μ, ν)` plane at `x`. -/
def plaquette (U : Links) (x : Site) (μ ν : Fin 4) : GaussianInt :=
  U x μ * U (x + e μ) ν * star (U (x + e ν) μ) * star (U x ν)

/-- **The plaquette is gauge invariant.** -/
theorem plaquette_gauge (g : Site → GaussianInt) (hg : IsUnitGauge g) (U : Links) (x : Site) (μ ν : Fin 4) :
    plaquette (gaugeU g U) x μ ν = plaquette U x μ ν := by
  simp only [plaquette, gaugeU, star_mul', star_star]
  rw [show x + e ν + e μ = x + e μ + e ν by abel]
  set P := U x μ * U (x + e μ) ν * star (U (x + e ν) μ) * star (U x ν)
  linear_combination
    (P * (star (g (x + e μ)) * g (x + e μ)) * (star (g (x + e ν)) * g (x + e ν)) *
        (star (g (x + e μ + e ν)) * g (x + e μ + e ν))) * hg x +
      (P * (star (g (x + e ν)) * g (x + e ν)) * (star (g (x + e μ + e ν)) * g (x + e μ + e ν))) *
        hg (x + e μ) +
      (P * (star (g (x + e μ + e ν)) * g (x + e μ + e ν))) * hg (x + e ν) + P * hg (x + e μ + e ν)

/-! ## A uniform magnetic field -/

/-- `i^n`, for any integer `n`. -/
def ipow (n : ℤ) : GaussianInt := gi ^ (n % 4).toNat

theorem ipow_succ (n : ℤ) : ipow (n + 1) = gi * ipow n := by
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
  · rw [ipow, ipow, show (n + 1) % 4 = 1 by omega, h]; decide
  · rw [ipow, ipow, show (n + 1) % 4 = 2 by omega, h]; decide
  · rw [ipow, ipow, show (n + 1) % 4 = 3 by omega, h]; decide
  · rw [ipow, ipow, show (n + 1) % 4 = 0 by omega, h]; decide

theorem ipow_unit (n : ℤ) : star (ipow n) * ipow n = 1 := by
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;>
    (rw [ipow, h]; decide)

/-- The Landau gauge: `U₂(x) = i^(x₁)`, every other link `1`. -/
def landau : Links := fun x μ => if μ = 2 then ipow (x 1) else 1

/-- **A uniform magnetic field**: every plaquette in the `(1, 2)` plane is `i`. -/
theorem landau_plaquette (x : Site) : plaquette landau x 1 2 = gi := by
  have h : (x + e 1) 1 = x 1 + 1 := by simp [e]
  simp [plaquette, landau, h, ipow_succ]
  linear_combination gi * ipow_unit (x 1)

/-- The empty field: every link `1`. -/
def empty : Links := fun _ _ => 1

/-- **The field is physical**: no gauge transformation of the empty field gives it. -/
theorem landau_not_pure_gauge :
    ¬ ∃ g : Site → GaussianInt, IsUnitGauge g ∧ landau = gaugeU g empty := by
  rintro ⟨g, hg, h⟩
  have := plaquette_gauge g hg empty 0 1 2
  rw [← h, landau_plaquette] at this
  revert this; simp [plaquette, empty]; decide

end AlgebraicPhysics.Gauge
