import AlgebraicPhysics.Charge12
import Mathlib.Tactic.IntervalCases

/-!
# The lattice with `Z12` link phases

`Gauge.lean` couples the Dirac equation to `Z4` link phases, the Gaussian units. `Charge12.lean` finds that
the Standard Model's vector-like `Z12` charge is `3(B − L)`, acting as `ζ^(3(B − L))` with `ζ = −i·ω`. This file
puts `Z12` on the links, so that every field couples to one link field through the power its charge names.

## Spinors over ℤ[ζ₁₂]

`ℤ[ζ₁₂]` is `a + b·ω` with Gaussian `a`, `b`, so a spinor over it is a pair `ψ₀ + ψ₁·ω` of the tessarine spinors
of `Dirac.lean` (`ES`). The gammas of `Clifford.lean` act on each part. A scalar `a + b·ω` acts by
`ω² = −1 − ω`, which mixes the parts, and every gamma commutes with it (`egamma_esmul`): the gammas commute
with the Gaussian vector phase (`Gauge.gamma_cs`) and are additive, and nothing more is needed.

## What is proved

* `star_mul12`, `star_unit`: conjugation `a + b·ω ↦ a* + b*·ω²` is multiplicative, and every power of `ζ` is
  a unit for it.
* `gauge_covariant12`, `dirac_gauge12`: **exact gauge invariance** with `Z12` links, with and without mass.
* `charge_covariant`: **one link field, every charge**. A field of charge `q` hops with `U^q`. Under one gauge
  transformation `g` of the links, it transforms by `g^q`, and its Dirac operator is again exactly covariant. A
  quark (`q = 1`) and a lepton (`q = 9`, that is `−3`) sit on the same links.
* `plaquette_gauge12`, `plaquette_pow`: the plaquette is gauge invariant, and a field of charge `q` sees the
  plaquette's `q`-th power.
* `landau12_plaquette`: the field `U₂(x) = ζ^(x₁)` has plaquette `ζ` in the `(1, 2)` plane, a flux of 30° a
  square. A quark sees `ζ`, a lepton `ζ⁹ = −i` (`landau12_charges`).
* `landau12_not_gaussian`: **no Gaussian link field is gauge equivalent to it**, even under `Z12` gauge
  transformations: a `Z4` field's plaquettes are Gaussian, and `ζ` is not. The `Z12` lattice has a flux quantum
  a third the size of `Gauge.lean`'s.
* `D12_gauss`: on Gaussian links, the `Z12` operator is `Gauge.lean`'s operator on each part. `Gauge.lean` is
  the case `b = 0`.

Not here: the axial charge `X` on the lattice, the continuum limit, and the doublers.
-/

open Matrix

namespace AlgebraicPhysics.Lattice12

open Motion Dirac Clifford Gauge Charge12

/-! ## ℤ[ζ₁₂] as a commutative ring with conjugation -/

instance : Add Z12 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg Z12 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub Z12 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Zero Z12 := ⟨⟨0, 0⟩⟩

theorem add_def (x y : Z12) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
theorem neg_def (x : Z12) : -x = ⟨-x.a, -x.b⟩ := rfl
theorem sub_def (x y : Z12) : x - y = ⟨x.a - y.a, x.b - y.b⟩ := rfl
theorem zero_def : (0 : Z12) = ⟨0, 0⟩ := rfl
theorem one_def : (1 : Z12) = ⟨1, 0⟩ := rfl

instance : CommRing Z12 where
  add_assoc _ _ _ := by ext <;> simp [add_def] <;> ring_nf
  zero_add _ := by ext <;> simp [add_def, zero_def]
  add_zero _ := by ext <;> simp [add_def, zero_def]
  add_comm _ _ := by ext <;> simp [add_def] <;> ring_nf
  neg_add_cancel _ := by ext <;> simp [add_def, neg_def, zero_def]
  sub_eq_add_neg _ _ := by ext <;> simp [add_def, neg_def, sub_def] <;> ring_nf
  mul_assoc _ _ _ := by ext <;> simp [mul_def] <;> ring_nf
  one_mul _ := by ext <;> simp [mul_def, one_def]
  mul_one _ := by ext <;> simp [mul_def, one_def]
  zero_mul _ := by ext <;> simp [mul_def, zero_def]
  mul_zero _ := by ext <;> simp [mul_def, zero_def]
  left_distrib _ _ _ := by ext <;> simp [mul_def, add_def] <;> ring_nf
  right_distrib _ _ _ := by ext <;> simp [mul_def, add_def] <;> ring_nf
  mul_comm _ _ := by ext <;> simp [mul_def] <;> ring_nf
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Conjugation, `a + b·ω ↦ a* + b*·ω² = (a* − b*) − b*·ω`. -/
instance : Star Z12 := ⟨fun x => ⟨star x.a - star x.b, -star x.b⟩⟩

theorem star_def (x : Z12) : star x = ⟨star x.a - star x.b, -star x.b⟩ := rfl

theorem star_mul12 (x y : Z12) : star (x * y) = star x * star y := by
  ext <;> simp [star_def, mul_def] <;> ring_nf

theorem star_star12 (x : Z12) : star (star x) = x := by
  ext <;> simp [star_def]

theorem star_one12 : star (1 : Z12) = 1 := by ext <;> simp [star_def, one_def]

/-- Conjugation makes `ℤ[ζ₁₂]` a star ring. -/
instance : StarRing Z12 where
  star_involutive := star_star12
  star_mul x y := by rw [star_mul12, mul_comm]
  star_add x y := by ext <;> simp [star_def, add_def] <;> ring

theorem star_pow12 (x : Z12) (n : ℕ) : star (x ^ n) = star x ^ n := by
  induction n with
  | zero => simp [star_one12]
  | succ n ih => rw [pow_succ, pow_succ, star_mul12, ih]

theorem star_gauss (c : GaussianInt) : star (gauss c) = gauss (star c) := by
  ext <;> simp [star_def, gauss]

theorem zpow_eq_pow (x : Z12) (n : ℕ) : zpow x n = x ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [zpow, ih, pow_succ]

/-! ## Spinors over ℤ[ζ₁₂] -/

/-- `ψ₀ + ψ₁·ω`, two tessarine spinors. -/
abbrev ES := DSpinor × DSpinor

def eadd (ψ φ : ES) : ES := (dadd ψ.1 φ.1, dadd ψ.2 φ.2)

/-- A scalar `a + b·ω` on `ψ₀ + ψ₁·ω`, with `ω² = −1 − ω`. -/
def esmul (z : Z12) (ψ : ES) : ES :=
  (dadd (cs z.a ψ.1) (cs (-z.b) ψ.2), dadd (dadd (cs z.a ψ.2) (cs z.b ψ.1)) (cs (-z.b) ψ.2))

theorem esmul_esmul (z w : Z12) (ψ : ES) : esmul z (esmul w ψ) = esmul (z * w) ψ := by
  ext a <;> simp only [esmul, dadd, tadd, cs, mul_def] <;> ring_nf

theorem esmul_eadd (z : Z12) (ψ φ : ES) : esmul z (eadd ψ φ) = eadd (esmul z ψ) (esmul z φ) := by
  ext a <;> simp only [esmul, eadd, dadd, tadd, cs] <;> ring_nf

theorem esmul_one (ψ : ES) : esmul 1 ψ = ψ := by
  ext a <;> simp [esmul, dadd, tadd, cs, one_def]

theorem esmul_gauss (c : GaussianInt) (ψ : ES) : esmul (gauss c) ψ = (cs c ψ.1, cs c ψ.2) := by
  ext a <;> simp [esmul, dadd, tadd, cs, gauss]

theorem gamma_dadd (μ : Fin 4) (ψ φ : DSpinor) : gamma μ (dadd ψ φ) = dadd (gamma μ ψ) (gamma μ φ) := by
  apply halves_inj
  · rw [left_dadd, gamma, gammaM_left, right_dadd, gammaM_left, gammaM_left, mulVec_add]
  · rw [right_dadd, gamma, gammaM_right, left_dadd, gammaM_right, gammaM_right, mulVec_add, neg_add]

/-- The gammas, on each part. -/
def egamma (μ : Fin 4) (ψ : ES) : ES := (gamma μ ψ.1, gamma μ ψ.2)

theorem egamma_eadd (μ : Fin 4) (ψ φ : ES) : egamma μ (eadd ψ φ) = eadd (egamma μ ψ) (egamma μ φ) := by
  simp only [egamma, eadd, gamma_dadd]

/-- **Every gamma commutes with every scalar of ℤ[ζ₁₂].** -/
theorem egamma_esmul (μ : Fin 4) (z : Z12) (ψ : ES) : egamma μ (esmul z ψ) = esmul z (egamma μ ψ) := by
  simp only [egamma, esmul, gamma_dadd, gamma_cs]

/-! ## The lattice -/

abbrev Links12 := Site → Fin 4 → Z12

abbrev Field12 := Site → ES

def hop12 (U : Links12) (ψ : Field12) (x : Site) (μ : Fin 4) : ES :=
  eadd (esmul (U x μ) (ψ (x + e μ))) (esmul (-star (U (x - e μ) μ)) (ψ (x - e μ)))

/-- The lattice Dirac operator `Σ_μ γ^μ · hop_μ`, as in `Gauge.lean`. -/
def D12 (U : Links12) (ψ : Field12) (x : Site) : ES :=
  eadd (eadd (egamma 0 (hop12 U ψ x 0)) (egamma 1 (hop12 U ψ x 1)))
    (eadd (egamma 2 (hop12 U ψ x 2)) (egamma 3 (hop12 U ψ x 3)))

def gauge12 (g : Site → Z12) (ψ : Field12) : Field12 := fun x => esmul (g x) (ψ x)

def gaugeU12 (g : Site → Z12) (U : Links12) : Links12 := fun x μ => g x * U x μ * star (g (x + e μ))

def IsUnitGauge12 (g : Site → Z12) : Prop := ∀ x, star (g x) * g x = 1

theorem hop12_gauge (g : Site → Z12) (hg : IsUnitGauge12 g) (U : Links12) (ψ : Field12) (x : Site)
    (μ : Fin 4) : hop12 (gaugeU12 g U) (gauge12 g ψ) x μ = esmul (g x) (hop12 U ψ x μ) := by
  have h1 : g x * U x μ * star (g (x + e μ)) * g (x + e μ) = g x * U x μ := by
    rw [mul_assoc, hg, mul_one]
  have h2 : -star (g (x - e μ) * U (x - e μ) μ * star (g (x - e μ + e μ))) * g (x - e μ) =
      g x * -star (U (x - e μ) μ) := by
    rw [sub_add_cancel, star_mul12, star_mul12, star_star12]
    linear_combination (-(star (U (x - e μ) μ)) * g x) * hg (x - e μ)
  simp only [hop12, gaugeU12, gauge12, esmul_esmul, esmul_eadd, h1, h2]

/-- **Exact gauge invariance with `Z12` links.** -/
theorem gauge_covariant12 (g : Site → Z12) (hg : IsUnitGauge12 g) (U : Links12) (ψ : Field12) (x : Site) :
    D12 (gaugeU12 g U) (gauge12 g ψ) x = esmul (g x) (D12 U ψ x) := by
  simp only [D12, hop12_gauge g hg, egamma_esmul, esmul_eadd]

/-- A mass term, on each part. -/
def ezsmul (m : ℤ) (ψ : ES) : ES := (zsmul m ψ.1, zsmul m ψ.2)

def Dm12 (m : ℤ) (U : Links12) (ψ : Field12) (x : Site) : ES := eadd (D12 U ψ x) (ezsmul (-m) (ψ x))

theorem esmul_ezsmul (z : Z12) (m : ℤ) (ψ : ES) : esmul z (ezsmul m ψ) = ezsmul m (esmul z ψ) := by
  ext a <;> simp only [esmul, ezsmul, zsmul, dadd, tadd, cs] <;> ring_nf

/-- With a mass term, gauge invariance still holds exactly. -/
theorem dirac_gauge12 (m : ℤ) (g : Site → Z12) (hg : IsUnitGauge12 g) (U : Links12) (ψ : Field12)
    (x : Site) : Dm12 m (gaugeU12 g U) (gauge12 g ψ) x = esmul (g x) (Dm12 m U ψ x) := by
  rw [Dm12, Dm12, gauge_covariant12 g hg, esmul_eadd, esmul_ezsmul]; rfl

/-! ## Charges: one link field, every power -/

/-- The links a field of charge `q` hops with. -/
def charged (q : ℕ) (U : Links12) : Links12 := fun x μ => U x μ ^ q

theorem unit_pow (g : Site → Z12) (hg : IsUnitGauge12 g) (q : ℕ) : IsUnitGauge12 (fun x => g x ^ q) := by
  intro x; simp only [star_pow12, ← mul_pow, hg x, one_pow]

theorem charged_gauge (q : ℕ) (g : Site → Z12) (U : Links12) :
    charged q (gaugeU12 g U) = gaugeU12 (fun x => g x ^ q) (charged q U) := by
  funext x μ; simp only [charged, gaugeU12, mul_pow, star_pow12]

/-- **One link field, every charge.** Gauge the links by `g`; a field of charge `q` transforms by `g^q`, and its
Dirac operator, hopping with `U^q`, is exactly covariant. -/
theorem charge_covariant (q : ℕ) (m : ℤ) (g : Site → Z12) (hg : IsUnitGauge12 g) (U : Links12)
    (ψ : Field12) (x : Site) :
    Dm12 m (charged q (gaugeU12 g U)) (gauge12 (fun y => g y ^ q) ψ) x =
      esmul (g x ^ q) (Dm12 m (charged q U) ψ x) := by
  rw [charged_gauge]; exact dirac_gauge12 m _ (unit_pow g hg q) _ ψ x

/-! ## The field strength -/

def plaquette12 (U : Links12) (x : Site) (μ ν : Fin 4) : Z12 :=
  U x μ * U (x + e μ) ν * star (U (x + e ν) μ) * star (U x ν)

/-- **The plaquette is gauge invariant.** -/
theorem plaquette_gauge12 (g : Site → Z12) (hg : IsUnitGauge12 g) (U : Links12) (x : Site) (μ ν : Fin 4) :
    plaquette12 (gaugeU12 g U) x μ ν = plaquette12 U x μ ν := by
  simp only [plaquette12, gaugeU12, star_mul12, star_star12]
  rw [show x + e ν + e μ = x + e μ + e ν by abel]
  set P := U x μ * U (x + e μ) ν * star (U (x + e ν) μ) * star (U x ν)
  linear_combination
    (P * (star (g (x + e μ)) * g (x + e μ)) * (star (g (x + e ν)) * g (x + e ν)) *
        (star (g (x + e μ + e ν)) * g (x + e μ + e ν))) * hg x +
      (P * (star (g (x + e ν)) * g (x + e ν)) * (star (g (x + e μ + e ν)) * g (x + e μ + e ν))) *
        hg (x + e μ) +
      (P * (star (g (x + e μ + e ν)) * g (x + e μ + e ν))) * hg (x + e ν) + P * hg (x + e μ + e ν)

/-- A field of charge `q` sees the plaquette's `q`-th power. -/
theorem plaquette_pow (q : ℕ) (U : Links12) (x : Site) (μ ν : Fin 4) :
    plaquette12 (charged q U) x μ ν = plaquette12 U x μ ν ^ q := by
  simp only [plaquette12, charged, star_pow12, mul_pow]

/-! ## A flux of 30° a square -/

/-- `ζ^n`, for any integer `n`. -/
def zetaPow (n : ℤ) : Z12 := zpow zeta (n % 12).toNat

theorem zetaPow_succ (n : ℤ) : zetaPow (n + 1) = zeta * zetaPow n := by
  have h0 : 0 ≤ n % 12 := Int.emod_nonneg _ (by norm_num)
  have h1 : n % 12 < 12 := Int.emod_lt_of_pos _ (by norm_num)
  have h : (n + 1) % 12 = if n % 12 = 11 then 0 else n % 12 + 1 := by split_ifs <;> omega
  rw [zetaPow, zetaPow, h]
  generalize n % 12 = k at *
  interval_cases k <;> decide

theorem zetaPow_unit (n : ℤ) : star (zetaPow n) * zetaPow n = 1 := by
  have h0 : 0 ≤ n % 12 := Int.emod_nonneg _ (by norm_num)
  have h1 : n % 12 < 12 := Int.emod_lt_of_pos _ (by norm_num)
  rw [zetaPow]
  generalize n % 12 = k at *
  interval_cases k <;> decide

/-- `U₂(x) = ζ^(x₁)`, every other link `1`. -/
def landau12 : Links12 := fun x μ => if μ = 2 then zetaPow (x 1) else 1

/-- **A flux of 30° a square**: every plaquette in the `(1, 2)` plane is `ζ`. -/
theorem landau12_plaquette (x : Site) : plaquette12 landau12 x 1 2 = zeta := by
  have h : (x + e 1) 1 = x 1 + 1 := by simp [e]
  simp [plaquette12, landau12, h, zetaPow_succ, star_one12]
  linear_combination zeta * zetaPow_unit (x 1)

/-- On that field a quark (`3(B − L) = 1`) sees `ζ` a square, a lepton (`3(B − L) = −3 ≡ 9`) sees `ζ⁹ = −i`, a
quarter turn, and a boson (`0`) sees nothing. -/
theorem landau12_charges (x : Site) :
    plaquette12 (charged 1 landau12) x 1 2 = zeta ∧
      plaquette12 (charged 9 landau12) x 1 2 = gauss (-gi) ∧
      plaquette12 (charged 0 landau12) x 1 2 = 1 := by
  simp only [plaquette_pow, landau12_plaquette, ← zpow_eq_pow]
  decide

/-- Gaussian links, inside the `Z12` ones. -/
def gaussLinks (U : Links) : Links12 := fun x μ => gauss (U x μ)

theorem plaquette_gaussLinks (U : Links) (x : Site) (μ ν : Fin 4) :
    plaquette12 (gaussLinks U) x μ ν = gauss (Gauge.plaquette U x μ ν) := by
  simp only [plaquette12, gaussLinks, Gauge.plaquette, star_gauss, gauss_mul]

/-- **The flux is finer than any `Z4` field.** No Gaussian link field, gauged by any `Z12` transformation, gives
`landau12`: its plaquettes are Gaussian, and `ζ` is not. -/
theorem landau12_not_gaussian :
    ¬ ∃ (g : Site → Z12) (U : Links), IsUnitGauge12 g ∧ landau12 = gaugeU12 g (gaussLinks U) := by
  rintro ⟨g, U, hg, h⟩
  have := plaquette_gauge12 g hg (gaussLinks U) 0 1 2
  rw [← h, landau12_plaquette, plaquette_gaussLinks] at this
  have hb := congrArg Z12.b this
  revert hb; simp [zeta, gauss]; decide

/-! ## `Gauge.lean` as the Gaussian case -/

theorem gauss_neg (c : GaussianInt) : gauss (-c) = -gauss c := by ext <;> simp [gauss, neg_def]

/-- **On Gaussian links, the `Z12` operator is `Gauge.lean`'s on each part.** -/
theorem D12_gauss (U : Links) (ψ φ : Gauge.Field) (x : Site) :
    D12 (gaussLinks U) (fun y => (ψ y, φ y)) x = (Gauge.D U ψ x, Gauge.D U φ x) := by
  simp only [D12, hop12, gaussLinks, star_gauss, ← gauss_neg, esmul_gauss, eadd, egamma, Gauge.D, hop]
end AlgebraicPhysics.Lattice12
