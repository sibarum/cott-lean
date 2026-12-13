import AlgebraicPhysics.Lattice12

/-!
# The axial charge on the lattice

`Charge12.lean` finds one axial `Z12` charge in the Standard Model, `X = 5(B − L) − 4Y` mod 4 with triality mod 3:
left-handed fermions at `ζ` or `ζ⁹`, right-handed at `ζ⁷` or `ζ³`, the Higgs at `ζ⁶`. `Lattice12.lean` gauges only
the vector-like charge. This file gauges the axial one.

## The axial action

The tessarine `ofK c` multiplies the left half by `c` and the right half by `c*`, as `k` does with `c = i`
(`Dirac.lean`). On a spinor over `ℤ[ζ₁₂]` (`Lattice12.ES`), let each Gaussian coefficient act this way (`asmul`).
Then `a + b·ω` multiplies the left half by itself and the right half by `σ(a + b·ω) = a* + b*·ω`, where `σ`
conjugates `i` and fixes `ω`: an automorphism of `ℤ[ζ₁₂]`. On `ζ`, `σ(ζ) = ζ⁷`, so a field whose left half carries
`ζ^q` has a right half carrying `ζ^(7q)` (`sig_zeta_pow`). That is the pattern of `X` in `Charge12.lean`, partner by
partner (`axial_partners`).

## What is proved

* `egamma_asmul`: the gammas swap the halves, so they do not commute with an axial scalar; they conjugate it,
  `γ(z·ψ) = σ(z)·γψ`. The triality part `ω` passes through unchanged and the Gaussian part is conjugated.
* `axial_covariant`: **exact axial gauge covariance**. With the links acting axially and gauged by the ordinary rule
  `U ↦ g(x)·U·g(x + e_μ)*`, `D_{U'}(g·ψ) = σ(g)·D_U(ψ)` at every site. The massless equation `D_U ψ = 0` is
  invariant, and the plaquettes are those of `Lattice12.lean`, so the field strength is unchanged.
* `charge_axial`: one link field, every charge: a field of charge `q` hops with `U^q` and transforms by `g^q`.
* `mass_breaks`: a bare mass does not survive. Under the axial `i` it would have to turn into `−m`.
* `yukawa_covariant`: **a Higgs restores it**. With a Yukawa term `φ·ψ` and the Higgs transforming as
  `φ ↦ σ(g)·φ·g*`, the massive operator is exactly covariant.
* `higgs_charge`: under the axial generator `ζ`, the Higgs picks up `σ(ζ)·ζ* = ζ⁶ = −1`, the Higgs charge `6` of
  `Charge12.lean`; under the vector-like `ω` it picks up nothing.

Not here: the continuum limit, and the doublers of the naive operator, which carry opposite axial charges.
-/

open Matrix

namespace AlgebraicPhysics.Axial12

open Motion Spinor Dirac Clifford Gauge Charge12 Lattice12

/-! ## The conjugation `σ` that fixes `ω` -/

/-- `σ(a + b·ω) = a* + b*·ω`. -/
def sig (z : Z12) : Z12 := ⟨star z.a, star z.b⟩

theorem sig_mul (z w : Z12) : sig (z * w) = sig z * sig w := by
  ext <;> simp [sig, mul_def]

theorem sig_one : sig 1 = 1 := by ext <;> simp [sig, one_def]

theorem sig_neg (z : Z12) : sig (-z) = -sig z := by ext <;> simp [sig, neg_def]

theorem sig_star (z : Z12) : sig (star z) = star (sig z) := by ext <;> simp [sig, star_def]

theorem sig_pow (z : Z12) (n : ℕ) : sig (z ^ n) = sig z ^ n := by
  induction n with
  | zero => simp [sig_one]
  | succ n ih => rw [pow_succ, pow_succ, sig_mul, ih]

/-- `σ(ζ) = ζ⁷`, and so `σ(ζ^q) = ζ^(7q)`. -/
theorem sig_zeta_pow : (List.range 12).all fun n => sig (zpow zeta n) == zpow zeta (7 * n % 12) := by
  decide

/-- **The axial pattern of `X`**: on every Dirac partner pair, the right-handed field's axial charge is `7` times the
left-handed one's, mod 12. -/
theorem axial_partners :
    partners.all fun (l, r) => charge 12 7 6 (field r) == 7 * charge 12 7 6 (field l) % 12 := by decide

/-! ## The axial action on spinors -/

/-- A Gaussian scalar acting axially: `c` on the left half, `c*` on the right. -/
def ax (c : GaussianInt) (ψ : DSpinor) : DSpinor := smul (ofK c) ψ

theorem left_ax (c : GaussianInt) (ψ : DSpinor) : left (ax c ψ) = c • left ψ := by
  rw [ax, smul_left, plus_ofK]

theorem right_ax (c : GaussianInt) (ψ : DSpinor) : right (ax c ψ) = star c • right ψ := by
  rw [ax, smul_right, minus_ofK]

/-- With `c = i`, the axial action is the tessarine `k`. -/
theorem ax_i (ψ : DSpinor) : left (ax gi ψ) = gi • left ψ ∧ right (ax gi ψ) = -gi • right ψ := by
  refine ⟨left_ax _ _, ?_⟩; rw [right_ax]; rfl

/-- The gammas conjugate an axial scalar. -/
theorem gamma_ax (μ : Fin 4) (c : GaussianInt) (ψ : DSpinor) : gamma μ (ax c ψ) = ax (star c) (gamma μ ψ) := by
  apply halves_inj
  · rw [gamma, gammaM_left, right_ax, left_ax, gammaM_left, mulVec_smul]
  · rw [gamma, gammaM_right, left_ax, right_ax, gammaM_right, mulVec_smul, smul_neg, star_star]

/-- A scalar of `ℤ[ζ₁₂]` acting axially on `ψ₀ + ψ₁·ω`. -/
def asmul (z : Z12) (ψ : ES) : ES :=
  (dadd (ax z.a ψ.1) (ax (-z.b) ψ.2), dadd (dadd (ax z.a ψ.2) (ax z.b ψ.1)) (ax (-z.b) ψ.2))

theorem dspinor_ext {ψ φ : DSpinor} (hl : ∀ a, left ψ a = left φ a) (hr : ∀ a, right ψ a = right φ a) :
    ψ = φ := halves_inj (funext hl) (funext hr)

theorem asmul_asmul (z w : Z12) (ψ : ES) : asmul z (asmul w ψ) = asmul (z * w) ψ := by
  ext1 <;> apply dspinor_ext <;> intro a <;>
    simp only [asmul, left_dadd, right_dadd, left_ax, right_ax, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_def, star_add, star_sub, star_neg, star_mul'] <;> ring

theorem asmul_eadd (z : Z12) (ψ φ : ES) : asmul z (eadd ψ φ) = eadd (asmul z ψ) (asmul z φ) := by
  ext1 <;> apply dspinor_ext <;> intro a <;>
    simp only [asmul, eadd, left_dadd, right_dadd, left_ax, right_ax, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] <;> ring

/-- **The gammas conjugate by `σ`**: `γ(z·ψ) = σ(z)·γψ`. -/
theorem egamma_asmul (μ : Fin 4) (z : Z12) (ψ : ES) : egamma μ (asmul z ψ) = asmul (sig z) (egamma μ ψ) := by
  simp only [egamma, asmul, sig, gamma_dadd, gamma_ax, star_neg]

/-- On the triality part the axial action is the vector one: `ω` passes through the gammas. -/
theorem sig_omega : sig (ofT T.«ω») = ofT T.«ω» := by decide

/-! ## The lattice, with links acting axially -/

def hopA (U : Links12) (ψ : Field12) (x : Site) (μ : Fin 4) : ES :=
  eadd (asmul (U x μ) (ψ (x + e μ))) (asmul (-star (U (x - e μ) μ)) (ψ (x - e μ)))

def DA (U : Links12) (ψ : Field12) (x : Site) : ES :=
  eadd (eadd (egamma 0 (hopA U ψ x 0)) (egamma 1 (hopA U ψ x 1)))
    (eadd (egamma 2 (hopA U ψ x 2)) (egamma 3 (hopA U ψ x 3)))

def gaugeA (g : Site → Z12) (ψ : Field12) : Field12 := fun x => asmul (g x) (ψ x)

theorem hopA_gauge (g : Site → Z12) (hg : IsUnitGauge12 g) (U : Links12) (ψ : Field12) (x : Site)
    (μ : Fin 4) : hopA (gaugeU12 g U) (gaugeA g ψ) x μ = asmul (g x) (hopA U ψ x μ) := by
  have h1 : g x * U x μ * star (g (x + e μ)) * g (x + e μ) = g x * U x μ := by
    rw [mul_assoc, hg, mul_one]
  have h2 : -star (g (x - e μ) * U (x - e μ) μ * star (g (x - e μ + e μ))) * g (x - e μ) =
      g x * -star (U (x - e μ) μ) := by
    rw [sub_add_cancel, star_mul12, star_mul12, star_star12]
    linear_combination (-(star (U (x - e μ) μ)) * g x) * hg (x - e μ)
  simp only [hopA, gaugeU12, gaugeA, asmul_asmul, asmul_eadd, h1, h2]

/-- **Exact axial gauge covariance**: `D_{U'}(g·ψ) = σ(g)·D_U(ψ)`. -/
theorem axial_covariant (g : Site → Z12) (hg : IsUnitGauge12 g) (U : Links12) (ψ : Field12) (x : Site) :
    DA (gaugeU12 g U) (gaugeA g ψ) x = asmul (sig (g x)) (DA U ψ x) := by
  simp only [DA, hopA_gauge g hg, egamma_asmul, asmul_eadd]

/-- **One link field, every axial charge.** -/
theorem charge_axial (q : ℕ) (g : Site → Z12) (hg : IsUnitGauge12 g) (U : Links12) (ψ : Field12) (x : Site) :
    DA (charged q (gaugeU12 g U)) (gaugeA (fun y => g y ^ q) ψ) x = asmul (sig (g x) ^ q) (DA (charged q U) ψ x) := by
  rw [charged_gauge, axial_covariant _ (unit_pow g hg q), sig_pow]

/-! ## Mass needs the Higgs -/

/-- **A bare mass does not survive**: for the mass term `m·ψ` to be covariant under the axial `i` it would have to
equal `σ(i)·m·i* = −m`. -/
theorem mass_breaks : sig (gauss gi) * star (gauss gi) = -1 := by decide

/-- The operator with a Yukawa term, the Higgs field `φ` acting on `ψ` axially. -/
def DY (U : Links12) (φ : Site → Z12) (ψ : Field12) (x : Site) : ES :=
  eadd (DA U ψ x) (asmul (-φ x) (ψ x))

/-- The Higgs's gauge transformation, `φ ↦ σ(g)·φ·g*`. -/
def gaugeH (g : Site → Z12) (φ : Site → Z12) : Site → Z12 := fun x => sig (g x) * φ x * star (g x)

/-- **A Higgs restores covariance**: with the Yukawa term, the massive operator is exactly covariant. -/
theorem yukawa_covariant (g : Site → Z12) (hg : IsUnitGauge12 g) (U : Links12) (φ : Site → Z12)
    (ψ : Field12) (x : Site) :
    DY (gaugeU12 g U) (gaugeH g φ) (gaugeA g ψ) x = asmul (sig (g x)) (DY U φ ψ x) := by
  have h : -(sig (g x) * φ x * star (g x)) * g x = sig (g x) * -φ x := by
    linear_combination (-(sig (g x) * φ x)) * hg x
  simp only [DY, gaugeH, gaugeA, axial_covariant g hg, asmul_asmul, asmul_eadd, h]

/-- **The Higgs's charge**: under the axial generator `ζ` the Higgs picks up `σ(ζ)·ζ* = ζ⁶ = −1`, the charge `6` of
`Charge12.lean`; under `ω`, the triality part, it picks up nothing. -/
theorem higgs_charge :
    sig zeta * star zeta = zpow zeta 6 ∧ sig (ofT T.«ω») * star (ofT T.«ω») = 1 := by decide

end AlgebraicPhysics.Axial12
