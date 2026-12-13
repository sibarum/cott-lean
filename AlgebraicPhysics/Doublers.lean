import AlgebraicPhysics.Axial12

/-!
# The doublers

The naive lattice Dirac operator of `Gauge.lean`, `Lattice12.lean` and `Axial12.lean` replaces a derivative by the
symmetric difference `ψ(x + e_μ) − ψ(x − e_μ)`. That difference cannot see a field that alternates in sign along
`μ`: such a field is a second particle at the edge of the Brillouin zone, momentum `π` instead of `0`. In four
dimensions there are `2⁴ = 16` of them, the doublers. Everything here is exact, in integers: the alternating signs
`(−1)^(x_μ)` are the lattice's own plane waves at momentum `π`.

## What is proved

* `free_zero`, `doubler_zero`: **sixteen zero modes**. On the free lattice, every field with
  `ψ(x + e_μ) = ψ(x − e_μ)` is annihilated, and for each of the 16 patterns `n ∈ {0, π}⁴` and every constant spinor
  `u`, the field `(−1)^(n·x)·u` is one. The continuum has one, at momentum `0`.
* `doubling`: **the doubling symmetry**. `S_μ ψ(x) = (−1)^(x_μ)·γ^μ·j·ψ(x)` commutes with the lattice Dirac operator
  for every `Z12` link field, so it carries every solution, free or not, to another. `j` is `γ⁵`, and `γ^μ γ⁵` commutes
  with every `γ^ν` but `γ^μ`, with which it anticommutes (`gamma_G`); the sign `(−1)^(x_μ)` undoes exactly that one.
* `G_flips_chirality`: `S_μ` exchanges the halves, so it takes a left-handed solution to a right-handed one. The 16
  doublers alternate in chirality with the number of `π`s.
* `doubling_axial`: **the doublers carry the opposite axial charge**. With the links acting axially, `S_μ` carries a
  solution on the links `σ(U)` to one on the links `U`: the doubler feels the axial phase conjugated, `i ↦ −i`, while
  triality (`σ(ω) = ω`) is unchanged. Half the 16 species carry `X` and half `−X`, so the naive lattice cannot hold a
  single chiral species. This is the integer form of the Nielsen–Ninomiya theorem for this operator.
* `wilson_doubler`: **the Wilson term lifts them**. `W ψ(x) = Σ_μ (2ψ(x) − U_μ(x)·ψ(x + e_μ) − U_μ(x − e_μ)*·ψ(x − e_μ))`
  gives the doubler with `k` momenta at `π` the mass `4k`, and leaves the `k = 0` mode massless: masses
  `0, 4, 8, 12, 16` for `1, 4, 6, 4, 1` species.
* `wilson_gauge`, `wilson_axial`: the Wilson term is gauge covariant by `g`, vector and axial alike. The axial Dirac
  operator is covariant by `σ(g)` (`Axial12.axial_covariant`), so their sum is covariant only where `σ(g) = g`, the
  triality part (`sig_split`). Removing the doublers breaks the axial `Z4`, as a bare mass does, and keeps triality.

Not here: the continuum limit, and any operator that removes the doublers while keeping an exact lattice chiral
symmetry (Ginsparg–Wilson).
-/

open Matrix

namespace AlgebraicPhysics.Doublers

open Motion Spinor Dirac Clifford Gauge Charge12 Lattice12 Axial12

/-! ## Alternating signs -/

/-- `(−1)^n`. -/
def alt (n : ℤ) : ℤ := if n % 2 = 0 then 1 else -1

theorem alt_add_one (n : ℤ) : alt (n + 1) = -alt n := by
  simp only [alt]; split_ifs <;> omega

theorem alt_sub_one (n : ℤ) : alt (n - 1) = -alt n := by
  simp only [alt]; split_ifs <;> omega

theorem alt_mul_alt (n : ℤ) : alt n * alt n = 1 := by
  simp only [alt]; split_ifs <;> norm_num

/-- `−1` along the doubling direction `μ`, `1` along the others. -/
def sg (μ ν : Fin 4) : ℤ := if ν = μ then -1 else 1

theorem sg_sq (μ ν : Fin 4) (s : ℤ) : sg μ ν * s * sg μ ν = s := by
  simp only [sg]; split_ifs <;> ring_nf

theorem alt_shift_add (x : Site) (μ ν : Fin 4) : alt ((x + e ν) μ) = sg μ ν * alt (x μ) := by
  by_cases h : ν = μ
  · subst h; simp [e, sg, alt_add_one]
  · simp [e, sg, h, Ne.symm h]

theorem alt_shift_sub (x : Site) (μ ν : Fin 4) : alt ((x - e ν) μ) = sg μ ν * alt (x μ) := by
  by_cases h : ν = μ
  · subst h; simp [e, sg, alt_sub_one]
  · simp [e, sg, h, Ne.symm h]

/-! ## `γ^μ γ⁵` on tessarine spinors -/

theorem left_j (ψ : DSpinor) : left (smul Tess.j ψ) = left ψ := (chirality ψ).1
theorem right_j (ψ : DSpinor) : right (smul Tess.j ψ) = -right ψ := (chirality ψ).2

theorem j_dadd (ψ φ : DSpinor) : smul Tess.j (dadd ψ φ) = dadd (smul Tess.j ψ) (smul Tess.j φ) := by
  apply halves_inj
  · simp only [left_j, left_dadd]
  · simp only [right_j, right_dadd, neg_add]

theorem j_cs (c : GaussianInt) (ψ : DSpinor) : smul Tess.j (cs c ψ) = cs c (smul Tess.j ψ) := by
  apply halves_inj
  · simp only [left_j, left_cs]
  · simp only [right_j, right_cs, smul_neg]

theorem j_zsmul (m : ℤ) (ψ : DSpinor) : smul Tess.j (zsmul m ψ) = zsmul m (smul Tess.j ψ) := by
  apply halves_inj
  · simp only [left_j, left_zsmul]
  · simp only [right_j, right_zsmul, smul_neg]

theorem j_ax (c : GaussianInt) (ψ : DSpinor) : smul Tess.j (ax c ψ) = ax c (smul Tess.j ψ) := by
  apply halves_inj
  · simp only [left_j, left_ax]
  · simp only [right_j, right_ax, smul_neg]

/-- `γ^μ γ⁵`. -/
def G (μ : Fin 4) (ψ : DSpinor) : DSpinor := gamma μ (smul Tess.j ψ)

theorem left_G (μ : Fin 4) (ψ : DSpinor) : left (G μ ψ) = -(Γ μ *ᵥ right ψ) := by
  rw [G, gamma, gammaM_left, right_j, mulVec_neg]

theorem right_G (μ : Fin 4) (ψ : DSpinor) : right (G μ ψ) = -(conjM (Γ μ) *ᵥ left ψ) := by
  rw [G, gamma, gammaM_right, left_j]

/-- **`γ^μ γ⁵` swaps the halves**: it takes a left-handed spinor to a right-handed one and back. -/
theorem G_flips_chirality (μ : Fin 4) (ψ : DSpinor) :
    (right ψ = 0 → left (G μ ψ) = 0) ∧ (left ψ = 0 → right (G μ ψ) = 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [left_G, h, mulVec_zero, neg_zero]
  · rw [right_G, h, mulVec_zero, neg_zero]

theorem G_dadd (μ : Fin 4) (ψ φ : DSpinor) : G μ (dadd ψ φ) = dadd (G μ ψ) (G μ φ) := by
  rw [G, j_dadd, gamma_dadd]; rfl

theorem G_cs (μ : Fin 4) (c : GaussianInt) (ψ : DSpinor) : G μ (cs c ψ) = cs c (G μ ψ) := by
  rw [G, j_cs, gamma_cs]; rfl

theorem G_zsmul (μ : Fin 4) (m : ℤ) (ψ : DSpinor) : G μ (zsmul m ψ) = zsmul m (G μ ψ) := by
  rw [G, j_zsmul, gamma, gammaM_zsmul]; rfl

theorem G_ax (μ : Fin 4) (c : GaussianInt) (ψ : DSpinor) : G μ (ax c ψ) = ax (star c) (G μ ψ) := by
  rw [G, j_ax, gamma_ax]; rfl

theorem gamma_zsmul (ν : Fin 4) (m : ℤ) (ψ : DSpinor) : gamma ν (zsmul m ψ) = zsmul m (gamma ν ψ) :=
  gammaM_zsmul _ _ _

theorem anti_left (μ ν : Fin 4) :
    Γ ν * conjM (Γ μ) = -(((sg μ ν : ℤ) : GaussianInt) • (Γ μ * conjM (Γ ν))) := by
  revert μ ν; decide

theorem anti_right (μ ν : Fin 4) :
    conjM (Γ ν) * Γ μ = -(((sg μ ν : ℤ) : GaussianInt) • (conjM (Γ μ) * Γ ν)) := by
  revert μ ν; decide

/-- **`γ^μ γ⁵` commutes with every `γ^ν` but `γ^μ`, and anticommutes with that one.** -/
theorem gamma_G (μ ν : Fin 4) (ψ : DSpinor) : gamma ν (G μ ψ) = zsmul (sg μ ν) (G μ (gamma ν ψ)) := by
  apply halves_inj
  · rw [gamma, gammaM_left, right_G, left_zsmul, left_G, gammaM_right, mulVec_neg, mulVec_neg,
      neg_neg, mulVec_mulVec, mulVec_mulVec, anti_left, neg_mulVec, smul_mulVec, neg_neg]
  · rw [gamma, gammaM_right, left_G, right_zsmul, right_G, gammaM_left, mulVec_neg, neg_neg,
      mulVec_mulVec, mulVec_mulVec, anti_right, neg_mulVec, smul_mulVec, smul_neg]

/-! ## On spinors over ℤ[ζ₁₂] -/

def eG (μ : Fin 4) (ψ : ES) : ES := (G μ ψ.1, G μ ψ.2)

theorem eG_eadd (μ : Fin 4) (ψ φ : ES) : eG μ (eadd ψ φ) = eadd (eG μ ψ) (eG μ φ) := by
  simp only [eG, eadd, G_dadd]

theorem esmul_eG (μ : Fin 4) (z : Z12) (ψ : ES) : esmul z (eG μ ψ) = eG μ (esmul z ψ) := by
  simp only [eG, esmul, G_dadd, G_cs]

theorem asmul_eG (μ : Fin 4) (z : Z12) (ψ : ES) : asmul z (eG μ ψ) = eG μ (asmul (sig z) ψ) := by
  simp only [eG, asmul, sig, G_dadd, G_ax, star_neg, star_star]

theorem eG_ezsmul (μ : Fin 4) (m : ℤ) (ψ : ES) : eG μ (ezsmul m ψ) = ezsmul m (eG μ ψ) := by
  simp only [eG, ezsmul, G_zsmul]

theorem egamma_ezsmul (ν : Fin 4) (m : ℤ) (ψ : ES) : egamma ν (ezsmul m ψ) = ezsmul m (egamma ν ψ) := by
  simp only [egamma, ezsmul, gamma_zsmul]

theorem egamma_eG (μ ν : Fin 4) (ψ : ES) : egamma ν (eG μ ψ) = ezsmul (sg μ ν) (eG μ (egamma ν ψ)) := by
  simp only [egamma, eG, ezsmul, gamma_G]

theorem ezsmul_ezsmul (a b : ℤ) (ψ : ES) : ezsmul a (ezsmul b ψ) = ezsmul (a * b) ψ := by
  simp only [ezsmul, zsmul_zsmul]

theorem ezsmul_eadd (m : ℤ) (ψ φ : ES) : ezsmul m (eadd ψ φ) = eadd (ezsmul m ψ) (ezsmul m φ) := by
  ext a <;> simp only [ezsmul, eadd, zsmul, dadd, tadd] <;> ring_nf

theorem asmul_ezsmul (z : Z12) (m : ℤ) (ψ : ES) : asmul z (ezsmul m ψ) = ezsmul m (asmul z ψ) := by
  ext1 <;> apply dspinor_ext <;> intro a <;>
    simp only [asmul, ezsmul, left_dadd, right_dadd, left_ax, right_ax, left_zsmul, right_zsmul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring_nf

/-! ## The doubling symmetry -/

/-- `S_μ ψ(x) = (−1)^(x_μ)·γ^μ γ⁵·ψ(x)`. -/
def S (μ : Fin 4) (ψ : Field12) : Field12 := fun x => ezsmul (alt (x μ)) (eG μ (ψ x))

theorem hop12_S (μ : Fin 4) (U : Links12) (ψ : Field12) (x : Site) (ν : Fin 4) :
    hop12 U (S μ ψ) x ν = ezsmul (sg μ ν * alt (x μ)) (eG μ (hop12 U ψ x ν)) := by
  simp only [hop12, S, alt_shift_add, alt_shift_sub, esmul_ezsmul, esmul_eG, eG_eadd, ezsmul_eadd]

theorem egamma_hop_S (μ ν : Fin 4) (h : ES) (s : ℤ) :
    egamma ν (ezsmul (sg μ ν * s) (eG μ h)) = ezsmul s (eG μ (egamma ν h)) := by
  rw [egamma_ezsmul, egamma_eG, ezsmul_ezsmul, sg_sq]

/-- **The doubling symmetry**: `S_μ` commutes with the lattice Dirac operator, for every `Z12` link field. -/
theorem doubling (μ : Fin 4) (U : Links12) (ψ : Field12) (x : Site) :
    D12 U (S μ ψ) x = S μ (D12 U ψ) x := by
  simp only [D12, hop12_S, egamma_hop_S, S, eG_eadd, ezsmul_eadd]

/-- `σ` on every link. -/
def sigL (U : Links12) : Links12 := fun x μ => sig (U x μ)

theorem hopA_S (μ : Fin 4) (U : Links12) (ψ : Field12) (x : Site) (ν : Fin 4) :
    hopA U (S μ ψ) x ν = ezsmul (sg μ ν * alt (x μ)) (eG μ (hopA (sigL U) ψ x ν)) := by
  simp only [hopA, S, sigL, alt_shift_add, alt_shift_sub, asmul_ezsmul, asmul_eG, eG_eadd, ezsmul_eadd,
    sig_neg, sig_star]

/-- **The doublers carry the opposite axial charge**: `S_μ` carries a solution on the axial links `σ(U)` to one on
the links `U`. -/
theorem doubling_axial (μ : Fin 4) (U : Links12) (ψ : Field12) (x : Site) :
    DA U (S μ ψ) x = S μ (DA (sigL U) ψ) x := by
  simp only [DA, hopA_S, egamma_hop_S, S, eG_eadd, ezsmul_eadd]

/-- `σ` conjugates the axial `i` and fixes triality's `ω`. -/
theorem sig_split : sig (gauss gi) = gauss (-gi) ∧ sig (ofT T.«ω») = ofT T.«ω» ∧ sig zeta ≠ zeta := by
  decide

/-! ## Sixteen zero modes -/

/-- The free lattice: every link `1`. -/
def free12 : Links12 := fun _ _ => 1

def ezero : ES := (fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩)

theorem ezsmul_zero (ψ : ES) : ezsmul 0 ψ = ezero := by
  ext a <;> simp [ezsmul, ezero, zsmul]

theorem eadd_ezero (ψ : ES) : eadd ψ ezero = ψ := by
  ext a <;> simp [eadd, ezero, dadd, tadd]

theorem egamma_ezero (ν : Fin 4) : egamma ν ezero = ezero := by
  have := egamma_ezsmul ν 0 ezero
  rwa [ezsmul_zero, ezsmul_zero] at this

theorem free_hop (φ : ES) : eadd (esmul 1 φ) (esmul (-star 1) φ) = ezero := by
  rw [star_one12, esmul_one]
  ext a <;> simp [esmul, eadd, ezero, dadd, tadd, cs, one_def, neg_def]

/-- **The free operator cannot see a period-2 field**: if `ψ(x + e_μ) = ψ(x − e_μ)` everywhere, `D ψ = 0`. -/
theorem free_zero (ψ : Field12) (h : ∀ x ν, ψ (x + e ν) = ψ (x - e ν)) (x : Site) : D12 free12 ψ x = ezero := by
  have hop : ∀ ν, hop12 free12 ψ x ν = ezero := fun ν => by
    simp only [hop12, free12, h x ν, free_hop]
  simp only [D12, hop, egamma_ezero, eadd_ezero]

/-- `(−1)^(n·x)` for `n ∈ {0, π}⁴`, a Boolean per axis. -/
def phase (n : Fin 4 → Bool) (x : Site) : ℤ := ∏ ν, if n ν then alt (x ν) else 1

/-- The doubler `n` with spinor `u`. -/
def doubler (n : Fin 4 → Bool) (u : ES) : Field12 := fun x => ezsmul (phase n x) u

theorem phase_shift (n : Fin 4 → Bool) (x : Site) (ν : Fin 4) : phase n (x + e ν) = phase n (x - e ν) := by
  apply Finset.prod_congr rfl
  intro ν' _
  by_cases h : ν' = ν
  · subst h; simp [e, alt_add_one, alt_sub_one]
  · simp [e, h]

/-- **Sixteen zero modes**: every doubler pattern, with every constant spinor, solves the free equation. -/
theorem doubler_zero (n : Fin 4 → Bool) (u : ES) (x : Site) : D12 free12 (doubler n u) x = ezero :=
  free_zero _ (fun y ν => by simp only [doubler, phase_shift]) x

/-- The sixteen patterns differ: `n` and `n'` disagree at a site one step from the origin. -/
theorem phase_unit (n : Fin 4 → Bool) (ν : Fin 4) : phase n (e ν) = if n ν then -1 else 1 := by
  fin_cases ν <;>
    simp [phase, Fin.prod_univ_four, e, Pi.single_apply, alt]

/-! ## The Wilson term -/

/-- One direction of the Wilson term, before the `2ψ(x)`: `U ψ(x + e_μ) + U* ψ(x − e_μ)`. -/
def wh (U : Links12) (ψ : Field12) (x : Site) (ν : Fin 4) : ES :=
  eadd (esmul (U x ν) (ψ (x + e ν))) (esmul (star (U (x - e ν) ν)) (ψ (x - e ν)))

/-- `W ψ(x) = 8ψ(x) − Σ_μ (U ψ(x + e_μ) + U* ψ(x − e_μ))`. -/
def W (U : Links12) (ψ : Field12) (x : Site) : ES :=
  eadd (ezsmul 8 (ψ x)) (ezsmul (-1) (eadd (eadd (wh U ψ x 0) (wh U ψ x 1)) (eadd (wh U ψ x 2) (wh U ψ x 3))))

def flipSign (n : Fin 4 → Bool) (ν : Fin 4) : ℤ := if n ν then -1 else 1

theorem phase_add (n : Fin 4 → Bool) (x : Site) (ν : Fin 4) :
    phase n (x + e ν) = flipSign n ν * phase n x := by
  fin_cases ν <;> simp [phase, flipSign, Fin.prod_univ_four, e, Pi.single_apply, alt_add_one] <;>
    split_ifs <;> ring_nf

theorem eadd_ezsmul (a b : ℤ) (u : ES) : eadd (ezsmul a u) (ezsmul b u) = ezsmul (a + b) u := by
  ext i <;> simp only [eadd, ezsmul, zsmul, dadd, tadd] <;> push_cast <;> ring_nf

theorem wh_doubler (n : Fin 4 → Bool) (u : ES) (x : Site) (ν : Fin 4) :
    wh free12 (doubler n u) x ν = ezsmul (2 * flipSign n ν * phase n x) u := by
  have h1 : phase n (x - e ν) = flipSign n ν * phase n x := by rw [← phase_shift, phase_add]
  simp only [wh, free12, star_one12, esmul_one, doubler, phase_add, h1, eadd_ezsmul]
  congr 1; ring

/-- The number of momenta at `π`. -/
def count (n : Fin 4 → Bool) : ℤ := ∑ ν, if n ν then 1 else 0

theorem wilson_count (n : Fin 4 → Bool) :
    8 - 2 * (flipSign n 0 + flipSign n 1 + flipSign n 2 + flipSign n 3) = 4 * count n := by
  simp only [flipSign, count, Fin.sum_univ_four]
  split_ifs <;> norm_num

/-- **The Wilson term lifts the doublers**: the doubler with `k` momenta at `π` gets the mass `4k`, and the
`k = 0` mode stays massless. -/
theorem wilson_doubler (n : Fin 4 → Bool) (u : ES) (x : Site) :
    W free12 (doubler n u) x = ezsmul (4 * count n) (doubler n u x) := by
  simp only [W, wh_doubler, eadd_ezsmul, ezsmul_ezsmul, doubler]
  congr 1
  rw [← wilson_count]; ring

/-- The masses: `0` once, `4` four times, `8` six times, `12` four times, `16` once. -/
theorem wilson_spectrum :
    (List.range 5).map (fun k => ((Finset.univ : Finset (Fin 4 → Bool)).filter
      (fun n => count n = k)).card) = [1, 4, 6, 4, 1] := by
  decide

/-! ## Lifting the doublers breaks the axial charge -/

theorem wh_gauge (g : Site → Z12) (hg : IsUnitGauge12 g) (U : Links12) (ψ : Field12) (x : Site) (ν : Fin 4) :
    wh (gaugeU12 g U) (gauge12 g ψ) x ν = esmul (g x) (wh U ψ x ν) := by
  have h1 : g x * U x ν * star (g (x + e ν)) * g (x + e ν) = g x * U x ν := by
    rw [mul_assoc, hg, mul_one]
  have h2 : star (g (x - e ν) * U (x - e ν) ν * star (g (x - e ν + e ν))) * g (x - e ν) =
      g x * star (U (x - e ν) ν) := by
    rw [sub_add_cancel, star_mul12, star_mul12, star_star12]
    linear_combination (star (U (x - e ν) ν) * g x) * hg (x - e ν)
  simp only [wh, gaugeU12, gauge12, esmul_esmul, esmul_eadd, h1, h2]

/-- The Wilson term is gauge covariant, with the links acting as vector phases. -/
theorem wilson_gauge (g : Site → Z12) (hg : IsUnitGauge12 g) (U : Links12) (ψ : Field12) (x : Site) :
    W (gaugeU12 g U) (gauge12 g ψ) x = esmul (g x) (W U ψ x) := by
  simp only [W, wh_gauge g hg, esmul_eadd, esmul_ezsmul]; rfl

/-- The Wilson term with the links acting axially. -/
def whA (U : Links12) (ψ : Field12) (x : Site) (ν : Fin 4) : ES :=
  eadd (asmul (U x ν) (ψ (x + e ν))) (asmul (star (U (x - e ν) ν)) (ψ (x - e ν)))

def WA (U : Links12) (ψ : Field12) (x : Site) : ES :=
  eadd (ezsmul 8 (ψ x)) (ezsmul (-1) (eadd (eadd (whA U ψ x 0) (whA U ψ x 1)) (eadd (whA U ψ x 2) (whA U ψ x 3))))

theorem whA_gauge (g : Site → Z12) (hg : IsUnitGauge12 g) (U : Links12) (ψ : Field12) (x : Site) (ν : Fin 4) :
    whA (gaugeU12 g U) (gaugeA g ψ) x ν = asmul (g x) (whA U ψ x ν) := by
  have h1 : g x * U x ν * star (g (x + e ν)) * g (x + e ν) = g x * U x ν := by
    rw [mul_assoc, hg, mul_one]
  have h2 : star (g (x - e ν) * U (x - e ν) ν * star (g (x - e ν + e ν))) * g (x - e ν) =
      g x * star (U (x - e ν) ν) := by
    rw [sub_add_cancel, star_mul12, star_mul12, star_star12]
    linear_combination (star (U (x - e ν) ν) * g x) * hg (x - e ν)
  simp only [whA, gaugeU12, gaugeA, asmul_asmul, asmul_eadd, h1, h2]

/-- **The axial Wilson term transforms by `g`, not `σ(g)`**: with the Dirac operator's `σ(g)`
(`Axial12.axial_covariant`), the sum is covariant only where `σ(g) = g`, the triality part. -/
theorem wilson_axial (g : Site → Z12) (hg : IsUnitGauge12 g) (U : Links12) (ψ : Field12) (x : Site) :
    WA (gaugeU12 g U) (gaugeA g ψ) x = asmul (g x) (WA U ψ x) := by
  simp only [WA, whA_gauge g hg, asmul_eadd, asmul_ezsmul]; rfl

end AlgebraicPhysics.Doublers
