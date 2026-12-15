import CliffordMachine.Phases
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The oscillator picture: Kuramoto dynamics and the Ising energy

Core `i` holds a phase `θ_i`, and the phases move by

`dθ_i/dt = ω_i + Σ_j K_ij sin(θ_j − θ_i) − s · sin(2θ_i)`.

The first two terms are Kuramoto's. The last is a *pinning* term, which pulls each phase towards `0` or `π`;
`s = 0` is the plain model. What is proved:

* **It descends an energy** (`energy_flow`, `energy_antitone`), for symmetric `K`.
* **On bits the energy is Ising's** (`energy_ofBits`), and every bit string is stationary (`field_ofBits`).
* **Without pinning, bits are not enough**: on the antiferromagnetic triangle the phases reach `−3/2`, and
  every bit string has at least `−1` (`triangle_phases`, `triangle_bits`).
* **With enough pinning they are**: if `s ≥ 2 Σ_j |K_ij|`, rounding the phases to bits never raises the energy
  (`energy_round_le`), so an Ising ground state is a ground state of the phases (`ising_ground`).
* **But then every bit string is a trap**: once `s > Σ_j |K_ij|` each one is a strict local minimum
  (`bits_strict_min`), so the flow alone does not search.
* **A local readout cannot give Bell's cosine** (`no_local_cosine`).
-/

namespace CliffordMachine.Kuramoto

open Finset

variable {ι : Type*} [Fintype ι]

/-- The velocity of core `i`. -/
noncomputable def field (K : ι → ι → ℝ) (ω : ι → ℝ) (s : ℝ) (θ : ι → ℝ) (i : ι) : ℝ :=
  ω i + ∑ j, K i j * Real.sin (θ j - θ i) - s * Real.sin (2 * θ i)

/-- The energy. The double sum meets every link twice, hence the half. -/
noncomputable def energy (K : ι → ι → ℝ) (ω : ι → ℝ) (s : ℝ) (θ : ι → ℝ) : ℝ :=
  -(1 / 2) * ∑ i, ∑ j, K i j * Real.cos (θ i - θ j) - ∑ i, ω i * θ i - s / 2 * ∑ i, Real.cos (2 * θ i)

/-! ## Descent -/

/-- The velocity is minus the gradient: moving the phases at any rates `v` changes the energy at the rate
`−Σ field_i · v_i`. -/
theorem energy_hasDerivAt {K : ι → ι → ℝ} (hK : ∀ i j, K i j = K j i) (ω : ι → ℝ) (s : ℝ)
    {θ : ℝ → ι → ℝ} {v : ι → ℝ} {t : ℝ} (h : ∀ i, HasDerivAt (fun t => θ t i) (v i) t) :
    HasDerivAt (fun t => energy K ω s (θ t)) (-∑ i, field K ω s (θ t) i * v i) t := by
  have h1 := HasDerivAt.fun_sum (u := univ) fun i _ => HasDerivAt.fun_sum (u := univ) fun j _ =>
    (((h i).sub (h j)).cos).const_mul (K i j)
  have h2 := HasDerivAt.fun_sum (u := univ) fun i _ => (h i).const_mul (ω i)
  have h3 := HasDerivAt.fun_sum (u := univ) fun i _ => ((h i).const_mul 2).cos
  refine (((h1.const_mul (-(1 / 2))).sub h2).sub (h3.const_mul (s / 2))).congr_deriv ?_
  -- both ends of a link see the same torque, with opposite signs
  have hswap : ∑ i, ∑ j, K i j * (Real.sin (θ t j - θ t i) * v j)
      = -∑ i, ∑ j, K i j * (Real.sin (θ t j - θ t i) * v i) := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hK j i, ← neg_sub (θ t j), Real.sin_neg]; ring
  have e1 : ∑ i, ∑ j, K i j * (-Real.sin (θ t i - θ t j) * (v i - v j))
      = 2 * ∑ i, ∑ j, K i j * (Real.sin (θ t j - θ t i) * v i) := by
    have : ∀ i j, K i j * (-Real.sin (θ t i - θ t j) * (v i - v j))
        = K i j * (Real.sin (θ t j - θ t i) * v i) - K i j * (Real.sin (θ t j - θ t i) * v j) := fun i j => by
      rw [← neg_sub (θ t j), Real.sin_neg]; ring
    simp only [this, sum_sub_distrib]
    rw [hswap]; ring
  have e2 : ∑ i, field K ω s (θ t) i * v i = ∑ i, ω i * v i
      + ∑ i, ∑ j, K i j * (Real.sin (θ t j - θ t i) * v i) - s * ∑ i, Real.sin (2 * θ t i) * v i := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : ∑ j, K i j * (Real.sin (θ t j - θ t i) * v i) = (∑ j, K i j * Real.sin (θ t j - θ t i)) * v i := by
      rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
    rw [this, field]; ring
  have e3 : ∑ i, -Real.sin (2 * θ t i) * (2 * v i) = -2 * ∑ i, Real.sin (2 * θ t i) * v i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  simp only [Pi.sub_apply] at *
  rw [e1, e2, e3]; ring

/-- A trajectory of the machine. -/
def Flows (K : ι → ι → ℝ) (ω : ι → ℝ) (s : ℝ) (θ : ℝ → ι → ℝ) : Prop :=
  ∀ t i, HasDerivAt (fun t => θ t i) (field K ω s (θ t) i) t

/-- **The dynamics descends**: along a trajectory the energy falls at the rate `Σ (dθ_i/dt)²`. -/
theorem energy_flow {K : ι → ι → ℝ} (hK : ∀ i j, K i j = K j i) {ω : ι → ℝ} {s : ℝ} {θ : ℝ → ι → ℝ}
    (h : Flows K ω s θ) (t : ℝ) :
    HasDerivAt (fun t => energy K ω s (θ t)) (-∑ i, field K ω s (θ t) i ^ 2) t := by
  simpa only [sq] using energy_hasDerivAt hK ω s (h t)

theorem energy_antitone {K : ι → ι → ℝ} (hK : ∀ i j, K i j = K j i) {ω : ι → ℝ} {s : ℝ} {θ : ℝ → ι → ℝ}
    (h : Flows K ω s θ) : Antitone fun t => energy K ω s (θ t) :=
  antitone_of_deriv_nonpos (fun t => (energy_flow hK h t).differentiableAt) fun t => by
    rw [(energy_flow hK h t).deriv]
    exact neg_nonpos.2 (sum_nonneg fun i _ => sq_nonneg _)

/-! ## Symmetry, and two cores -/

/-- Without pinning only differences matter, so the zero of phase is a convention. A bit read as `θ = 0` or
`θ = π` needs a reference, and pinning supplies it. -/
theorem field_shift (K : ι → ι → ℝ) (ω : ι → ℝ) (θ : ι → ℝ) (c : ℝ) :
    field K ω 0 (fun i => θ i + c) = field K ω 0 θ := by
  funext i; simp [field]

/-- The links move no phase on average: the total rate is the total frequency. -/
theorem sum_field {K : ι → ι → ℝ} (hK : ∀ i j, K i j = K j i) (ω θ : ι → ℝ) :
    ∑ i, field K ω 0 θ i = ∑ i, ω i := by
  have : ∑ i, ∑ j, K i j * Real.sin (θ j - θ i) = -∑ i, ∑ j, K i j * Real.sin (θ j - θ i) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [hK j i, ← neg_sub (θ j), Real.sin_neg]; ring
  simp only [field, zero_mul, sub_zero, sum_add_distrib]
  linarith

/-- The phase difference of two cores. -/
theorem two_cores (K : Fin 2 → Fin 2 → ℝ) (hK : K 1 0 = K 0 1) (ω θ : Fin 2 → ℝ) :
    field K ω 0 θ 1 - field K ω 0 θ 0 = (ω 1 - ω 0) - 2 * K 0 1 * Real.sin (θ 1 - θ 0) := by
  simp only [field, Fin.sum_univ_two, sub_self, Real.sin_zero, hK]
  rw [← neg_sub (θ 1), Real.sin_neg]; ring

/-- **Two cores can lock** exactly when their frequencies differ by at most `2k`. -/
theorem lock_iff {k : ℝ} (hk : 0 < k) (Δ : ℝ) : (∃ φ, Δ - 2 * k * Real.sin φ = 0) ↔ |Δ| ≤ 2 * k := by
  constructor
  · rintro ⟨φ, h⟩
    rw [sub_eq_zero.1 h, abs_mul, abs_of_pos (by positivity : 0 < 2 * k)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one φ)
  · intro h
    obtain ⟨h1, h2⟩ := abs_le.1 h
    refine ⟨Real.arcsin (Δ / (2 * k)), ?_⟩
    rw [Real.sin_arcsin (by rw [le_div_iff₀ (by positivity)]; linarith)
      (by rw [div_le_iff₀ (by positivity)]; linarith)]
    field_simp; ring

/-- **The order parameter**: the sum over all links is the squared length of `Σ e^(iθ)`. -/
theorem order_parameter (θ : ι → ℝ) : ∑ i, ∑ j, Real.cos (θ i - θ j)
    = (∑ i, Real.cos (θ i)) ^ 2 + (∑ i, Real.sin (θ i)) ^ 2 := by
  simp only [Real.cos_sub, sum_add_distrib, sq, sum_mul_sum]

/-! ## Bits -/

/-- The phase of a bit: `0` reads `0`, `π` reads `1`. -/
noncomputable def ph (b : ZMod 2) : ℝ := if b = 0 then 0 else Real.pi

/-- The spin of a bit, the eigenvalue of `Z`. -/
def spin (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

/-- A bit string as phases. -/
noncomputable def ofBits (e : ι → ZMod 2) : ι → ℝ := fun i => ph (e i)

theorem bitOf_ph (b : ZMod 2) : bitOf (ph b) = if b = 0 then 0 else 1 := by
  unfold bitOf ph; split_ifs <;> norm_num

theorem cos_ph (b : ZMod 2) : Real.cos (ph b) = spin b := by
  unfold ph spin; split_ifs <;> simp

theorem cos_near (a b : ZMod 2) (x y : ℝ) :
    Real.cos (ph a + x - (ph b + y)) = spin a * spin b * Real.cos (x - y) := by
  unfold ph spin
  split_ifs
  · simp
  · rw [show 0 + x - (Real.pi + y) = x - y - Real.pi by ring, Real.cos_sub_pi]; ring
  · rw [show Real.pi + x - (0 + y) = x - y + Real.pi by ring, Real.cos_add_pi]; ring
  · rw [show Real.pi + x - (Real.pi + y) = x - y by ring]; ring

theorem cos_two_near (b : ZMod 2) (x : ℝ) : Real.cos (2 * (ph b + x)) = Real.cos (2 * x) := by
  unfold ph
  split_ifs
  · simp
  · rw [show 2 * (Real.pi + x) = 2 * x + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- The Ising energy of a bit string. -/
noncomputable def ising (K : ι → ι → ℝ) (e : ι → ZMod 2) : ℝ :=
  -(1 / 2) * ∑ i, ∑ j, K i j * (spin (e i) * spin (e j))

/-- **On bits the energy is Ising's**, up to a constant that pinning adds to every bit string alike. -/
theorem energy_ofBits (K : ι → ι → ℝ) (s : ℝ) (e : ι → ZMod 2) :
    energy K 0 s (ofBits e) = ising K e - s / 2 * Fintype.card ι := by
  have h1 : ∀ i j, Real.cos (ph (e i) - ph (e j)) = spin (e i) * spin (e j) := fun i j => by
    simpa using cos_near (e i) (e j) 0 0
  have h2 : ∀ i, Real.cos (2 * ph (e i)) = 1 := fun i => by simpa using cos_two_near (e i) 0
  simp [energy, ising, ofBits, h1, h2]

/-- **Every bit string is stationary**, pinned or not: started exactly on bits, the dynamics does nothing. -/
theorem field_ofBits (K : ι → ι → ℝ) (s : ℝ) (e : ι → ZMod 2) : field K 0 s (ofBits e) = 0 := by
  have h1 : ∀ a b : ZMod 2, Real.sin (ph a - ph b) = 0 := fun a b => by
    unfold ph; split_ifs <;> simp
  have h2 : ∀ a : ZMod 2, Real.sin (2 * ph a) = 0 := fun a => by unfold ph; split_ifs <;> simp
  funext i; simp [field, ofBits, h1, h2]

/-- **CZ's phase is three Kuramoto links**: on bits, `π · b_a · b_b` is made of the link between the two cores
and a link from each to a reference core held at phase `0`. -/
theorem link_phase_links (a b : ZMod 2) : Real.pi * bitOf (ph a) * bitOf (ph b) =
    Real.pi / 4 * (1 - Real.cos (ph a - ph 0) - Real.cos (ph b - ph 0) + Real.cos (ph a - ph b)) := by
  have h : Real.cos (ph a - ph b) = Real.cos (ph a) * Real.cos (ph b) := by
    simpa [cos_ph] using cos_near a b 0 0
  rw [link_phase, h]; simp [ph]

/-! ## Links that agree, and links that cannot -/

/-- When no link is negative, all phases equal is a ground state, and it is a bit string. -/
theorem sync_ground {K : ι → ι → ℝ} (hK : ∀ i j, 0 ≤ K i j) (θ : ι → ℝ) :
    energy K 0 0 (ofBits 0) ≤ energy K 0 0 θ := by
  have : ∑ i, ∑ j, K i j * Real.cos (θ i - θ j) ≤ ∑ i, ∑ j, K i j :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_of_le_one_right (hK i j) (Real.cos_le_one _)
  simp [energy, ofBits, ph]
  linarith

/-- The antiferromagnetic triangle: three cores, every two of them wanting to differ. -/
def triangle : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then 0 else -1

theorem triangle_energy (θ : Fin 3 → ℝ) : energy triangle 0 0 θ =
    Real.cos (θ 0 - θ 1) + Real.cos (θ 0 - θ 2) + Real.cos (θ 1 - θ 2) := by
  simp only [energy, triangle, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.reduceEq, if_true, if_false, zero_mul, Pi.zero_apply]
  rw [← neg_sub (θ 0) (θ 1), ← neg_sub (θ 0) (θ 2), ← neg_sub (θ 1) (θ 2)]
  simp only [Real.cos_neg]; ring

/-- No bit string goes below `−1`. -/
theorem triangle_bits (e : Fin 3 → ZMod 2) : -1 ≤ energy triangle 0 0 (ofBits e) := by
  have h : ∀ i j, Real.cos (ph (e i) - ph (e j)) = spin (e i) * spin (e j) := fun i j => by
    simpa using cos_near (e i) (e j) 0 0
  rw [triangle_energy]
  simp only [ofBits, h]
  unfold spin
  split_ifs <;> norm_num

/-- `−3/2` is the least energy over all phases. -/
theorem triangle_bound (θ : Fin 3 → ℝ) : -(3 / 2) ≤ energy triangle 0 0 θ := by
  have h := order_parameter θ
  simp only [Fin.sum_univ_three, sub_self, Real.cos_zero] at h
  rw [← neg_sub (θ 0) (θ 1), ← neg_sub (θ 0) (θ 2), ← neg_sub (θ 1) (θ 2)] at h
  simp only [Real.cos_neg] at h
  rw [triangle_energy]
  nlinarith [sq_nonneg (Real.cos (θ 0) + Real.cos (θ 1) + Real.cos (θ 2)),
    sq_nonneg (Real.sin (θ 0) + Real.sin (θ 1) + Real.sin (θ 2))]

/-- **Frustration leaves the lattice**: phases a third of a turn apart reach `−3/2`, below every bit string. -/
theorem triangle_phases : energy triangle 0 0 ![0, 2 * Real.pi / 3, -(2 * Real.pi / 3)] = -(3 / 2) := by
  have h : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [triangle_energy]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_sub, Real.cos_neg, neg_neg]
  rw [show 2 * Real.pi / 3 - -(2 * Real.pi / 3) = 2 * (2 * Real.pi / 3) by ring, Real.cos_two_mul, h]
  norm_num

/-! ## Pinning -/

/-- The total strength of the links at core `i`. -/
def strength (K : ι → ι → ℝ) (i : ι) : ℝ := ∑ j, |K i j|

theorem one_sub_cos_sub (x y : ℝ) :
    1 - Real.cos (x - y) ≤ 2 * (1 - Real.cos x) + 2 * (1 - Real.cos y) := by
  rw [Real.cos_sub]
  nlinarith [sq_nonneg (Real.cos x + Real.cos y - 2), sq_nonneg (Real.sin x + Real.sin y),
    Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]

/-- The energy near a bit string, for displacements `δ` of any size. -/
theorem energy_near {K : ι → ι → ℝ} (hK : ∀ i j, K i j = K j i) (s : ℝ) (e : ι → ZMod 2) (δ : ι → ℝ) :
    energy K 0 s (ofBits e)
      + ∑ i, (1 - Real.cos (δ i)) * (s * (1 + Real.cos (δ i)) - 2 * strength K i)
      ≤ energy K 0 s fun i => ph (e i) + δ i := by
  have hspin : ∀ b, |spin b| = 1 := fun b => by unfold spin; split_ifs <;> simp
  -- the links lose at most `2 Σ_i strength_i (1 − cos δ_i)`
  have hlink : ∑ i, ∑ j, K i j * (spin (e i) * spin (e j) * Real.cos (δ i - δ j))
      ≤ ∑ i, ∑ j, K i j * (spin (e i) * spin (e j)) + 4 * ∑ i, strength K i * (1 - Real.cos (δ i)) := by
    have hb : ∑ i, ∑ j, |K i j| * (2 * (1 - Real.cos (δ i)) + 2 * (1 - Real.cos (δ j)))
        = 4 * ∑ i, strength K i * (1 - Real.cos (δ i)) := by
      have h1 : ∑ i, ∑ j, |K i j| * (1 - Real.cos (δ i)) = ∑ i, strength K i * (1 - Real.cos (δ i)) :=
        sum_congr rfl fun i _ => by rw [strength, sum_mul]
      have h2 : ∑ i, ∑ j, |K i j| * (1 - Real.cos (δ j)) = ∑ i, strength K i * (1 - Real.cos (δ i)) := by
        rw [sum_comm, ← h1]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hK]
      have h3 : ∀ i j, |K i j| * (2 * (1 - Real.cos (δ i)) + 2 * (1 - Real.cos (δ j)))
          = 2 * (|K i j| * (1 - Real.cos (δ i))) + 2 * (|K i j| * (1 - Real.cos (δ j))) := fun i j => by ring
      simp only [h3, sum_add_distrib, ← mul_sum]
      rw [h1, h2]; ring
    rw [← hb, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have ha : |K i j * (spin (e i) * spin (e j))| = |K i j| := by rw [abs_mul, abs_mul, hspin, hspin]; ring
    have hc : 0 ≤ 1 - Real.cos (δ i - δ j) := sub_nonneg.2 (Real.cos_le_one _)
    have h1 := mul_le_mul_of_nonneg_right (neg_abs_le (K i j * (spin (e i) * spin (e j)))) hc
    have h2 := mul_le_mul_of_nonneg_left (one_sub_cos_sub (δ i) (δ j)) (abs_nonneg (K i j))
    rw [ha] at h1
    linarith
  have hpin : ∑ i, (1 - Real.cos (δ i)) * (s * (1 + Real.cos (δ i)) - 2 * strength K i)
      = s / 2 * Fintype.card ι - s / 2 * ∑ i, Real.cos (2 * δ i)
        - 2 * ∑ i, strength K i * (1 - Real.cos (δ i)) := by
    have : (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by simp
    rw [this]
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [Real.cos_two_mul]; ring
  rw [energy_ofBits, hpin]
  simp only [energy, ising, cos_near, cos_two_near, Pi.zero_apply, zero_mul, sum_const_zero]
  linarith

/-- **Every bit string is a strict local minimum** once pinning beats the links. The condition holds near
`δ = 0` as soon as `s > strength K i`, and it says how far the basin reaches. -/
theorem bits_strict_min {K : ι → ι → ℝ} (hK : ∀ i j, K i j = K j i) {s : ℝ} (e : ι → ZMod 2) {δ : ι → ℝ}
    (h : ∀ i, 2 * strength K i < s * (1 + Real.cos (δ i))) (hδ : ∃ i, Real.cos (δ i) ≠ 1) :
    energy K 0 s (ofBits e) < energy K 0 s fun i => ph (e i) + δ i := by
  refine lt_of_lt_of_le (lt_add_of_pos_right _ ?_) (energy_near hK s e δ)
  obtain ⟨i, hi⟩ := hδ
  exact sum_pos' (fun i _ => mul_nonneg (sub_nonneg.2 (Real.cos_le_one _)) (sub_nonneg.2 (h i).le))
    ⟨i, mem_univ i, mul_pos (sub_pos.2 (lt_of_le_of_ne (Real.cos_le_one _) hi)) (sub_pos.2 (h i))⟩

/-- Reading a phase as the nearer bit. -/
noncomputable def round (θ : ι → ℝ) : ι → ZMod 2 := fun i => if 0 ≤ Real.cos (θ i) then 0 else 1

/-- **Rounding never raises the energy**, when pinning is at least twice the links at every core. -/
theorem energy_round_le {K : ι → ι → ℝ} (hK : ∀ i j, K i j = K j i) {s : ℝ}
    (hs : ∀ i, 2 * strength K i ≤ s) (θ : ι → ℝ) : energy K 0 s (ofBits (round θ)) ≤ energy K 0 s θ := by
  have h := energy_near hK s (round θ) fun i => θ i - ph (round θ i)
  simp only [add_sub_cancel] at h
  refine le_trans (le_add_of_nonneg_right (sum_nonneg fun i _ => ?_)) h
  have hc : 0 ≤ Real.cos (θ i - ph (round θ i)) := by
    by_cases hi : 0 ≤ Real.cos (θ i)
    · simp [round, ph, hi]
    · simp only [round, ph, hi, if_false, one_ne_zero, Real.cos_sub_pi]; linarith
  have hs0 : 0 ≤ s := le_trans (mul_nonneg two_pos.le (sum_nonneg fun j _ => abs_nonneg (K i j))) (hs i)
  exact mul_nonneg (sub_nonneg.2 (Real.cos_le_one _)) (by nlinarith [hs i, mul_nonneg hs0 hc])

/-- **The pinned machine's ground states include Ising's**: a bit string that is best among bit strings is best
among all phases. -/
theorem ising_ground {K : ι → ι → ℝ} (hK : ∀ i j, K i j = K j i) {s : ℝ}
    (hs : ∀ i, 2 * strength K i ≤ s) {e : ι → ZMod 2} (he : ∀ e', ising K e ≤ ising K e') (θ : ι → ℝ) :
    energy K 0 s (ofBits e) ≤ energy K 0 s θ := by
  refine le_trans ?_ (energy_round_le hK hs θ)
  rw [energy_ofBits, energy_ofBits]
  linarith [he (round θ)]

/-! ## The readout -/

/-- **Bell's bound for a local readout** (CHSH). `w` is a distribution over hidden states, and each side's
outcome depends on the hidden state and on its own setting alone. -/
theorem chsh {Λ : Type*} [Fintype Λ] (w : Λ → ℝ) (hw : ∀ l, 0 ≤ w l) (h1 : ∑ l, w l = 1)
    (A A' B B' : Λ → ZMod 2) :
    ∑ l, w l * (spin (A l) * spin (B l)) + ∑ l, w l * (spin (A l) * spin (B' l))
      + ∑ l, w l * (spin (A' l) * spin (B l)) - ∑ l, w l * (spin (A' l) * spin (B' l)) ≤ 2 := by
  have hp : ∀ l, w l * (spin (A l) * spin (B l)) + w l * (spin (A l) * spin (B' l))
      + w l * (spin (A' l) * spin (B l)) - w l * (spin (A' l) * spin (B' l)) ≤ w l * 2 := fun l => by
    have : spin (A l) * spin (B l) + spin (A l) * spin (B' l) + spin (A' l) * spin (B l)
        - spin (A' l) * spin (B' l) ≤ 2 := by unfold spin; split_ifs <;> norm_num
    have := mul_le_mul_of_nonneg_left this (hw l)
    linarith
  calc _ = ∑ l, (w l * (spin (A l) * spin (B l)) + w l * (spin (A l) * spin (B' l))
      + w l * (spin (A' l) * spin (B l)) - w l * (spin (A' l) * spin (B' l))) := by
        rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib]
    _ ≤ ∑ l, w l * 2 := sum_le_sum fun l _ => hp l
    _ = 2 := by rw [← sum_mul, h1, one_mul]

/-- **No local readout gives the cosine.** Whatever the hidden phases are and however each core turns them into
a bit, the correlation of two bits cannot be `cos(a − b)` for every pair of settings. -/
theorem no_local_cosine {Λ : Type*} [Fintype Λ] (w : Λ → ℝ) (hw : ∀ l, 0 ≤ w l) (h1 : ∑ l, w l = 1)
    (A B : ℝ → Λ → ZMod 2) :
    ¬ ∀ a b, ∑ l, w l * (spin (A a l) * spin (B b l)) = Real.cos (a - b) := by
  intro h
  have hc := chsh w hw h1 (A 0) (A (Real.pi / 2)) (B (Real.pi / 4)) (B (-(Real.pi / 4)))
  rw [h, h, h, h, show 0 - Real.pi / 4 = -(Real.pi / 4) by ring, show 0 - -(Real.pi / 4) = Real.pi / 4 by ring,
    show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring,
    show Real.pi / 2 - -(Real.pi / 4) = Real.pi / 4 + Real.pi / 2 by ring, Real.cos_neg, Real.cos_add_pi_div_two,
    Real.cos_pi_div_four, Real.sin_pi_div_four] at hc
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

end CliffordMachine.Kuramoto
