import Mathlib

/-!
# Bell correlations as one rotor whose middle drops out

The structure of [the rotor note](docs/rotors-and-bell.md). Alice's detector axis is `a`, Bob's is `b`, the photon
emitted from the source is `p`. Alice's record is `a p`, Bob's is `p b`, and comparing them multiplies them: the
photon meets itself, `p p = 1`, and the middle drops out, `(a p)(p b) = a b`.

## In any Clifford algebra

* **The middle drops out** for every vector of unit square, over any ring and any quadratic form (`middle_drops`).
  In general the middle leaves its square as a scalar (`middle_scales`): a null photon kills the relation
  (`middle_null`), and one of square `−1` flips it (`middle_neg_one`).
* **Only relative sign exists**: `p ↦ −p` flips both records (`gauge_alice`, `gauge_bob`) and leaves their product
  (`gauge_compare`).
* **Bob reads the relation backwards**: his record `p b` is the reverse of `b p` (`bob_reverse`; on the plane, `bob_conj`).

## On the polarization plane

A vector of the plane is a complex number, and the geometric product of two of them is `u v = conj u · v`: its real
part is `u · v` and its imaginary part `u ∧ v`, with `e₁₂ = i` (`gp_self`, `gp_comm_add`, `gp_e12`). A polarizer at
angle `α` is the unit vector at `2α` (`pol`).

* **The cancellation and the gauge** (`compare`, `compare_gauge`), and the comparison does not depend on the photon or
  on a rotation of the whole setup (`compare_indep`, `gp_rotate`).
* **Each record alone carries nothing.** Over any source that emits `p` and `−p` equally, each record averages to
  zero (`alice_mean_zero`, `bob_mean_zero`). Over a source that is symmetric under a rotation group, Alice's record
  is distributed exactly as the photon is, whatever her setting (`alice_uniform`).
* **The probability is the rotor's scalar part squared.** For a unit `M`, the rotor `(1 + M)/|1 + M|` has
  `⟨R⟩₀² = (1 + ⟨M⟩₀)/2` (`pSame_eq`) and `⟨R⟩₂² = (1 − ⟨M⟩₀)/2`, and the two add to `1` (`pDiff_eq`, `pSame_add_pDiff`).
  For polarizers this is Malus's law, `cos²(α − β)` (`malus`), and the correlation is `cos 2(α − β)` (`corr_pol`).
* **The two halves of the meeting**: the rotor squares back to the relation, `R R = M` (`rotor_sq`), so each side
  supplying `R` makes the whole, and the probability is the half's scalar part squared.
* **Angle doubling is squaring**: a polarizer is the square of its half-angle rotor (`pol_eq_sq`), and Malus's law is
  the half-angle relation's scalar part, squared (`malus_half`).
* **The rule is forced**: any probability of "same" that depends on the relation alone, reads a mixture of relations
  as the same mixture, is unchanged by swapping the ends (`gp_swap`), swaps "same" and "different" when one polarizer
  turns `90°` (`gp_neg_right`), and makes equal settings agree, is `(1 + ⟨M⟩₀)/2` (`born_of_mixture`, `born_forced`).
* **Without assuming linearity**: Alice's unread measurement leaves Bob the relation of her weighted directions
  (`steer_sum`), zero exactly when they are balanced (`steer_unread`). Any rule on unit relations that reads every
  balanced ensemble as `1/2`, with the swap and equal settings, is the rotor rule (`born_of_steering`,
  `born_steered`), and the rotor rule passes (`rotor_balanced`). No continuity is assumed.
* **Measurements with more outcomes are readings of the record**: Malus's law against each direction, weighted
  (`reading`), a probability for every photon exactly when the measurement is balanced (`reading_total_iff`). Bob's
  list in the meeting with Alice local must be a list his own record could give (no signalling), and that forces the
  rotor rule (`born_of_local_list`); with it the meeting is the quantum measurement with effects
  `t_k (1 + a_k·σ)` (`meet_quantum`, `effect_sum`).
* **What makes Bob's list local**: a reading of one photon must add to `1` whatever the photon, and asked of every
  balanced measurement that forces Malus's law (`born_of_local_total`). The middle drops out, so a set end reads the
  far outcome by the same rule, and Bob's list is then the same for every balanced measurement at Alice
  (`no_signal_of_local_total`). Either end can be the local one (`set_end_total`).
* **The set end's rule is forced on its own**: it must give some outcome for every direction it can be steered to,
  which is every unit vector (`steered_all`), so it meets the same totality as a photon reading (`TotalReading`),
  which has one solution (`total_reading_unique`, `pSame_total`). Bob's list is local from that alone
  (`no_signal_of_set_total`).
* **Noncontextuality from a coin**: a coin choosing between devices is the device of the mixed list, reading as the
  chosen one scaled (`MixConsistent`), and equal entries of one list read alike (`LabelBlind`). Then an outcome reads
  the same on every list (`noncontextual`), linearly in its weight (`reading_form`), and totality gives the rotor rule
  (`born_of_mixing`).
* **Why a device is its list, in part**: a reading from unlabelled records is label-blind and relational
  (`labelBlind_of_records`, `relational_of_records`), but consistency with coins is not given by that (`ctx_not_mix`)
  and picks the rotor rule (`rotor_mix`); it only matters for devices beyond coins of polarizers, such as the trine
  (`trine_not_polarCoin`, `polarCoin_total`).
* **Polarization and path together**: detectors that read their own amplitude, sign a gauge, adding to `1` on three
  modes and with an empty path, read the square (`path_born`). A detector then reads a function of its list entry
  alone, whatever its row holds on the paths (`path_reads_entry`, `path_noncontextual`), the rotor reading
  (`path_rotor`); a coin is a beam splitter and scales readings (`path_coin`); rows exist exactly for balanced lists
  (`frame_iff_balanced`); the trine is three orthonormal rows on one extra path (`trineRow_orthonormal`,
  `trine_path_reading`).
* **Two photons, each with paths**: an amplitude is the scalar part of a record (`amp_row`), and the pair's amplitude
  the scalar part of the compared records (`pair_records`), so the middle drops out with paths and nothing on them
  reaches the pair (`pair_middle`, `pair_indep`). The square is forced as for one photon (`pair_born`); it is the
  plane's meeting `t s (1 + ⟨a b⟩₀)` (`pair_rotor`, `pair_meet`), local at Alice whatever Bob's device
  (`pair_marginal`), and adds to `1` (`pair_total`).
* **Two photons at a beam splitter**: with no labels on the records the two histories add, and the coincidence's cross
  term is the photons' own relation, squared (`hom_coinc`, against `hom_labelled`); the records add to `1`
  (`hom_total`), and at a balanced splitter identical photons never part, Hong–Ou–Mandel (`hom_balanced`,
  `hom_dip`).
* **The delayed-choice eraser**: the Bell pair on paths (`eraser_pair`). The signal alone is flat whatever the idler
  meets (`eraser_signal`); sorted by the idler's records it shows a fringe of visibility `2|α||β|` (`eraser_sorted`),
  none for which path (`eraser_which_path`), a fringe and its complement for `(a ± b)/√2` (`eraser_fringe`). No time
  order enters.
* **The complex rule**: a rule for complex amplitudes that is the path rule on real ones, nonnegative and blind to
  phase, is `|z|²` (`complex_born`), since a phase takes any amplitude to its size; the eraser's rule follows
  (`eraser_born`).
* **Phase as real modes**: with two real modes per path a complex amplitude is two real ones (`amp_two_modes`),
  complex devices are real devices (`orthogonal_two_modes`), a phase is a rotation of the path's plane, and a detector
  on a path reads `|z|²` by the real rule alone (`two_modes_born`), blind to phase as a consequence
  (`two_modes_phase`, `eraser_two_modes`).

## The bounds

* **The relational model reaches `2√2`** at `0, π/4` against `π/8, 3π/8` (`chsh_pol`), **and no more** for any four
  settings (`chsh_le`, `chsh_ge`).
* **A detector that writes its own result stops at `2`.** Any model in which each side's result, or its mean, is a
  function of its own setting and a shared variable, averaged over any distribution, has `|S| ≤ 2` (`local_chsh_le`),
  so **no such model gives the relational correlation** (`no_local_rel`). Writing the sign of one's own record is
  such a model, and its sign is not gauge invariant (`sign_gauge`).
* **With three settings, a third against a quarter.** At `0°, 60°, 120°` at both ends, any such model whose equal
  settings always agree has different settings agree at least a third of the time (`local_three_ge`,
  `local_three_agree`); the relation gives `cos² 60° = 1/4` (`trio_agree`), so no such model gives it
  (`no_local_three`).
* **Malus's law at each detector alone gives half strength.** Over a source symmetric under a quarter turn of the
  Poincaré circle, the local Malus model's correlation is `½ cos 2(α − β)` (`malus_local_corr`), so equal settings
  agree `3/4` of the time (`malus_local_agree`).

## Against quantum mechanics

The relational model's joint distribution is `(1 + x y cos 2(α − β))/4` (`relJoint_eq`). Its marginals are `1/2`
whatever either setting (`relJoint_marg_left`, `relJoint_marg_right`), and it equals the quantum prediction for two
photons in `(|HH⟩ + |VV⟩)/√2` with polarizers at `α` and `β` (`relJoint_eq_quantum`). Flipping both results leaves
it (`relJoint_flip`), equal settings always agree, on every axis (`relJoint_equal`), and turning the whole setup
leaves it (`relJoint_rotate`).

## Three records, and space

The same cancellation with three detectors gives GHZ: only the three records together carry a relation, the angles
add, Mermin's products come out certain, and no local values give them (section *Three records: GHZ*). A meeting that draws nothing gives GHZ as well: two clicks
read alone, the fact set by comparing, Mermin certain for every emission, and any two clicks even given the fact
(section *A deterministic meeting for three records*). With settings anywhere on the sphere the pairs
correlate along the axis, the photons are a symmetry of the relation, and the same meeting, two clicks by Malus's law
against their own records and the product set by the rotor rule against the steered direction, gives the quantum
distribution (section *GHZ with settings out of the plane*). On n records all ends but one can be local and the
last is set at the meeting by the same rule, Mermin's polynomial reaching 2^(n−1) against at most 2^(n/2) for
local values (section *n records*). A result at one end is a reading of the shared branch, a local fact, plus
its share of the plane relation, which only all the ends together see (section *A result at one end*). W's relations are pairwise and its
symmetries only a common rotation, so one end is local and two are set at the meeting (section *W states*). On
quaternions the settings may point anywhere in space, and the rule is spin-1/2's `cos²(θ/2)`, still bounded by
`2√2` (section *In space*).
-/

namespace CliffordMachine.Rotors

open CliffordAlgebra

/-! ## In any Clifford algebra -/

section Clifford

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

/-- In any ring, a factor squaring to `1` in the middle drops out. -/
theorem middle_drops_ring {A : Type*} [Ring A] (a p b : A) (hp : p * p = 1) : (a * p) * (p * b) = a * b := by
  rw [mul_assoc, ← mul_assoc p, hp, one_mul]

/-- **The middle leaves its square as a scalar.** -/
theorem middle_scales (a p b : M) :
    (ι Q a * ι Q p) * (ι Q p * ι Q b) = algebraMap R _ (Q p) * (ι Q a * ι Q b) := by
  rw [mul_assoc, ← mul_assoc (ι Q p), ι_sq_scalar, ← mul_assoc, ← Algebra.commutes, mul_assoc]

/-- **The middle drops out**: `(a p)(p b) = a b` for every `p` of unit square. -/
theorem middle_drops (a p b : M) (hp : Q p = 1) : (ι Q a * ι Q p) * (ι Q p * ι Q b) = ι Q a * ι Q b := by
  rw [middle_scales, hp, map_one, one_mul]

/-- A null middle kills the relation. -/
theorem middle_null (a p b : M) (hp : Q p = 0) : (ι Q a * ι Q p) * (ι Q p * ι Q b) = 0 := by
  rw [middle_scales, hp, map_zero, zero_mul]

/-- A middle of square `−1` flips it. -/
theorem middle_neg_one (a p b : M) (hp : Q p = -1) :
    (ι Q a * ι Q p) * (ι Q p * ι Q b) = -(ι Q a * ι Q b) := by
  rw [middle_scales, hp, map_neg, map_one, neg_one_mul]

/-- `p ↦ −p` flips Alice's record. -/
theorem gauge_alice (a p : M) : ι Q a * ι Q (-p) = -(ι Q a * ι Q p) := by
  rw [map_neg, mul_neg]

/-- `p ↦ −p` flips Bob's record. -/
theorem gauge_bob (p b : M) : ι Q (-p) * ι Q b = -(ι Q p * ι Q b) := by
  rw [map_neg, neg_mul]

/-- **Only relative sign exists**: `p ↦ −p` leaves the comparison unchanged. -/
theorem gauge_compare (a p b : M) :
    (ι Q a * ι Q (-p)) * (ι Q (-p) * ι Q b) = (ι Q a * ι Q p) * (ι Q p * ι Q b) := by
  rw [gauge_alice, gauge_bob, neg_mul_neg]

/-- **Bob reads the relation backwards**: `p b` is the reverse of `b p`. -/
theorem bob_reverse (p b : M) : reverse (ι Q b * ι Q p) = ι Q p * ι Q b := by
  rw [reverse.map_mul, reverse_ι, reverse_ι]

end Clifford

/-! ## On the polarization plane -/

section Plane

open Complex ComplexConjugate
open scoped Real

/-- The geometric product of two vectors of the plane, written as complex numbers: `u v = conj u · v`. Its real
part is `u · v` and its imaginary part `u ∧ v`, the bivector `e₁₂` being `i`. -/
def gp (u v : ℂ) : ℂ := conj u * v

/-- A vector times itself is its squared length. -/
theorem gp_self (u : ℂ) : gp u u = normSq u := by
  rw [gp, normSq_eq_conj_mul_self]

/-- The symmetric part is the dot product. -/
theorem gp_comm_add (u v : ℂ) : gp u v + gp v u = 2 * (u.re * v.re + u.im * v.im) := by
  apply Complex.ext <;> simp [gp] <;> ring

/-- `e₁ e₂ = e₁₂ = i`, the two anticommute, and `e₁₂` squares to `−1`. -/
theorem gp_e12 : gp 1 I = I ∧ gp I 1 = -gp 1 I ∧ gp 1 I * gp 1 I = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [gp]

/-- A polarizer at angle `α`: the unit vector at `2α` on the Poincaré circle. -/
noncomputable def pol (α : ℝ) : ℂ := exp (↑(2 * α) * I)

/-- Alice's record: her axis against the photon. -/
def alice (a p : ℂ) : ℂ := gp a p

/-- Bob's record: the photon against his axis. -/
def bob (p b : ℂ) : ℂ := gp p b

theorem normSq_of_norm {z : ℂ} (h : ‖z‖ = 1) : normSq z = 1 := by
  rw [← Complex.sq_norm, h, one_pow]

/-- **Comparing the records**: the photon meets itself and leaves only its squared length. -/
theorem compare_scales (a p b : ℂ) : alice a p * bob p b = normSq p * gp a b := by
  rw [alice, bob, gp, gp, gp, normSq_eq_conj_mul_self]; ring

/-- **The middle drops out**: for a unit photon, `(a p)(p b) = a b`. -/
theorem compare {a p b : ℂ} (hp : ‖p‖ = 1) : alice a p * bob p b = gp a b := by
  rw [compare_scales, normSq_of_norm hp, ofReal_one, one_mul]

/-- The gauge `p ↦ −p` flips each record. -/
theorem alice_neg (a p : ℂ) : alice a (-p) = -alice a p := by simp [alice, gp]

theorem bob_neg (p b : ℂ) : bob (-p) b = -bob p b := by simp [bob, gp]

/-- **Only relative sign exists**: the gauge leaves the comparison. -/
theorem compare_gauge (a p b : ℂ) : alice a (-p) * bob (-p) b = alice a p * bob p b := by
  rw [alice_neg, bob_neg, neg_mul_neg]

/-- The comparison does not depend on which unit photon was emitted. -/
theorem compare_indep {a p q b : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    alice a p * bob p b = alice a q * bob q b := by
  rw [compare hp, compare hq]

/-- Bob's record is the reverse (conjugate) of `b p`. -/
theorem bob_conj (p b : ℂ) : bob p b = conj (gp b p) := by simp [bob, gp, mul_comm]

/-- Turning the whole setup leaves the relation between the settings. -/
theorem gp_rotate {g : ℂ} (hg : ‖g‖ = 1) (a b : ℂ) : gp (g * a) (g * b) = gp a b := by
  have h := normSq_eq_conj_mul_self (z := g)
  rw [normSq_of_norm hg, ofReal_one] at h
  simp only [gp, map_mul]
  linear_combination (-(conj a * b)) * h

/-! ### Each record alone -/

/-- **Each record alone averages to zero** over any source that emits `p` and `−p` equally. -/
theorem alice_mean_zero {ι : Type*} [Fintype ι] (src : ι → ℂ) (flip : ι ≃ ι)
    (hflip : ∀ i, src (flip i) = -src i) (a : ℂ) : ∑ i, alice a (src i) = 0 := by
  have h : ∑ i, alice a (src (flip i)) = ∑ i, alice a (src i) := Equiv.sum_comp flip (fun i => alice a (src i))
  simp only [hflip, alice_neg, Finset.sum_neg_distrib] at h
  linear_combination (-1 / 2 : ℂ) * h

theorem bob_mean_zero {ι : Type*} [Fintype ι] (src : ι → ℂ) (flip : ι ≃ ι)
    (hflip : ∀ i, src (flip i) = -src i) (b : ℂ) : ∑ i, bob (src i) b = 0 := by
  have h : ∑ i, bob (src (flip i)) b = ∑ i, bob (src i) b := Equiv.sum_comp flip (fun i => bob (src i) b)
  simp only [hflip, bob_neg, Finset.sum_neg_distrib] at h
  linear_combination (-1 / 2 : ℂ) * h

/-- **Alice's record is distributed as the photon is, whatever her setting**: over a source that is a finite group
of rotations `e : G →* ℂ`, emitting each element once, any statistic of her record equals that of the photon. -/
theorem alice_uniform {G : Type*} [Group G] [Fintype G] (e : G →* ℂ) (he : ∀ g, ‖e g‖ = 1) (a : G)
    {β : Type*} [AddCommMonoid β] (f : ℂ → β) : ∑ p, f (alice (e a) (e p)) = ∑ p, f (e p) := by
  have hconj : conj (e a) = e a⁻¹ := by
    have h := normSq_eq_conj_mul_self (z := e a)
    rw [normSq_of_norm (he a), ofReal_one] at h
    have h' : e a⁻¹ * e a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have hne : e a ≠ 0 := fun h0 => by simpa [h0] using he a
    exact mul_right_cancel₀ hne (h.symm.trans h'.symm)
  simp only [alice, gp, hconj, ← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft a⁻¹) (fun p => f (e p))

/-! ### The probability -/

/-- The rotor `(1 + M)/|1 + M|` halfway from `1` to `M`. -/
noncomputable def rotor (M : ℂ) : ℂ := (1 + M) * ((‖1 + M‖⁻¹ : ℝ) : ℂ)

/-- The probability the comparison reads "same": the rotor's scalar part, squared. -/
noncomputable def pSame (M : ℂ) : ℝ := (rotor M).re ^ 2

/-- The probability of "different": the rotor's bivector part, squared. -/
noncomputable def pDiff (M : ℂ) : ℝ := (rotor M).im ^ 2

theorem normSq_one_add {M : ℂ} (hM : normSq M = 1) : ‖1 + M‖ ^ 2 = 2 * (1 + M.re) := by
  rw [Complex.sq_norm, normSq_apply]; rw [normSq_apply] at hM; simp; linarith

/-- **The half-angle rule**: for a unit `M`, `⟨R⟩₀² = (1 + ⟨M⟩₀)/2`. -/
theorem pSame_eq {M : ℂ} (hM : normSq M = 1) : pSame M = (1 + M.re) / 2 := by
  have hn := normSq_one_add hM
  simp only [pSame, rotor, re_mul_ofReal, mul_pow, inv_pow, hn]
  simp only [add_re, one_re]
  rcases eq_or_ne (1 + M.re) 0 with h | h
  · simp [h]
  · field_simp

/-- `⟨R⟩₂² = (1 − ⟨M⟩₀)/2`, for a unit `M` other than `−1`. -/
theorem pDiff_eq {M : ℂ} (hM : normSq M = 1) (h : M.re ≠ -1) : pDiff M = (1 - M.re) / 2 := by
  have hn := normSq_one_add hM
  have h1 : 1 + M.re ≠ 0 := fun h0 => h (by linarith)
  rw [normSq_apply] at hM
  simp only [pDiff, rotor, im_mul_ofReal, mul_pow, inv_pow, hn]
  simp only [add_im, one_im, zero_add]
  field_simp
  nlinarith

/-- **Agreement and difference share the whole**: `⟨R⟩₀² + ⟨R⟩₂² = 1`. -/
theorem pSame_add_pDiff {M : ℂ} (hM : normSq M = 1) (h : M.re ≠ -1) : pSame M + pDiff M = 1 := by
  rw [pSame_eq hM, pDiff_eq hM h]; ring

theorem normSq_gp {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : normSq (gp a b) = 1 := by
  rw [gp, map_mul, normSq_conj, normSq_of_norm ha, normSq_of_norm hb, one_mul]

/-- **The comparison's probability depends on the settings alone.** -/
theorem same_prob {a p b : ℂ} (ha : ‖a‖ = 1) (hp : ‖p‖ = 1) (hb : ‖b‖ = 1) :
    pSame (alice a p * bob p b) = (1 + (gp a b).re) / 2 := by
  rw [compare hp, pSame_eq (normSq_gp ha hb)]

theorem norm_pol (α : ℝ) : ‖pol α‖ = 1 := norm_exp_ofReal_mul_I _

theorem gp_pol (α β : ℝ) : gp (pol α) (pol β) = exp (↑(2 * (β - α)) * I) := by
  rw [gp, pol, pol, ← exp_conj, ← exp_add]
  congr 1
  simp only [map_mul, conj_ofReal, conj_I]
  push_cast; ring

theorem gp_pol_re (α β : ℝ) : (gp (pol α) (pol β)).re = Real.cos (2 * (α - β)) := by
  rw [gp_pol, exp_ofReal_mul_I_re, ← Real.cos_neg]; ring_nf

/-- **Malus's law**: the probability of "same" for polarizers at `α` and `β`, whatever photon was emitted. -/
theorem malus (α β : ℝ) {p : ℂ} (hp : ‖p‖ = 1) :
    pSame (alice (pol α) p * bob p (pol β)) = Real.cos (α - β) ^ 2 := by
  rw [same_prob (norm_pol α) hp (norm_pol β), gp_pol_re, Real.cos_sq (α - β)]; ring

/-- The relational correlation: `P(same) − P(different)`. -/
noncomputable def relCorr (a b : ℂ) : ℝ := 2 * pSame (gp a b) - 1

theorem relCorr_eq {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : relCorr a b = (gp a b).re := by
  rw [relCorr, pSame_eq (normSq_gp ha hb)]; ring

/-- **The correlation is `cos 2(α − β)`.** -/
theorem corr_pol (α β : ℝ) : relCorr (pol α) (pol β) = Real.cos (2 * (α - β)) := by
  rw [relCorr_eq (norm_pol α) (norm_pol β), gp_pol_re]

/-- **The two halves of the meeting**: the rotor squares back to the relation, `R R = M`, for a unit `M` other than
`−1`. Each side supplies `R`, whose scalar part is the half-angle cosine, and the probability is that scalar part
squared (`pSame`). -/
theorem rotor_sq {M : ℂ} (hM : normSq M = 1) (h : M.re ≠ -1) : rotor M * rotor M = M := by
  have hn := normSq_one_add hM
  have h1 : (1 : ℝ) + M.re ≠ 0 := fun h0 => h (by linarith)
  have hc : conj M * M = 1 := by rw [← normSq_eq_conj_mul_self, hM, ofReal_one]
  have hsq : (1 + M) * (1 + M) = M * ((2 * (1 + M.re) : ℝ) : ℂ) := by
    have hre : ((2 * (1 + M.re) : ℝ) : ℂ) = 2 + M + conj M := by
      apply Complex.ext <;> simp; ring
    rw [hre]; linear_combination (-1 : ℂ) * hc
  have hpos : (0 : ℝ) < ‖1 + M‖ := by
    have : ‖1 + M‖ ^ 2 ≠ 0 := by rw [hn]; exact mul_ne_zero two_ne_zero h1
    exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => this (by rw [← h0]; ring))
  simp only [rotor]
  calc (1 + M) * ((‖1 + M‖⁻¹ : ℝ) : ℂ) * ((1 + M) * ((‖1 + M‖⁻¹ : ℝ) : ℂ))
      = (1 + M) * (1 + M) * (((‖1 + M‖ ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; ring
    _ = M := by
      rw [hsq, hn, mul_assoc, ← ofReal_mul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero h1), ofReal_one, mul_one]

/-- A polarizer is the square of its half-angle rotor: **angle doubling is squaring**. -/
theorem pol_eq_sq (α : ℝ) : pol α = exp (↑α * I) ^ 2 := by
  rw [pol, sq, ← exp_add]; push_cast; ring_nf

/-- **Malus's law is the half-angle relation, squared**: the probability for polarizers at `α` and `β` is the
square of the scalar part of the relation between their half-angle rotors. -/
theorem malus_half (α β : ℝ) :
    pSame (gp (pol α) (pol β)) = ((gp (exp (↑α * I)) (exp (↑β * I))).re) ^ 2 := by
  have h : gp (exp (↑α * I)) (exp (↑β * I)) = exp (↑(β - α) * I) := by
    rw [gp, ← exp_conj, ← exp_add]; congr 1; simp only [map_mul, conj_ofReal, conj_I]; push_cast; ring
  rw [pSame_eq (normSq_gp (norm_pol α) (norm_pol β)), gp_pol_re, h, exp_ofReal_mul_I_re, Real.cos_sq (β - α),
    ← Real.cos_neg]
  ring_nf

/-! ## The bounds -/

/-- The CHSH combination. -/
def chsh (E : ℂ → ℂ → ℝ) (a a' b b' : ℂ) : ℝ := E a b - E a b' + E a' b + E a' b'

/-- **The relational model reaches `2√2`.** -/
theorem chsh_pol : chsh relCorr (pol 0) (pol (π / 4)) (pol (π / 8)) (pol (3 * π / 8)) = 2 * √2 := by
  simp only [chsh, corr_pol]
  have h1 : 2 * (0 - π / 8) = -(π / 4) := by ring
  have h2 : 2 * (0 - 3 * π / 8) = -(π - π / 4) := by ring
  have h3 : 2 * (π / 4 - π / 8) = π / 4 := by ring
  have h4 : 2 * (π / 4 - 3 * π / 8) = -(π / 4) := by ring
  rw [h1, h2, h3, h4, Real.cos_neg, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_four]
  ring

theorem re_gp_le {a : ℂ} (ha : ‖a‖ = 1) (z : ℂ) : (gp a z).re ≤ ‖z‖ := by
  calc (gp a z).re ≤ ‖gp a z‖ := re_le_norm _
    _ = ‖z‖ := by rw [gp, norm_mul, norm_conj, ha, one_mul]

theorem norm_sub_add_le {b b' : ℂ} (hb : ‖b‖ = 1) (hb' : ‖b'‖ = 1) : ‖b - b'‖ + ‖b + b'‖ ≤ 2 * √2 := by
  have hsum : ‖b - b'‖ ^ 2 + ‖b + b'‖ ^ 2 = 4 := by
    have h1 := normSq_of_norm hb
    have h2 := normSq_of_norm hb'
    rw [Complex.sq_norm, Complex.sq_norm]
    rw [normSq_apply] at h1 h2
    simp [normSq_apply]; nlinarith
  have hx := norm_nonneg (b - b')
  have hy := norm_nonneg (b + b')
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  nlinarith [sq_nonneg (‖b - b'‖ - ‖b + b'‖), sq_nonneg (‖b - b'‖ + ‖b + b'‖ - 2 * √2)]

/-- **No four settings give more than `2√2`.** -/
theorem chsh_le {a a' b b' : ℂ} (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1) (hb : ‖b‖ = 1) (hb' : ‖b'‖ = 1) :
    chsh relCorr a a' b b' ≤ 2 * √2 := by
  simp only [chsh, relCorr_eq ha hb, relCorr_eq ha hb', relCorr_eq ha' hb, relCorr_eq ha' hb']
  have e1 : (gp a b).re - (gp a b').re = (gp a (b - b')).re := by simp [gp, mul_sub]
  have e2 : (gp a' b).re + (gp a' b').re = (gp a' (b + b')).re := by simp [gp, mul_add]
  have := re_gp_le ha (b - b')
  have := re_gp_le ha' (b + b')
  have := norm_sub_add_le hb hb'
  linarith

theorem chsh_ge {a a' b b' : ℂ} (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1) (hb : ‖b‖ = 1) (hb' : ‖b'‖ = 1) :
    -(2 * √2) ≤ chsh relCorr a a' b b' := by
  have h := chsh_le (a := -a) (a' := -a') (norm_neg a ▸ ha) (norm_neg a' ▸ ha') hb hb'
  have hn : ∀ x y : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → relCorr (-x) y = -relCorr x y := fun x y hx hy => by
    rw [relCorr_eq (norm_neg x ▸ hx) hy, relCorr_eq hx hy]; simp [gp]
  simp only [chsh, hn a b ha hb, hn a b' ha hb', hn a' b ha' hb, hn a' b' ha' hb'] at h
  simp only [chsh]; linarith

/-- A local model: a shared variable drawn with weights `w`, and each side's result, or its mean, in `[−1, 1]`, a
function of its own setting and the shared variable only. -/
structure LocalModel (Λ S T : Type*) [Fintype Λ] where
  w : Λ → ℝ
  w_nonneg : ∀ l, 0 ≤ w l
  w_sum : ∑ l, w l = 1
  A : S → Λ → ℝ
  B : T → Λ → ℝ
  A_le : ∀ s l, |A s l| ≤ 1
  B_le : ∀ t l, |B t l| ≤ 1

/-- Its correlation at settings `s` and `t`. -/
def LocalModel.corr {Λ S T : Type*} [Fintype Λ] (m : LocalModel Λ S T) (s : S) (t : T) : ℝ :=
  ∑ l, m.w l * (m.A s l * m.B t l)

theorem chsh_point {x x' y y' : ℝ} (hx : |x| ≤ 1) (hx' : |x'| ≤ 1) (hy : |y| ≤ 1) (hy' : |y'| ≤ 1) :
    |x * (y - y') + x' * (y + y')| ≤ 2 := by
  have h1 : |x * (y - y')| ≤ |y - y'| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hx
  have h2 : |x' * (y + y')| ≤ |y + y'| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hx'
  have h3 : |y - y'| + |y + y'| ≤ 2 := by
    rw [abs_le] at hy hy'
    rcases abs_cases (y - y') with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases (y + y') with ⟨h', _⟩ | ⟨h', _⟩ <;>
      rw [h, h'] <;> linarith
  calc _ ≤ |x * (y - y')| + |x' * (y + y')| := abs_add_le _ _
    _ ≤ 2 := by linarith

/-- **A detector that writes its own result stops at `2`.** -/
theorem local_chsh_le {Λ S T : Type*} [Fintype Λ] (m : LocalModel Λ S T) (s s' : S) (t t' : T) :
    |m.corr s t - m.corr s t' + m.corr s' t + m.corr s' t'| ≤ 2 := by
  have e : m.corr s t - m.corr s t' + m.corr s' t + m.corr s' t'
      = ∑ l, m.w l * (m.A s l * (m.B t l - m.B t' l) + m.A s' l * (m.B t l + m.B t' l)) := by
    simp only [LocalModel.corr, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  calc _ ≤ ∑ l, |m.w l * (m.A s l * (m.B t l - m.B t' l) + m.A s' l * (m.B t l + m.B t' l))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, m.w l * 2 := Finset.sum_le_sum fun l _ => by
        rw [abs_mul, abs_of_nonneg (m.w_nonneg l)]
        exact mul_le_mul_of_nonneg_left (chsh_point (m.A_le s l) (m.A_le s' l) (m.B_le t l) (m.B_le t' l))
          (m.w_nonneg l)
    _ = 2 := by rw [← Finset.sum_mul, m.w_sum, one_mul]

/-- **Writing the sign of one's own record is not gauge invariant.** -/
theorem sign_gauge (a p : ℂ) : Real.sign (alice a (-p)).re = -Real.sign (alice a p).re := by
  rw [alice_neg, neg_re, Real.sign_neg]

/-- The local Malus model: given `p`, each side passes with probability `(1 + ⟨record⟩₀)/2` on its own, so its mean
is the record's scalar part, and the two sides are independent. Over a source symmetric under a quarter turn of the
Poincaré circle (a polarizer turn of `45°`), **its correlation is half the relation's**. -/
theorem malus_local_corr {ι : Type*} [Fintype ι] (src : ι → ℂ) (hunit : ∀ i, ‖src i‖ = 1) (q : ι ≃ ι)
    (hq : ∀ i, src (q i) = I * src i) (a b : ℂ) :
    ∑ i, (alice a (src i)).re * (bob (src i) b).re = Fintype.card ι / 2 * (gp a b).re := by
  -- the squares of the source cancel
  have hsq : ∑ i, src i ^ 2 = 0 := by
    have h : ∑ i, src (q i) ^ 2 = ∑ i, src i ^ 2 := Equiv.sum_comp q (fun i => src i ^ 2)
    simp only [hq, mul_pow, I_sq, neg_one_mul, Finset.sum_neg_distrib] at h
    linear_combination (-1 / 2 : ℂ) * h
  have hpt : ∀ i, (alice a (src i)).re * (bob (src i) b).re
      = (gp a b).re / 2 + (conj a * conj b * src i ^ 2).re / 2 := fun i => by
    have h := normSq_of_norm (hunit i)
    rw [normSq_apply] at h
    simp only [alice, bob, gp, mul_re, conj_re, conj_im, mul_im, sq]
    linear_combination ((a.re * b.re + a.im * b.im) / 2) * h
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h0 : ∑ i, (conj a * conj b * src i ^ 2).re / 2 = 0 := by
    rw [← Finset.sum_div, ← re_sum, ← Finset.mul_sum, hsq, mul_zero, zero_re, zero_div]
  rw [h0]; ring

/-- **Equal settings agree `3/4` of the time** under the local Malus model. -/
theorem malus_local_agree {ι : Type*} [Fintype ι] [Nonempty ι] (src : ι → ℂ) (hunit : ∀ i, ‖src i‖ = 1)
    (q : ι ≃ ι) (hq : ∀ i, src (q i) = I * src i) {a : ℂ} (ha : ‖a‖ = 1) :
    (1 + (∑ i, (alice a (src i)).re * (bob (src i) a).re) / Fintype.card ι) / 2 = 3 / 4 := by
  rw [malus_local_corr src hunit q hq, gp_self, normSq_of_norm ha, ofReal_one, one_re]
  have : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp; ring

/-! ## Against quantum mechanics -/

/-- `±1` for an outcome. -/
def sgn : Bool → ℝ
  | true => 1
  | false => -1

/-- The relational joint distribution: the gauge coin sets Alice's sign, and the comparison the relative one. -/
noncomputable def relJoint (a b : ℂ) (x y : Bool) : ℝ :=
  if x = y then pSame (gp a b) / 2 else (1 - pSame (gp a b)) / 2

theorem relJoint_eq {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (x y : Bool) :
    relJoint a b x y = (1 + sgn x * sgn y * (gp a b).re) / 4 := by
  rw [relJoint, pSame_eq (normSq_gp ha hb)]
  cases x <;> cases y <;> simp [sgn] <;> ring

/-- **Alice's results do not depend on either setting.** -/
theorem relJoint_marg_left (a b : ℂ) (x : Bool) : relJoint a b x true + relJoint a b x false = 1 / 2 := by
  cases x <;> simp [relJoint] <;> ring

/-- **Nor do Bob's.** -/
theorem relJoint_marg_right (a b : ℂ) (y : Bool) : relJoint a b true y + relJoint a b false y = 1 / 2 := by
  cases y <;> simp [relJoint] <;> ring

/-- The projector of a polarizer at `α`: `true` passes, `false` is blocked. -/
noncomputable def proj (α : ℝ) : Bool → Matrix (Fin 2) (Fin 2) ℝ
  | true => !![Real.cos α ^ 2, Real.cos α * Real.sin α; Real.cos α * Real.sin α, Real.sin α ^ 2]
  | false => !![Real.sin α ^ 2, -(Real.cos α * Real.sin α); -(Real.cos α * Real.sin α), Real.cos α ^ 2]

/-- `|HH⟩ + |VV⟩`, unnormalized; the state is this over `√2`, hence the `1/2` in `quantumJoint`. -/
def phiPlus : Fin 2 × Fin 2 → ℝ := fun ij => if ij.1 = ij.2 then 1 else 0

/-- The quantum prediction `⟨Φ⁺| Π_x(α) ⊗ Π_y(β) |Φ⁺⟩`. -/
noncomputable def quantumJoint (α β : ℝ) (x y : Bool) : ℝ :=
  (1 / 2) * dotProduct phiPlus (Matrix.mulVec (Matrix.kronecker (proj α x) (proj β y)) phiPlus)

theorem relJoint_pol (α β : ℝ) (x y : Bool) :
    relJoint (pol α) (pol β) x y = if x = y then Real.cos (α - β) ^ 2 / 2 else Real.sin (α - β) ^ 2 / 2 := by
  have h : pSame (gp (pol α) (pol β)) = Real.cos (α - β) ^ 2 := by
    rw [pSame_eq (normSq_gp (norm_pol α) (norm_pol β)), gp_pol_re, Real.cos_sq (α - β)]; ring
  rw [relJoint, h, ← Real.sin_sq]

/-- **The relational model is quantum mechanics** for two photons in `(|HH⟩ + |VV⟩)/√2`. -/
theorem relJoint_eq_quantum (α β : ℝ) (x y : Bool) : relJoint (pol α) (pol β) x y = quantumJoint α β x y := by
  rw [relJoint_pol]
  cases x <;> cases y <;>
    simp [quantumJoint, proj, phiPlus, dotProduct, Matrix.mulVec, Matrix.kronecker, Matrix.kroneckerMap,
      Fintype.sum_prod_type, Fin.sum_univ_two, Real.cos_sub, Real.sin_sub] <;> ring

/-- **No local model gives the relational correlation**: at the four settings of `chsh_pol` it would need
`|S| = 2√2 > 2`. -/
theorem no_local_rel {Λ : Type*} [Fintype Λ] (m : LocalModel Λ ℂ ℂ) :
    ¬ (∀ a b, m.corr a b = relCorr a b) := by
  intro h
  have hS := local_chsh_le m (pol 0) (pol (π / 4)) (pol (π / 8)) (pol (3 * π / 8))
  have hv := chsh_pol
  simp only [chsh] at hv
  rw [h, h, h, h, hv, abs_of_pos (by positivity)] at hS
  have h2 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-! ### Three settings

Bell's first argument, in Mermin's form: each end chooses one of three polarizers, `0°`, `60°`, `120°`, and equal
settings always agree. Then a detector that writes its own result must carry an answer for all three, the same at both
ends; of three two-valued answers two agree, so different settings agree at least a third of the time. The relation
gives `cos² 60° = 1/4`. Unlike CHSH this needs equal settings to agree every time, which the relation gives
(`relJoint_equal`). -/

/-- **Agreeing every time fixes both results**: in `[−1, 1]`, `a b = 1` makes `a = b = ±1`. -/
theorem eq_of_mul_eq_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (h : a * b = 1) : b = a ∧ (a = 1 ∨ a = -1) := by
  rw [abs_le] at ha hb
  have ha2 : a ^ 2 ≤ 1 := by nlinarith
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  have hsq : (a - b) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  have hab : b = a := by linarith [sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq)]
  subst hab
  exact ⟨rfl, mul_self_eq_one_iff.1 h⟩

/-- Three answers at each end, equal settings agreeing: the different settings correlate at least `−1` in sum. -/
theorem three_point {x y z x' y' z' : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (hx' : |x'| ≤ 1)
    (hy' : |y'| ≤ 1) (hz' : |z'| ≤ 1) (h1 : x * x' = 1) (h2 : y * y' = 1) (h3 : z * z' = 1) :
    -1 ≤ x * y' + x * z' + y * z' := by
  obtain ⟨rfl, hx1⟩ := eq_of_mul_eq_one hx hx' h1
  obtain ⟨rfl, hy1⟩ := eq_of_mul_eq_one hy hy' h2
  obtain ⟨rfl, hz1⟩ := eq_of_mul_eq_one hz hz' h3
  rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl <;> rcases hz1 with rfl | rfl <;> norm_num

/-- A local model whose correlation is `1` agrees on every shared variable that has weight. -/
theorem LocalModel.agree_of_corr {Λ S T : Type*} [Fintype Λ] (m : LocalModel Λ S T) {s : S} {t : T}
    (h : m.corr s t = 1) {l : Λ} (hl : 0 < m.w l) : m.A s l * m.B t l = 1 := by
  have hle : ∀ l, 0 ≤ m.w l * (1 - m.A s l * m.B t l) := fun l => by
    have hA := abs_le.1 (m.A_le s l)
    have hB := abs_le.1 (m.B_le t l)
    exact mul_nonneg (m.w_nonneg l)
      (by nlinarith [mul_nonneg (sub_nonneg.2 hA.2) (neg_le_iff_add_nonneg.1 hB.1),
        mul_nonneg (neg_le_iff_add_nonneg.1 hA.1) (sub_nonneg.2 hB.2)])
  have hsum : ∑ l, m.w l * (1 - m.A s l * m.B t l) = 0 := by
    have e : ∑ l, m.w l * (1 - m.A s l * m.B t l) = ∑ l, m.w l - m.corr s t := by
      rw [LocalModel.corr, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e, m.w_sum, h, sub_self]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hle l)).1 hsum l (Finset.mem_univ l)
  rcases mul_eq_zero.1 h0 with h0 | h0
  · exact absurd h0 hl.ne'
  · linarith

/-- **With three settings, a detector that writes its own result**: if equal settings always agree, the three pairs
of different settings correlate at least `−1` in sum. -/
theorem local_three_ge {Λ : Type*} [Fintype Λ] (m : LocalModel Λ (Fin 3) (Fin 3)) (heq : ∀ i, m.corr i i = 1) :
    -1 ≤ m.corr 0 1 + m.corr 0 2 + m.corr 1 2 := by
  have e : m.corr 0 1 + m.corr 0 2 + m.corr 1 2
      = ∑ l, m.w l * (m.A 0 l * m.B 1 l + m.A 0 l * m.B 2 l + m.A 1 l * m.B 2 l) := by
    simp only [LocalModel.corr, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  calc (-1 : ℝ) = ∑ l, m.w l * (-1) := by rw [← Finset.sum_mul, m.w_sum]; ring
    _ ≤ _ := Finset.sum_le_sum fun l _ => by
      rcases (m.w_nonneg l).eq_or_lt with h0 | hl
      · rw [← h0]; simp
      · exact mul_le_mul_of_nonneg_left (three_point (m.A_le 0 l) (m.A_le 1 l) (m.A_le 2 l) (m.B_le 0 l)
          (m.B_le 1 l) (m.B_le 2 l) (m.agree_of_corr (heq 0) hl) (m.agree_of_corr (heq 1) hl)
          (m.agree_of_corr (heq 2) hl)) hl.le

/-- **Different settings agree at least a third of the time** under any local model whose equal settings always
agree. -/
theorem local_three_agree {Λ : Type*} [Fintype Λ] (m : LocalModel Λ (Fin 3) (Fin 3)) (heq : ∀ i, m.corr i i = 1) :
    1 / 3 ≤ ((1 + m.corr 0 1) / 2 + (1 + m.corr 0 2) / 2 + (1 + m.corr 1 2) / 2) / 3 := by
  have := local_three_ge m heq
  linarith

/-- Mermin's three polarizers: `0°`, `60°`, `120°`. -/
noncomputable def trio : Fin 3 → ℝ := ![0, π / 3, 2 * π / 3]

/-- **The relation at the three settings**: each pair of different settings correlates `−1/2`, so `−3/2` in sum. -/
theorem trio_corr : relCorr (pol (trio 0)) (pol (trio 1)) + relCorr (pol (trio 0)) (pol (trio 2))
    + relCorr (pol (trio 1)) (pol (trio 2)) = -3 / 2 := by
  simp only [trio, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, corr_pol]
  have h1 : 2 * (0 - π / 3) = -(π - π / 3) := by ring
  have h2 : 2 * (0 - 2 * π / 3) = -(π / 3 + π) := by ring
  have h3 : 2 * (π / 3 - 2 * π / 3) = -(π - π / 3) := by ring
  rw [h1, h2, h3, Real.cos_neg, Real.cos_neg, Real.cos_pi_sub, Real.cos_add_pi, Real.cos_pi_div_three]
  ring

/-- **Different settings agree a quarter of the time**, `cos² 60°`, below the third that local models need. -/
theorem trio_agree : ((1 + relCorr (pol (trio 0)) (pol (trio 1))) / 2 + (1 + relCorr (pol (trio 0)) (pol (trio 2))) / 2
    + (1 + relCorr (pol (trio 1)) (pol (trio 2))) / 2) / 3 = 1 / 4 := by
  have := trio_corr
  linarith

/-- **No local model gives the relational correlation at three settings**: equal settings agree, so it would need
different settings to agree a third of the time, and the relation gives a quarter. -/
theorem no_local_three {Λ : Type*} [Fintype Λ] (m : LocalModel Λ (Fin 3) (Fin 3)) :
    ¬ (∀ i j, m.corr i j = relCorr (pol (trio i)) (pol (trio j))) := by
  intro h
  have heq : ∀ i, m.corr i i = 1 := fun i => by rw [h, corr_pol, sub_self, mul_zero, Real.cos_zero]
  have hl := local_three_ge m heq
  rw [h, h, h] at hl
  linarith [trio_corr]

/-- **Only relative sign, at the level of outcomes**: flipping both results leaves the joint distribution. -/
theorem relJoint_flip (a b : ℂ) (x y : Bool) : relJoint a b (!x) (!y) = relJoint a b x y := by
  cases x <;> cases y <;> rfl

/-- **Same along every axis**: equal settings always agree, whatever the axis. -/
theorem relJoint_equal {a : ℂ} (ha : ‖a‖ = 1) (x y : Bool) : relJoint a a x y = if x = y then 1 / 2 else 0 := by
  rw [relJoint_eq ha ha, gp_self, normSq_of_norm ha]
  cases x <;> cases y <;> simp [sgn] <;> norm_num

/-- Turning the whole setup leaves the joint distribution. -/
theorem relJoint_rotate {g : ℂ} (hg : ‖g‖ = 1) (a b : ℂ) (x y : Bool) :
    relJoint (g * a) (g * b) x y = relJoint a b x y := by
  rw [relJoint, relJoint, gp_rotate hg]

/-! ### The rule is forced -/

/-- Swapping Alice and Bob reverses the relation. -/
theorem gp_swap (a b : ℂ) : gp b a = conj (gp a b) := by simp [gp, mul_comm]

/-- Turning one polarizer by `90°` (its ports swap) negates the relation. -/
theorem gp_neg_right (a b : ℂ) : gp a (-b) = -gp a b := by simp [gp]

/-- **The probability rule is forced.** Let the probability of "same" be any function `P` of the relation alone such
that a mixture of relations is read as the same mixture of readings, swapping Alice and Bob (`gp_swap`) changes
nothing, swapping one detector's ports (`gp_neg_right`) exchanges "same" and "different", and equal settings always
agree. Then `P M = (1 + ⟨M⟩₀)/2`. -/
theorem born_of_mixture (P : ℂ → ℝ)
    (hmix : ∀ (M N : ℂ) (t : ℝ), 0 ≤ t → t ≤ 1 → P (t * M + (1 - t) * N) = t * P M + (1 - t) * P N)
    (hrev : ∀ M, P (conj M) = P M) (hport : ∀ M, P (-M) = 1 - P M) (hone : P 1 = 1) (M : ℂ) :
    P M = (1 + M.re) / 2 := by
  have h0 : P 0 = 1 / 2 := by have := hport 0; rw [neg_zero] at this; linarith
  have hsc : ∀ (X : ℂ) (t : ℝ), 0 ≤ t → t ≤ 1 → P (t * X) - 1 / 2 = t * (P X - 1 / 2) := by
    intro X t h1 h2
    have := hmix X 0 t h1 h2
    simp only [mul_zero, add_zero] at this
    rw [this, h0]; ring
  have hdbl : ∀ X : ℂ, P (2 * X) - 1 / 2 = 2 * (P X - 1 / 2) := by
    intro X
    have := hsc (2 * X) (1 / 2) (by norm_num) (by norm_num)
    have e : ((1 / 2 : ℝ) : ℂ) * (2 * X) = X := by push_cast; ring
    rw [e] at this; linarith
  have hadd : ∀ X Y : ℂ, P (X + Y) - 1 / 2 = (P X - 1 / 2) + (P Y - 1 / 2) := by
    intro X Y
    have hm := hmix X Y (1 / 2) (by norm_num) (by norm_num)
    have e : ((1 / 2 : ℝ) : ℂ) * X + (1 - ((1 / 2 : ℝ) : ℂ)) * Y = (1 / 2 : ℂ) * (X + Y) := by push_cast; ring
    rw [e] at hm
    have hd := hdbl ((1 / 2 : ℂ) * (X + Y))
    rw [show (2 : ℂ) * ((1 / 2) * (X + Y)) = X + Y by ring, hm] at hd
    linarith
  have hreal : ∀ r : ℝ, P (r : ℂ) - 1 / 2 = r * (P 1 - 1 / 2) := by
    have hpos : ∀ r : ℝ, 0 ≤ r → P (r : ℂ) - 1 / 2 = r * (P 1 - 1 / 2) := by
      intro r hr
      rcases le_or_gt r 1 with h | h
      · simpa using hsc 1 r hr h
      · have hr0 : 0 < r := by linarith
        have := hsc (r : ℂ) (1 / r) (by positivity) (by rw [div_le_one hr0]; linarith)
        rw [show ((1 / r : ℝ) : ℂ) * (r : ℂ) = 1 by rw [← ofReal_mul, one_div, inv_mul_cancel₀ hr0.ne', ofReal_one]] at this
        field_simp at this ⊢; linarith
    intro r
    rcases le_or_gt 0 r with h | h
    · exact hpos r h
    · have := hpos (-r) (by linarith)
      have hn := hport (r : ℂ)
      rw [ofReal_neg, hn] at this
      linarith
  have hsum := hadd M (conj M)
  rw [hrev, add_conj, hreal, hone] at hsum
  linarith

/-- The rotor rule satisfies the same, so on unit relations **any rule meeting those conditions is the rotor rule**. -/
theorem born_forced (P : ℂ → ℝ)
    (hmix : ∀ (M N : ℂ) (t : ℝ), 0 ≤ t → t ≤ 1 → P (t * M + (1 - t) * N) = t * P M + (1 - t) * P N)
    (hrev : ∀ M, P (conj M) = P M) (hport : ∀ M, P (-M) = 1 - P M) (hone : P 1 = 1) {M : ℂ}
    (hM : normSq M = 1) : P M = pSame M := by
  rw [born_of_mixture P hmix hrev hport hone, pSame_eq hM]

/-! ### Linearity from steering

`born_of_mixture` assumes that the reading is affine on every relation, unit or not. What follows needs it nowhere.
Alice measures with outcomes `k` of frequency `t k`, each outcome a direction `a k`. Given outcome `k`, the middle
drops out and Bob's relation is `gp (a k) b`. Unread, her measurement leaves Bob the weighted sum, which is
`gp (∑ t a) b` (`steer_sum`); Bob's relation alone averages to zero (`bob_mean_zero`), so a measurement that
changes nothing at the other end has its directions balanced, `∑ t a = 0` (`steer_unread`). Asking Bob's
statistics to be unchanged too, every balanced ensemble of unit relations is read as `1/2` on average, and that
alone, with the swap of the ends and agreement at equal settings, forces the rotor rule (`born_of_steering`). The
rotor rule passes the test (`rotor_balanced`). Antipodal pairs are the two-outcome measurements, so `hport` is
derived, not assumed; one three-outcome family, `{M, conj M, −1}`, does the rest. -/

/-- Unread, a measurement at Alice leaves Bob the weighted sum of the steered relations, the relation of the
weighted sum of her directions. -/
theorem steer_sum {n : ℕ} (a : Fin n → ℂ) (t : Fin n → ℝ) (b : ℂ) :
    ∑ k, (t k : ℂ) * gp (a k) b = gp (∑ k, (t k : ℂ) * a k) b := by
  simp only [gp, map_sum, map_mul, conj_ofReal, Finset.sum_mul, mul_assoc]

/-- **No signalling in the algebra.** Alice's unread measurement leaves Bob's averaged relation at zero, as it is
with no measurement, exactly when her directions are balanced. -/
theorem steer_unread {n : ℕ} (a : Fin n → ℂ) (t : Fin n → ℝ) {b : ℂ} (hb : b ≠ 0) :
    ∑ k, (t k : ℂ) * gp (a k) b = 0 ↔ ∑ k, (t k : ℂ) * a k = 0 := by
  rw [steer_sum]; simp only [gp, mul_eq_zero, hb, or_false, map_eq_zero]

/-- **The probability rule from steering.** Let the probability of "same" be any function `f` of a unit relation
such that every balanced ensemble of unit relations (weights summing to `1`, relations summing to `0`: what Alice
can steer Bob into without signalling) reads `1/2` on average, swapping the ends changes nothing, and equal settings
agree. Then `f M = (1 + ⟨M⟩₀)/2`. Nothing is asked of non-unit relations, and no continuity. -/
theorem born_of_steering (f : ℂ → ℝ)
    (hbal : ∀ (n : ℕ) (M : Fin n → ℂ) (t : Fin n → ℝ), (∀ k, normSq (M k) = 1) → (∀ k, 0 ≤ t k) →
      ∑ k, t k = 1 → ∑ k, (t k : ℂ) * M k = 0 → ∑ k, t k * f (M k) = 1 / 2)
    (hrev : ∀ M, f (conj M) = f M) (hone : f 1 = 1) {M : ℂ} (hM : normSq M = 1) :
    f M = (1 + M.re) / 2 := by
  have hanti : ∀ N, normSq N = 1 → f (-N) = 1 - f N := by
    intro N hN
    have h := hbal 2 ![N, -N] ![1 / 2, 1 / 2] (by intro k; fin_cases k <;> simp [hN])
      (by intro k; fin_cases k <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
      (by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring)
    simp [Fin.sum_univ_two] at h; linarith
  have hm1 : f (-1) = 0 := by rw [hanti 1 (by simp), hone]; ring
  have key : ∀ N, normSq N = 1 → 0 ≤ N.re → f N = (1 + N.re) / 2 := by
    intro N hN hx
    have h1 : 0 < 1 + N.re := by linarith
    have h := hbal 3 ![N, conj N, -1] ![1 / (2 + 2 * N.re), 1 / (2 + 2 * N.re), N.re / (1 + N.re)]
      (by intro k; fin_cases k <;> simp [hN])
      (by intro k; fin_cases k <;> simp <;> positivity)
      (by simp [Fin.sum_univ_three]; field_simp; ring)
      (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        rw [← mul_add, add_conj]
        have r : 1 / (2 + 2 * N.re) * (2 * N.re) - N.re / (1 + N.re) = 0 := by field_simp; ring
        have r' := congrArg (fun r : ℝ => (r : ℂ)) r
        push_cast at r' ⊢
        linear_combination r')
    simp [Fin.sum_univ_three, hrev, hm1] at h
    field_simp at h; linarith
  rcases le_or_gt 0 M.re with hx | hx
  · exact key M hM hx
  · have hn : normSq (-M) = 1 := by simpa using hM
    have h := key (-M) hn (by simp; linarith)
    have h2 := hanti (-M) hn
    rw [neg_neg] at h2; simp at h; linarith

/-- The rotor rule reads every balanced ensemble of unit relations as `1/2`, so it meets `born_of_steering`. -/
theorem rotor_balanced {n : ℕ} (M : Fin n → ℂ) (t : Fin n → ℝ) (hM : ∀ k, normSq (M k) = 1)
    (ht : ∑ k, t k = 1) (hz : ∑ k, (t k : ℂ) * M k = 0) : ∑ k, t k * pSame (M k) = 1 / 2 := by
  have hre : ∑ k, t k * (M k).re = 0 := by
    have := congrArg re hz; simpa [re_sum] using this
  simp_rw [pSame_eq (hM _)]
  have : ∑ k, t k * ((1 + (M k).re) / 2) = (∑ k, t k + ∑ k, t k * (M k).re) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]; congr 1; ext k; ring
  rw [this, ht, hre]; norm_num

/-- So on unit relations **any rule that steering cannot signal through is the rotor rule**. -/
theorem born_steered (f : ℂ → ℝ)
    (hbal : ∀ (n : ℕ) (M : Fin n → ℂ) (t : Fin n → ℝ), (∀ k, normSq (M k) = 1) → (∀ k, 0 ≤ t k) →
      ∑ k, t k = 1 → ∑ k, (t k : ℂ) * M k = 0 → ∑ k, t k * f (M k) = 1 / 2)
    (hrev : ∀ M, f (conj M) = f M) (hone : f 1 = 1) {M : ℂ} (hM : normSq M = 1) : f M = pSame M := by
  rw [born_of_steering f hbal hrev hone hM, pSame_eq hM]

/-! ### Measurements with more outcomes, as readings of the record

A local end with two outcomes applies Malus's law against its own record: `+` with probability
`(1 + ⟨a p⟩₀)/2`. With outcomes `k`, directions `a k` and weights `t k`, the same reading is
`t k · (1 + ⟨a_k p⟩₀)` (`reading`); two outcomes are `a, −a` with weights `1/2`. Each term is never negative
(`reading_nonneg`), and the terms add to `1` for every photon **exactly when the directions are balanced**
(`reading_total_iff`): which measurements exist is a fact of the reading, not an assumption. Over a source that emits
`p` and `−p` equally, outcome `k` comes `t k` of the time, whatever the photon (`reading_mean`).

The meeting then sets Bob as it does for two outcomes, by a rule `f` of the steered relation `a_k b` (`meetJoint`),
and Bob's list comes out at `∑ t_k f(a_k b)` (`meet_bob`). Read Bob locally instead, by Malus against his own record,
and his list is `1/2` (`bob_local`). Asking the two to agree for every balanced measurement, that is, asking Bob's
list to be one his own record could give, forces the rotor rule (`born_of_local_list`). This is no signalling, asked
here; it is derived below from one end's totality (`no_signal_of_local_total`). With the rotor rule the joint distribution is the quantum one for the measurement with
effects `t_k (1 + a_k·σ)` on `Φ⁺` (`meet_quantum`), and those effects add to the identity exactly when the directions
are balanced (`effect_sum`). -/

theorem norm_of_normSq {z : ℂ} (h : normSq z = 1) : ‖z‖ = 1 := by
  have h2 : ‖z‖ ^ 2 = 1 := by rw [← normSq_eq_norm_sq, h]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 h2

/-- A local reading of Alice's record with outcomes `k`: Malus's law against each direction, weighted. -/
noncomputable def reading {n : ℕ} (a : Fin n → ℂ) (t : Fin n → ℝ) (p : ℂ) (k : Fin n) : ℝ :=
  t k * (1 + (alice (a k) p).re)

theorem reading_sum {n : ℕ} (a : Fin n → ℂ) (t : Fin n → ℝ) (p : ℂ) :
    ∑ k, reading a t p k = ∑ k, t k + (alice (∑ k, (t k : ℂ) * a k) p).re := by
  simp only [reading, alice, ← steer_sum, re_sum, re_ofReal_mul, mul_add, mul_one, Finset.sum_add_distrib]

theorem reading_nonneg {n : ℕ} (a : Fin n → ℂ) (t : Fin n → ℝ) {p : ℂ} (k : Fin n) (ht : 0 ≤ t k)
    (ha : ‖a k‖ = 1) (hp : ‖p‖ = 1) : 0 ≤ reading a t p k := by
  apply mul_nonneg ht
  have := re_gp_le ha (-p)
  rw [gp_neg_right, neg_re, norm_neg, hp] at this
  simp only [alice]; linarith

/-- **The reading is a probability for every photon exactly when the measurement is balanced.** -/
theorem reading_total_iff {n : ℕ} (a : Fin n → ℂ) (t : Fin n → ℝ) :
    (∀ p : ℂ, ‖p‖ = 1 → ∑ k, reading a t p k = 1) ↔ (∑ k, t k = 1 ∧ ∑ k, (t k : ℂ) * a k = 0) := by
  constructor
  · intro h
    have h1 := h 1 (by simp)
    have h2 := h (-1) (by simp)
    have h3 := h I (by simp)
    rw [reading_sum] at h1 h2 h3
    simp only [alice, gp, mul_one, mul_neg, neg_re, conj_re, mul_re, conj_im, I_re, I_im] at h1 h2 h3
    simp only [mul_zero, zero_sub, neg_neg] at h3
    refine ⟨by linarith, Complex.ext (by rw [zero_re]; linarith) (by rw [zero_im]; linarith)⟩
  · rintro ⟨h1, h2⟩ p _
    rw [reading_sum, h2, h1]; simp [alice, gp]

/-- Over a source that emits `p` and `−p` equally, **outcome `k` comes `t k` of the time**. -/
theorem reading_mean {ι : Type*} [Fintype ι] (src : ι → ℂ) (flip : ι ≃ ι) (hflip : ∀ i, src (flip i) = -src i)
    {n : ℕ} (a : Fin n → ℂ) (t : Fin n → ℝ) (k : Fin n) :
    ∑ i, reading a t (src i) k = Fintype.card ι * t k := by
  have h : ∑ i, (alice (a k) (src i)).re = 0 := by
    rw [← re_sum, alice_mean_zero src flip hflip, zero_re]
  simp only [reading, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, h]
  ring

/-- The meeting with Alice local: her outcome is read from her record, and Bob is set by `f` of the steered
relation `a_k b`. -/
noncomputable def meetJoint (f : ℂ → ℝ) {n : ℕ} (a : Fin n → ℂ) (t : Fin n → ℝ) (b p : ℂ) (k : Fin n)
    (y : Bool) : ℝ :=
  reading a t p k * (if y then f (gp (a k) b) else 1 - f (gp (a k) b))

theorem meet_source {ι : Type*} [Fintype ι] (src : ι → ℂ) (flip : ι ≃ ι) (hflip : ∀ i, src (flip i) = -src i)
    (f : ℂ → ℝ) {n : ℕ} (a : Fin n → ℂ) (t : Fin n → ℝ) (b : ℂ) (k : Fin n) (y : Bool) :
    ∑ i, meetJoint f a t b (src i) k y =
      Fintype.card ι * (t k * (if y then f (gp (a k) b) else 1 - f (gp (a k) b))) := by
  simp only [meetJoint, ← Finset.sum_mul, reading_mean src flip hflip]; ring

/-- Bob's list in the meeting with Alice local. -/
theorem meet_bob {ι : Type*} [Fintype ι] (src : ι → ℂ) (flip : ι ≃ ι) (hflip : ∀ i, src (flip i) = -src i)
    (f : ℂ → ℝ) {n : ℕ} (a : Fin n → ℂ) (t : Fin n → ℝ) (b : ℂ) :
    ∑ k, ∑ i, meetJoint f a t b (src i) k true = Fintype.card ι * ∑ k, t k * f (gp (a k) b) := by
  simp only [meet_source src flip hflip, if_true, Finset.mul_sum]

/-- Bob's list read locally, by Malus against his own record: `1/2`. -/
theorem bob_local {ι : Type*} [Fintype ι] (src : ι → ℂ) (flip : ι ≃ ι) (hflip : ∀ i, src (flip i) = -src i)
    (b : ℂ) : ∑ i, (1 + (bob (src i) b).re) / 2 = Fintype.card ι * (1 / 2) := by
  have h : ∑ i, (bob (src i) b).re = 0 := by rw [← re_sum, bob_mean_zero src flip hflip, zero_re]
  rw [← Finset.sum_div, Finset.sum_add_distrib, h]; simp; ring

/-- **The rule from Bob's local list.** If, for every balanced measurement at Alice, the meeting with Alice local
gives Bob's list as reading Bob locally does, then `f` is the rotor rule on unit relations. -/
theorem born_of_local_list (f : ℂ → ℝ)
    (hgauge : ∀ {ι : Type} [Fintype ι] (src : ι → ℂ) (flip : ι ≃ ι), (∀ i, src (flip i) = -src i) →
      ∀ (n : ℕ) (a : Fin n → ℂ) (t : Fin n → ℝ) (b : ℂ), (∀ k, ‖a k‖ = 1) → ‖b‖ = 1 → (∀ k, 0 ≤ t k) →
      ∑ k, t k = 1 → ∑ k, (t k : ℂ) * a k = 0 →
      ∑ k, ∑ i, meetJoint f a t b (src i) k true = ∑ i, (1 + (bob (src i) b).re) / 2)
    (hrev : ∀ M, f (conj M) = f M) (hone : f 1 = 1) {M : ℂ} (hM : normSq M = 1) :
    f M = (1 + M.re) / 2 := by
  apply born_of_steering f _ hrev hone hM
  intro n N t hN ht hs hz
  let src : Fin 2 → ℂ := ![1, -1]
  have hflip : ∀ i, src (Equiv.swap 0 1 i) = -src i := by
    intro i; fin_cases i <;> simp [src, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hza : ∑ k, (t k : ℂ) * conj (N k) = 0 := by
    have : ∑ k, (t k : ℂ) * conj (N k) = conj (∑ k, (t k : ℂ) * N k) := by simp [map_sum, conj_ofReal]
    rw [this, hz, map_zero]
  have h := hgauge src (Equiv.swap 0 1) hflip n (fun k => conj (N k)) t 1
    (fun k => by rw [norm_conj]; exact norm_of_normSq (hN k)) (by simp) ht hs hza
  rw [meet_bob src (Equiv.swap 0 1) hflip, bob_local src (Equiv.swap 0 1) hflip] at h
  simp only [Fintype.card_fin, gp, Complex.conj_conj, mul_one] at h
  linarith

/-- The effect `1 + a·σ` of an outcome with direction `a`, in the `H, V` basis: `σ_z` along `1`, `σ_x` along `i`. -/
noncomputable def effect (a : ℂ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 + a.re, a.im; a.im, 1 - a.re]

/-- **The effects add to the identity exactly when the measurement is balanced**: quantum mechanics has the same
measurements as the reading. -/
theorem effect_sum {n : ℕ} (a : Fin n → ℂ) (t : Fin n → ℝ) :
    ∑ k, t k • effect (a k) = 1 ↔ (∑ k, t k = 1 ∧ ∑ k, (t k : ℂ) * a k = 0) := by
  have hre : (∑ k, (t k : ℂ) * a k).re = ∑ k, t k * (a k).re := by simp [re_sum]
  have him : (∑ k, (t k : ℂ) * a k).im = ∑ k, t k * (a k).im := by simp [im_sum]
  constructor
  · intro h
    have e00 := congrFun (congrFun h 0) 0
    have e11 := congrFun (congrFun h 1) 1
    have e01 := congrFun (congrFun h 0) 1
    simp [Matrix.sum_apply, effect, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at e00 e11 e01
    refine ⟨by linarith, Complex.ext ?_ ?_⟩
    · rw [hre, zero_re]; linarith
    · rw [him, zero_im]; linarith
  · rintro ⟨h1, h2⟩
    have r : ∑ k, t k * (a k).re = 0 := by rw [← hre, h2, zero_re]
    have i : ∑ k, t k * (a k).im = 0 := by rw [← him, h2, zero_im]
    ext i' j'
    fin_cases i' <;> fin_cases j' <;>
      simp [Matrix.sum_apply, effect, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, r, i]

/-- Bob's projector along `b`, outcome `y`. -/
noncomputable def bobProj (b : ℂ) (y : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • !![1 + sgn y * b.re, sgn y * b.im; sgn y * b.im, 1 - sgn y * b.re]

/-- The quantum prediction `⟨Φ⁺| t E(a) ⊗ Π_y(b) |Φ⁺⟩`. -/
noncomputable def quantumPovm (a : ℂ) (t : ℝ) (b : ℂ) (y : Bool) : ℝ :=
  (1 / 2) * dotProduct phiPlus (Matrix.mulVec (Matrix.kronecker (t • effect a) (bobProj b y)) phiPlus)

/-- **With the rotor rule the meeting is quantum mechanics**, outcome by outcome, for any measurement at Alice. -/
theorem meet_quantum {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (t : ℝ) (y : Bool) :
    t * (if y then pSame (gp a b) else 1 - pSame (gp a b)) = quantumPovm a t b y := by
  rw [pSame_eq (normSq_gp ha hb)]
  cases y <;>
    simp [quantumPovm, effect, bobProj, sgn, phiPlus, dotProduct, Matrix.mulVec, Matrix.kronecker,
      Matrix.kroneckerMap, Fintype.sum_prod_type, Fin.sum_univ_two, gp] <;> ring

/-! ### What makes Bob's list local

Let a single end read its photon with a rule `g` of its record: outcome `k` with probability `2 t_k g(a_k p)`; two
outcomes are `g` itself. A measurement on one photon must give probabilities adding to `1`, whatever the photon. Asked
of every balanced measurement, that alone forces `g` to be the rotor rule, Malus's law (`born_of_local_total`): no
second end, no steering, no signalling enters. The middle drops out, so the relation a set end holds to the far
outcome, `(a_k p)(p b) = a_k b`, has the same form as its relation to a photon, and the end reads it with the same
rule. Then **Bob's list is the same for every balanced measurement at Alice** (`no_signal_of_local_total`): no
signalling is derived from one end's totality and one rule. Read the other way round, with Bob local and Alice set at
the meeting, Alice's reading of the direction Bob's result steers her to adds to `1` for either result
(`set_end_total`), so either end can be the local one. -/

/-- **One end's totality forces the rule.** If a measurement on one photon, read by `g` of the record as
`2 t_k g(a_k p)`, gives probabilities adding to `1` for every photon and every balanced measurement, and `g` is
unchanged by reversing the record and passes a photon along the polarizer, then `g` is the rotor rule. -/
theorem born_of_local_total (g : ℂ → ℝ)
    (htot : ∀ (n : ℕ) (a : Fin n → ℂ) (t : Fin n → ℝ) (p : ℂ), (∀ k, ‖a k‖ = 1) → ‖p‖ = 1 → (∀ k, 0 ≤ t k) →
      ∑ k, t k = 1 → ∑ k, (t k : ℂ) * a k = 0 → ∑ k, 2 * t k * g (gp (a k) p) = 1)
    (hrev : ∀ M, g (conj M) = g M) (hone : g 1 = 1) {M : ℂ} (hM : normSq M = 1) :
    g M = (1 + M.re) / 2 := by
  apply born_of_steering g _ hrev hone hM
  intro n N t hN ht hs hz
  have hza : ∑ k, (t k : ℂ) * conj (N k) = 0 := by
    have : ∑ k, (t k : ℂ) * conj (N k) = conj (∑ k, (t k : ℂ) * N k) := by simp [map_sum, conj_ofReal]
    rw [this, hz, map_zero]
  have h := htot n (fun k => conj (N k)) t 1 (fun k => by rw [norm_conj]; exact norm_of_normSq (hN k)) (by simp)
    ht hs hza
  simp only [gp, Complex.conj_conj, mul_one] at h
  have e : ∑ k, 2 * t k * g (N k) = 2 * ∑ k, t k * g (N k) := by rw [Finset.mul_sum]; congr 1; ext k; ring
  linarith

/-- **No signalling, derived.** With `g` forced by one end's totality and read by the set end on the steered
relation, Bob's list is the same whichever balanced measurement Alice makes. -/
theorem no_signal_of_local_total (g : ℂ → ℝ)
    (htot : ∀ (n : ℕ) (a : Fin n → ℂ) (t : Fin n → ℝ) (p : ℂ), (∀ k, ‖a k‖ = 1) → ‖p‖ = 1 → (∀ k, 0 ≤ t k) →
      ∑ k, t k = 1 → ∑ k, (t k : ℂ) * a k = 0 → ∑ k, 2 * t k * g (gp (a k) p) = 1)
    (hrev : ∀ M, g (conj M) = g M) (hone : g 1 = 1) {n m : ℕ} (a : Fin n → ℂ) (t : Fin n → ℝ)
    (a' : Fin m → ℂ) (t' : Fin m → ℝ) {b : ℂ} (ha : ∀ k, ‖a k‖ = 1) (ha' : ∀ k, ‖a' k‖ = 1) (hb : ‖b‖ = 1)
    (hs : ∑ k, t k = 1) (hz : ∑ k, (t k : ℂ) * a k = 0) (hs' : ∑ k, t' k = 1) (hz' : ∑ k, (t' k : ℂ) * a' k = 0) :
    ∑ k, t k * g (gp (a k) b) = ∑ k, t' k * g (gp (a' k) b) := by
  have hg : ∀ M, normSq M = 1 → g M = pSame M := fun M hM => by
    rw [born_of_local_total g htot hrev hone hM, pSame_eq hM]
  have side : ∀ {r : ℕ} (c : Fin r → ℂ) (w : Fin r → ℝ), (∀ k, ‖c k‖ = 1) → ∑ k, w k = 1 →
      ∑ k, (w k : ℂ) * c k = 0 → ∑ k, w k * g (gp (c k) b) = 1 / 2 := by
    intro r c w hc hw hcz
    rw [Finset.sum_congr rfl (fun k _ => by rw [hg _ (normSq_gp (hc k) hb)])]
    exact rotor_balanced _ _ (fun k => normSq_gp (hc k) hb) hw (by rw [steer_sum, hcz]; simp [gp])
  rw [side a t ha hs hz, side a' t' ha' hs' hz']

/-- **Either end can be local.** With Bob read at his end, result `y`, Alice's outcome set at the meeting by the
rotor rule against the steered direction `±b` is a probability: the weights add to `1` for either result. -/
theorem set_end_total {n : ℕ} (a : Fin n → ℂ) (t : Fin n → ℝ) {b : ℂ} (ha : ∀ k, ‖a k‖ = 1) (hb : ‖b‖ = 1)
    (hs : ∑ k, t k = 1) (hz : ∑ k, (t k : ℂ) * a k = 0) (y : Bool) :
    ∑ k, 2 * t k * pSame (gp (a k) (if y then b else -b)) = 1 := by
  have hb' : ‖(if y then b else -b)‖ = 1 := by cases y <;> simp [hb]
  have h := rotor_balanced (fun k => gp (a k) (if y then b else -b)) t (fun k => normSq_gp (ha k) hb') hs
    (by rw [steer_sum, hz]; simp [gp])
  have e : ∑ k, 2 * t k * pSame (gp (a k) (if y then b else -b)) =
      2 * ∑ k, t k * pSame (gp (a k) (if y then b else -b)) := by rw [Finset.mul_sum]; congr 1; ext k; ring
  rw [e, h]; norm_num

/-! ### Why the set end reads by the photon rule

It need not be told to. A set end, given the direction `d` the local end's result steers it to, gives outcome `k` of
its measurement with probability `2 t_k h(a_k d)`, for some rule `h`. It must give *some* outcome, so the weights add
to `1`, for every direction it can be steered to and every balanced measurement it can make. The steered directions
are every unit vector (`steered_all`: Bob's setting is any `b`, his result `±`), so this is the same condition that a
reading of one photon meets (`TotalReading`), and that condition has one solution (`total_reading_unique`): the
set end's rule and the photon rule are both the rotor rule because both are total, not because one is copied from the
other. The middle dropping out is what makes the two conditions the same: the set end's input, `a_k b`, is a unit
relation as a photon's is. Bob's list is then local from the set end's totality alone (`no_signal_of_set_total`). -/

/-- A reading `2 t_k g(a_k d)` that adds to `1` for every unit direction `d` and every balanced measurement. -/
def TotalReading (g : ℂ → ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℂ) (t : Fin n → ℝ) (p : ℂ), (∀ k, ‖a k‖ = 1) → ‖p‖ = 1 → (∀ k, 0 ≤ t k) →
    ∑ k, t k = 1 → ∑ k, (t k : ℂ) * a k = 0 → ∑ k, 2 * t k * g (gp (a k) p) = 1

/-- **Every unit direction is a steered direction**: Bob's result `+` at setting `d` steers the far end to `d`. -/
theorem steered_all {d : ℂ} (hd : ‖d‖ = 1) : ∃ b : ℂ, ∃ y : Bool, ‖b‖ = 1 ∧ (if y then b else -b) = d :=
  ⟨d, true, hd, rfl⟩

/-- **A total reading is unique**: two rules that are both total, unchanged by reversing the relation and passing a
photon along the polarizer agree on every unit relation. -/
theorem total_reading_unique {g h : ℂ → ℝ} (hg : TotalReading g) (hh : TotalReading h)
    (hrg : ∀ M, g (conj M) = g M) (hrh : ∀ M, h (conj M) = h M) (h1g : g 1 = 1) (h1h : h 1 = 1)
    {M : ℂ} (hM : normSq M = 1) : g M = h M := by
  rw [born_of_local_total g hg hrg h1g hM, born_of_local_total h hh hrh h1h hM]

/-- The rotor rule is a total reading. -/
theorem pSame_total : TotalReading pSame := by
  intro n a t p ha hp _ hs hz
  have h := rotor_balanced (fun k => gp (a k) p) t (fun k => normSq_gp (ha k) hp) hs (by rw [steer_sum, hz]; simp [gp])
  have e : ∑ k, 2 * t k * pSame (gp (a k) p) = 2 * ∑ k, t k * pSame (gp (a k) p) := by
    rw [Finset.mul_sum]; congr 1; ext k; ring
  rw [e, h]; norm_num

/-- **No signalling from the set end's totality.** If the set end's rule `h` is total, Bob's list
`∑ t_k h(a_k b)` is the same for every balanced measurement at Alice. -/
theorem no_signal_of_set_total {h : ℂ → ℝ} (hh : TotalReading h) (hrh : ∀ M, h (conj M) = h M) (h1h : h 1 = 1)
    {n m : ℕ} (a : Fin n → ℂ) (t : Fin n → ℝ) (a' : Fin m → ℂ) (t' : Fin m → ℝ) {b : ℂ}
    (ha : ∀ k, ‖a k‖ = 1) (ha' : ∀ k, ‖a' k‖ = 1) (hb : ‖b‖ = 1)
    (hs : ∑ k, t k = 1) (hz : ∑ k, (t k : ℂ) * a k = 0) (hs' : ∑ k, t' k = 1) (hz' : ∑ k, (t' k : ℂ) * a' k = 0) :
    ∑ k, t k * h (gp (a k) b) = ∑ k, t' k * h (gp (a' k) b) :=
  no_signal_of_local_total h hh hrh h1h a t a' t' ha ha' hb hs hz hs' hz'


/-! ### Noncontextuality from mixing

The rule above takes one assumption: an outcome's probability depends on its own weight and direction only, not on
the rest of the measurement. Readings built from the algebra alone need not do so (the bench's part 5 has a total,
nonnegative, merge-consistent one that agrees with every polarizer yet shifts the trine's outcomes by what else is on
the list). What forces it is a coin. A coin choosing device `M` with chance `q`, else `M'`, is a device too, whose list
is `M`'s weights times `q` beside `M'`'s times `1 − q` (`mixW`, `balanced_mix`), and its readings are the chosen
device's scaled by the coin (`MixConsistent`). A device is nothing but its list, so two outcomes with the same weight
and direction on one list read alike (`LabelBlind`). Then an outcome reads the same on every list
(`noncontextual`), the reading is linear in the weight (`reading_form`), and with totality the rotor rule follows
(`born_of_mixing`). -/

/-- A measurement on one photon: unit directions, nonnegative weights adding to `1`, unbiased. -/
def Balanced {n : ℕ} (t : Fin n → ℝ) (a : Fin n → ℂ) : Prop :=
  (∀ k, ‖a k‖ = 1) ∧ (∀ k, 0 ≤ t k) ∧ ∑ k, t k = 1 ∧ ∑ k, (t k : ℂ) * a k = 0

/-- The weights of the device a coin makes: `M`'s times `q`, then `M'`'s times `1 − q`. -/
def mixW {n m : ℕ} (q : ℝ) (t : Fin n → ℝ) (t' : Fin m → ℝ) : Fin (n + m) → ℝ :=
  Fin.append (fun k => q * t k) (fun k => (1 - q) * t' k)

theorem balanced_mix {n m : ℕ} {q : ℝ} {t : Fin n → ℝ} {a : Fin n → ℂ} {t' : Fin m → ℝ} {a' : Fin m → ℂ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h : Balanced t a) (h' : Balanced t' a') :
    Balanced (mixW q t t') (Fin.append a a') := by
  obtain ⟨ha, ht, hs, hz⟩ := h
  obtain ⟨ha', ht', hs', hz'⟩ := h'
  refine ⟨fun k => ?_, fun k => ?_, ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [ha, ha']
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [mixW, Fin.append_left]; exact mul_nonneg hq0 (ht i)
    · simp only [mixW, Fin.append_right]; exact mul_nonneg (by linarith) (ht' j)
  · simp only [mixW, Fin.sum_univ_add, Fin.append_left, Fin.append_right, ← Finset.mul_sum, hs, hs']; ring
  · simp only [mixW, Fin.sum_univ_add, Fin.append_left, Fin.append_right, ofReal_mul, mul_assoc,
      ← Finset.mul_sum, hz, hz', mul_zero, add_zero]

/-- A reading of measurement `(t, a)` on photon `p`: outcome `k`'s probability. -/
abbrev Reading := (n : ℕ) → (Fin n → ℝ) → (Fin n → ℂ) → ℂ → Fin n → ℝ

/-- A device is its list: outcomes with equal weight and direction read alike. -/
def LabelBlind (R : Reading) : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℝ) (a : Fin n → ℂ) (p : ℂ), Balanced t a → ‖p‖ = 1 →
    ∀ i j, t i = t j → a i = a j → R n t a p i = R n t a p j

/-- A coin choosing between devices: the made device reads as the chosen one, scaled by the coin. -/
def MixConsistent (R : Reading) : Prop :=
  ∀ (n m : ℕ) (t : Fin n → ℝ) (a : Fin n → ℂ) (t' : Fin m → ℝ) (a' : Fin m → ℂ) (p : ℂ) (r : ℝ),
    Balanced t a → Balanced t' a' → ‖p‖ = 1 → 0 < r → r < 1 →
    (∀ i, R (n + m) (mixW r t t') (Fin.append a a') p (Fin.castAdd m i) = r * R n t a p i) ∧
    (∀ j, R (n + m) (mixW r t t') (Fin.append a a') p (Fin.natAdd n j) = (1 - r) * R m t' a' p j)

/-- The reading depends on the relations only: turning photon and device together changes nothing. -/
def Relational (R : Reading) : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℝ) (a : Fin n → ℂ) (p u : ℂ), Balanced t a → ‖u‖ = 1 →
    ∀ k, R n t (fun l => u * a l) (u * p) k = R n t a p k

/-- **Noncontextual, from the coin.** An outcome with the same weight and direction reads the same on any two
lists. -/
theorem noncontextual {R : Reading} (hL : LabelBlind R) (hM : MixConsistent R) {n m : ℕ}
    {t : Fin n → ℝ} {a : Fin n → ℂ} {t' : Fin m → ℝ} {a' : Fin m → ℂ} {p : ℂ}
    (h : Balanced t a) (h' : Balanced t' a') (hp : ‖p‖ = 1) {i : Fin n} {j : Fin m}
    (hti : t i = t' j) (hai : a i = a' j) : R n t a p i = R m t' a' p j := by
  have e := hL (n + m) (mixW (1 / 2) t t') (Fin.append a a') p
    (balanced_mix (by norm_num) (by norm_num) h h') hp (Fin.castAdd m i) (Fin.natAdd n j)
    (by simp only [mixW, Fin.append_left, Fin.append_right, hti]; ring)
    (by simp only [Fin.append_left, Fin.append_right, hai])
  rw [(hM n m t a t' a' p (1 / 2) h h' hp (by norm_num) (by norm_num)).1 i,
    (hM n m t a t' a' p (1 / 2) h h' hp (by norm_num) (by norm_num)).2 j] at e
  linarith

/-- No outcome of a balanced measurement carries more than half the weight. -/
theorem weight_le_half {n : ℕ} {t : Fin n → ℝ} {a : Fin n → ℂ} (h : Balanced t a) (k : Fin n) : t k ≤ 1 / 2 := by
  obtain ⟨ha, ht, hs, hz⟩ := h
  have hz2 := Finset.add_sum_erase Finset.univ (fun l => (t l : ℂ) * a l) (Finset.mem_univ k)
  have hs2 := Finset.add_sum_erase Finset.univ t (Finset.mem_univ k)
  rw [hz] at hz2
  rw [hs] at hs2
  have hk : ‖(t k : ℂ) * a k‖ = t k := by rw [norm_mul, ha k, mul_one, norm_real, Real.norm_of_nonneg (ht k)]
  have hneg : (t k : ℂ) * a k = -∑ l ∈ Finset.univ.erase k, (t l : ℂ) * a l := by
    linear_combination hz2
  have hle : ‖∑ l ∈ Finset.univ.erase k, (t l : ℂ) * a l‖ ≤ ∑ l ∈ Finset.univ.erase k, t l := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun l _ => ?_)))
    rw [norm_mul, ha l, mul_one, norm_real, Real.norm_of_nonneg (ht l)]
  rw [hneg, norm_neg] at hk
  linarith

/-- The rule a reading gives a polarizer: outcome `+` of `{½ conj M, ½ (−conj M)}` on the photon `1`. -/
noncomputable def pairRule (R : Reading) (M : ℂ) : ℝ := R 2 (fun _ => 1 / 2) ![conj M, -conj M] 1 0

theorem balanced_polar {c : ℂ} (hc : ‖c‖ = 1) : Balanced (fun _ : Fin 2 => (1 / 2 : ℝ)) ![c, -c] := by
  refine ⟨fun k => ?_, fun _ => by norm_num, ?_, ?_⟩
  · fin_cases k <;> simp [hc]
  · norm_num [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]

/-- **Linear in the weight.** A label-blind, mix-consistent, relational reading is `2 t_k` times its polarizer rule
of the outcome's record. -/
theorem reading_form {R : Reading} (hL : LabelBlind R) (hM : MixConsistent R) (hRel : Relational R)
    {n : ℕ} {t : Fin n → ℝ} {a : Fin n → ℂ} {p : ℂ} (h : Balanced t a) (hp : ‖p‖ = 1) (k : Fin n) :
    R n t a p k = 2 * t k * pairRule R (gp (a k) p) := by
  have hak := h.1 k
  have hN := balanced_polar hak
  have hpol : R 2 (fun _ => 1 / 2) ![a k, -a k] p 0 = pairRule R (gp (a k) p) := by
    have hu : ‖conj p‖ = 1 := by rw [norm_conj, hp]
    rw [← hRel 2 _ _ p (conj p) hN hu 0]
    have h1 : conj p * p = 1 := by
      rw [Complex.conj_mul', hp]; norm_num
    have h2 : (fun l => conj p * ![a k, -a k] l) = ![conj (gp (a k) p), -conj (gp (a k) p)] := by
      ext l; fin_cases l <;> simp [gp] <;> ring
    rw [h1, h2]; rfl
  rcases (h.2.1 k).eq_or_lt with h0 | hpos
  · -- weight `0`: the coin with itself halves it and leaves it
    have hW := balanced_mix (q := 1 / 2) (by norm_num) (by norm_num) h h
    have e := noncontextual hL hM h hW hp (i := k) (j := Fin.castAdd n k)
      (by simp only [mixW, Fin.append_left, ← h0]; ring) (by simp only [Fin.append_left])
    rw [(hM n n t a t a p (1 / 2) h h hp (by norm_num) (by norm_num)).1 k] at e
    rw [← h0]; linarith
  rcases (weight_le_half h k).lt_or_eq with hlt | hhalf
  · -- `0 < t_k < ½`: a coin of chance `2 t_k` on the polarizer
    have hW := balanced_mix (q := 2 * t k) (by linarith) (by linarith) hN hN
    have e := noncontextual hL hM h hW hp (i := k) (j := Fin.castAdd 2 0)
      (by simp only [mixW, Fin.append_left]; ring) (by rw [Fin.append_left]; rfl)
    rw [(hM 2 2 _ _ _ _ p (2 * t k) hN hN hp (by linarith) (by linarith)).1 0, hpol] at e
    exact e
  · -- `t_k = ½`: the polarizer itself
    have e := noncontextual hL hM h hN hp (i := k) (j := 0) (by simp [hhalf]) (by simp)
    rw [e, hpol, hhalf]; ring

/-- **The rule from totality and the coin.** A reading that is label-blind, consistent with coins, relational and
total, whose polarizer rule is unchanged by reversing the record and passes a photon along the polarizer, is the rotor
rule `t_k (1 + ⟨a_k p⟩₀)`: noncontextuality is not assumed. -/
theorem born_of_mixing {R : Reading} (hL : LabelBlind R) (hM : MixConsistent R) (hRel : Relational R)
    (hTot : ∀ (n : ℕ) (t : Fin n → ℝ) (a : Fin n → ℂ) (p : ℂ), Balanced t a → ‖p‖ = 1 → ∑ k, R n t a p k = 1)
    (hrev : ∀ M, pairRule R (conj M) = pairRule R M) (hone : pairRule R 1 = 1)
    {n : ℕ} {t : Fin n → ℝ} {a : Fin n → ℂ} {p : ℂ} (h : Balanced t a) (hp : ‖p‖ = 1) (k : Fin n) :
    R n t a p k = t k * (1 + (gp (a k) p).re) := by
  have hT : TotalReading (pairRule R) := by
    intro n a t p ha hp ht hs hz
    have hb : Balanced t a := ⟨ha, ht, hs, hz⟩
    rw [← hTot n t a p hb hp]
    exact Finset.sum_congr rfl (fun k _ => (reading_form hL hM hRel hb hp k).symm)
  rw [reading_form hL hM hRel h hp k,
    born_of_local_total _ hT hrev hone (normSq_gp (h.1 k) hp)]
  ring

/-! ### Why a device is its list

`LabelBlind` and `MixConsistent` together say a device is its list. They are of different kinds.

The first is the meeting principle. A reading that sees only the photon's records, `a_k p` with their weights, and
not which entry made which record, is label-blind and relational at once (`FromRecords`, `labelBlind_of_records`,
`relational_of_records`): a record carries no name of the device, the coin or the entry that formed it.

The second is not given by that. `ctxReading` sees only records too, adds to `1` (`ctx_total`), is nonnegative
(`ctx_nonneg`), and is the rotor rule on every polarizer (`ctx_polar`), yet a coin between two polarizers reads
`1/16` away from the chosen one halved (`ctx_not_mix`). The rotor reading is consistent with coins (`rotor_mix`). So
among readings from records, consistency with coins is exactly what picks the rotor rule.

And it bites only where the plane cannot reach with polarizers. Every device a coin builds from polarizers has third
moment `∑ t_k a_k³ = 0` (`PolarCoin`, `polarCoin_m3`), while the trine has `1` (`trine_m3`), so the trine is not
such a device (`trine_not_polarCoin`). On polarizers and their coins, any rule with `h(M) + h(−M) = 1` is total
(`polarCoin_total`): the rule linear in the angle passes. The devices that force the rule are the ones that need more
than polarizers and coins, as optics builds them, with interfering paths. Why such a device is its list is a question
about that larger system, not the plane. -/

/-- A reading that sees only the photon's weighted records, relabelled freely. -/
def FromRecords (R : Reading) : Prop :=
  ∃ F : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℂ) → Fin n → ℝ,
    (∀ (n : ℕ) (t : Fin n → ℝ) (r : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (k : Fin n),
      F n (t ∘ σ) (r ∘ σ) k = F n t r (σ k)) ∧
    ∀ (n : ℕ) (t : Fin n → ℝ) (a : Fin n → ℂ) (p : ℂ) (k : Fin n), R n t a p k = F n t (fun l => gp (a l) p) k

theorem comp_swap_eq {α : Type*} {n : ℕ} (f : Fin n → α) {i j : Fin n} (h : f i = f j) :
    f ∘ Equiv.swap i j = f := by
  ext l
  simp only [Function.comp]
  by_cases hi : l = i
  · subst hi; rw [Equiv.swap_apply_left, h]
  by_cases hj : l = j
  · subst hj; rw [Equiv.swap_apply_right, h]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- **The meeting principle gives label-blindness**: equal records with equal weights cannot be told apart. -/
theorem labelBlind_of_records {R : Reading} (h : FromRecords R) : LabelBlind R := by
  obtain ⟨F, hσ, hR⟩ := h
  intro n t a p _ _ i j hti hai
  rw [hR, hR]
  have e := hσ n t (fun l => gp (a l) p) (Equiv.swap i j) i
  rw [comp_swap_eq t hti, comp_swap_eq (fun l => gp (a l) p) (by simp only [hai]), Equiv.swap_apply_left] at e
  exact e

/-- **And relational**: turning photon and device together leaves every record. -/
theorem relational_of_records {R : Reading} (h : FromRecords R) : Relational R := by
  obtain ⟨F, -, hR⟩ := h
  intro n t a p u _ hu k
  rw [hR, hR]
  simp only [gp_rotate hu]

/-- A reading from records that also sees the list's second moment: `t_k(1 + ⟨r_k⟩₀) + ¼ t_k(⟨r_k²⟩₀ − ∑ t_l ⟨r_l²⟩₀)`. -/
noncomputable def ctxF (n : ℕ) (t : Fin n → ℝ) (r : Fin n → ℂ) (k : Fin n) : ℝ :=
  t k * (1 + (r k).re) + 1 / 4 * t k * ((r k ^ 2).re - ∑ l, t l * (r l ^ 2).re)

noncomputable def ctxReading : Reading := fun n t a p k => ctxF n t (fun l => gp (a l) p) k

theorem ctx_records : FromRecords ctxReading := by
  refine ⟨ctxF, fun n t r σ k => ?_, fun _ _ _ _ _ => rfl⟩
  simp only [ctxF, Function.comp]
  rw [Equiv.sum_comp σ (fun l => t l * (r l ^ 2).re)]

theorem ctx_total {n : ℕ} {t : Fin n → ℝ} {a : Fin n → ℂ} {p : ℂ} (h : Balanced t a) :
    ∑ k, ctxReading n t a p k = 1 := by
  obtain ⟨_, _, hs, hz⟩ := h
  have hre : ∑ k, t k * (gp (a k) p).re = 0 := by
    have := congrArg Complex.re (steer_sum a t p)
    rw [hz] at this
    simpa [gp, Complex.re_sum, re_ofReal_mul] using this
  set S := ∑ l, t l * (gp (a l) p ^ 2).re
  have e : ∀ k, ctxReading n t a p k =
      t k + t k * (gp (a k) p).re + 1 / 4 * (t k * (gp (a k) p ^ 2).re) - 1 / 4 * S * t k := by
    intro k; simp only [ctxReading, ctxF]; ring
  rw [Finset.sum_congr rfl (fun k _ => e k)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hs, hre]; ring

theorem ctx_nonneg {n : ℕ} {t : Fin n → ℝ} {a : Fin n → ℂ} {p : ℂ} (h : Balanced t a) (hp : ‖p‖ = 1)
    (k : Fin n) : 0 ≤ ctxReading n t a p k := by
  obtain ⟨ha, ht, hs, _⟩ := h
  have unit : ∀ l, (gp (a l) p).re ^ 2 + (gp (a l) p).im ^ 2 = 1 := fun l => by
    have := normSq_gp (ha l) hp; rw [normSq_apply] at this; nlinarith [this]
  have sq : ∀ l, (gp (a l) p ^ 2).re = 2 * (gp (a l) p).re ^ 2 - 1 := fun l => by
    rw [pow_two, mul_re]; nlinarith [unit l]
  have hS : ∑ l, t l * (gp (a l) p ^ 2).re ≤ 1 := by
    calc ∑ l, t l * (gp (a l) p ^ 2).re ≤ ∑ l, t l :=
          Finset.sum_le_sum (fun l _ => by
            have : (gp (a l) p ^ 2).re ≤ 1 := by rw [sq l]; nlinarith [unit l, sq_nonneg (gp (a l) p).im]
            nlinarith [ht l])
      _ = 1 := hs
  have hx : -1 ≤ (gp (a k) p).re := by nlinarith [unit k, sq_nonneg (gp (a k) p).im]
  simp only [ctxReading, ctxF]
  rw [sq k]
  have : 0 ≤ 1 + (gp (a k) p).re + 1 / 4 * ((2 * (gp (a k) p).re ^ 2 - 1) -
      ∑ l, t l * (gp (a l) p ^ 2).re) := by nlinarith [sq_nonneg ((gp (a k) p).re + 1)]
  nlinarith [ht k]

/-- On a polarizer the extra term vanishes: `ctxReading` is the rotor rule there. -/
theorem ctx_polar {c p : ℂ} (k : Fin 2) :
    ctxReading 2 (fun _ => 1 / 2) ![c, -c] p k = 1 / 2 * (1 + (gp (![c, -c] k) p).re) := by
  have hneg : gp (-c) p ^ 2 = gp c p ^ 2 := by simp [gp]
  fin_cases k <;> simp [ctxReading, ctxF, Fin.sum_univ_two, hneg] <;> ring

/-- **The coin catches it**: a fair coin between the polarizers at `0` and `45°` reads `1/16` away. -/
theorem ctx_not_mix : ¬ MixConsistent ctxReading := by
  intro h
  have h1 := (h 2 2 (fun _ => 1 / 2) ![1, -1] (fun _ => 1 / 2) ![I, -I] 1 (1 / 2)
    (balanced_polar (by simp)) (balanced_polar (by simp)) (by simp) (by norm_num) (by norm_num)).1 0
  simp only [ctxReading, ctxF, mixW, Fin.sum_univ_add, Fin.sum_univ_two, Fin.append_left, Fin.append_right] at h1
  simp [gp] at h1
  norm_num at h1

/-- The rotor reading `t_k (1 + ⟨a_k p⟩₀)`. -/
noncomputable def rotorReading : Reading := fun _ t a p k => t k * (1 + (gp (a k) p).re)

theorem rotor_mix : MixConsistent rotorReading := by
  intro n m t a t' a' p r _ _ _ _ _
  refine ⟨fun i => ?_, fun j => ?_⟩ <;> simp only [rotorReading, mixW, Fin.append_left, Fin.append_right] <;> ring

/-- Devices a coin builds from polarizers. -/
inductive PolarCoin : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℂ) → Prop
  | polar {c : ℂ} : ‖c‖ = 1 → PolarCoin 2 (fun _ => 1 / 2) ![c, -c]
  | mix {n m : ℕ} {t : Fin n → ℝ} {a : Fin n → ℂ} {t' : Fin m → ℝ} {a' : Fin m → ℂ} (q : ℝ) :
      PolarCoin n t a → PolarCoin m t' a' → PolarCoin (n + m) (mixW q t t') (Fin.append a a')

/-- **Polarizers and coins have no third moment.** -/
theorem polarCoin_m3 {n : ℕ} {t : Fin n → ℝ} {a : Fin n → ℂ} (h : PolarCoin n t a) :
    ∑ k, (t k : ℂ) * a k ^ 3 = 0 := by
  induction h with
  | polar _ => simp [Fin.sum_univ_two]; ring
  | mix q _ _ ih ih' =>
    simp only [mixW, Fin.sum_univ_add, Fin.append_left, Fin.append_right, ofReal_mul, mul_assoc,
      ← Finset.mul_sum, ih, ih', mul_zero, add_zero]

/-- **On polarizers and coins any complementary rule is total**, the linear one included. -/
theorem polarCoin_total (h : ℂ → ℝ) (hc : ∀ M, h M + h (-M) = 1) {n : ℕ} {t : Fin n → ℝ} {a : Fin n → ℂ}
    (hd : PolarCoin n t a) (p : ℂ) : ∑ k, 2 * t k * h (gp (a k) p) = 1 := by
  induction hd with
  | @polar c _ =>
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : gp (-c) p = -gp c p := by simp [gp]
    rw [this]; linarith [hc (gp c p)]
  | mix q _ _ ih ih' =>
    simp only [mixW, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    have e1 : ∀ (s : ℕ) (w : Fin s → ℝ) (c : Fin s → ℂ) (x : ℝ),
        ∑ k, 2 * (x * w k) * h (gp (c k) p) = x * ∑ k, 2 * w k * h (gp (c k) p) := by
      intro s w c x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [e1, e1, ih, ih']; ring

/-- The trine's directions on the Poincaré circle: `1`, `ω`, `ω²`, `ω = e^{2πi/3}`. -/
noncomputable def ω3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem ω3_sq : ω3 ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  apply Complex.ext <;> simp [ω3, pow_two] <;> nlinarith [h3]

theorem ω3_cube : ω3 ^ 3 = 1 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [pow_succ, ω3_sq]
  apply Complex.ext <;> simp [ω3] <;> nlinarith [h3]

/-- The trine has third moment `1`. -/
theorem trine_m3 :
    ∑ k, ((fun _ : Fin 3 => (1 / 3 : ℝ)) k : ℂ) * (![1, ω3, ω3 ^ 2] k) ^ 3 = 1 := by
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  rw [← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, ω3_cube]; push_cast; ring

/-- **The trine is not built from polarizers and coins.** -/
theorem trine_not_polarCoin : ¬ PolarCoin 3 (fun _ => 1 / 3) ![1, ω3, ω3 ^ 2] := by
  intro h
  have := polarCoin_m3 h
  rw [trine_m3] at this
  exact one_ne_zero this

/-! ### Polarization and path together

The plane has polarization only, and the devices that force the rule are not coins of polarizers. In optics they are
built from polarization and path: the photon enters on two polarization modes, interferes with empty paths, and each
output mode ends in a detector. Here the photon's state is a real unit vector `ψ` over modes, its linear polarization
`g` (the half-angle, `p = g²`) on the first two and nothing on the rest, and a device is an orthonormal set of rows,
one per detector; the amplitude at detector `k` is `amp (u k) ψ`.

* **Detectors are local.** A detector sees only the amplitude that reaches it, so it clicks with chance `G(z)` of its
  own amplitude, the same `G` for every detector. An amplitude's sign is a gauge, `G(−z) = G(z)`, as only relative sign
  exists (`gauge_alice`).
* **The path rule is forced** (`path_born`): if the clicks add to `1` for every state, on three modes and on four
  (an empty path added), then `G z = z²`. Three modes alone leave `G(x) = αx² + (1 − α)/3`; the empty path, a detector
  nothing reaches, fixes `α = 1`. No continuity is assumed: `G ≥ 0` makes the rule monotone, and that suffices.
* **A device reads as its list** (`path_reads_entry`): detector `k`, whose row has polarization part `c` and anything
  at all on the paths, reads `(|c²| + ⟨conj(c²) p⟩₀)/2`, a function of `c² = 2 t_k a_k` alone. The paths the photon does
  not enter cannot reach its amplitude. With `t = |c|²/2` and `a = c²/|c|²` that is the rotor reading
  `t(1 + ⟨a p⟩₀)` (`path_rotor`). Two detectors with the same entry read alike in any devices (`path_noncontextual`).
* **A coin is a beam splitter** (`path_coin`): sending the photon to a device with amplitude `√q` scales every one of
  its detectors' readings by `q`, which is `MixConsistent`, now derived.
* **Rows exist exactly for balanced lists**: the polarization parts of a device are the first two rows of an orthogonal
  matrix, orthonormal, iff `Σ |c_k|² = 2` and `Σ c_k² = 0` (`frame_iff_balanced`), which is `Σ t_k = 1`,
  `Σ t_k a_k = 0`. Naimark's theorem then completes them (not formalized here).
* **The trine with one extra path** (`trineRow_orthonormal`, `trine_path_reading`): three rows on two polarization
  modes and one path, orthonormal, read the trine's list, `⅓(1 + ⟨a_k p⟩₀)`. -/

/-- The amplitude a detector with row `u` receives from state `ψ`. -/
def amp {N : ℕ} (u ψ : Fin N → ℝ) : ℝ := ∑ j, u j * ψ j

/-- Detectors reading `G` of their own amplitude add to `1` for every state. -/
def PathTotal (G : ℝ → ℝ) : Prop := ∀ (N : ℕ) (ψ : Fin N → ℝ), ∑ j, ψ j ^ 2 = 1 → ∑ j, G (ψ j) = 1

/-- **The path rule from totality and an empty path.** -/
theorem path_born {G : ℝ → ℝ} (hG : PathTotal G) (heven : ∀ z, G (-z) = G z) (hpos : ∀ z, 0 ≤ G z)
    {z : ℝ} (hz : |z| ≤ 1) : G z = z ^ 2 := by
  set g : ℝ → ℝ := fun x => G (Real.sqrt x) with hg
  have eq3 : ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → g x + g y + g (1 - x - y) = 1 := by
    intro x y hx hy hxy
    have := hG 3 ![Real.sqrt x, Real.sqrt y, Real.sqrt (1 - x - y)] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      rw [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sq_sqrt (by linarith)]; ring)
    simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, hg] using this
  have h3 := hG 3 ![1, 0, 0] (by simp [Fin.sum_univ_three])
  have h4 := hG 4 ![1, 0, 0, 0] (by simp [Fin.sum_univ_four])
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three] at h3 h4
  have G0 : G 0 = 0 := by linarith
  have g0 : g 0 = 0 := by simp only [hg, Real.sqrt_zero, G0]
  have add : ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → g (x + y) = g x + g y := by
    intro x y hx hy hxy
    have e1 := eq3 x y hx hy hxy
    have e2 := eq3 (x + y) 0 (by linarith) le_rfl (by linarith)
    rw [g0, show 1 - (x + y) - 0 = 1 - x - y by ring] at e2
    linarith
  have mono : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → g x ≤ g y := by
    intro x y hx hxy hy
    have e := add x (y - x) hx (by linarith) (by linarith)
    rw [show x + (y - x) = y by ring] at e
    have : 0 ≤ g (y - x) := hpos _
    linarith
  have g1 : g 1 = 1 := by
    have e := eq3 1 0 (by norm_num) le_rfl (by norm_num)
    rw [g0, show (1 : ℝ) - 1 - 0 = 0 by ring, g0] at e; linarith
  have frac : ∀ n : ℕ, 0 < n → ∀ k : ℕ, k ≤ n → g (k / n) = k / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have step : ∀ k : ℕ, k ≤ n → g (k / n) = k * g (1 / n) := by
      intro k
      induction k with
      | zero => intro _; simp [g0]
      | succ k ih =>
        intro hk
        have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
        have e := add (k / n) (1 / n) (by positivity) (by positivity)
          (by rw [← add_div, div_le_one hn']; exact hk')
        rw [show ((k + 1 : ℕ) : ℝ) / n = k / n + 1 / n by push_cast; ring, e, ih (by omega)]
        push_cast; ring
    have hone : g (1 / n) = 1 / n := by
      have e := step n le_rfl
      rw [div_self hn'.ne', g1] at e
      field_simp; linarith
    intro k hk; rw [step k hk, hone]; ring
  have key : ∀ x, 0 ≤ x → x ≤ 1 → g x = x := by
    intro x hx0 hx1
    rcases hx1.lt_or_eq with hx1 | hx1
    swap
    · rw [hx1, g1]
    by_contra hne
    have hd : 0 < |g x - x| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / |g x - x|)
    have hnr : (0 : ℝ) < n := lt_trans (by positivity) hn
    have hn0 : 0 < n := by exact_mod_cast hnr
    set m := ⌊(n : ℝ) * x⌋₊ with hmdef
    have hm1 : (m : ℝ) ≤ n * x := Nat.floor_le (by positivity)
    have hm2 : (n : ℝ) * x < m + 1 := Nat.lt_floor_add_one _
    have hmn : m + 1 ≤ n := by
      have : (m : ℝ) < n := by nlinarith
      exact_mod_cast this
    have lo : (m : ℝ) / n ≤ x := by rw [div_le_iff₀ hnr]; linarith
    have hi : x ≤ ((m + 1 : ℕ) : ℝ) / n := by rw [le_div_iff₀ hnr]; push_cast; linarith
    have glo := mono _ _ (by positivity) lo hx1.le
    have ghi := mono _ _ hx0 hi (by rw [div_le_one hnr]; exact_mod_cast hmn)
    rw [frac n hn0 m (by omega)] at glo
    rw [frac n hn0 (m + 1) hmn] at ghi
    push_cast at hi ghi
    have hb : |g x - x| ≤ 1 / n := by
      rw [abs_sub_le_iff]; constructor
      · have : ((m : ℝ) + 1) / n - m / n = 1 / n := by field_simp; ring
        linarith
      · have : ((m : ℝ) + 1) / n - m / n = 1 / n := by field_simp; ring
        linarith
    have : 1 / (n : ℝ) < |g x - x| := by rw [div_lt_iff₀ hnr]; rw [div_lt_iff₀ hd] at hn; linarith
    linarith
  have habs : G z = G |z| := by
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, heven]
  rw [habs, ← Real.sqrt_sq_eq_abs]
  exact key _ (sq_nonneg z) (by rw [sq_le_one_iff_abs_le_one]; exact hz)

/-- A detector whose row has polarization part `c` and path part `w`, on a photon of linear polarization `g`. -/
theorem path_amp {M : ℕ} (c g : ℂ) (w : Fin M → ℝ) :
    amp (Fin.append ![c.re, c.im] w) (Fin.append ![g.re, g.im] (fun _ : Fin M => (0 : ℝ))) = (conj c * g).re := by
  simp [amp, Fin.sum_univ_add, Fin.sum_univ_two, mul_re]

theorem amp_sq {c g : ℂ} (hg : ‖g‖ = 1) :
    (conj c * g).re ^ 2 = (‖c ^ 2‖ + (conj (c ^ 2) * g ^ 2).re) / 2 := by
  have hu : g.re ^ 2 + g.im ^ 2 = 1 := by
    have := normSq_of_norm hg; rw [normSq_apply] at this; nlinarith [this]
  rw [norm_pow, Complex.sq_norm, normSq_apply]
  simp only [pow_two, mul_re, mul_im, conj_re, conj_im]
  linear_combination ((c.re * c.re + c.im * c.im) / 2) * hu

/-- **A device reads as its list.** Whatever the row holds on the paths, detector `k` reads a function of the list
entry `c² = 2 t_k a_k` alone. -/
theorem path_reads_entry {G : ℝ → ℝ} (hG : PathTotal G) (heven : ∀ z, G (-z) = G z) (hpos : ∀ z, 0 ≤ G z)
    {M : ℕ} (c : ℂ) (w : Fin M → ℝ) {g : ℂ} (hc : ‖c‖ ≤ 1) (hg : ‖g‖ = 1) :
    G (amp (Fin.append ![c.re, c.im] w) (Fin.append ![g.re, g.im] (fun _ : Fin M => (0 : ℝ)))) =
      (‖c ^ 2‖ + (conj (c ^ 2) * g ^ 2).re) / 2 := by
  rw [path_amp, path_born hG heven hpos, amp_sq hg]
  calc |(conj c * g).re| ≤ ‖conj c * g‖ := Complex.abs_re_le_norm _
    _ = ‖c‖ := by rw [norm_mul, norm_conj, hg, mul_one]
    _ ≤ 1 := hc

/-- **Noncontextual, derived**: two detectors with the same list entry read alike, whatever devices they belong to and
whatever their rows hold on the paths. -/
theorem path_noncontextual {G : ℝ → ℝ} (hG : PathTotal G) (heven : ∀ z, G (-z) = G z) (hpos : ∀ z, 0 ≤ G z)
    {M M' : ℕ} {c c' : ℂ} (w : Fin M → ℝ) (w' : Fin M' → ℝ) {g : ℂ} (hc : ‖c‖ ≤ 1) (hc' : ‖c'‖ ≤ 1)
    (hg : ‖g‖ = 1) (h : c ^ 2 = c' ^ 2) :
    G (amp (Fin.append ![c.re, c.im] w) (Fin.append ![g.re, g.im] (fun _ : Fin M => (0 : ℝ)))) =
      G (amp (Fin.append ![c'.re, c'.im] w') (Fin.append ![g.re, g.im] (fun _ : Fin M' => (0 : ℝ)))) := by
  rw [path_reads_entry hG heven hpos c w hc hg, path_reads_entry hG heven hpos c' w' hc' hg, h]

/-- **The rotor reading, in paths**: with `t = |c|²/2` and `a = c²/|c|²`, the entry reads `t(1 + ⟨a p⟩₀)`, `p = g²`. -/
theorem path_rotor {c g : ℂ} (hc : c ≠ 0) :
    (‖c ^ 2‖ + (conj (c ^ 2) * g ^ 2).re) / 2 =
      normSq c / 2 * (1 + (gp (c ^ 2 / (normSq c : ℂ)) (g ^ 2)).re) := by
  have hn : normSq c ≠ 0 := by rwa [Ne, normSq_eq_zero]
  rw [norm_pow, Complex.sq_norm, gp, map_div₀, conj_ofReal,
    show conj (c ^ 2) / (normSq c : ℂ) * g ^ 2 = (conj (c ^ 2) * g ^ 2) / (normSq c : ℂ) by ring, div_ofReal_re]
  field_simp

/-- **A coin is a beam splitter.** Sending the photon to a device with amplitude `√q` multiplies the list entry, and
so every reading, by `q`. -/
theorem path_coin {q : ℝ} (hq : 0 ≤ q) (c g : ℂ) :
    (‖((Real.sqrt q : ℂ) * c) ^ 2‖ + (conj (((Real.sqrt q : ℂ) * c) ^ 2) * g ^ 2).re) / 2 =
      q * ((‖c ^ 2‖ + (conj (c ^ 2) * g ^ 2).re) / 2) := by
  have e : ((Real.sqrt q : ℂ) * c) ^ 2 = (q : ℂ) * c ^ 2 := by
    rw [mul_pow, ← ofReal_pow, Real.sq_sqrt hq]
  rw [e, norm_mul, norm_real, Real.norm_of_nonneg hq, map_mul, conj_ofReal, mul_assoc, re_ofReal_mul]
  ring

/-- **Rows exist exactly for balanced lists.** The polarization parts are orthonormal rows iff `Σ |c_k|² = 2` and
`Σ c_k² = 0`. -/
theorem frame_iff_balanced {n : ℕ} (c : Fin n → ℂ) :
    (∑ k, (c k).re ^ 2 = 1 ∧ ∑ k, (c k).im ^ 2 = 1 ∧ ∑ k, (c k).re * (c k).im = 0) ↔
      (∑ k, normSq (c k) = 2 ∧ ∑ k, c k ^ 2 = 0) := by
  have hn : ∑ k, normSq (c k) = ∑ k, (c k).re ^ 2 + ∑ k, (c k).im ^ 2 := by
    rw [← Finset.sum_add_distrib]; simp only [normSq_apply, pow_two]
  have hre : (∑ k, c k ^ 2).re = ∑ k, (c k).re ^ 2 - ∑ k, (c k).im ^ 2 := by
    rw [Complex.re_sum, ← Finset.sum_sub_distrib]; simp only [pow_two, mul_re]
  have him : (∑ k, c k ^ 2).im = 2 * ∑ k, (c k).re * (c k).im := by
    rw [Complex.im_sum, Finset.mul_sum]; simp only [pow_two, mul_im]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by rw [hn, h1, h2]; norm_num, Complex.ext ?_ ?_⟩
    · rw [hre, h1, h2, zero_re]; ring
    · rw [him, h3, zero_im]; ring
  · rintro ⟨h1, h2⟩
    have a := congrArg Complex.re h2
    have b := congrArg Complex.im h2
    rw [hre, zero_re] at a
    rw [him, zero_im] at b
    refine ⟨by linarith, by linarith, by linarith⟩

/-- The trine's polarization parts: `√(2/3)` times the half-angles `1, ω, ω²`. -/
noncomputable def trinePol (k : Fin 3) : ℂ := (Real.sqrt (2 / 3) : ℂ) * ![1, ω3, ω3 ^ 2] k

/-- The trine's rows: two polarization modes and one path. -/
noncomputable def trineRow (k : Fin 3) : Fin (2 + 1) → ℝ :=
  Fin.append ![(trinePol k).re, (trinePol k).im] ![Real.sqrt (1 / 3)]

theorem ω3_re : ω3.re = -1 / 2 := rfl
theorem ω3_im : ω3.im = Real.sqrt 3 / 2 := rfl

/-- **The trine is a device** with one extra path: its rows are orthonormal. -/
theorem trineRow_orthonormal (k l : Fin 3) :
    ∑ j, trineRow k j * trineRow l j = if k = l then 1 else 0 := by
  have hs : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
  have hr : Real.sqrt (1 / 3) * Real.sqrt (1 / 3) = 1 / 3 := Real.mul_self_sqrt (by norm_num)
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have row : ∑ j, trineRow k j * trineRow l j =
      2 / 3 * (conj (![1, ω3, ω3 ^ 2] k) * ![1, ω3, ω3 ^ 2] l).re + 1 / 3 := by
    rw [trineRow, trineRow, Fin.sum_univ_add]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.append_left, Fin.append_right, Matrix.cons_val_zero,
      Matrix.cons_val_one, trinePol, mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im]
    linear_combination ((![1, ω3, ω3 ^ 2] k).re * (![1, ω3, ω3 ^ 2] l).re +
      (![1, ω3, ω3 ^ 2] k).im * (![1, ω3, ω3 ^ 2] l).im) * hs + hr
  rw [row]
  fin_cases k <;> fin_cases l <;> simp [ω3_sq, ω3_re, ω3_im, mul_re, conj_re, conj_im] <;> nlinarith [h3]

/-- **The trine, read in paths**: each detector reads `⅓(1 + ⟨a_k p⟩₀)` with `a_k` the square of its half-angle. -/
theorem trine_path_reading {G : ℝ → ℝ} (hG : PathTotal G) (heven : ∀ z, G (-z) = G z) (hpos : ∀ z, 0 ≤ G z)
    (k : Fin 3) {g : ℂ} (hg : ‖g‖ = 1) :
    G (amp (trineRow k) (Fin.append ![g.re, g.im] (fun _ : Fin 1 => (0 : ℝ)))) =
      1 / 3 * (1 + (gp ((![1, ω3, ω3 ^ 2] k) ^ 2) (g ^ 2)).re) := by
  have hω : ‖ω3‖ = 1 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply norm_of_normSq
    rw [normSq_apply, ω3_re, ω3_im]; nlinarith [h3]
  have hh : ‖![1, ω3, ω3 ^ 2] k‖ = 1 := by fin_cases k <;> simp [hω]
  have hs : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hc : ‖trinePol k‖ ≤ 1 := by
    rw [trinePol, norm_mul, hh, mul_one, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.sqrt_le_one]; norm_num
  rw [trineRow, path_reads_entry hG heven hpos _ _ hc hg]
  have e : trinePol k ^ 2 = ((2 / 3 : ℝ) : ℂ) * (![1, ω3, ω3 ^ 2] k) ^ 2 := by
    rw [trinePol, mul_pow, ← ofReal_pow, hs]
  rw [e, norm_mul, norm_real, Real.norm_of_nonneg (by norm_num), norm_pow, hh, one_pow, map_mul, conj_ofReal,
    mul_assoc, re_ofReal_mul, gp]
  ring
/-! ### Two photons, each with paths

The pair on polarization and path. Each photon has two polarization modes and its own paths, and a detector at either
end has a row with polarization part `c` (or `d`) and anything on the paths. The pair is photon `g` at both ends plus
photon `i g` at both ends, over `√2` (`pairAmp`): on the polarization modes that is `(|HH⟩ + |VV⟩)/√2`, nothing on the
paths.

* **An amplitude is the scalar part of a record** (`amp_row`): a detector receives `⟨c̄ g⟩₀`, the agreement part of
  the half-angle relation between its row and the photon.
* **The pair's amplitude is the scalar part of the compared records**, `⟨(c̄ g)(ḡ d)⟩₀/√2` (`pair_records`), so the
  middle drops out with paths as on the plane: it is `⟨c̄ d⟩₀/√2` (`pair_middle`), whichever photon names the pair
  (`pair_indep`), and nothing on either end's paths reaches it.
* **The rule is forced** (`pair_born`): the two photons' modes together are modes, so a coincidence reading `G` of its
  joint amplitude, total on every state, reads its square.
* **It is the plane's meeting**: in list entries `t s (1 + ⟨a b⟩₀)` (`pair_sq`, `pair_rotor`), against a polarizer
  `t ⟨R⟩₀²` (`pair_meet`, which is `meet_quantum`'s left side), Alice's list is her own whatever Bob's device
  (`pair_marginal`, no signalling) and the pair adds to `1` (`pair_total`). Each end reads its list entry alone, so
  both ends are noncontextual at once. -/

/-- A photon of linear polarization `g` (the half-angle) on the two polarization modes, nothing on `M` paths. -/
noncomputable def photon (M : ℕ) (g : ℂ) : Fin (2 + M) → ℝ := Fin.append ![g.re, g.im] (fun _ => 0)

/-- A detector's row: polarization part `c`, anything `w` on the paths. -/
noncomputable def row {M : ℕ} (c : ℂ) (w : Fin M → ℝ) : Fin (2 + M) → ℝ := Fin.append ![c.re, c.im] w

/-- A detector's amplitude is the scalar part of its record: the half-angle relation `c̄ g`. -/
theorem amp_row {M : ℕ} (c : ℂ) (w : Fin M → ℝ) (g : ℂ) : amp (row c w) (photon M g) = (gp c g).re :=
  path_amp c g w

/-- **The pair, each photon with paths**: photon `g` at both ends, and the photon `i g` across it, over `√2`. The
amplitude at Alice's detector `u` and Bob's detector `v` together. -/
noncomputable def pairAmp {M M' : ℕ} (u : Fin (2 + M) → ℝ) (v : Fin (2 + M') → ℝ) (g : ℂ) : ℝ :=
  (amp u (photon M g) * amp v (photon M' g) + amp u (photon M (I * g)) * amp v (photon M' (I * g))) / √2

/-- **The pair's amplitude is the scalar part of the compared records**, `(c̄ g)(ḡ d)`, whatever the paths. -/
theorem pair_records {M M' : ℕ} (c d : ℂ) (w : Fin M → ℝ) (w' : Fin M' → ℝ) (g : ℂ) :
    pairAmp (row c w) (row d w') g = (alice c g * bob g d).re / √2 := by
  rw [pairAmp, amp_row, amp_row, amp_row, amp_row]
  simp only [gp, alice, bob, mul_re, mul_im, conj_re, conj_im, I_re, I_im]
  ring

/-- **The middle drops out with paths**: for a unit photon the pair's amplitude is `⟨c̄ d⟩₀/√2`, the relation between
the two detectors' polarization parts. Neither the photon nor anything on the paths is left. -/
theorem pair_middle {M M' : ℕ} (c d : ℂ) (w : Fin M → ℝ) (w' : Fin M' → ℝ) {g : ℂ} (hg : ‖g‖ = 1) :
    pairAmp (row c w) (row d w') g = (gp c d).re / √2 := by
  rw [pair_records, compare hg]

/-- The pair does not depend on which photon names it. -/
theorem pair_indep {M M' : ℕ} (c d : ℂ) (w : Fin M → ℝ) (w' : Fin M' → ℝ) {g g' : ℂ} (hg : ‖g‖ = 1)
    (hg' : ‖g'‖ = 1) : pairAmp (row c w) (row d w') g = pairAmp (row c w) (row d w') g' := by
  rw [pair_middle c d w w' hg, pair_middle c d w w' hg']

/-- The square of the pair's amplitude, in list entries: `(|c²||d²| + ⟨conj(c²) d²⟩₀)/4`. -/
theorem pair_sq (c d : ℂ) :
    ((gp c d).re / √2) ^ 2 = (‖c ^ 2‖ * ‖d ^ 2‖ + (conj (c ^ 2) * d ^ 2).re) / 4 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [norm_pow, norm_pow, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply, div_pow, h2]
  simp only [gp, pow_two, mul_re, mul_im, conj_re, conj_im]
  ring

/-- **The pair's rule is forced**: the two photons' modes together are modes, so a coincidence that reads `G` of
its joint amplitude, total on every state, reads its square. -/
theorem pair_born {G : ℝ → ℝ} (hG : PathTotal G) (heven : ∀ z, G (-z) = G z) (hpos : ∀ z, 0 ≤ G z)
    {M M' : ℕ} {c d : ℂ} (w : Fin M → ℝ) (w' : Fin M' → ℝ) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) {g : ℂ}
    (hg : ‖g‖ = 1) :
    G (pairAmp (row c w) (row d w') g) = (‖c ^ 2‖ * ‖d ^ 2‖ + (conj (c ^ 2) * d ^ 2).re) / 4 := by
  rw [pair_middle c d w w' hg, path_born hG heven hpos, pair_sq]
  have h1 : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have hr : |(gp c d).re| ≤ 1 := by
    calc |(gp c d).re| ≤ ‖gp c d‖ := Complex.abs_re_le_norm _
      _ = ‖c‖ * ‖d‖ := by rw [gp, norm_mul, norm_conj]
      _ ≤ 1 := by nlinarith [norm_nonneg c, norm_nonneg d]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < √2), div_le_one (by positivity)]
  linarith

/-- **The rotor reading at both ends**: with `t = |c|²/2`, `a = c²/|c|²` at Alice and `s`, `b` likewise at Bob, the
pair reads `t s (1 + ⟨a b⟩₀)`. -/
theorem pair_rotor {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) :
    (‖c ^ 2‖ * ‖d ^ 2‖ + (conj (c ^ 2) * d ^ 2).re) / 4 =
      normSq c / 2 * (normSq d / 2) *
        (1 + (gp (c ^ 2 / (normSq c : ℂ)) (d ^ 2 / (normSq d : ℂ))).re) := by
  have hn : normSq c ≠ 0 := by rwa [Ne, normSq_eq_zero]
  have hn' : normSq d ≠ 0 := by rwa [Ne, normSq_eq_zero]
  rw [norm_pow, norm_pow, Complex.sq_norm, Complex.sq_norm, gp, map_div₀, conj_ofReal,
    show conj (c ^ 2) / (normSq c : ℂ) * (d ^ 2 / (normSq d : ℂ)) =
      (conj (c ^ 2) * d ^ 2) / ((normSq c * normSq d : ℝ) : ℂ) by push_cast; ring, div_ofReal_re]
  field_simp
  ring

/-- **Against a polarizer at Bob it is the plane's meeting**: an entry `c² = 2 t a` at Alice and a polarizer outcome
`d` (`|d| = 1`) at Bob read `t · ⟨R⟩₀²` of the relation `a d²`, which is `meet_quantum`'s left side. -/
theorem pair_meet {c d a : ℂ} {t : ℝ} (ht : 0 ≤ t) (ha : ‖a‖ = 1) (hc : c ^ 2 = (2 * t : ℝ) * a)
    (hd : ‖d‖ = 1) :
    (‖c ^ 2‖ * ‖d ^ 2‖ + (conj (c ^ 2) * d ^ 2).re) / 4 = t * pSame (gp a (d ^ 2)) := by
  have hd2 : ‖d ^ 2‖ = 1 := by rw [norm_pow, hd, one_pow]
  rw [pSame_eq (normSq_gp ha hd2), hc, hd2, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), ha,
    map_mul, conj_ofReal]
  simp only [mul_assoc ((2 * t : ℝ) : ℂ), re_ofReal_mul, gp]
  ring

/-- **No signalling with paths**: over any device at Bob, Alice's detector reads its own weight `|c|²/2`, the weight
it has on a photon alone, whatever Bob's paths. -/
theorem pair_marginal {n : ℕ} (c : ℂ) (d : Fin n → ℂ) (h1 : ∑ l, normSq (d l) = 2) (h2 : ∑ l, d l ^ 2 = 0) :
    ∑ l, (‖c ^ 2‖ * ‖d l ^ 2‖ + (conj (c ^ 2) * d l ^ 2).re) / 4 = normSq c / 2 := by
  have e : ∑ l, (conj (c ^ 2) * d l ^ 2).re = 0 := by
    rw [← Complex.re_sum, ← Finset.mul_sum, h2, mul_zero, zero_re]
  simp only [norm_pow, Complex.sq_norm] at *
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, h1, e]
  ring

/-- **The pair adds to `1`** over any two devices. -/
theorem pair_total {n m : ℕ} (c : Fin n → ℂ) (d : Fin m → ℂ) (hc : ∑ k, normSq (c k) = 2)
    (h1 : ∑ l, normSq (d l) = 2) (h2 : ∑ l, d l ^ 2 = 0) :
    ∑ k, ∑ l, (‖c k ^ 2‖ * ‖d l ^ 2‖ + (conj (c k ^ 2) * d l ^ 2).re) / 4 = 1 := by
  simp only [pair_marginal _ d h1 h2, ← Finset.sum_div, hc]; norm_num

/-! ### Two photons at a beam splitter

Two photons enter a beam splitter from opposite ports, `a` with polarization `g` and `b` with `h`. The splitter is
real and orthogonal: transmission `τ`, reflection `ρ`, `τ² + ρ² = 1`, outputs `c = τ a + ρ b` and `d = ρ a − τ b`.
A coincidence leaves one record at `c` with polarization `p` and one at `d` with `q`. Two histories leave those
records: the photon from `a` at `c` and the one from `b` at `d`, amplitude `τ g_p · (−τ) h_q`, or the other way
round, `ρ h_p · ρ g_q`. Records carry no label, as for one device's entries (`labelBlind_of_records`), so the
meeting cannot tell the histories apart, and a detector reads the whole amplitude that reaches it, as with paths: the
two add, with a swap sign `s`, `s² = 1`. The reading does not fix `s`; photons take `s = 1`, and `s = −1` is the
other sign the swap allows.

* **The coincidence** is `τ⁴ + ρ⁴ − 2 s τ² ρ² ⟨ḡ h⟩₀²` (`hom_coinc`): the cross term is the scalar part of the two
  photons' own relation, squared. With labels the histories add as chances and give `τ⁴ + ρ⁴` whatever the
  polarizations (`hom_labelled`); crossed polarizations leave distinct records and give the same (`hom_crossed`).
* **Both at one output** is `x² y² (1 + s ⟨ḡ h⟩₀²)` (`hom_bunch`), and coincidences and bunchings add to `1` for
  either sign (`hom_total`).
* **Hong–Ou–Mandel**: at a balanced splitter photons part with chance `½(1 − ⟨R⟩₀²)` of the relation between their
  polarizations (`hom_balanced`), half the complement of Malus's law between the two photons, and identical photons
  never part (`hom_dip`). -/

/-- A polarization as two real components. -/
def pv (g : ℂ) : Fin 2 → ℝ := ![g.re, g.im]

/-- The coincidence amplitude at `(c, p)` and `(d, q)`: the two histories added with swap sign `s`. -/
def homAmp (τ ρ s : ℝ) (g h : ℂ) (p q : Fin 2) : ℝ :=
  -(τ ^ 2) * (pv g p * pv h q) + s * ρ ^ 2 * (pv h p * pv g q)

/-- The chance of a coincidence, one photon at each output, summed over polarizations. -/
def homCoinc (τ ρ s : ℝ) (g h : ℂ) : ℝ := ∑ p, ∑ q, homAmp τ ρ s g h p q ^ 2

/-- With labels, histories are told apart and their chances add instead. -/
def homLabelled (τ ρ : ℝ) (g h : ℂ) : ℝ := ∑ p, ∑ q, ((τ ^ 2 * (pv g p * pv h q)) ^ 2 + (ρ ^ 2 * (pv h p * pv g q)) ^ 2)

/-- Both photons at one output: `x y` are the two amplitudes into it (`τ, ρ` at `c`, `ρ, −τ` at `d`). Each unordered
pair of records is counted once; a repeated record has both histories in one term. -/
noncomputable def homBunch (x y s : ℝ) (g h : ℂ) : ℝ := (1 / 2) * ∑ p, ∑ q, (x * y * (pv g p * pv h q + s * pv g q * pv h p)) ^ 2

theorem unit_re_im {g : ℂ} (hg : ‖g‖ = 1) : g.re ^ 2 + g.im ^ 2 = 1 := by
  have := normSq_of_norm hg; rw [normSq_apply] at this; nlinarith [this]

/-- **The coincidence**: `τ⁴ + ρ⁴ − 2 s τ² ρ² ⟨ḡ h⟩₀²`, the cross term the scalar part of the photons' own relation,
squared. -/
theorem hom_coinc {τ ρ s : ℝ} (hs : s ^ 2 = 1) {g h : ℂ} (hg : ‖g‖ = 1) (hh : ‖h‖ = 1) :
    homCoinc τ ρ s g h = τ ^ 4 + ρ ^ 4 - 2 * s * τ ^ 2 * ρ ^ 2 * (gp g h).re ^ 2 := by
  have ug := unit_re_im hg
  have uh := unit_re_im hh
  simp only [homCoinc, homAmp, pv, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    gp, mul_re, conj_re, conj_im]
  linear_combination (τ ^ 4 + ρ ^ 4 * s ^ 2) * (h.re ^ 2 + h.im ^ 2) * ug + (τ ^ 4 + ρ ^ 4 * s ^ 2) * uh + ρ ^ 4 * hs

/-- **With labels the photons pass independently**: `τ⁴ + ρ⁴`, whatever their polarizations. -/
theorem hom_labelled {τ ρ : ℝ} {g h : ℂ} (hg : ‖g‖ = 1) (hh : ‖h‖ = 1) :
    homLabelled τ ρ g h = τ ^ 4 + ρ ^ 4 := by
  have ug := unit_re_im hg
  have uh := unit_re_im hh
  simp only [homLabelled, pv, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (τ ^ 4 + ρ ^ 4) * (h.re ^ 2 + h.im ^ 2) * ug + (τ ^ 4 + ρ ^ 4) * uh

/-- **Both at one output**: `x² y² (1 + s ⟨ḡ h⟩₀²)`. -/
theorem hom_bunch {x y s : ℝ} (hs : s ^ 2 = 1) {g h : ℂ} (hg : ‖g‖ = 1) (hh : ‖h‖ = 1) :
    homBunch x y s g h = x ^ 2 * y ^ 2 * (1 + s * (gp g h).re ^ 2) := by
  have ug := unit_re_im hg
  have uh := unit_re_im hh
  simp only [homBunch, pv, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, gp, mul_re, conj_re,
    conj_im]
  linear_combination (1 / 2 * x ^ 2 * y ^ 2 * (1 + s ^ 2) * (h.re ^ 2 + h.im ^ 2)) * ug +
    (1 / 2 * x ^ 2 * y ^ 2 * (1 + s ^ 2)) * uh + (1 / 2 * x ^ 2 * y ^ 2) * hs

/-- **The records add to `1`**: coincidences and both bunchings, for either swap sign. -/
theorem hom_total {τ ρ s : ℝ} (hτρ : τ ^ 2 + ρ ^ 2 = 1) (hs : s ^ 2 = 1) {g h : ℂ} (hg : ‖g‖ = 1)
    (hh : ‖h‖ = 1) :
    homCoinc τ ρ s g h + homBunch τ ρ s g h + homBunch ρ (-τ) s g h = 1 := by
  rw [hom_coinc hs hg hh, hom_bunch hs hg hh, hom_bunch hs hg hh]
  linear_combination (τ ^ 2 + ρ ^ 2 + 1) * hτρ

/-- **Hong–Ou–Mandel**: at a balanced splitter, photons (`s = 1`) meet in coincidence with chance
`½(1 − ⟨R⟩₀²)` of the relation between their polarizations, `ḡ² h²`: half Malus's law's complement. -/
theorem hom_balanced {τ ρ : ℝ} (hτ : τ ^ 2 = 1 / 2) (hρ : ρ ^ 2 = 1 / 2) {g h : ℂ} (hg : ‖g‖ = 1)
    (hh : ‖h‖ = 1) :
    homCoinc τ ρ 1 g h = (1 - pSame (gp (g ^ 2) (h ^ 2))) / 2 := by
  have g2 : ‖g ^ 2‖ = 1 := by rw [norm_pow, hg, one_pow]
  have h2 : ‖h ^ 2‖ = 1 := by rw [norm_pow, hh, one_pow]
  rw [hom_coinc (by norm_num) hg hh, pSame_eq (normSq_gp g2 h2),
    show τ ^ 4 = (τ ^ 2) ^ 2 by ring, show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, hτ, hρ]
  have ug := unit_re_im hg
  have uh := unit_re_im hh
  simp only [gp, pow_two, mul_re, mul_im, conj_re, conj_im]
  linear_combination (-(1 / 4) * (h.re * h.re + h.im * h.im)) * ug - (1 / 4) * uh

/-- **Identical photons never part**: same polarization at a balanced splitter, no coincidence at all. -/
theorem hom_dip {τ ρ : ℝ} (hτ : τ ^ 2 = 1 / 2) (hρ : ρ ^ 2 = 1 / 2) {g : ℂ} (hg : ‖g‖ = 1) :
    homCoinc τ ρ 1 g g = 0 := by
  rw [hom_coinc (by norm_num) hg hg, gp_self, normSq_of_norm hg, ofReal_one, one_re,
    show τ ^ 4 = (τ ^ 2) ^ 2 by ring, show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, hτ, hρ]
  norm_num

/-- **Crossed polarizations are told apart**: the photons pass as if labelled. -/
theorem hom_crossed {τ ρ s : ℝ} (hs : s ^ 2 = 1) {g h : ℂ} (hg : ‖g‖ = 1) (hh : ‖h‖ = 1)
    (hx : (gp g h).re = 0) : homCoinc τ ρ s g h = homLabelled τ ρ g h := by
  rw [hom_coinc hs hg hh, hom_labelled hg hh, hx]; ring

/-! ### The delayed-choice eraser

The signal photon takes path `A` or `B` and the idler is left on `a` or `b` to match:
`(|A a⟩ + |B b⟩)/√2`, the Bell pair on paths. The signal ends at a balanced splitter with phase `e` between its
paths, and its record there is fixed when it lands. The idler is read later, on any device: on `a` and `b`, which
names the signal's path, or on `(a ± b)/√2`, which does not. A phase needs complex amplitudes, so rows here are
complex, and the rule is the square of the amplitude's size, derived from the path rule below (`eraser_born`).

* **It is the Bell pair on paths** (`eraser_pair`): with real rows the joint amplitude is `⟨c̄ d⟩₀/√2`, the relation
  between the two rows, so the middle drops out as for polarization.
* **The signal alone shows no fringe** (`eraser_signal`): over the idler's two outcomes, whatever device it meets,
  the signal reads half its weight, the same at every phase.
* **Sorted by the idler's records** the signal reads `(|α|² + |β|² + 2 s ⟨e ᾱ β⟩₀)/4` (`eraser_sorted`), a fringe of
  visibility `2|α||β|`. Sorted by which path it is flat, `¼` at every phase (`eraser_which_path`); sorted by
  `(a ± b)/√2` it is a fringe and its complement, `(1 ± s ⟨e⟩₀)/4`, which add back to the flat `½`
  (`eraser_fringe`).

No time order enters: every chance is a function of the two rows. The fringe is not in the signal's records but in
their comparison with the idler's, and what the idler is read on chooses which comparison is made. -/

/-- **The eraser's pair**: signal on path `A` with the idler on `a`, or `B` with `b`, over `√2`. The joint amplitude
at a signal detector with row `u` and an idler detector with row `v`, each over its two modes. -/
noncomputable def eraserAmp (u v : Fin 2 → ℂ) : ℂ := (conj (u 0) * conj (v 0) + conj (u 1) * conj (v 1)) / √2

/-- The chance of that pair of records. -/
noncomputable def eraserP (u v : Fin 2 → ℂ) : ℝ := normSq (eraserAmp u v)

/-- The signal's last splitter, balanced, with phase `e` between the paths; `s = ±1` names the output. -/
noncomputable def screen (e : ℂ) (s : ℝ) : Fin 2 → ℂ := ![1 / √2, s * e / √2]

/-- **It is the Bell pair on paths**: with real rows the joint amplitude is `⟨c̄ d⟩₀/√2`, the relation between the
two rows, as for polarization (`pair_middle`). -/
theorem eraser_pair (c d : ℂ) :
    eraserAmp ![(c.re : ℂ), c.im] ![(d.re : ℂ), d.im] = (((gp c d).re / √2 : ℝ) : ℂ) := by
  simp only [eraserAmp, gp, Matrix.cons_val_zero, Matrix.cons_val_one, conj_ofReal, mul_re,
    conj_re, conj_im]
  push_cast; ring

/-- **The signal alone shows no fringe**, whatever device the idler meets: over the idler's two outcomes, rows
`(α, β)` and `(−β̄, ᾱ)`, the signal detector reads half its weight. -/
theorem eraser_signal (u : Fin 2 → ℂ) (α β : ℂ) :
    eraserP u ![α, β] + eraserP u ![-conj β, conj α] =
      (normSq (u 0) + normSq (u 1)) / 2 * (normSq α + normSq β) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [eraserP, eraserAmp, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg,
    conj_conj]
  rw [normSq_div, normSq_div, normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [normSq_apply, mul_re, mul_im, add_re, add_im, neg_re, neg_im, conj_re, conj_im]
  ring

/-- **Sorted by the idler**: the signal at output `s` with phase `e`, against an idler result with row `(α, β)`,
reads `(|α|² + |β|² + 2 s ⟨e ᾱ β⟩₀)/4`. -/
theorem eraser_sorted {e : ℂ} (he : ‖e‖ = 1) {s : ℝ} (hs : s ^ 2 = 1) (α β : ℂ) :
    eraserP (screen e s) ![α, β] = (normSq α + normSq β + 2 * s * (e * conj α * β).re) / 4 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ue := normSq_of_norm he
  rw [normSq_apply] at ue
  have hA : eraserAmp (screen e s) ![α, β] = (conj α + s * conj e * conj β) / 2 := by
    simp only [eraserAmp, screen, Matrix.cons_val_zero, Matrix.cons_val_one, map_div₀,
      map_mul, conj_ofReal, map_one]
    have this2 : (√2 : ℂ) ^ 2 = 2 := by rw [← ofReal_pow, h2]; norm_num
    field_simp
    linear_combination (-1) * (conj α + s * conj e * conj β) * this2
  rw [eraserP, hA]
  simp only [normSq_apply, div_re, div_im, add_re, add_im, mul_re, mul_im, conj_re, conj_im, ofReal_re,
    ofReal_im]
  norm_num
  linear_combination (1 / 4 * (β.re ^ 2 + β.im ^ 2)) * ue + (1 / 4 * (β.re ^ 2 + β.im ^ 2) * (e.re ^ 2 + e.im ^ 2)) * hs

/-- **Which path**: an idler read on `a` or `b` leaves the signal flat, `¼` at every phase. -/
theorem eraser_which_path {e : ℂ} (he : ‖e‖ = 1) {s : ℝ} (hs : s ^ 2 = 1) {α : ℂ} (hα : ‖α‖ = 1) :
    eraserP (screen e s) ![α, 0] = 1 / 4 ∧ eraserP (screen e s) ![0, α] = 1 / 4 := by
  have ua := normSq_of_norm hα
  constructor
  · rw [eraser_sorted he hs, ua]; simp
  · rw [eraser_sorted he hs, ua]; simp

/-- **Erased**: an idler read on `(a ± b)/√2` sorts the signal into a fringe and its complement,
`(1 ± s ⟨e⟩₀)/4`, which add back to the flat `½`. -/
theorem eraser_fringe {e : ℂ} (he : ‖e‖ = 1) {s : ℝ} (hs : s ^ 2 = 1) (t : ℝ) (ht : t ^ 2 = 1) :
    eraserP (screen e s) ![((1 / √2 : ℝ) : ℂ), ((t / √2 : ℝ) : ℂ)] = (1 + s * t * e.re) / 4 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have q : ∀ x y : ℝ, x / √2 * (y / √2) = x * y / 2 := by
    intro x y; rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
  rw [eraser_sorted he hs, normSq_ofReal, normSq_ofReal, conj_ofReal]
  simp only [mul_assoc, ← ofReal_mul, re_mul_ofReal, q]
  linear_combination (1 / 8) * ht
/-! ### The complex rule

The eraser's rows are complex, because a phase between paths is. Its rule need not be taken. Only relative phase
exists: turning the whole state by a phase `u`, `‖u‖ = 1`, turns every amplitude by `u`, so a reading of one amplitude
is unchanged by any phase. The sign gauge of real amplitudes is the phase `−1`.

* **The complex rule is the real one** (`complex_born`): a rule for complex amplitudes that is total on real states,
  nonnegative and blind to phase is `|z|²`. A phase takes any amplitude to its size, which is real, and there the path
  rule is already forced (`path_born`). No totality on complex states is assumed; `|z|²` has it.
* **The eraser's rule, derived** (`eraser_born`): the joint amplitude of unit rows is at most `1` (`eraserAmp_le`), so
  such a reading of it is `eraserP`. -/

/-- **The complex rule from the real one and the phase gauge.** If a rule for complex amplitudes is the path rule on
real ones (total on every real state), nonnegative, and unchanged by any phase, it is `|z|²`. No totality on complex
states is assumed. -/
theorem complex_born {G : ℂ → ℝ} (hT : PathTotal (fun x : ℝ => G x)) (hph : ∀ (u z : ℂ), ‖u‖ = 1 → G (u * z) = G z)
    (hpos : ∀ z, 0 ≤ G z) {z : ℂ} (hz : ‖z‖ ≤ 1) : G z = normSq z := by
  set g : ℝ → ℝ := fun x => G (x : ℂ) with hg
  have heven : ∀ x, g (-x) = g x := by
    intro x
    have := hph (-1) (x : ℂ) (by simp)
    simpa [hg] using this
  have hreal : G z = g ‖z‖ := by
    rcases eq_or_ne z 0 with h | h
    · simp [h, hg]
    · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
      have hu : ‖z / (‖z‖ : ℂ)‖ = 1 := by
        rw [norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h)]
      have e : z = z / (‖z‖ : ℂ) * (‖z‖ : ℂ) := by field_simp
      conv_lhs => rw [e]
      rw [hph _ _ hu]
  rw [hreal, path_born hT heven (fun x => hpos _) (by rw [abs_of_nonneg (norm_nonneg _)]; exact hz),
    Complex.sq_norm]

/-- The eraser's amplitude is at most `1` for unit rows. -/
theorem eraserAmp_le {u v : Fin 2 → ℂ} (hu : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1) (hv : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 1) :
    ‖eraserAmp u v‖ ≤ 1 := by
  have h1 : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have tri : ‖conj (u 0) * conj (v 0) + conj (u 1) * conj (v 1)‖ ≤ ‖u 0‖ * ‖v 0‖ + ‖u 1‖ * ‖v 1‖ := by
    calc _ ≤ ‖conj (u 0) * conj (v 0)‖ + ‖conj (u 1) * conj (v 1)‖ := norm_add_le _ _
      _ = _ := by simp only [norm_mul, norm_conj]
  have cs : ‖u 0‖ * ‖v 0‖ + ‖u 1‖ * ‖v 1‖ ≤ 1 := by
    nlinarith [sq_nonneg (‖u 0‖ * ‖v 1‖ - ‖u 1‖ * ‖v 0‖), sq_nonneg (‖u 0‖ * ‖v 0‖ + ‖u 1‖ * ‖v 1‖ - 1),
      norm_nonneg (u 0), norm_nonneg (u 1), norm_nonneg (v 0), norm_nonneg (v 1)]
  rw [eraserAmp, norm_div, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_le_one (by positivity)]
  linarith

/-- **The eraser's rule, derived**: a total, nonnegative, phase-blind reading of the joint amplitude is `eraserP`. -/
theorem eraser_born {G : ℂ → ℝ} (hT : PathTotal (fun x : ℝ => G x)) (hph : ∀ (u z : ℂ), ‖u‖ = 1 → G (u * z) = G z)
    (hpos : ∀ z, 0 ≤ G z) {u v : Fin 2 → ℂ} (hu : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1)
    (hv : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 1) : G (eraserAmp u v) = eraserP u v :=
  complex_born hT hph hpos (eraserAmp_le hu hv)

/-! ### Phase as real modes

The complex rule above takes a phase between paths to be a complex number. It need not be: give each path two real
modes, as the photon has two polarization modes, and a complex amplitude is the pair of real amplitudes on them. The
phase `e` then turns each path's pair by its angle, a rotation of that path's plane, with `i` the quarter turn
`e₁₂` (`gp_e12`): what a polarization rotator does to the polarization modes.

* **A complex amplitude is two real ones** (`amp_two_modes`): `⟨u, ψ⟩` has real part the real amplitude of row `u`
  and imaginary part that of row `i u`, the same row turned a quarter in each path's plane.
* **Complex devices are real devices** (`orthogonal_two_modes`, `rinner_self_two_modes`): complex rows are orthonormal
  exactly when their real rows `u`, `i u` are, so every complex device is a device of the real path model.
* **A detector on a path reads both its modes** (`two_modes_born`): it clicks for either of the path's two modes,
  whose clicks exclude each other, so by the real path rule it reads `G(Re z) + G(Im z) = |z|²`.
* **Phase-blindness is derived** (`two_modes_phase`): a phase turns the pair, and what the detector reads is the
  pair's length. The eraser's chances follow from the real rule alone (`eraser_two_modes`). -/

/-- The real inner product of two rows, each path's amplitude read as its two real modes. -/
def rinner {n : ℕ} (u v : Fin n → ℂ) : ℝ := ∑ j, ((u j).re * (v j).re + (u j).im * (v j).im)

/-- **A complex amplitude is two real ones**: `⟨u, ψ⟩` has real part the real amplitude of row `u` and imaginary part
that of row `i u`, the same row turned a quarter in each path's plane. -/
theorem amp_two_modes {n : ℕ} (u ψ : Fin n → ℂ) :
    ∑ j, conj (u j) * ψ j = ⟨rinner u ψ, rinner (fun j => I * u j) ψ⟩ := by
  apply Complex.ext
  · simp only [rinner, re_sum, mul_re, conj_re, conj_im]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  · simp only [rinner, im_sum, mul_re, mul_im, conj_re, conj_im, I_re, I_im]
    exact Finset.sum_congr rfl (fun j _ => by ring)

/-- **Complex devices are real devices**: two complex rows are orthogonal exactly when each real row of the one is
orthogonal to both real rows of the other, `v` and `i v`. -/
theorem orthogonal_two_modes {n : ℕ} (u v : Fin n → ℂ) :
    ∑ j, conj (u j) * v j = 0 ↔ rinner u v = 0 ∧ rinner (fun j => I * u j) v = 0 := by
  rw [amp_two_modes, Complex.ext_iff]
  simp

/-- A row's two real rows have the same length, its complex length, and are orthogonal to each other. -/
theorem rinner_self_two_modes {n : ℕ} (u : Fin n → ℂ) :
    rinner u u = ∑ j, normSq (u j) ∧ rinner (fun j => I * u j) (fun j => I * u j) = ∑ j, normSq (u j) ∧
      rinner u (fun j => I * u j) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [rinner, normSq_apply]
  · simp only [rinner, normSq_apply, mul_re, mul_im, I_re, I_im]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  · simp only [rinner, mul_re, mul_im, I_re, I_im]
    exact Finset.sum_eq_zero (fun j _ => by ring)

/-- **A detector on a path reads both its modes**: by the real path rule, `G(Re z) + G(Im z) = |z|²`. -/
theorem two_modes_born {G : ℝ → ℝ} (hG : PathTotal G) (heven : ∀ x, G (-x) = G x) (hpos : ∀ x, 0 ≤ G x)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : G z.re + G z.im = normSq z := by
  rw [path_born hG heven hpos (le_trans (abs_re_le_norm z) hz),
    path_born hG heven hpos (le_trans (abs_im_le_norm z) hz), normSq_apply]
  ring

/-- **Phase-blindness, derived**: turning a path's modes by a phase leaves what its detector reads. -/
theorem two_modes_phase {G : ℝ → ℝ} (hG : PathTotal G) (heven : ∀ x, G (-x) = G x) (hpos : ∀ x, 0 ≤ G x)
    {e z : ℂ} (he : ‖e‖ = 1) (hz : ‖z‖ ≤ 1) : G (e * z).re + G (e * z).im = G z.re + G z.im := by
  have hez : ‖e * z‖ ≤ 1 := by rw [norm_mul, he, one_mul]; exact hz
  rw [two_modes_born hG heven hpos hez, two_modes_born hG heven hpos hz, map_mul, normSq_of_norm he, one_mul]

/-- **The eraser on real modes**: its detectors read both modes of their paths by the real rule, which gives
`eraserP`, with no complex rule taken. -/
theorem eraser_two_modes {G : ℝ → ℝ} (hG : PathTotal G) (heven : ∀ x, G (-x) = G x) (hpos : ∀ x, 0 ≤ G x)
    {u v : Fin 2 → ℂ} (hu : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1) (hv : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 1) :
    G (eraserAmp u v).re + G (eraserAmp u v).im = eraserP u v :=
  two_modes_born hG heven hpos (eraserAmp_le hu hv)

end Plane

/-! ## Three records: GHZ

The same cancellation with three detectors. The source emits three photons whose product is `1`, `(p, q, (p q)⁻¹)`,
drawn from a finite group of rotations `e : G →* ℂ`; each detector's record is its setting rotor times its own
photon, and comparing the three multiplies them.

* **The middle drops out** of the three records, leaving the product of the settings (`ghz_compare`).
* **Each record alone, and each pair, averages to zero** whenever the source group sums to zero (`ghz_single_zero`,
  `ghz_pair_ab_zero`, `ghz_pair_ac_zero`): only the three together carry a relation.
* The comparison reads "product `+1`" with probability `(1 + cos(φ_a + φ_b + φ_c))/2` (`ghz_prob`), the angles adding.
  This is the quantum value for `(|000⟩ + |111⟩)/√2` with settings in the `xy` plane (`ghz_quantum`).
* **Mermin's settings**: the relational model gives each product with certainty, `+1` for `XXX` and `−1` for `XYY`,
  `YXY`, `YYX` (`ghz_mermin`), while **no assignment of local `±1` values** gives all four (`mermin_local`).
-/

section GHZ

open Complex
open scoped Real

variable {G : Type*} [CommGroup G] (e : G →* ℂ)

/-- **The middle drops out of three records.** -/
theorem ghz_compare (a b c : ℂ) (p q : G) : (a * e p) * (b * e q) * (c * e (p * q)⁻¹) = a * b * c := by
  have h : e p * e q * e (p * q)⁻¹ = 1 := by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one]
  linear_combination (a * b * c) * h

/-- Each record alone averages to zero. -/
theorem ghz_single_zero [Fintype G] (hsum : ∑ g, e g = 0) (a : ℂ) : ∑ p : G, ∑ _q : G, a * e p = 0 := by
  rw [← Finset.sum_comm]; simp [← Finset.mul_sum, hsum]

/-- The first two records together average to zero. -/
theorem ghz_pair_ab_zero [Fintype G] (hsum : ∑ g, e g = 0) (a b : ℂ) : ∑ p : G, ∑ q : G, (a * e p) * (b * e q) = 0 := by
  have : ∀ p : G, ∑ q : G, (a * e p) * (b * e q) = (a * e p) * b * ∑ q, e q := fun p => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
  simp [this, hsum]

/-- The first and the third together average to zero (and by symmetry the second and third). -/
theorem ghz_pair_ac_zero [Fintype G] (hsum : ∑ g, e g = 0) (a c : ℂ) :
    ∑ p : G, ∑ q : G, (a * e p) * (c * e (p * q)⁻¹) = 0 := by
  have hq : ∀ p : G, ∑ q : G, e (p * q)⁻¹ = 0 := fun p => by
    rw [← hsum]; exact Equiv.sum_comp ((Equiv.mulLeft p).trans (Equiv.inv G)) (fun g => e g)
  have : ∀ p : G, ∑ q : G, (a * e p) * (c * e (p * q)⁻¹) = (a * e p) * c * ∑ q, e (p * q)⁻¹ := fun p => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
  rw [Finset.sum_congr rfl fun p _ => this p]
  simp only [hq, mul_zero, Finset.sum_const_zero]

/-- A setting rotor at angle `φ`. -/
noncomputable def rot (φ : ℝ) : ℂ := exp (↑φ * I)

theorem rot_mul_re (φa φb φc : ℝ) : (rot φa * rot φb * rot φc).re = Real.cos (φa + φb + φc) := by
  have h := exp_ofReal_mul_I_re (φa + φb + φc)
  push_cast at h
  rw [rot, rot, rot, ← exp_add, ← exp_add, ← add_mul, ← add_mul, h]

theorem normSq_rot3 (φa φb φc : ℝ) : normSq (rot φa * rot φb * rot φc) = 1 := by
  simp [rot, map_mul, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]

/-- **The three-way probability**: "product `+1`" with probability `(1 + cos(φ_a + φ_b + φ_c))/2`. -/
theorem ghz_prob (φa φb φc : ℝ) (p q : G) :
    pSame ((rot φa * e p) * (rot φb * e q) * (rot φc * e (p * q)⁻¹)) = (1 + Real.cos (φa + φb + φc)) / 2 := by
  rw [ghz_compare, pSame_eq (normSq_rot3 _ _ _), rot_mul_re]

/-- **Mermin's settings are certain**: `XXX` gives `+1`, and `XYY`, `YXY`, `YYX` give `−1`, every time. -/
theorem ghz_mermin :
    pSame (rot 0 * rot 0 * rot 0) = 1 ∧ pSame (rot 0 * rot (π / 2) * rot (π / 2)) = 0 ∧
      pSame (rot (π / 2) * rot 0 * rot (π / 2)) = 0 ∧ pSame (rot (π / 2) * rot (π / 2) * rot 0) = 0 := by
  simp only [pSame_eq (normSq_rot3 _ _ _), rot_mul_re]
  refine ⟨by simp, ?_, ?_, ?_⟩ <;> ring_nf <;> simp

/-- **No local `±1` values give Mermin's four products.** -/
theorem mermin_local (xA yA xB yB xC yC : ℤ) (hA : yA * yA = 1) (hB : yB * yB = 1) (hC : yC * yC = 1) :
    ¬ (xA * yB * yC = -1 ∧ yA * xB * yC = -1 ∧ yA * yB * xC = -1 ∧ xA * xB * xC = 1) := by
  rintro ⟨h1, h2, h3, h4⟩
  have : (xA * yB * yC) * (yA * xB * yC) * (yA * yB * xC) = xA * xB * xC := by
    linear_combination (xA * xB * xC * yB * yB * yC * yC) * hA + (xA * xB * xC * yC * yC) * hB +
      (xA * xB * xC) * hC
  rw [h1, h2, h3, h4] at this
  norm_num at this

/-- The quantum `σ` at angle `φ` in the `xy` plane. -/
noncomputable def sigma (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, exp (-(↑φ * I)); exp (↑φ * I), 0]

/-- `|000⟩ + |111⟩`, unnormalized. -/
def ghzVec : (Fin 2 × Fin 2) × Fin 2 → ℂ := fun i => if i.1.1 = i.1.2 ∧ i.1.2 = i.2 then 1 else 0

/-- **The quantum value**: `⟨GHZ| σ(φ_a) ⊗ σ(φ_b) ⊗ σ(φ_c) |GHZ⟩ = cos(φ_a + φ_b + φ_c)`, so the relational
probability of `ghz_prob` is quantum mechanics. -/
theorem ghz_quantum (φa φb φc : ℝ) :
    (1 / 2 : ℂ) * dotProduct ghzVec
      (Matrix.mulVec (Matrix.kronecker (Matrix.kronecker (sigma φa) (sigma φb)) (sigma φc)) ghzVec)
      = Real.cos (φa + φb + φc) := by
  have key : (2 : ℂ)⁻¹ * (exp (-(↑φa * I)) * exp (-(↑φb * I)) * exp (-(↑φc * I)) +
      exp (↑φa * I) * exp (↑φb * I) * exp (↑φc * I)) = Complex.cos (↑φa + ↑φb + ↑φc) := by
    rw [Complex.cos, ← exp_add, ← exp_add, ← exp_add, ← exp_add]
    ring_nf
  simpa [dotProduct, Matrix.mulVec, Matrix.kronecker, Matrix.kroneckerMap, Fintype.sum_prod_type,
    Fin.sum_univ_two, ghzVec, sigma] using key

end GHZ

/-! ## A deterministic meeting for three records

Two clicks are read locally, each from its own record alone, as the sign of the record's bivector part (`click`).
The joint fact, "the product is `+1`", is set when the three records are compared: it holds when the meeting's own
number, read from the doubled phases of two records (`ghzDice`), lies below the rotor rule (`ghzFact`). The third
click is the product of the first two and the fact (`ghzZ`). Nothing is drawn but the photons at the source.

* **The fact is gauge invariant**: flipping any two of the three photons keeps their product `1` and changes neither
  the doubled phases nor the comparison (`ghzFact_ab`, `ghzFact_ac`, `ghzFact_bc`). The set click follows the third
  record: kept when the first two flip, flipped with it otherwise (`ghzZ_ab`, `ghzZ_ac`, `ghzZ_bc`).
* **The three clicks multiply to the fact** (`ghzMeet_product`).
* **Mermin's settings are certain** in the meeting itself, not only in probability: `XXX` makes the fact hold and
  `XYY`, `YXY`, `YYX` make it fail, for every photon the source emits (`ghzMeet_mermin`).
* **Any two local clicks are even given the fact**: over a source closed under a half turn of each photon, any two of
  the three clicks read alone take each pair of signs equally often among the emissions with any given fact, so
  each list, and each pair of lists, says nothing of the settings or of the fact (`ghzMeet_even_ab`,
  `ghzMeet_even_ac`, `ghzMeet_even_bc`). The same fact therefore serves whichever two ends are read locally.
-/

section GHZMeet

open Complex
open scoped Real

/-- A click read from one record alone: the sign of its bivector part (`0` on the edge). -/
noncomputable def click (w : ℂ) : ℝ := if 0 < w.im then 1 else if w.im < 0 then -1 else 0

theorem click_neg (w : ℂ) : click (-w) = -click w := by
  unfold click; rw [neg_im]
  split_ifs <;> linarith

theorem click_sq {w : ℂ} (h : click w ≠ 0) : click w * click w = 1 := by
  unfold click at *; split_ifs at * <;> norm_num at *

/-- The meeting's own number, read from the doubled phases of the first two records. -/
noncomputable def ghzDice (A B : ℂ) : ℝ := Int.fract ((arg (A ^ 2) + arg (B ^ 2)) / (2 * π))

/-- The joint fact: the meeting's number lies below the rotor rule for the comparison. -/
abbrev ghzFact (A B C : ℂ) : Prop := ghzDice A B < pSame (A * B * C)

/-- The fact as a sign. -/
noncomputable def ghzSign (A B C : ℂ) : ℝ := if ghzFact A B C then 1 else -1

/-- The click set at the meeting. -/
noncomputable def ghzZ (A B C : ℂ) : ℝ := click A * click B * ghzSign A B C

theorem ghzFact_ab (A B C : ℂ) : ghzFact (-A) (-B) C ↔ ghzFact A B C := by
  simp only [ghzFact, ghzDice, neg_sq, show -A * -B * C = A * B * C by ring]

theorem ghzFact_ac (A B C : ℂ) : ghzFact (-A) B (-C) ↔ ghzFact A B C := by
  simp only [ghzFact, ghzDice, neg_sq, show -A * B * -C = A * B * C by ring]

theorem ghzFact_bc (A B C : ℂ) : ghzFact A (-B) (-C) ↔ ghzFact A B C := by
  simp only [ghzFact, ghzDice, neg_sq, show A * -B * -C = A * B * C by ring]

theorem ghzSign_ab (A B C : ℂ) : ghzSign (-A) (-B) C = ghzSign A B C := by
  unfold ghzSign; rw [if_congr (ghzFact_ab A B C) rfl rfl]

theorem ghzSign_ac (A B C : ℂ) : ghzSign (-A) B (-C) = ghzSign A B C := by
  unfold ghzSign; rw [if_congr (ghzFact_ac A B C) rfl rfl]

theorem ghzSign_bc (A B C : ℂ) : ghzSign A (-B) (-C) = ghzSign A B C := by
  unfold ghzSign; rw [if_congr (ghzFact_bc A B C) rfl rfl]

theorem ghzZ_ab (A B C : ℂ) : ghzZ (-A) (-B) C = ghzZ A B C := by
  simp only [ghzZ, click_neg, ghzSign_ab]; ring

theorem ghzZ_ac (A B C : ℂ) : ghzZ (-A) B (-C) = -ghzZ A B C := by
  simp only [ghzZ, click_neg, ghzSign_ac]; ring

theorem ghzZ_bc (A B C : ℂ) : ghzZ A (-B) (-C) = -ghzZ A B C := by
  simp only [ghzZ, click_neg, ghzSign_bc]; ring

/-- **The three clicks multiply to the fact.** -/
theorem ghzMeet_product {A B : ℂ} (C : ℂ) (hA : click A ≠ 0) (hB : click B ≠ 0) :
    click A * click B * ghzZ A B C = ghzSign A B C := by
  unfold ghzZ
  rw [show click A * click B * (click A * click B * ghzSign A B C) =
      (click A * click A) * (click B * click B) * ghzSign A B C by ring, click_sq hA, click_sq hB]
  ring

theorem ghzFact_of_one {A B C : ℂ} (h : pSame (A * B * C) = 1) : ghzFact A B C := by
  rw [ghzFact, h]; exact Int.fract_lt_one _

theorem not_ghzFact_of_zero {A B C : ℂ} (h : pSame (A * B * C) = 0) : ¬ ghzFact A B C := by
  rw [ghzFact, h]; exact not_lt.mpr (Int.fract_nonneg _)

variable {G : Type*} [CommGroup G] (e : G →* ℂ)

/-- **Mermin's settings are certain in the meeting**, for every emission. -/
theorem ghzMeet_mermin (p q : G) :
    ghzFact (rot 0 * e p) (rot 0 * e q) (rot 0 * e (p * q)⁻¹) ∧
      ¬ ghzFact (rot 0 * e p) (rot (π / 2) * e q) (rot (π / 2) * e (p * q)⁻¹) ∧
      ¬ ghzFact (rot (π / 2) * e p) (rot 0 * e q) (rot (π / 2) * e (p * q)⁻¹) ∧
      ¬ ghzFact (rot (π / 2) * e p) (rot (π / 2) * e q) (rot 0 * e (p * q)⁻¹) := by
  refine ⟨ghzFact_of_one ?_, not_ghzFact_of_zero ?_, not_ghzFact_of_zero ?_, not_ghzFact_of_zero ?_⟩ <;>
    rw [ghz_prob]
  · simp
  · rw [show (0 : ℝ) + π / 2 + π / 2 = π by ring]; simp
  · rw [show π / 2 + (0 : ℝ) + π / 2 = π by ring]; simp
  · rw [show π / 2 + π / 2 + (0 : ℝ) = π by ring]; simp

/-- Flipping one sign under an involution that keeps the other and the weight. -/
theorem even_split {α : Type*} [Fintype α] (σ : α ≃ α) (c d h : α → ℝ) (hc : ∀ a, c (σ a) = -c a)
    (hd : ∀ a, d (σ a) = d a) (hh : ∀ a, h (σ a) = h a) (k l : ℝ) :
    ∑ a, (if c a = k ∧ d a = l then h a else 0) = ∑ a, (if c a = -k ∧ d a = l then h a else 0) := by
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [hc, hd, hh, neg_eq_iff_eq_neg]

theorem even_split' {α : Type*} [Fintype α] (σ : α ≃ α) (c d h : α → ℝ) (hc : ∀ a, c (σ a) = c a)
    (hd : ∀ a, d (σ a) = -d a) (hh : ∀ a, h (σ a) = h a) (k l : ℝ) :
    ∑ a, (if c a = k ∧ d a = l then h a else 0) = ∑ a, (if c a = k ∧ d a = -l then h a else 0) := by
  simp only [and_comm (a := c _ = k)]
  exact even_split σ d c h hd hc hh l k

/-- The three records of an emission `(p, q, (p q)⁻¹)`. -/
noncomputable def recA (φ : ℝ) (s : G × G) : ℂ := rot φ * e s.1
noncomputable def recB (φ : ℝ) (s : G × G) : ℂ := rot φ * e s.2
noncomputable def recC (φ : ℝ) (s : G × G) : ℂ := rot φ * e (s.1 * s.2)⁻¹

/-- Any weight on the fact. -/
noncomputable def factWeight (g : ℝ → ℝ) (φa φb φc : ℝ) (s : G × G) : ℝ :=
  g (ghzSign (recA e φa s) (recB e φb s) (recC e φc s))

section Flips

variable {e} {t : G} (ht : e t = -1)
include ht

/-- Half turns of two photons: `A, B`; `A, C`; `B, C`. -/
def flipAB (t : G) : G × G ≃ G × G := (Equiv.mulLeft t).prodCongr (Equiv.mulLeft t)
def flipAC (t : G) : G × G ≃ G × G := (Equiv.mulLeft t).prodCongr (Equiv.refl G)
def flipBC (t : G) : G × G ≃ G × G := (Equiv.refl G).prodCongr (Equiv.mulLeft t)

theorem e_half (p : G) : e (t * p) = -e p := by rw [map_mul, ht, neg_one_mul]

theorem e_half_inv (p q : G) : e (t * p * q)⁻¹ = -e (p * q)⁻¹ := by
  rw [mul_assoc, mul_inv, map_mul, map_inv, ht]; norm_num

theorem e_half2_inv (p q : G) : e (t * p * (t * q))⁻¹ = e (p * q)⁻¹ := by
  rw [show t * p * (t * q) = t * (t * (p * q)) by rw [mul_comm t p]; simp only [mul_assoc, mul_left_comm t],
    mul_inv, mul_inv, map_mul, map_mul, map_inv, ht]; norm_num

theorem recs_ab (φa φb φc : ℝ) (s : G × G) :
    recA e φa (flipAB t s) = -recA e φa s ∧ recB e φb (flipAB t s) = -recB e φb s ∧
      recC e φc (flipAB t s) = recC e φc s := by
  simp only [flipAB, Equiv.prodCongr_apply, Prod.map, Equiv.coe_mulLeft, recA, recB, recC, e_half ht,
    e_half2_inv ht]
  exact ⟨by ring, by ring, trivial⟩

theorem recs_ac (φa φb φc : ℝ) (s : G × G) :
    recA e φa (flipAC t s) = -recA e φa s ∧ recB e φb (flipAC t s) = recB e φb s ∧
      recC e φc (flipAC t s) = -recC e φc s := by
  simp only [flipAC, Equiv.prodCongr_apply, Prod.map, Equiv.coe_mulLeft, Equiv.coe_refl, id, recA, recB, recC,
    e_half ht, e_half_inv ht]
  exact ⟨by ring, trivial, by ring⟩

theorem recs_bc (φa φb φc : ℝ) (s : G × G) :
    recA e φa (flipBC t s) = recA e φa s ∧ recB e φb (flipBC t s) = -recB e φb s ∧
      recC e φc (flipBC t s) = -recC e φc s := by
  simp only [flipBC, Equiv.prodCongr_apply, Prod.map, Equiv.coe_mulLeft, Equiv.coe_refl, id, recA, recB, recC,
    e_half ht]
  refine ⟨trivial, by ring, ?_⟩
  rw [show s.1 * (t * s.2) = t * s.1 * s.2 by rw [mul_left_comm, mul_assoc], e_half_inv ht]; ring

theorem weight_ab (g : ℝ → ℝ) (φa φb φc : ℝ) (s : G × G) :
    factWeight e g φa φb φc (flipAB t s) = factWeight e g φa φb φc s := by
  obtain ⟨h1, h2, h3⟩ := recs_ab ht φa φb φc s
  simp only [factWeight, h1, h2, h3, ghzSign_ab]

theorem weight_ac (g : ℝ → ℝ) (φa φb φc : ℝ) (s : G × G) :
    factWeight e g φa φb φc (flipAC t s) = factWeight e g φa φb φc s := by
  obtain ⟨h1, h2, h3⟩ := recs_ac ht φa φb φc s
  simp only [factWeight, h1, h2, h3, ghzSign_ac]

theorem weight_bc (g : ℝ → ℝ) (φa φb φc : ℝ) (s : G × G) :
    factWeight e g φa φb φc (flipBC t s) = factWeight e g φa φb φc s := by
  obtain ⟨h1, h2, h3⟩ := recs_bc ht φa φb φc s
  simp only [factWeight, h1, h2, h3, ghzSign_bc]

variable [Fintype G]

/-- **The first two clicks are even given the fact**: each of `x` and `y` can be flipped without changing the
weight of any fact. -/
theorem ghzMeet_even_ab (g : ℝ → ℝ) (φa φb φc k l : ℝ) :
    (∑ s, if click (recA e φa s) = k ∧ click (recB e φb s) = l then factWeight e g φa φb φc s else 0) =
        (∑ s, if click (recA e φa s) = -k ∧ click (recB e φb s) = l then factWeight e g φa φb φc s else 0) ∧
      (∑ s, if click (recA e φa s) = k ∧ click (recB e φb s) = l then factWeight e g φa φb φc s else 0) =
        (∑ s, if click (recA e φa s) = k ∧ click (recB e φb s) = -l then factWeight e g φa φb φc s else 0) :=
  ⟨even_split (flipAC t) _ _ _ (fun s => by rw [(recs_ac ht φa φb φc s).1, click_neg])
      (fun s => by rw [(recs_ac ht φa φb φc s).2.1]) (weight_ac ht g φa φb φc) k l,
    even_split' (flipBC t) _ _ _ (fun s => by rw [(recs_bc ht φa φb φc s).1])
      (fun s => by rw [(recs_bc ht φa φb φc s).2.1, click_neg]) (weight_bc ht g φa φb φc) k l⟩

/-- **The first and third clicks are even given the fact.** -/
theorem ghzMeet_even_ac (g : ℝ → ℝ) (φa φb φc k l : ℝ) :
    (∑ s, if click (recA e φa s) = k ∧ click (recC e φc s) = l then factWeight e g φa φb φc s else 0) =
        (∑ s, if click (recA e φa s) = -k ∧ click (recC e φc s) = l then factWeight e g φa φb φc s else 0) ∧
      (∑ s, if click (recA e φa s) = k ∧ click (recC e φc s) = l then factWeight e g φa φb φc s else 0) =
        (∑ s, if click (recA e φa s) = k ∧ click (recC e φc s) = -l then factWeight e g φa φb φc s else 0) :=
  ⟨even_split (flipAB t) _ _ _ (fun s => by rw [(recs_ab ht φa φb φc s).1, click_neg])
      (fun s => by rw [(recs_ab ht φa φb φc s).2.2]) (weight_ab ht g φa φb φc) k l,
    even_split' (flipBC t) _ _ _ (fun s => by rw [(recs_bc ht φa φb φc s).1])
      (fun s => by rw [(recs_bc ht φa φb φc s).2.2, click_neg]) (weight_bc ht g φa φb φc) k l⟩

/-- **The second and third clicks are even given the fact.** -/
theorem ghzMeet_even_bc (g : ℝ → ℝ) (φa φb φc k l : ℝ) :
    (∑ s, if click (recB e φb s) = k ∧ click (recC e φc s) = l then factWeight e g φa φb φc s else 0) =
        (∑ s, if click (recB e φb s) = -k ∧ click (recC e φc s) = l then factWeight e g φa φb φc s else 0) ∧
      (∑ s, if click (recB e φb s) = k ∧ click (recC e φc s) = l then factWeight e g φa φb φc s else 0) =
        (∑ s, if click (recB e φb s) = k ∧ click (recC e φc s) = -l then factWeight e g φa φb φc s else 0) :=
  ⟨even_split (flipAB t) _ _ _ (fun s => by rw [(recs_ab ht φa φb φc s).2.1, click_neg])
      (fun s => by rw [(recs_ab ht φa φb φc s).2.2]) (weight_ab ht g φa φb φc) k l,
    even_split' (flipAC t) _ _ _ (fun s => by rw [(recs_ac ht φa φb φc s).2.1])
      (fun s => by rw [(recs_ac ht φa φb φc s).2.2, click_neg]) (weight_ac ht g φa φb φc) k l⟩

end Flips

end GHZMeet

/-! ## GHZ with settings out of the plane

A setting is a Bloch direction `(w, z)`: `w` its part in the plane, `z` its part along the axis. Quantum mechanics
for `(|000⟩ + |111⟩)/√2` gives `P(x₁, x₂, x₃) = (1 + Σ xⱼ xₖ zⱼ zₖ + x₁ x₂ x₃ Re(w₁ w₂ w₃))/8` (`ghz_sphere_quantum`):
out of the plane the pairs are correlated, along the axis.

* **The photons are a symmetry of the relation**: rotations about the axis whose product is `1`
  (`ghz_phase_symm`), and the half turn of all three (`ghz_flip_symm`). A record is the setting seen through its
  photon (`sphRec`, `sphAxis`), and the meeting reads from the records exactly what the settings would give: the
  plane parts multiply with the photons dropping out (`sph_compare`), the axis parts compare as the settings do
  (`sph_axis_compare`), so the whole distribution is read from the records (`sph_records`).
* **Two clicks can be local**: Malus's law against each record's own axis part, with the half turn shared, gives the
  pair distribution of quantum mechanics (`sph_pair_local`, `sph_pair_quantum`).
* **The meeting sets the product** with the rule `sphFact`, and the local pair times the rule is the quantum joint
  (`sph_meeting`). The rule is the rotor rule against `x₁ x₂` times the direction the two local clicks steer the
  third photon to, a unit vector (`sph_steer_unit`, `sph_fact_eq`), so it is a probability (`sph_fact_bound`).
* **In the plane it is the plane meeting** (`sph_plane`), and **on the axis the three agree** (`sph_axis_agree`).
-/
section GHZSphere

open Complex ComplexConjugate
open scoped Real

/-- The projector onto the result `x` along the Bloch direction `(w, z)`, `(1 + x n · σ)/2`. -/
noncomputable def projB (x : ℝ) (w : ℂ) (z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((1 + x * z) / 2 : ℝ) : ℂ), ((x / 2 : ℝ) : ℂ) * conj w; ((x / 2 : ℝ) : ℂ) * w, (((1 - x * z) / 2 : ℝ) : ℂ)]

/-- The quantum joint distribution of GHZ with settings anywhere. -/
noncomputable def sphJoint (w₁ w₂ w₃ : ℂ) (z₁ z₂ z₃ x₁ x₂ x₃ : ℝ) : ℝ :=
  (1 + x₁ * x₂ * (z₁ * z₂) + x₁ * x₃ * (z₁ * z₃) + x₂ * x₃ * (z₂ * z₃) + x₁ * x₂ * x₃ * (w₁ * w₂ * w₃).re) / 8

theorem ghz_sphere_quantum (w₁ w₂ w₃ : ℂ) (z₁ z₂ z₃ x₁ x₂ x₃ : ℝ) :
    (1 / 2 : ℂ) * dotProduct ghzVec
      (Matrix.mulVec (Matrix.kronecker (Matrix.kronecker (projB x₁ w₁ z₁) (projB x₂ w₂ z₂)) (projB x₃ w₃ z₃))
        ghzVec) = sphJoint w₁ w₂ w₃ z₁ z₂ z₃ x₁ x₂ x₃ := by
  simp only [dotProduct, Matrix.mulVec, Matrix.kronecker, Matrix.kroneckerMap, Fintype.sum_prod_type,
    Fin.sum_univ_two, ghzVec, projB, sphJoint]
  apply Complex.ext <;> simp [mul_re, mul_im] <;> ring

variable {G : Type*} [CommGroup G] (e : G →* ℂ)

/-- **The photons are a symmetry of the relation**: rotations about the axis whose product is `1`. -/
theorem ghz_phase_symm (p q : G) :
    Matrix.mulVec (Matrix.kronecker (Matrix.kronecker (!![1, 0; 0, e p] : Matrix (Fin 2) (Fin 2) ℂ)
      !![1, 0; 0, e q]) !![1, 0; 0, e (p * q)⁻¹]) ghzVec = ghzVec := by
  have hp : e p ≠ 0 := by intro h0; have := map_mul_eq_one e (mul_inv_cancel p); simp [h0] at this
  have hq : e q ≠ 0 := by intro h0; have := map_mul_eq_one e (mul_inv_cancel q); simp [h0] at this
  funext ⟨⟨i, j⟩, k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Matrix.mulVec, dotProduct, Matrix.kronecker, Matrix.kroneckerMap, Fintype.sum_prod_type,
      Fin.sum_univ_two, ghzVec, hp, hq, mul_assoc]

/-- **And so is the half turn of all three**. -/
theorem ghz_flip_symm :
    Matrix.mulVec (Matrix.kronecker (Matrix.kronecker (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)
      !![0, 1; 1, 0]) !![0, 1; 1, 0]) ghzVec = ghzVec := by
  funext ⟨⟨i, j⟩, k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Matrix.mulVec, dotProduct, Matrix.kronecker, Matrix.kroneckerMap, Fintype.sum_prod_type,
      Fin.sum_univ_two, ghzVec]

/-- A record: the setting's part in the plane seen through the photon `t`, conjugated by the half turn. -/
noncomputable def sphRec (lam : Bool) (t w : ℂ) : ℂ := t * (if lam then w else conj w)

/-- A record's part along the axis. -/
def sphAxis (lam : Bool) (z : ℝ) : ℝ := if lam then z else -z

/-- **The middle drops out of the plane parts.** -/
theorem sph_compare (lam : Bool) (p q : G) (w₁ w₂ w₃ : ℂ) :
    (sphRec lam (e p) w₁ * sphRec lam (e q) w₂ * sphRec lam (e (p * q)⁻¹) w₃).re = (w₁ * w₂ * w₃).re := by
  have h : e p * e q * e (p * q)⁻¹ = 1 := by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one]
  cases lam
  · simp only [sphRec, Bool.false_eq_true, if_false]
    rw [show e p * conj w₁ * (e q * conj w₂) * (e (p * q)⁻¹ * conj w₃) =
        (e p * e q * e (p * q)⁻¹) * conj (w₁ * w₂ * w₃) by simp only [map_mul]; ring, h, one_mul, conj_re]
  · simp only [sphRec, if_true]
    rw [show e p * w₁ * (e q * w₂) * (e (p * q)⁻¹ * w₃) = (e p * e q * e (p * q)⁻¹) * (w₁ * w₂ * w₃) by ring,
      h, one_mul]

/-- **The axis parts compare as the settings do.** -/
theorem sph_axis_compare (lam : Bool) (z₁ z₂ : ℝ) : sphAxis lam z₁ * sphAxis lam z₂ = z₁ * z₂ := by
  cases lam <;> simp [sphAxis]

/-- **The meeting reads the settings' distribution from the records**, whatever the photons. -/
theorem sph_records (lam : Bool) (p q : G) (w₁ w₂ w₃ : ℂ) (z₁ z₂ z₃ x₁ x₂ x₃ : ℝ) :
    sphJoint (sphRec lam (e p) w₁) (sphRec lam (e q) w₂) (sphRec lam (e (p * q)⁻¹) w₃)
      (sphAxis lam z₁) (sphAxis lam z₂) (sphAxis lam z₃) x₁ x₂ x₃ = sphJoint w₁ w₂ w₃ z₁ z₂ z₃ x₁ x₂ x₃ := by
  simp only [sphJoint, sph_compare, sph_axis_compare]

/-- **Two clicks can be local**: Malus's law against each record's own axis part, the half turn shared, gives the
pair distribution of quantum mechanics. -/
theorem sph_pair_local (x₁ x₂ z₁ z₂ : ℝ) :
    (1 / 2) * ((1 + x₁ * sphAxis true z₁) / 2 * ((1 + x₂ * sphAxis true z₂) / 2)) +
      (1 / 2) * ((1 + x₁ * sphAxis false z₁) / 2 * ((1 + x₂ * sphAxis false z₂) / 2)) =
      (1 + x₁ * x₂ * (z₁ * z₂)) / 4 := by
  simp only [sphAxis, if_true, Bool.false_eq_true, if_false]; ring

theorem sph_pair_quantum (w₁ w₂ w₃ : ℂ) (z₁ z₂ z₃ x₁ x₂ : ℝ) :
    sphJoint w₁ w₂ w₃ z₁ z₂ z₃ x₁ x₂ 1 + sphJoint w₁ w₂ w₃ z₁ z₂ z₃ x₁ x₂ (-1) = (1 + x₁ * x₂ * (z₁ * z₂)) / 4 := by
  unfold sphJoint; ring

theorem sph_single_quantum (z₁ z₂ x₁ : ℝ) :
    (1 + x₁ * 1 * (z₁ * z₂)) / 4 + (1 + x₁ * (-1) * (z₁ * z₂)) / 4 = (1 : ℝ) / 2 := by ring

/-- The meeting's rule: the probability that the product is `+1`, given the two local clicks. -/
noncomputable def sphFact (w₁ w₂ w₃ : ℂ) (z₁ z₂ z₃ x₁ x₂ : ℝ) : ℝ :=
  (1 + (x₂ * (z₁ * z₃) + x₁ * (z₂ * z₃) + (w₁ * w₂ * w₃).re) / (1 + x₁ * x₂ * (z₁ * z₂))) / 2

/-- **The meeting gives quantum mechanics**: the local pair's distribution times the meeting's rule for the
product is the quantum joint distribution. -/
theorem sph_meeting {x₁ x₂ : ℝ} (w₁ w₂ w₃ : ℂ) (z₁ z₂ z₃ : ℝ) (hx₁ : x₁ = 1 ∨ x₁ = -1) (hx₂ : x₂ = 1 ∨ x₂ = -1)
    (hd : 1 + x₁ * x₂ * (z₁ * z₂) ≠ 0) (x₃ : ℝ) (hx₃ : x₃ = 1 ∨ x₃ = -1) :
    (1 + x₁ * x₂ * (z₁ * z₂)) / 4 *
        (if x₁ * x₂ * x₃ = 1 then sphFact w₁ w₂ w₃ z₁ z₂ z₃ x₁ x₂ else 1 - sphFact w₁ w₂ w₃ z₁ z₂ z₃ x₁ x₂) =
      sphJoint w₁ w₂ w₃ z₁ z₂ z₃ x₁ x₂ x₃ := by
  unfold sphFact sphJoint
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;> rcases hx₃ with rfl | rfl <;> norm_num at hd ⊢ <;>
    field_simp <;> ring

/-- **The steered direction is a unit vector**: the meeting's rule is the rotor rule against
`(conj(w₁ w₂), x₂ z₁ + x₁ z₂)/(1 + x₁ x₂ z₁ z₂)` (`sph_fact_eq`), which is `x₁ x₂` times the direction the two local
clicks steer the third photon to, and it has unit length. -/
theorem sph_steer_unit {w₁ w₂ : ℂ} {z₁ z₂ x₁ x₂ : ℝ} (h₁ : normSq w₁ + z₁ ^ 2 = 1) (h₂ : normSq w₂ + z₂ ^ 2 = 1)
    (hx₁ : x₁ = 1 ∨ x₁ = -1) (hx₂ : x₂ = 1 ∨ x₂ = -1) :
    (x₂ * z₁ + x₁ * z₂) ^ 2 + normSq (w₁ * w₂) = (1 + x₁ * x₂ * (z₁ * z₂)) ^ 2 := by
  rw [map_mul, show normSq w₁ = 1 - z₁ ^ 2 by linarith, show normSq w₂ = 1 - z₂ ^ 2 by linarith]
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;> ring

theorem sph_fact_eq (w₁ w₂ w₃ : ℂ) (z₁ z₂ z₃ x₁ x₂ : ℝ) :
    sphFact w₁ w₂ w₃ z₁ z₂ z₃ x₁ x₂ =
      (1 + (z₃ * (x₂ * z₁ + x₁ * z₂) + (w₃ * (w₁ * w₂)).re) / (1 + x₁ * x₂ * (z₁ * z₂))) / 2 := by
  unfold sphFact; congr 3; rw [show w₃ * (w₁ * w₂) = w₁ * w₂ * w₃ by ring]; ring

/-- **The rule is a probability.** -/
theorem sph_fact_bound {w₁ w₂ w₃ : ℂ} {z₁ z₂ z₃ x₁ x₂ : ℝ} (h₁ : normSq w₁ + z₁ ^ 2 = 1)
    (h₂ : normSq w₂ + z₂ ^ 2 = 1) (h₃ : normSq w₃ + z₃ ^ 2 = 1) (hx₁ : x₁ = 1 ∨ x₁ = -1)
    (hx₂ : x₂ = 1 ∨ x₂ = -1) :
    0 ≤ sphFact w₁ w₂ w₃ z₁ z₂ z₃ x₁ x₂ ∧ sphFact w₁ w₂ w₃ z₁ z₂ z₃ x₁ x₂ ≤ 1 := by
  rw [sph_fact_eq]
  set d := 1 + x₁ * x₂ * (z₁ * z₂) with hd
  set P := x₂ * z₁ + x₁ * z₂
  set Q := (w₁ * w₂).re
  set S := (w₁ * w₂).im
  have hunit : P ^ 2 + (Q ^ 2 + S ^ 2) = d ^ 2 := by
    have := sph_steer_unit h₁ h₂ hx₁ hx₂
    rw [normSq_apply] at this; nlinarith [this]
  have hN : (w₃ * (w₁ * w₂)).re = w₃.re * Q - w₃.im * S := by simp [Q, S, mul_re]
  have h3 : w₃.re ^ 2 + w₃.im ^ 2 + z₃ ^ 2 = 1 := by rw [normSq_apply] at h₃; nlinarith [h₃]
  have z1 : z₁ ^ 2 ≤ 1 := by nlinarith [normSq_nonneg w₁]
  have z2 : z₂ ^ 2 ≤ 1 := by nlinarith [normSq_nonneg w₂]
  have hd0 : 0 ≤ d := by
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;> nlinarith [sq_nonneg (z₁ * z₂), sq_nonneg (z₁ + z₂),
      sq_nonneg (z₁ - z₂), mul_self_nonneg (1 - z₁ ^ 2), mul_nonneg (sub_nonneg.mpr z1) (sub_nonneg.mpr z2)]
  set N := z₃ * P + (w₃ * (w₁ * w₂)).re
  have hNN : N ^ 2 ≤ d ^ 2 := by
    have : N = z₃ * P + w₃.re * Q - w₃.im * S := by simp only [N, hN]; ring
    rw [this, ← hunit]
    nlinarith [sq_nonneg (z₃ * Q - w₃.re * P), sq_nonneg (z₃ * S + w₃.im * P), sq_nonneg (w₃.re * S + w₃.im * Q)]
  rcases hd0.eq_or_lt with h0 | hpos
  · rw [← h0]; norm_num
  · have hlo : -d ≤ N := by nlinarith
    have hhi : N ≤ d := by nlinarith
    constructor
    · have : -1 ≤ N / d := by rw [le_div_iff₀ hpos]; linarith
      linarith
    · have : N / d ≤ 1 := by rw [div_le_one hpos]; exact hhi
      linarith

/-- **In the plane the meeting is the plane meeting**: with every setting in the plane the rule is the rotor rule of
the comparison, and the joint is the plane one. -/
theorem sph_plane (w₁ w₂ w₃ : ℂ) (x₁ x₂ x₃ : ℝ) :
    sphFact w₁ w₂ w₃ 0 0 0 x₁ x₂ = (1 + (w₁ * w₂ * w₃).re) / 2 ∧
      sphJoint w₁ w₂ w₃ 0 0 0 x₁ x₂ x₃ = (1 + x₁ * x₂ * x₃ * (w₁ * w₂ * w₃).re) / 8 := by
  constructor <;> simp [sphFact, sphJoint]

/-- **On the axis the three agree**: with every setting at the pole, the three results are equal, each way half the
time. -/
theorem sph_axis_agree {x₁ x₂ x₃ : ℝ} (hx₁ : x₁ = 1 ∨ x₁ = -1) (hx₂ : x₂ = 1 ∨ x₂ = -1)
    (hx₃ : x₃ = 1 ∨ x₃ = -1) :
    sphJoint 0 0 0 1 1 1 x₁ x₂ x₃ = if x₁ = x₂ ∧ x₂ = x₃ then 1 / 2 else 0 := by
  unfold sphJoint
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;> rcases hx₃ with rfl | rfl <;> norm_num

end GHZSphere

/-! ## n records

GHZ on `n` records, `(|0…0⟩ + |1…1⟩)/√2`, with settings anywhere on the sphere. The quantum prediction is read on
the state's two corners (`nQuantum`); for three records it is `sphJoint` (`nQuantum_three`), and splitting off the
last record gives `nJoint` (`nQuantum_snoc`).

* **The meeting reads the distribution from the records**: the photons, rotations about the axis whose product is
  `1`, drop out of the plane product (`n_compare`), and the half turn of all swaps the two corners and leaves the
  distribution (`n_records`).
* **All records but one can be local**: Malus's law against each record's own axis part, with the half turn shared,
  gives the quantum distribution of any `n` of `n + 1` ends (`n_local`).
* **The last is set at the meeting**: the local distribution times the rule `nFact` for the product is the quantum
  joint (`n_meeting`); the rule is the rotor rule against a unit vector (`n_steer_unit`), so a probability
  (`n_fact_bound`); in the plane it is the rotor rule of the comparison (`n_plane`).
* **Mermin's polynomial**: on local values it is `Re ∏ (aₖ + bₖ i)` (`mermin_n_expand`) and so at most `2^(n/2)`
  (`mermin_n_local`), while in the meeting every one of its terms is certain.
-/
section GHZn

open Complex ComplexConjugate

variable {n : ℕ}

/-- The quantum prediction for GHZ on `n` records: the state has only the two corners `|0…0⟩` and `|1…1⟩`, so a
product of projectors `(1 + xₖ nₖ · σ)/2` is read on their four corner entries. -/
noncomputable def nQuantum (w : Fin n → ℂ) (z x : Fin n → ℝ) : ℝ :=
  (∏ k, ((1 + x k * z k) / 2) + ∏ k, ((1 - x k * z k) / 2)) / 2 + (∏ k, (((x k / 2 : ℝ) : ℂ) * w k)).re

theorem nQuantum_three (w₁ w₂ w₃ : ℂ) (z₁ z₂ z₃ x₁ x₂ x₃ : ℝ) :
    nQuantum ![w₁, w₂, w₃] ![z₁, z₂, z₃] ![x₁, x₂, x₃] = sphJoint w₁ w₂ w₃ z₁ z₂ z₃ x₁ x₂ x₃ := by
  have h : ∏ k, (((![x₁, x₂, x₃] k / 2 : ℝ) : ℂ) * ![w₁, w₂, w₃] k) =
      ((x₁ * x₂ * x₃ / 8 : ℝ) : ℂ) * (w₁ * w₂ * w₃) := by
    simp [Fin.prod_univ_three]; ring
  rw [nQuantum, h, re_ofReal_mul]
  simp [Fin.prod_univ_three, sphJoint]; ring

/-- The joint distribution of `n` local records and one more, the last. -/
noncomputable def nJoint (w : Fin n → ℂ) (z x : Fin n → ℝ) (wl : ℂ) (zl xl : ℝ) : ℝ :=
  ((∏ k, (1 + x k * z k)) * (1 + xl * zl) + (∏ k, (1 - x k * z k)) * (1 - xl * zl)) / 2 ^ (n + 2) +
    (∏ k, x k) * xl * ((∏ k, w k) * wl).re / 2 ^ (n + 1)

theorem nQuantum_snoc (w : Fin n → ℂ) (z x : Fin n → ℝ) (wl : ℂ) (zl xl : ℝ) :
    nQuantum (Fin.snoc w wl : Fin (n + 1) → ℂ) (Fin.snoc z zl : Fin (n + 1) → ℝ) (Fin.snoc x xl : Fin (n + 1) → ℝ) = nJoint w z x wl zl xl := by
  have h : ∏ k, ((((Fin.snoc x xl : Fin (n + 1) → ℝ) k / 2 : ℝ) : ℂ) * (Fin.snoc w wl : Fin (n + 1) → ℂ) k) =
      (((∏ k, x k) * xl / 2 ^ (n + 1) : ℝ) : ℂ) * ((∏ k, w k) * wl) := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.prod_mul_distrib, ← ofReal_prod, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; ring
  rw [nQuantum, h, re_ofReal_mul, nJoint, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  field_simp; ring

theorem prod_pm {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ k, x k = 1 ∨ x k = -1) :
    ∏ k ∈ s, x k = 1 ∨ ∏ k ∈ s, x k = -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases hx a with h | h <;> rcases ih with h' | h' <;> simp [h, h']

/-- **The middle drops out of `n` records**: the photons, whose product is `1`, leave the plane product. -/
theorem n_compare (lam : Bool) (t : Fin n → ℂ) (tl : ℂ) (ht : (∏ k, t k) * tl = 1) (w : Fin n → ℂ) (wl : ℂ) :
    ((∏ k, sphRec lam (t k) (w k)) * sphRec lam tl wl).re = ((∏ k, w k) * wl).re := by
  cases lam
  · simp only [sphRec, Bool.false_eq_true, if_false, Finset.prod_mul_distrib, ← map_prod]
    rw [show (∏ k, t k) * conj (∏ k, w k) * (tl * conj wl) = ((∏ k, t k) * tl) * conj ((∏ k, w k) * wl) by
      rw [map_mul]; ring, ht, one_mul, conj_re]
  · simp only [sphRec, if_true, Finset.prod_mul_distrib]
    rw [show (∏ k, t k) * (∏ k, w k) * (tl * wl) = ((∏ k, t k) * tl) * ((∏ k, w k) * wl) by ring, ht, one_mul]

/-- **The meeting reads the distribution from the records**, whatever the photons. -/
theorem n_records (lam : Bool) (t : Fin n → ℂ) (tl : ℂ) (ht : (∏ k, t k) * tl = 1) (w : Fin n → ℂ) (wl : ℂ)
    (z x : Fin n → ℝ) (zl xl : ℝ) :
    nJoint (fun k => sphRec lam (t k) (w k)) (fun k => sphAxis lam (z k)) x (sphRec lam tl wl) (sphAxis lam zl) xl =
      nJoint w z x wl zl xl := by
  unfold nJoint
  rw [n_compare lam t tl ht]
  cases lam
  · simp only [sphAxis, Bool.false_eq_true, if_false, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add]; ring
  · simp only [sphAxis, if_true]

/-- **`n` clicks can be local**: Malus's law against each record's own axis part, the half turn shared, gives the
quantum distribution of the `n` local ends. -/
theorem n_local (w : Fin n → ℂ) (z x : Fin n → ℝ) (wl : ℂ) (zl : ℝ) :
    (1 / 2) * ∏ k, ((1 + x k * sphAxis true (z k)) / 2) + (1 / 2) * ∏ k, ((1 + x k * sphAxis false (z k)) / 2) =
      nJoint w z x wl zl 1 + nJoint w z x wl zl (-1) := by
  simp only [sphAxis, if_true, Bool.false_eq_true, if_false, mul_neg, ← sub_eq_add_neg, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, nJoint]
  field_simp; ring

/-- The meeting's rule: the probability that the product of all the clicks is `+1`, given the local ones. -/
noncomputable def nFact (w : Fin n → ℂ) (z x : Fin n → ℝ) (wl : ℂ) (zl : ℝ) : ℝ :=
  (1 + (zl * (∏ k, x k) * (∏ k, (1 + x k * z k) - ∏ k, (1 - x k * z k)) + 2 * ((∏ k, w k) * wl).re) /
    (∏ k, (1 + x k * z k) + ∏ k, (1 - x k * z k))) / 2

/-- **The meeting gives quantum mechanics on `n + 1` records.** -/
theorem n_meeting {w : Fin n → ℂ} {z x : Fin n → ℝ} {wl : ℂ} {zl : ℝ} (hx : ∀ k, x k = 1 ∨ x k = -1)
    (hd : ∏ k, (1 + x k * z k) + ∏ k, (1 - x k * z k) ≠ 0) (xl : ℝ) (hxl : xl = 1 ∨ xl = -1) :
    (∏ k, (1 + x k * z k) + ∏ k, (1 - x k * z k)) / 2 ^ (n + 1) *
        (if (∏ k, x k) * xl = 1 then nFact w z x wl zl else 1 - nFact w z x wl zl) = nJoint w z x wl zl xl := by
  have hs := prod_pm Finset.univ x hx
  unfold nFact nJoint
  generalize ∏ k, x k = s at hs ⊢
  generalize ∏ k, (1 + x k * z k) = A at hd ⊢
  generalize ∏ k, (1 - x k * z k) = B at hd ⊢
  generalize ((∏ k, w k) * wl).re = R
  rw [pow_succ 2 (n + 1)]
  rcases hs with rfl | rfl <;> rcases hxl with rfl | rfl <;> norm_num <;> field_simp <;> ring

/-- **The steered direction is a unit vector**: `(A − B)² + 4 |∏ w|² = (A + B)²`. -/
theorem n_steer_unit {w : Fin n → ℂ} {z x : Fin n → ℝ} (hw : ∀ k, normSq (w k) + z k ^ 2 = 1)
    (hx : ∀ k, x k = 1 ∨ x k = -1) :
    (∏ k, (1 + x k * z k) - ∏ k, (1 - x k * z k)) ^ 2 + 4 * normSq (∏ k, w k) =
      (∏ k, (1 + x k * z k) + ∏ k, (1 - x k * z k)) ^ 2 := by
  have hAB : (∏ k, (1 + x k * z k)) * ∏ k, (1 - x k * z k) = normSq (∏ k, w k) := by
    rw [← Finset.prod_mul_distrib, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    have := hw k
    rcases hx k with h | h <;> rw [h] <;> linarith
  nlinarith [hAB]

theorem one_add_mul_nonneg {x z : ℝ} (hx : x = 1 ∨ x = -1) (hz : z ^ 2 ≤ 1) : 0 ≤ 1 + x * z ∧ 0 ≤ 1 - x * z := by
  rcases hx with rfl | rfl <;> constructor <;> nlinarith [sq_nonneg (z - 1), sq_nonneg (z + 1)]

/-- **The rule is a probability.** -/
theorem n_fact_bound {w : Fin n → ℂ} {z x : Fin n → ℝ} {wl : ℂ} {zl : ℝ} (hw : ∀ k, normSq (w k) + z k ^ 2 = 1)
    (hl : normSq wl + zl ^ 2 = 1) (hx : ∀ k, x k = 1 ∨ x k = -1) :
    0 ≤ nFact w z x wl zl ∧ nFact w z x wl zl ≤ 1 := by
  have hunit := n_steer_unit hw hx
  have hz : ∀ k, z k ^ 2 ≤ 1 := fun k => by nlinarith [hw k, normSq_nonneg (w k)]
  have hA : 0 ≤ ∏ k, (1 + x k * z k) := Finset.prod_nonneg fun k _ => (one_add_mul_nonneg (hx k) (hz k)).1
  have hB : 0 ≤ ∏ k, (1 - x k * z k) := Finset.prod_nonneg fun k _ => (one_add_mul_nonneg (hx k) (hz k)).2
  have hs := prod_pm Finset.univ x hx
  unfold nFact
  rw [mul_re] at *
  generalize ∏ k, x k = s at hs ⊢
  generalize ∏ k, (1 + x k * z k) = A at hA hunit ⊢
  generalize ∏ k, (1 - x k * z k) = B at hB hunit ⊢
  rw [normSq_apply] at hunit hl
  generalize (∏ k, w k).re = Q at hunit ⊢
  generalize (∏ k, w k).im = S at hunit ⊢
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  set P := s * (A - B)
  have hP : P ^ 2 = (A - B) ^ 2 := by simp only [P]; nlinarith [hss]
  set D := A + B
  set N := zl * s * (A - B) + 2 * (Q * wl.re - S * wl.im)
  have hNN : N ^ 2 ≤ D ^ 2 := by
    have : N = zl * P + wl.re * (2 * Q) + wl.im * (-(2 * S)) := by simp only [N, P]; ring
    rw [this]
    have hD : D ^ 2 = P ^ 2 + (2 * Q) ^ 2 + (-(2 * S)) ^ 2 := by simp only [D]; nlinarith [hP, hunit]
    rw [hD]
    nlinarith [sq_nonneg (zl * (2 * Q) - wl.re * P), sq_nonneg (zl * (-(2 * S)) - wl.im * P),
      sq_nonneg (wl.re * (-(2 * S)) - wl.im * (2 * Q))]
  have hD0 : 0 ≤ D := by simp only [D]; linarith
  rcases hD0.eq_or_lt with h0 | hpos
  · rw [← h0]; norm_num
  · have hlo : -D ≤ N := by nlinarith
    have hhi : N ≤ D := by nlinarith
    constructor
    · have : -1 ≤ N / D := by rw [le_div_iff₀ hpos]; linarith
      linarith
    · have : N / D ≤ 1 := by rw [div_le_one hpos]; exact hhi
      linarith

/-- **In the plane** the rule is the rotor rule of the comparison, and the joint is the plane one. -/
theorem n_plane (w : Fin n → ℂ) (x : Fin n → ℝ) (wl : ℂ) (xl : ℝ) :
    nFact w 0 x wl 0 = (1 + ((∏ k, w k) * wl).re) / 2 ∧
      nJoint w 0 x wl 0 xl = (1 + (∏ k, x k) * xl * ((∏ k, w k) * wl).re) / 2 ^ (n + 1) := by
  constructor
  · simp [nFact]; ring
  · simp only [nJoint, Pi.zero_apply, mul_zero, add_zero, sub_zero, Finset.prod_const_one, one_mul]
    rw [pow_succ 2 (n + 1)]; field_simp; ring

/-- **Mermin's polynomial of local values** is the real part of `∏ (aₖ + bₖ i)`: each subset `S` of ends set to the
second setting contributes `Re(i^|S|) ∏_S b ∏_{not S} a`, the coefficients `(−1)^m` on `|S| = 2m` and `0` on odd
sizes. -/
theorem mermin_n_expand (a b : Fin n → ℝ) :
    (∏ k, ((a k : ℂ) + b k * I)).re =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, (I ^ S.card).re * (∏ k ∈ S, b k) * ∏ k ∈ Finset.univ \ S, a k := by
  simp_rw [add_comm (a _ : ℂ)]
  rw [Finset.prod_add, re_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← ofReal_prod, ← ofReal_prod]
  rw [show (↑(∏ k ∈ S, b k) : ℂ) * I ^ S.card * ↑(∏ k ∈ Finset.univ \ S, a k) =
      ↑((∏ k ∈ S, b k) * ∏ k ∈ Finset.univ \ S, a k) * I ^ S.card by push_cast; ring, re_ofReal_mul]
  ring

/-- **Local values stop at `2^(n/2)`**, while the meeting gives `2^(n−1)` (every term certain). -/
theorem mermin_n_local (a b : Fin n → ℝ) (ha : ∀ k, a k = 1 ∨ a k = -1) (hb : ∀ k, b k = 1 ∨ b k = -1) :
    |(∏ k, ((a k : ℂ) + b k * I)).re| ≤ √2 ^ n := by
  refine (abs_re_le_norm _).trans (le_of_eq ?_)
  rw [norm_prod]
  rw [Finset.prod_congr rfl (g := fun _ => √2) fun k _ => ?_, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show (a k : ℂ) + b k * I = ⟨a k, b k⟩ by apply Complex.ext <;> simp, norm_def, normSq_mk]
  rcases ha k with h | h <;> rcases hb k with h' | h' <;> simp [h, h'] <;> norm_num

end GHZn

/-! ## A result at one end

What one end's result is, in and off the plane.

* **The statistics have two parts** (`nQuantum_parts`): the branch part, in which every end reads its own setting
  against the shared axis, `+` or `−` half the time each, and which factorizes given the branch; and the plane
  relation of all the ends, `(∏ xₖ) Re(w₁ ⋯ wₙ)/2ⁿ`.
* **Only all the ends together see the plane relation**: dropping any one end leaves the branch part
  (`n_drop_any`), so every proper set of ends, the set end included, looks exactly like ends reading the shared branch.
* **The plane relation's sign at one end is a gauge**: flipping two results leaves it (`corner_flip`). In the plane
  the branch part carries nothing, so there every pair of results is a gauge (`n_flip_plane`); off the plane the
  branch part makes a single result physical (`sph_flip_one`).
* **The set end reads the branch through the others**: the meeting's rule is Malus's law at the set end averaged over
  what the local results say of the branch (`n_posterior`), plus the plane relation (`n_fact_posterior`).
-/
section OneEnd

open Complex ComplexConjugate

variable {n : ℕ}

/-- The branch part: each end reads its own setting against the shared axis, `+` or `−`, half the time each. -/
noncomputable def branchPart (z x : Fin n → ℝ) : ℝ :=
  (1 / 2) * ∏ k, ((1 + x k * z k) / 2) + (1 / 2) * ∏ k, ((1 - x k * z k) / 2)

/-- **The two parts of the statistics**: the branch part, which factorizes given the branch, plus the plane relation
of all `n`, `(∏ xₖ) Re(w₁ ⋯ wₙ)/2ⁿ`. -/
theorem nQuantum_parts (w : Fin n → ℂ) (z x : Fin n → ℝ) :
    nQuantum w z x = branchPart z x + (∏ k, x k) * (∏ k, w k).re / 2 ^ n := by
  have h : ∏ k, (((x k / 2 : ℝ) : ℂ) * w k) = (((∏ k, x k) / 2 ^ n : ℝ) : ℂ) * ∏ k, w k := by
    rw [Finset.prod_mul_distrib, ← ofReal_prod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [nQuantum, h, re_ofReal_mul, branchPart]; ring

/-- **Dropping any one end leaves the branch part**: the plane relation is seen only by all `n + 1` together, so
every proper set of ends, whichever end was set at the meeting, looks exactly like ends reading the shared branch. -/
theorem n_drop_any (i : Fin (n + 1)) (wi : ℂ) (zi : ℝ) (w : Fin n → ℂ) (z x : Fin n → ℝ) :
    nQuantum (Fin.insertNth i wi w) (Fin.insertNth i zi z) (Fin.insertNth i 1 x) +
        nQuantum (Fin.insertNth i wi w) (Fin.insertNth i zi z) (Fin.insertNth i (-1) x) = branchPart z x := by
  rw [nQuantum_parts, nQuantum_parts]
  simp only [branchPart, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

/-- **The plane relation's sign at one end is a gauge**: flipping the results at two ends leaves it. -/
theorem corner_flip (x : Fin n → ℝ) (R : ℝ) {i j : Fin n} (hij : i ≠ j) :
    (∏ k, Function.update (Function.update x i (-x i)) j (-x j) k) * R = (∏ k, x k) * R := by
  classical
  have h1 : ∏ k, Function.update x i (-x i) k = -∏ k, x k := by
    rw [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
      ← Finset.mul_prod_erase _ x (Finset.mem_univ i)]; ring
  have h2 : ∏ k, Function.update (Function.update x i (-x i)) j (-x j) k = -∏ k, Function.update x i (-x i) k := by
    rw [Finset.prod_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
      ← Finset.mul_prod_erase _ (Function.update x i (-x i)) (Finset.mem_univ j), Function.update_of_ne hij.symm]
    ring
  rw [h2, h1]; ring

/-- **In the plane every pair of results is a gauge**: with every setting in the plane, flipping the results at any
two ends leaves the whole distribution. -/
theorem n_flip_plane (w : Fin n → ℂ) (x : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    nQuantum w 0 (Function.update (Function.update x i (-x i)) j (-x j)) = nQuantum w 0 x := by
  have key := corner_flip x ((∏ k, w k).re / 2 ^ n) hij
  rw [nQuantum_parts, nQuantum_parts]
  simp only [mul_div_assoc] at key ⊢
  rw [key]
  simp [branchPart]

/-- **Off the plane a single result is not a gauge**: the pair distribution of two ends is
`(1 + x₁ x₂ z₁ z₂)/4`, which flipping one result changes unless `z₁ z₂ = 0`. -/
theorem sph_flip_one {x₁ x₂ : ℝ} (w₁ w₂ w₃ : ℂ) (z₁ z₂ z₃ : ℝ) (hx₁ : x₁ = 1 ∨ x₁ = -1) (hx₂ : x₂ = 1 ∨ x₂ = -1) :
    (sphJoint w₁ w₂ w₃ z₁ z₂ z₃ (-x₁) x₂ 1 + sphJoint w₁ w₂ w₃ z₁ z₂ z₃ (-x₁) x₂ (-1) =
      sphJoint w₁ w₂ w₃ z₁ z₂ z₃ x₁ x₂ 1 + sphJoint w₁ w₂ w₃ z₁ z₂ z₃ x₁ x₂ (-1)) ↔ z₁ * z₂ = 0 := by
  rw [sph_pair_quantum, sph_pair_quantum]
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;> constructor <;> intro h <;> linarith

/-- The branch given the local results: `A/(A + B)` for `+`. -/
theorem n_posterior (z x : Fin n → ℝ) (hd : ∏ k, (1 + x k * z k) + ∏ k, (1 - x k * z k) ≠ 0) :
    (1 / 2) * (∏ k, ((1 + x k * z k) / 2)) / branchPart z x =
      (∏ k, (1 + x k * z k)) / (∏ k, (1 + x k * z k) + ∏ k, (1 - x k * z k)) := by
  have hA : ∏ k, ((1 + x k * z k) / 2) = (∏ k, (1 + x k * z k)) / 2 ^ n := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hB : ∏ k, ((1 - x k * z k) / 2) = (∏ k, (1 - x k * z k)) / 2 ^ n := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [branchPart, hA, hB]
  generalize ∏ k, (1 + x k * z k) = A at hd ⊢
  generalize ∏ k, (1 - x k * z k) = B at hd ⊢
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

/-- **The set end reads the branch through the others**: the meeting's rule is Malus's law at the set end averaged
over what the local results say of the branch, plus the plane relation. -/
theorem n_fact_posterior (w : Fin n → ℂ) (z x : Fin n → ℝ) (wl : ℂ) (zl : ℝ)
    (hd : ∏ k, (1 + x k * z k) + ∏ k, (1 - x k * z k) ≠ 0) :
    nFact w z x wl zl =
      (∏ k, (1 + x k * z k)) / (∏ k, (1 + x k * z k) + ∏ k, (1 - x k * z k)) * ((1 + (∏ k, x k) * zl) / 2) +
        (∏ k, (1 - x k * z k)) / (∏ k, (1 + x k * z k) + ∏ k, (1 - x k * z k)) * ((1 - (∏ k, x k) * zl) / 2) +
          ((∏ k, w k) * wl).re / (∏ k, (1 + x k * z k) + ∏ k, (1 - x k * z k)) := by
  unfold nFact
  generalize ∏ k, (1 + x k * z k) = A at hd ⊢
  generalize ∏ k, (1 - x k * z k) = B at hd ⊢
  field_simp; ring

end OneEnd

/-! ## W states

`(|001⟩ + |010⟩ + |100⟩)/√3`, with settings anywhere (`w_quantum`).

* **Its relations are pairwise.** The joint depends on the settings through `Re(wⱼ conj wₖ)` and the axis parts, not
  through the product of all three planes as GHZ does.
* **Its local symmetries are a common rotation** (`w_phase_symm`), and among diagonal ones only a common rotation
  (`w_diag_symm`); there is no flip. The photon is one angle shared by all three, and it drops out of each pair as
  Alice's `ap` and Bob's `pb` do (`w_compare`), so the meeting reads the distribution from the records (`w_records`).
* **Each end alone** is Malus's law at a third of the strength (`w_single`); **a pair** carries
  `(2/3) Re(wⱼ conj wₖ) − zⱼ zₖ/3` (`w_pair`).
* **Two ends cannot both be read locally from the common photon**: on the axis W never has two ends both `−`, while
  each is `−` a third of the time (`w_poles`), and clicks read from a shared photon cannot do that for every frame
  (`w_two_local_impossible`). So one end is local and the other two are set at the meeting, whose draw is a
  distribution (`w_cond_sum`).
-/
section WState

open Complex ComplexConjugate

/-- `|001⟩ + |010⟩ + |100⟩`, unnormalized. -/
def wVec : (Fin 2 × Fin 2) × Fin 2 → ℂ := fun i => if i.1.1.val + i.1.2.val + i.2.val = 1 then 1 else 0

/-- The quantum joint distribution of W with settings anywhere. -/
noncomputable def wJoint (w₁ w₂ w₃ : ℂ) (z₁ z₂ z₃ x₁ x₂ x₃ : ℝ) : ℝ :=
  (1 + (x₁ * z₁ + x₂ * z₂ + x₃ * z₃) / 3 +
    x₁ * x₂ * (2 / 3 * (w₁ * conj w₂).re - z₁ * z₂ / 3) + x₁ * x₃ * (2 / 3 * (w₁ * conj w₃).re - z₁ * z₃ / 3) +
    x₂ * x₃ * (2 / 3 * (w₂ * conj w₃).re - z₂ * z₃ / 3) +
    x₁ * x₂ * x₃ * (-(z₁ * z₂ * z₃) + 2 / 3 * (z₁ * (w₂ * conj w₃).re + z₂ * (w₁ * conj w₃).re +
      z₃ * (w₁ * conj w₂).re))) / 8

/-- **The quantum prediction for W.** -/
theorem w_quantum (w₁ w₂ w₃ : ℂ) (z₁ z₂ z₃ x₁ x₂ x₃ : ℝ) :
    (1 / 3 : ℂ) * dotProduct wVec
      (Matrix.mulVec (Matrix.kronecker (Matrix.kronecker (projB x₁ w₁ z₁) (projB x₂ w₂ z₂)) (projB x₃ w₃ z₃))
        wVec) = wJoint w₁ w₂ w₃ z₁ z₂ z₃ x₁ x₂ x₃ := by
  simp only [dotProduct, Matrix.mulVec, Matrix.kronecker, Matrix.kroneckerMap, Fintype.sum_prod_type,
    Fin.sum_univ_two, wVec, projB, wJoint]
  apply Complex.ext <;> simp [mul_re, mul_im] <;> ring

/-- **A common rotation leaves W** (up to a phase). -/
theorem w_phase_symm (t : ℂ) :
    Matrix.mulVec (Matrix.kronecker (Matrix.kronecker (!![1, 0; 0, t] : Matrix (Fin 2) (Fin 2) ℂ) !![1, 0; 0, t])
      !![1, 0; 0, t]) wVec = t • wVec := by
  funext ⟨⟨i, j⟩, k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Matrix.mulVec, dotProduct, Matrix.kronecker, Matrix.kroneckerMap, Fintype.sum_prod_type,
      Fin.sum_univ_two, wVec]

/-- **And only a common one**: a diagonal local symmetry of W turns every end by the same relative phase. -/
theorem w_diag_symm {u₁ v₁ u₂ v₂ u₃ v₃ c : ℂ} (h₁ : u₁ ≠ 0) (h₃ : u₃ ≠ 0)
    (h : Matrix.mulVec (Matrix.kronecker (Matrix.kronecker (!![u₁, 0; 0, v₁] : Matrix (Fin 2) (Fin 2) ℂ)
      !![u₂, 0; 0, v₂]) !![u₃, 0; 0, v₃]) wVec = c • wVec) :
    v₁ * u₂ = v₂ * u₁ ∧ v₂ * u₃ = v₃ * u₂ := by
  have e1 := congrFun h ((0, 0), 1)
  have e2 := congrFun h ((0, 1), 0)
  have e3 := congrFun h ((1, 0), 0)
  simp [Matrix.mulVec, dotProduct, Matrix.kronecker, Matrix.kroneckerMap, Fintype.sum_prod_type,
    Fin.sum_univ_two, wVec] at e1 e2 e3
  constructor
  · have : u₃ * (v₁ * u₂ - v₂ * u₁) = 0 := by linear_combination e3 - e2
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 h₃
    · linear_combination h0
  · have : u₁ * (v₂ * u₃ - v₃ * u₂) = 0 := by linear_combination e2 - e1
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 h₁
    · linear_combination h0

/-- **The middle drops out of each pair**: a common photon leaves `Re(wⱼ conj wₖ)`, as Alice's `ap` and Bob's `pb`. -/
theorem w_compare {t : ℂ} (ht : normSq t = 1) (wj wk : ℂ) : (t * wj * conj (t * wk)).re = (wj * conj wk).re := by
  rw [map_mul, show t * wj * (conj t * conj wk) = (t * conj t) * (wj * conj wk) by ring, mul_conj, ht]; simp

/-- **The meeting reads the distribution from the records.** -/
theorem w_records {t : ℂ} (ht : normSq t = 1) (w₁ w₂ w₃ : ℂ) (z₁ z₂ z₃ x₁ x₂ x₃ : ℝ) :
    wJoint (t * w₁) (t * w₂) (t * w₃) z₁ z₂ z₃ x₁ x₂ x₃ = wJoint w₁ w₂ w₃ z₁ z₂ z₃ x₁ x₂ x₃ := by
  simp only [wJoint, w_compare ht]

/-- **Each end alone**: Malus's law at a third of the strength. -/
theorem w_single (w₁ w₂ w₃ : ℂ) (z₁ z₂ z₃ x₁ : ℝ) :
    wJoint w₁ w₂ w₃ z₁ z₂ z₃ x₁ 1 1 + wJoint w₁ w₂ w₃ z₁ z₂ z₃ x₁ 1 (-1) + wJoint w₁ w₂ w₃ z₁ z₂ z₃ x₁ (-1) 1 +
      wJoint w₁ w₂ w₃ z₁ z₂ z₃ x₁ (-1) (-1) = (1 + x₁ * z₁ / 3) / 2 := by
  unfold wJoint; ring

/-- **A pair**: the relation `(2/3) Re(w₁ conj w₂)` in the plane, `−z₁ z₂/3` along the axis. -/
theorem w_pair (w₁ w₂ w₃ : ℂ) (z₁ z₂ z₃ x₁ x₂ : ℝ) :
    wJoint w₁ w₂ w₃ z₁ z₂ z₃ x₁ x₂ 1 + wJoint w₁ w₂ w₃ z₁ z₂ z₃ x₁ x₂ (-1) =
      (1 + (x₁ * z₁ + x₂ * z₂) / 3 + x₁ * x₂ * (2 / 3 * (w₁ * conj w₂).re - z₁ * z₂ / 3)) / 4 := by
  unfold wJoint; ring

/-- **On the axis two ends are never both `−`**, while each is `−` a third of the time. -/
theorem w_poles (w₃ : ℂ) (z₃ : ℝ) :
    wJoint 0 0 w₃ 1 1 z₃ (-1) (-1) 1 + wJoint 0 0 w₃ 1 1 z₃ (-1) (-1) (-1) = 0 ∧
      (1 + (-1) * 1 / 3) / 2 = (1 / 3 : ℝ) := by
  rw [w_pair]; constructor <;> simp <;> norm_num

/-- **Two ends of W cannot both be read locally from a common photon**: if each end's click is `−` with a
probability that depends only on its own record, the record being the common photon `t` times the end's frame, and
each is `−` a third of the time whatever its frame, then for some pair of frames both are `−` together, which on the
axis W never allows (`w_poles`). -/
theorem w_two_local_impossible {G : Type*} [Group G] [Fintype G] (p₁ p₂ : G → ℝ) (hp₁ : ∀ a, 0 ≤ p₁ a)
    (hp₂ : ∀ a, 0 ≤ p₂ a) (hm₁ : ∀ c, ∑ t, p₁ (t * c) = Fintype.card G / 3)
    (hm₂ : ∀ c, ∑ t, p₂ (t * c) = Fintype.card G / 3)
    (hzero : ∀ c₁ c₂, ∑ t, p₁ (t * c₁) * p₂ (t * c₂) = 0) : False := by
  have key : ∀ a b, p₁ a * p₂ b = 0 := by
    intro a b
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => mul_nonneg (hp₁ _) (hp₂ _))).mp (hzero 1 (a⁻¹ * b)) a
      (Finset.mem_univ a)
    simpa [mul_assoc] using h
  have hprod : (∑ a, p₁ a) * (∑ b, p₂ b) = 0 := by
    rw [Finset.sum_mul_sum]; simp [key]
  have h1 : ∑ a, p₁ a = Fintype.card G / 3 := by simpa using hm₁ 1
  have h2 : ∑ b, p₂ b = Fintype.card G / 3 := by simpa using hm₂ 1
  rw [h1, h2] at hprod
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  nlinarith

/-- The meeting's draw is a distribution: given the local end's result, the four results of the other two sum to
one. -/
theorem w_cond_sum (w₁ w₂ w₃ : ℂ) (z₁ z₂ z₃ x₁ : ℝ) (h : (1 + x₁ * z₁ / 3) / 2 ≠ 0) :
    (wJoint w₁ w₂ w₃ z₁ z₂ z₃ x₁ 1 1 + wJoint w₁ w₂ w₃ z₁ z₂ z₃ x₁ 1 (-1) + wJoint w₁ w₂ w₃ z₁ z₂ z₃ x₁ (-1) 1 +
      wJoint w₁ w₂ w₃ z₁ z₂ z₃ x₁ (-1) (-1)) / ((1 + x₁ * z₁ / 3) / 2) = 1 := by
  rw [w_single]; exact div_self h

end WState

/-! ## In space: spin-1/2 on quaternions

A vector of space is a pure quaternion, and the geometric product of two is `u v = −(u * v)`, whose scalar part is
`u · v`. Settings may now point anywhere.

* **The middle drops out** (`compare3`).
* **The probability is `(1 + a · b)/2 = cos²(θ/2)`** for Bloch directions `θ` apart, the spin-1/2 rule
  (`pSame3_eq`, `born3`).
* **No four settings give more than `2√2`** (`chsh3_le`).
-/

section Space

open Quaternion

/-- The geometric product of two vectors of space. -/
noncomputable def gp3 (u v : ℍ[ℝ]) : ℍ[ℝ] := -(u * v)

/-- The dot product of the vector parts. -/
noncomputable def dot3 (u v : ℍ[ℝ]) : ℝ := u.imI * v.imI + u.imJ * v.imJ + u.imK * v.imK

theorem gp3_re {u v : ℍ[ℝ]} (hu : u.re = 0) (hv : v.re = 0) : (gp3 u v).re = dot3 u v := by
  simp [gp3, dot3, re_mul, hu, hv]; ring

/-- **The middle drops out** in space. -/
theorem compare3 (a b : ℍ[ℝ]) {p : ℍ[ℝ]} (hp : p.re = 0) (hn : normSq p = 1) :
    gp3 a p * gp3 p b = gp3 a b := by
  have h : p * p = -1 := by
    have := (sq_eq_neg_normSq (a := p)).mpr hp
    rw [sq, hn] at this; simpa using this
  simp only [gp3, neg_mul_neg]
  rw [mul_assoc, ← mul_assoc p, h]; simp

/-- The rotor `(1 + M)/|1 + M|` in space. -/
noncomputable def rotor3 (M : ℍ[ℝ]) : ℍ[ℝ] := (√(normSq (1 + M)))⁻¹ • (1 + M)

/-- The probability of "same". -/
noncomputable def pSame3 (M : ℍ[ℝ]) : ℝ := (rotor3 M).re ^ 2

theorem pSame3_eq {M : ℍ[ℝ]} (hM : normSq M = 1) : pSame3 M = (1 + M.re) / 2 := by
  have hn : normSq (1 + M) = 2 * (1 + M.re) := by
    rw [normSq_add, hM]; simp; ring
  have hpos : 0 ≤ 2 * (1 + M.re) := hn ▸ normSq_nonneg
  simp only [pSame3, rotor3, re_smul, smul_eq_mul, mul_pow, inv_pow, hn, Real.sq_sqrt hpos]
  simp only [re_add, re_one]
  rcases eq_or_ne (1 + M.re) 0 with h | h
  · simp [h]
  · field_simp

theorem normSq_gp3 {a b : ℍ[ℝ]} (ha : normSq a = 1) (hb : normSq b = 1) : normSq (gp3 a b) = 1 := by
  rw [gp3, normSq_neg, map_mul, ha, hb, one_mul]

/-- **The spin-1/2 rule from the comparison**: `(1 + a · b)/2`, whatever photon was emitted. -/
theorem pSame3_compare {a p b : ℍ[ℝ]} (ha : a.re = 0) (hb : b.re = 0) (hp : p.re = 0) (han : normSq a = 1)
    (hbn : normSq b = 1) (hpn : normSq p = 1) : pSame3 (gp3 a p * gp3 p b) = (1 + dot3 a b) / 2 := by
  rw [compare3 a b hp hpn, pSame3_eq (normSq_gp3 han hbn), gp3_re ha hb]

/-- **`cos²(θ/2)`** for Bloch directions `θ` apart. -/
theorem born3 {a p b : ℍ[ℝ]} (ha : a.re = 0) (hb : b.re = 0) (hp : p.re = 0) (han : normSq a = 1)
    (hbn : normSq b = 1) (hpn : normSq p = 1) {θ : ℝ} (hθ : dot3 a b = Real.cos θ) :
    pSame3 (gp3 a p * gp3 p b) = Real.cos (θ / 2) ^ 2 := by
  rw [pSame3_compare ha hb hp han hbn hpn, hθ, Real.cos_sq (θ / 2), show 2 * (θ / 2) = θ by ring]; ring

/-- The correlation in space. -/
noncomputable def corr3 (a b : ℍ[ℝ]) : ℝ := 2 * pSame3 (gp3 a b) - 1

theorem corr3_eq {a b : ℍ[ℝ]} (ha : a.re = 0) (hb : b.re = 0) (han : normSq a = 1) (hbn : normSq b = 1) :
    corr3 a b = dot3 a b := by
  rw [corr3, pSame3_eq (normSq_gp3 han hbn), gp3_re ha hb]; ring

theorem sum_le_two_sqrt_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 + y ^ 2 = 4) : x + y ≤ 2 * √2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y - 2 * √2)]
theorem dot3_self_nonneg (z : ℍ[ℝ]) : 0 ≤ dot3 z z := by
  simp only [dot3]; nlinarith [mul_self_nonneg z.imI, mul_self_nonneg z.imJ, mul_self_nonneg z.imK]


theorem dot3_le {a : ℍ[ℝ]} (ha : a.re = 0) (han : normSq a = 1) (z : ℍ[ℝ]) :
    dot3 a z ≤ √(dot3 z z) := by
  rw [normSq_def', ha] at han
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  simp only [dot3] at *
  nlinarith [sq_nonneg (a.imI * z.imJ - a.imJ * z.imI), sq_nonneg (a.imI * z.imK - a.imK * z.imI),
    sq_nonneg (a.imJ * z.imK - a.imK * z.imJ)]

/-- **No four settings in space give more than `2√2`.** -/
theorem chsh3_le {a a' b b' : ℍ[ℝ]} (ha : a.re = 0) (ha' : a'.re = 0) (hb : b.re = 0) (hb' : b'.re = 0)
    (han : normSq a = 1) (han' : normSq a' = 1) (hbn : normSq b = 1) (hbn' : normSq b' = 1) :
    corr3 a b - corr3 a b' + corr3 a' b + corr3 a' b' ≤ 2 * √2 := by
  rw [corr3_eq ha hb han hbn, corr3_eq ha hb' han hbn', corr3_eq ha' hb han' hbn, corr3_eq ha' hb' han' hbn']
  have e1 : dot3 a b - dot3 a b' = dot3 a (b - b') := by simp [dot3]; ring
  have e2 : dot3 a' b + dot3 a' b' = dot3 a' (b + b') := by simp [dot3]; ring
  have h1 := dot3_le ha han (b - b')
  have h2 := dot3_le ha' han' (b + b')
  have hsum : √(dot3 (b - b') (b - b')) ^ 2 + √(dot3 (b + b') (b + b')) ^ 2 = 4 := by
    rw [normSq_def', hb] at hbn; rw [normSq_def', hb'] at hbn'
    rw [Real.sq_sqrt (dot3_self_nonneg _), Real.sq_sqrt (dot3_self_nonneg _)]
    simp only [dot3, imI_sub, imJ_sub, imK_sub, imI_add, imJ_add, imK_add] at *
    nlinarith
  have := sum_le_two_sqrt_two (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hsum
  linarith

end Space

end CliffordMachine.Rotors
