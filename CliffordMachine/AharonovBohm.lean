import CliffordMachine.Rotors

/-!
# Aharonov–Bohm: the loop is the comparison

An electron goes round a solenoid by two arms and the arms meet at a detector. The magnetic field is zero on both
arms, yet the fringe at the detector moves with the flux inside. The potential, which has no absolute value, seems
to act where the field does not.

Here a potential is a set of **link relations**: a unit complex number `U i` between neighbouring sites `i` and
`i + 1`, the phase a path picks up on that link. A site has no absolute phase. Each site picks its own reference
`g x`, and a link then reads `g i · U i · ḡ(i+1)` (`regauge`). That is the gauge, a site's reference with no meaning
of its own, as the photon's sign has none in the Bell meeting.

* **The middle drops out**: along a path the interior sites' references cancel, `ḡ x g x = 1`, and only the ends'
  remain (`transport_regauge`). This is `(a p)(p b) = a b` with a site in place of the photon.
* **An open path carries nothing**: every arm alone can be gauged to links of `1` (`open_pure_gauge`). Nothing on one
  arm is a fact.
* **A loop carries one number**: round a closed loop the ends are one site, so the transport is gauge invariant
  (`loop_regauge`), and the loop can be gauged to `1` exactly when its transport is `1` (`loop_pure_iff`).
* **The interferometer**: the two arms' transports `P` and `Q` share their ends. The detector reads the two
  histories added, `|(P + Q)/2|²`, which is `⟨R⟩₀²` of the relation `Q̄ P` (`ab_fringe`): the loop, out along one arm
  and back along the other. It is gauge invariant (`ab_gauge`, `ab_loop_gauge`), and both arms can be gauged to `1`
  at once exactly when the loop is `1` (`ab_arms_pure_iff`).

So the flux is not on either arm. It is the relation between the two arms' records, seen only where they meet, by the
same rotor rule as the Bell meeting. With `Q̄ P = e^{iΦ}` the detector reads `(1 + cos Φ)/2`.
-/

namespace CliffordMachine.AharonovBohm

open Complex ComplexConjugate Finset
open CliffordMachine.Rotors (gp pSame pSame_eq normSq_of_norm normSq_gp unit_re_im)

/-- Transport along a path of `n` links: the product of the link relations. -/
def transport (U : ℕ → ℂ) (n : ℕ) : ℂ := ∏ i ∈ range n, U i

/-- A gauge: site `x` takes its own reference `g x`, and link `i`, from site `i` to `i + 1`, reads
`g i · U i · ḡ(i+1)`. -/
def regauge (g U : ℕ → ℂ) : ℕ → ℂ := fun i => g i * U i * conj (g (i + 1))

theorem transport_succ (U : ℕ → ℂ) (n : ℕ) : transport U (n + 1) = transport U n * U n :=
  prod_range_succ _ _

theorem conj_mul_self_unit {z : ℂ} (h : ‖z‖ = 1) : conj z * z = 1 := by
  rw [mul_comm, mul_conj, normSq_of_norm h, ofReal_one]

theorem norm_transport {U : ℕ → ℂ} (hU : ∀ i, ‖U i‖ = 1) (n : ℕ) : ‖transport U n‖ = 1 := by
  rw [transport, norm_prod]; exact prod_eq_one (fun i _ => hU i)

/-- **The middle drops out**: along a path, the interior sites' references cancel and only the ends' remain. -/
theorem transport_regauge {g : ℕ → ℂ} (hg : ∀ i, ‖g i‖ = 1) (U : ℕ → ℂ) (n : ℕ) :
    transport (regauge g U) n = g 0 * transport U n * conj (g n) := by
  induction n with
  | zero =>
    simp only [transport, range_zero, prod_empty, mul_one]
    rw [mul_conj, normSq_of_norm (hg 0), ofReal_one]
  | succ n ih =>
    rw [transport_succ, ih, transport_succ, regauge]
    linear_combination (g 0 * transport U n * U n * conj (g (n + 1))) * conj_mul_self_unit (hg n)

/-- **An open path carries nothing**: every path can be gauged to links of `1`, starting from the reference `1`. -/
theorem open_pure_gauge {U : ℕ → ℂ} (hU : ∀ i, ‖U i‖ = 1) :
    ∃ g : ℕ → ℂ, (∀ i, ‖g i‖ = 1) ∧ g 0 = 1 ∧ ∀ i, regauge g U i = 1 := by
  refine ⟨transport U, norm_transport hU, by simp [transport], fun i => ?_⟩
  rw [regauge, ← transport_succ, mul_conj, normSq_of_norm, ofReal_one]
  exact norm_transport hU _

/-- **A loop carries one number**: with the ends one site, the transport round the loop is gauge invariant. -/
theorem loop_regauge {g : ℕ → ℂ} (hg : ∀ i, ‖g i‖ = 1) (U : ℕ → ℂ) {n : ℕ} (hn : g n = g 0) :
    transport (regauge g U) n = transport U n := by
  rw [transport_regauge hg, hn]
  linear_combination transport U n * conj_mul_self_unit (hg 0)

/-- A loop can be gauged to links of `1` exactly when its transport is `1`. -/
theorem loop_pure_iff {U : ℕ → ℂ} (hU : ∀ i, ‖U i‖ = 1) (n : ℕ) :
    (∃ g : ℕ → ℂ, (∀ i, ‖g i‖ = 1) ∧ g n = g 0 ∧ ∀ i < n, regauge g U i = 1) ↔ transport U n = 1 := by
  constructor
  · rintro ⟨g, hg, hn, h1⟩
    rw [← loop_regauge hg U hn, transport]
    exact prod_eq_one (fun i hi => h1 i (mem_range.mp hi))
  · intro h
    obtain ⟨g, hg, h0, h1⟩ := open_pure_gauge hU
    refine ⟨g, hg, ?_, fun i _ => h1 i⟩
    have e := transport_regauge hg U n
    rw [show transport (regauge g U) n = 1 from prod_eq_one (fun i _ => h1 i), h, h0, one_mul, one_mul] at e
    have := congrArg conj e
    rw [conj_conj, map_one] at this
    rw [← this, h0]

/-- **The fringe is the loop's rotor rule**: two histories with unit transports `P` and `Q` added at the detector read
`⟨R⟩₀²` of the loop `Q̄ P`. -/
theorem ab_fringe {P Q : ℂ} (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) : normSq ((P + Q) / 2) = pSame (gp Q P) := by
  rw [pSame_eq (normSq_gp hQ hP)]
  have uP := unit_re_im hP
  have uQ := unit_re_im hQ
  simp only [normSq_apply, gp, div_re, div_im, add_re, add_im, mul_re, conj_re, conj_im]
  norm_num
  linear_combination (1 / 4) * uP + (1 / 4) * uQ

/-- **The detector is gauge invariant**: gauges on the two arms that agree at the shared ends leave its reading. -/
theorem ab_gauge {g h U V : ℕ → ℂ} (hg : ∀ i, ‖g i‖ = 1) (hh : ∀ i, ‖h i‖ = 1) {n m : ℕ} (h0 : h 0 = g 0)
    (hm : h m = g n) :
    normSq ((transport (regauge g U) n + transport (regauge h V) m) / 2) =
      normSq ((transport U n + transport V m) / 2) := by
  rw [transport_regauge hg, transport_regauge hh, h0, hm,
    show g 0 * transport U n * conj (g n) + g 0 * transport V m * conj (g n) =
      g 0 * (transport U n + transport V m) * conj (g n) by ring, map_div₀, map_div₀, map_mul,
    map_mul, normSq_conj, normSq_of_norm (hg 0), normSq_of_norm (hg n)]
  ring

/-- The loop, out along one arm and back along the other, is gauge invariant. -/
theorem ab_loop_gauge {g h U V : ℕ → ℂ} (hg : ∀ i, ‖g i‖ = 1) (hh : ∀ i, ‖h i‖ = 1) {n m : ℕ} (h0 : h 0 = g 0)
    (hm : h m = g n) :
    gp (transport (regauge h V) m) (transport (regauge g U) n) = gp (transport V m) (transport U n) := by
  have hn' : g n * conj (g n) = 1 := by rw [mul_conj, normSq_of_norm (hg n), ofReal_one]
  rw [transport_regauge hg, transport_regauge hh, h0, hm, gp, gp]
  simp only [map_mul, conj_conj]
  linear_combination (conj (transport V m) * transport U n * (g n * conj (g n))) * conj_mul_self_unit (hg 0) +
    (conj (transport V m) * transport U n) * hn'

/-- **Both arms are pure gauge at once exactly when the loop is `1`**: each arm alone always is (`open_pure_gauge`),
but with shared ends the two together carry the loop. -/
theorem ab_arms_pure_iff {U V : ℕ → ℂ} (hU : ∀ i, ‖U i‖ = 1) (hV : ∀ i, ‖V i‖ = 1) (n m : ℕ) :
    (∃ g h : ℕ → ℂ, (∀ i, ‖g i‖ = 1) ∧ (∀ i, ‖h i‖ = 1) ∧ h 0 = g 0 ∧ h m = g n ∧
      (∀ i < n, regauge g U i = 1) ∧ ∀ i < m, regauge h V i = 1) ↔
      gp (transport V m) (transport U n) = 1 := by
  constructor
  · rintro ⟨g, h, hg, hh, h0, hm, hU1, hV1⟩
    rw [← ab_loop_gauge hg hh h0 hm, transport, transport, prod_eq_one (fun i hi => hU1 i (mem_range.mp hi)),
      prod_eq_one (fun i hi => hV1 i (mem_range.mp hi)), gp, map_one, one_mul]
  · intro hl
    refine ⟨transport U, transport V, norm_transport hU, norm_transport hV, by simp [transport], ?_,
      fun i _ => ?_, fun i _ => ?_⟩
    · have := congrArg (transport V m * ·) hl
      simp only [gp, mul_one, ← mul_assoc] at this
      rw [mul_conj, normSq_of_norm (norm_transport hV m), ofReal_one, one_mul] at this
      exact this.symm
    · rw [regauge, ← transport_succ, mul_conj, normSq_of_norm, ofReal_one]
      exact norm_transport hU _
    · rw [regauge, ← transport_succ, mul_conj, normSq_of_norm, ofReal_one]
      exact norm_transport hV _

end CliffordMachine.AharonovBohm
