import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Three outcomes from two pairs of distinctions

A distinction squares to `1` and has two outcomes. Take two pairs, `a, b` and `g, h`: swapping the order flips the sign
within a pair and changes nothing across pairs (`TwoPairs`). Let `c² + s² = 1`, and let one relation on the second
pair be certain, `c g + s h = 1`. Ask two questions:

* `M = c g − s a h` (`first`). If `M = −1`, stop: outcome 1.
* `W = b g` (`second`), if `M = 1`: outcomes 2 and 3.

Both are distinctions and they commute (`first_sq`, `second_sq`, `first_second`), so the three outcomes exclude each
other and add to `1` (`outcomes_total`, `outcomes_exclusive`). Seen by `a, b` alone, given the certain relation, they
are `(s²/2)(1 + a)` and `((1 + c²) − s² a ± 2c b)/4` (`seen_one`, `seen_two`, `seen_three`): the directions `(1, 0)`
and `(−s², ±2c)/(1 + c²)`, which are unit (`direction_unit`). With `(3/5, 4/5)` they are `(1, 0)` and `(−8/17, ±15/17)`.

**The squared rule follows from these measurements alone** (`rule_of_outcomes`). Let `E x` be the correlation of two
ends at an angle `x`, a function of the angle only, the same either way round, with `E 0 = 1`. Suppose that for each of
these measurements there are *some* frequencies with which its outcomes occur, so that the far end's list stays even
whatever it measures. Then `E = cos`, and the probability of agreement is `cos²(x/2)` (`agreement_of_outcomes`). The
frequencies are not assumed to be the weights above, and no continuity is assumed. The reason is short: the unknown
frequencies cancel and leave `E (β + φ) + E (β − φ) = 2 E φ E β`, the addition rule of the cosine, with `E φ ≤ 0` past a
right angle because frequencies are not negative (`addition`).

Taken, not derived: that there is a second pair, that a relation on it is certain, that a mixture of perpendicular
distinctions is a distinction for every `(c, s)`, that finding an outcome leaves the far end related to its direction,
and that the far list is even whatever is measured.
-/

namespace CliffordMachine.ThreeOutcomes

open Real

/-! ## The measurement -/

/-- Two pairs of distinctions: the order flips the sign within a pair and does not matter across pairs. -/
structure TwoPairs {A : Type*} [Ring A] (a b g h : A) : Prop where
  aa : a * a = 1
  bb : b * b = 1
  gg : g * g = 1
  hh : h * h = 1
  ba : b * a = -(a * b)
  hg : h * g = -(g * h)
  ga : g * a = a * g
  gb : g * b = b * g
  ha : h * a = a * h
  hb : h * b = b * h

section Algebra

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- The first question, `c g − s a h`. -/
def first (c s : K) (a g h : A) : A := c • g - s • (a * h)

/-- The second question, `b g`. -/
def second (b g : A) : A := b * g

/-- The certain relation `c g + s h = 1`, as the projection onto where it holds. -/
def given (c s : K) (g h : A) : A := (1 / 2 : K) • (1 + c • g + s • h)

/-- Outcome 1: the first question answers `−1`. -/
def one' (K : Type*) {A : Type*} [Field K] [Ring A] [Algebra K A] (M : A) : A := (1 / 2 : K) • (1 - M)

/-- Outcomes 2 and 3: the first question answers `1`, and the second `ε`. -/
def two' (K : Type*) {A : Type*} [Field K] [Ring A] [Algebra K A] (M W : A) : A :=
  (1 / 4 : K) • ((1 + M) * (1 + W))

private theorem assoc' {x y z : A} (h : x * y = z) (w : A) : x * (y * w) = z * w := by rw [← mul_assoc, h]

/-- Expand, put every word in the order `a b g h`, and compare coefficients. -/
local macro "words" t:term : tactic => `(tactic| (
  have H := $t
  simp only [first, second, given, one', two', mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_one, one_mul, mul_assoc, neg_mul, mul_neg, smul_neg, neg_neg,
    H.aa, H.bb, H.gg, H.hh, H.ba, H.hg, H.ga, H.gb, H.ha, H.hb,
    assoc' H.aa, assoc' H.bb, assoc' H.gg, assoc' H.hh, assoc' H.ba, assoc' H.hg, assoc' H.ga, assoc' H.gb,
    assoc' H.ha, assoc' H.hb]))

variable {a b g h : A} {c s : K}

/-- **The first question is a distinction.** -/
theorem first_sq (H : TwoPairs a b g h) (hcs : c ^ 2 + s ^ 2 = 1) : first c s a g h * first c s a g h = 1 := by
  words H
  match_scalars <;> grind

/-- **The second question is a distinction.** -/
theorem second_sq (H : TwoPairs a b g h) : second b g * second b g = 1 := by
  words H

/-- **Their order does not matter.** -/
theorem first_second (H : TwoPairs a b g h) :
    first c s a g h * second b g = second b g * first c s a g h := by
  words H

/-- The certain relation is a projection. -/
theorem given_sq [CharZero K] (H : TwoPairs a b g h) (hcs : c ^ 2 + s ^ 2 = 1) : given c s g h * given c s g h = given c s g h := by
  words H
  match_scalars <;> grind

/-- **The three outcomes add to `1`**, for any two questions. -/
theorem outcomes_total [CharZero K] (M W : A) : one' K M + two' K M W + two' K M (-W) = 1 := by
  simp only [one', two', mul_add, add_mul, mul_one, one_mul, mul_neg]
  module

/-- **The three outcomes exclude each other**, for any two distinctions that commute. -/
theorem outcomes_exclusive {M W : A} (hM : M * M = 1) (hW : W * W = 1) (hMW : M * W = W * M) :
    one' K M * two' K M W = 0 ∧ one' K M * two' K M (-W) = 0 ∧ two' K M W * two' K M (-W) = 0 := by
  have hWM : W * M = M * W := hMW.symm
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [one', two', mul_add, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
      mul_assoc, mul_neg, hM, hW, hWM, assoc' hM, assoc' hWM]
    module

/-- **Outcome 1 seen by the first pair**: weight `s²/2`, direction `a`. -/
theorem seen_one [CharZero K] (H : TwoPairs a b g h) (hcs : c ^ 2 + s ^ 2 = 1) :
    given c s g h * one' K (first c s a g h) * given c s g h = ((s ^ 2 / 2) • (1 + a)) * given c s g h := by
  words H
  match_scalars <;> grind

/-- **Outcome 2 seen by the first pair**: `((1 + c²) − s² a + 2c b)/4`. -/
theorem seen_two [CharZero K] (H : TwoPairs a b g h) (hcs : c ^ 2 + s ^ 2 = 1) :
    given c s g h * two' K (first c s a g h) (second b g) * given c s g h =
      ((1 / 4 : K) • ((1 + c ^ 2) • (1 : A) - s ^ 2 • a + (2 * c) • b)) * given c s g h := by
  words H
  match_scalars <;> grind

/-- **Outcome 3 seen by the first pair**: `((1 + c²) − s² a − 2c b)/4`. -/
theorem seen_three [CharZero K] (H : TwoPairs a b g h) (hcs : c ^ 2 + s ^ 2 = 1) :
    given c s g h * two' K (first c s a g h) (-second b g) * given c s g h =
      ((1 / 4 : K) • ((1 + c ^ 2) • (1 : A) - s ^ 2 • a - (2 * c) • b)) * given c s g h := by
  words H
  match_scalars <;> grind

end Algebra

/-- The directions of outcomes 2 and 3 are unit. -/
theorem direction_unit {K : Type*} [Field K] {c s : K} (hcs : c ^ 2 + s ^ 2 = 1) :
    (s ^ 2) ^ 2 + (2 * c) ^ 2 = (1 + c ^ 2) ^ 2 := by
  linear_combination (s ^ 2 + 1 - c ^ 2) * hcs

/-- **Two pairs exist**: four whole-number matrices of size 4. -/
theorem twoPairs_exist : TwoPairs (A := Matrix (Fin 4) (Fin 4) ℚ)
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
    !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
  constructor <;> decide +kernel

/-! ## The rule -/

/-- Some frequencies of the three outcomes keep the far list even: outcome 1 at the angle `0`, outcomes 2 and 3 at
`±φ`, and a far end at any `β`. -/
def KeepsEven (E : ℝ → ℝ) (φ : ℝ) : Prop :=
  ∃ t₁ t₂ t₃ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ 0 ≤ t₃ ∧ t₁ + t₂ + t₃ = 1 ∧
    ∀ β, t₁ * E β + t₂ * E (β - φ) + t₃ * E (β + φ) = 0

/-- **The frequencies cancel** and leave the addition rule of the cosine. -/
theorem addition {E : ℝ → ℝ} (hev : ∀ x, E (-x) = E x) (h0 : E 0 = 1) {φ : ℝ} (h : KeepsEven E φ) :
    E φ ≤ 0 ∧ ∀ β, E (β + φ) + E (β - φ) = 2 * E φ * E β := by
  obtain ⟨t₁, t₂, t₃, p₁, p₂, p₃, hs, H⟩ := h
  have hz := H 0
  rw [zero_sub, zero_add, hev, h0] at hz
  have hT : 0 < t₂ + t₃ := by
    rcases (add_nonneg p₂ p₃).lt_or_eq with h | h
    · exact h
    · have e : t₁ = 0 := by linear_combination hz + E φ * h
      linarith
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [mul_pos hT hc]
  · intro β
    have h1 := H β
    have h2 := H (-β)
    rw [hev, show -β - φ = -(β + φ) by ring, show -β + φ = -(β - φ) by ring, hev, hev] at h2
    apply mul_left_cancel₀ hT.ne'
    linear_combination h1 + h2 - 2 * E β * hz

section
variable {E : ℝ → ℝ} (hev : ∀ x, E (-x) = E x) (hper : ∀ x, E (x + 2 * π) = E x) (h0 : E 0 = 1)
  (hE : ∀ φ, π / 2 ≤ φ → φ ≤ π → KeepsEven E φ)
include hev hper h0 hE

/-- The opposite setting has the opposite correlation. -/
theorem opposite (x : ℝ) : E (x + π) = -E x := by
  have hp := pi_pos
  obtain ⟨n, H⟩ := addition hev h0 (hE π (by linarith) le_rfl)
  have h1 := H π
  rw [sub_self, h0, show π + π = 0 + 2 * π by ring, hper, h0] at h1
  have e : E π = -1 := by nlinarith
  have h2 := H x
  have h3 := hper (x - π)
  rw [show x - π + 2 * π = x + π by ring] at h3
  rw [e, ← h3] at h2
  linarith

/-- The addition rule up to a right angle, where the correlation is not negative. -/
theorem addition_acute {φ : ℝ} (h1 : 0 ≤ φ) (h2 : φ ≤ π / 2) :
    0 ≤ E φ ∧ ∀ β, E (β + φ) + E (β - φ) = 2 * E φ * E β := by
  have opp := opposite hev hper h0 hE
  obtain ⟨n, H⟩ := addition hev h0 (hE (π - φ) (by linarith) (by linarith))
  have e : E (π - φ) = -E φ := by rw [show π - φ = -φ + π by ring, opp, hev]
  refine ⟨by linarith, fun β => ?_⟩
  have h := H β
  have e1 := opp (β - φ)
  have e2 := opp (β - (π - φ))
  rw [show β - (π - φ) + π = β + φ by ring] at e2
  rw [e, show β + (π - φ) = β - φ + π by ring, e1] at h
  linarith

/-- The correlation falls from `0` to a half turn. -/
theorem falls {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π) : E y ≤ E x := by
  have opp := opposite hev hper h0 hE
  obtain ⟨p, H⟩ := addition_acute hev hper h0 hE (φ := π / 2 - (y - x) / 2) (by linarith) (by linarith)
  have q : 0 ≤ E ((x + y) / 2 - π / 2) := by
    rcases le_total 0 ((x + y) / 2 - π / 2) with h | h
    · exact (addition_acute hev hper h0 hE h (by linarith)).1
    · rw [← hev]
      exact (addition_acute hev hper h0 hE (by linarith) (by linarith)).1
  have h := H ((x + y) / 2 - π / 2)
  have e := opp (y - π)
  rw [show y - π + π = y by ring] at e
  rw [show (x + y) / 2 - π / 2 + (π / 2 - (y - x) / 2) = x by ring,
    show (x + y) / 2 - π / 2 - (π / 2 - (y - x) / 2) = y - π by ring] at h
  nlinarith [mul_nonneg p q]

/-- The cosine at each halving of a half turn. -/
theorem halvings (n : ℕ) : E (π / 2 ^ n) = cos (π / 2 ^ n) := by
  have hp := pi_pos
  induction n with
  | zero =>
    have h := opposite hev hper h0 hE 0
    rw [zero_add, h0] at h
    simpa using h
  | succ n ih =>
    have e : π / 2 ^ n = π / 2 ^ (n + 1) + π / 2 ^ (n + 1) := by rw [pow_succ]; field_simp; ring
    have hle : π / 2 ^ (n + 1) ≤ π / 2 := by
      apply div_le_div_of_nonneg_left hp.le (by norm_num)
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos : 0 ≤ π / 2 ^ (n + 1) := by positivity
    obtain ⟨p, H⟩ := addition_acute hev hper h0 hE hpos hle
    have h := H (π / 2 ^ (n + 1))
    rw [sub_self, h0, ← e, ih, e, ← two_mul, cos_two_mul] at h
    have q : 0 ≤ cos (π / 2 ^ (n + 1)) := cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩
    nlinarith

/-- The cosine at every multiple of a small enough step. -/
theorem multiples {δ : ℝ} (h1 : 0 ≤ δ) (h2 : δ ≤ π / 2) (hδ : E δ = cos δ) (k : ℕ) :
    E (k * δ) = cos (k * δ) ∧ E ((k + 1 : ℕ) * δ) = cos ((k + 1 : ℕ) * δ) := by
  obtain ⟨-, H⟩ := addition_acute hev hper h0 hE h1 h2
  induction k with
  | zero => simp [h0, hδ]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h := H ((k + 1 : ℕ) * δ)
    rw [show ((k + 1 : ℕ) : ℝ) * δ - δ = k * δ by push_cast; ring, ih.1, ih.2, hδ] at h
    have t := cos_add ((k + 1 : ℕ) * δ) δ
    have u := cos_sub ((k + 1 : ℕ) * δ) δ
    rw [show ((k + 1 : ℕ) : ℝ) * δ - δ = k * δ by push_cast; ring] at u
    rw [show ((k + 1 + 1 : ℕ) : ℝ) * δ = (k + 1 : ℕ) * δ + δ by push_cast; ring]
    linarith

/-- The cosine from `0` to a half turn, squeezed between multiples. -/
theorem half_turn {x : ℝ} (hx : 0 ≤ x) (hxp : x ≤ π) : E x = cos x := by
  have hp := pi_pos
  rcases hxp.eq_or_lt with rfl | hlt
  · simpa using halvings hev hper h0 hE 0
  have key : ∀ n : ℕ, |E x - cos x| ≤ π / 2 ^ (n + 1) := by
    intro n
    set δ := π / 2 ^ (n + 1) with hδ
    have hpos : 0 < δ := by positivity
    have hle : δ ≤ π / 2 := by
      apply div_le_div_of_nonneg_left hp.le (by norm_num)
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    set k := ⌊x / δ⌋₊ with hk
    have k1 : k * δ ≤ x := (le_div_iff₀ hpos).1 (Nat.floor_le (by positivity))
    have k2 : x < (k + 1 : ℕ) * δ := by
      have := Nat.lt_floor_add_one (x / δ)
      rw [div_lt_iff₀ hpos] at this
      push_cast; exact this
    have k3 : ((k + 1 : ℕ) : ℝ) * δ ≤ π := by
      have e : (2 ^ (n + 1) : ℝ) * δ = π := by rw [hδ]; field_simp
      have : (k : ℝ) < (2 ^ (n + 1) : ℕ) := by
        push_cast
        by_contra hc
        push Not at hc
        nlinarith [mul_le_mul_of_nonneg_right hc hpos.le]
      have : k + 1 ≤ 2 ^ (n + 1) := by exact_mod_cast this
      have : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ (n + 1) := by exact_mod_cast this
      nlinarith [mul_le_mul_of_nonneg_right this hpos.le]
    obtain ⟨m1, m2⟩ := multiples hev hper h0 hE hpos.le hle (halvings hev hper h0 hE (n + 1)) k
    have a1 := falls hev hper h0 hE (by positivity) k1 hxp
    have a2 := falls hev hper h0 hE hx k2.le k3
    have b1 := cos_le_cos_of_nonneg_of_le_pi (by positivity) hxp k1
    have b2 := cos_le_cos_of_nonneg_of_le_pi hx k3 k2.le
    have l := abs_cos_sub_cos_le (k * δ) ((k + 1 : ℕ) * δ)
    have l' : |(k : ℝ) * δ - (k + 1 : ℕ) * δ| = δ := by
      rw [show (k : ℝ) * δ - (k + 1 : ℕ) * δ = -δ by push_cast; ring, abs_neg, abs_of_pos hpos]
    rw [l'] at l
    have l2 := (abs_le.1 l).2
    rw [abs_le]
    constructor <;> linarith
  have lim : Filter.Tendsto (fun n : ℕ => π / 2 ^ (n + 1)) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (π / 2)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [pow_succ, one_div, inv_pow]; field_simp
  have := ge_of_tendsto' lim key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-- The cosine at every angle. -/
theorem every_angle (x : ℝ) : E x = cos x := by
  have hp := pi_pos
  have P : Function.Periodic E (2 * π) := hper
  have e1 := P.sub_int_mul_eq (x := x) (round (x / (2 * π)))
  have e2 := cos_periodic.sub_int_mul_eq (x := x) (round (x / (2 * π)))
  rw [← e1, ← e2]
  set y := x - round (x / (2 * π)) * (2 * π) with hy
  have hb : |y| ≤ π := by
    have h := abs_sub_round (x / (2 * π))
    have e : y = (x / (2 * π) - round (x / (2 * π))) * (2 * π) := by rw [hy]; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    nlinarith
  have a : E |y| = E y := by rcases abs_choice y with h | h <;> rw [h]; exact hev y
  rw [← a, ← cos_abs y]
  exact half_turn hev hper h0 hE (abs_nonneg y) hb
end

/-- Every angle from a right angle to a half turn is the direction of an outcome 2, for some `(c, s)`. -/
theorem direction_exists {φ : ℝ} (h1 : π / 2 ≤ φ) (h2 : φ ≤ π) :
    ∃ c s : ℝ, 0 ≤ c ∧ c ^ 2 + s ^ 2 = 1 ∧ cos φ = -s ^ 2 / (1 + c ^ 2) ∧ sin φ = 2 * c / (1 + c ^ 2) := by
  have hp := pi_pos
  set m := -cos φ with hm
  have m0 : 0 ≤ m := by
    have := cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith)
    linarith
  have m1 : m ≤ 1 := by have := neg_one_le_cos φ; linarith
  have hd : 0 < 1 + m := by linarith
  have hsin : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi (by linarith) h2
  have hsq : sin φ ^ 2 = (1 - m) * (1 + m) := by have := sin_sq_add_cos_sq φ; rw [hm]; linear_combination this
  have hc : (sin φ / (1 + m)) ^ 2 = (1 - m) / (1 + m) := by rw [div_pow, hsq]; field_simp
  have hs : √(2 * m / (1 + m)) ^ 2 = 2 * m / (1 + m) := sq_sqrt (by positivity)
  have hk : 1 + (1 - m) / (1 + m) = 2 / (1 + m) := by field_simp; ring
  refine ⟨sin φ / (1 + m), √(2 * m / (1 + m)), by positivity, ?_, ?_, ?_⟩
  · rw [hc, hs]; field_simp; ring
  · rw [hc, hs, hk]
    have : cos φ = -m := by rw [hm]; ring
    rw [this]; field_simp
  · rw [hc, hk]; field_simp

/-- **The squared rule from three outcomes.** Let the correlation of the two ends be a function `E` of the angle
between their settings, the same either way round, with equal settings agreeing. Suppose that for every measurement
built from two pairs, `(c, s)` with outcomes 2 and 3 at the angles `±φ`, *some* frequencies of the outcomes keep the far
list even at every setting. Then `E` is the cosine. The frequencies are not given, and no continuity is assumed. -/
theorem rule_of_outcomes {E : ℝ → ℝ} (hev : ∀ x, E (-x) = E x) (hper : ∀ x, E (x + 2 * π) = E x) (h0 : E 0 = 1)
    (hE : ∀ c s φ : ℝ, 0 ≤ c → c ^ 2 + s ^ 2 = 1 → cos φ = -s ^ 2 / (1 + c ^ 2) → sin φ = 2 * c / (1 + c ^ 2) →
      KeepsEven E φ) (x : ℝ) : E x = cos x := by
  refine every_angle hev hper h0 (fun φ h1 h2 => ?_) x
  obtain ⟨c, s, hc, hcs, e1, e2⟩ := direction_exists h1 h2
  exact hE c s φ hc hcs e1 e2

/-- The same as a probability of agreement, `cos²(x/2)`. -/
theorem agreement_of_outcomes {E : ℝ → ℝ} (hev : ∀ x, E (-x) = E x) (hper : ∀ x, E (x + 2 * π) = E x) (h0 : E 0 = 1)
    (hE : ∀ c s φ : ℝ, 0 ≤ c → c ^ 2 + s ^ 2 = 1 → cos φ = -s ^ 2 / (1 + c ^ 2) → sin φ = 2 * c / (1 + c ^ 2) →
      KeepsEven E φ) (x : ℝ) : (1 + E x) / 2 = cos (x / 2) ^ 2 := by
  rw [rule_of_outcomes hev hper h0 hE x, cos_sq, show 2 * (x / 2) = x by ring]; ring

/-- **The cosine meets the condition**, with the weights the algebra gives, so the hypotheses are not empty. -/
theorem cos_keepsEven {c s φ : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (h : cos φ = -s ^ 2 / (1 + c ^ 2)) :
    KeepsEven cos φ := by
  have hd : 0 < 1 + c ^ 2 := by positivity
  refine ⟨s ^ 2 / 2, (1 + c ^ 2) / 4, (1 + c ^ 2) / 4, by positivity, by positivity, by positivity,
    by linear_combination hcs / 2, fun β => ?_⟩
  rw [cos_sub, cos_add, h]
  field_simp
  ring

end CliffordMachine.ThreeOutcomes
