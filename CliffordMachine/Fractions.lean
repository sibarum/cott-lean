import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Algebra.Basic
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fractions are enough for the squared rule

`ThreeOutcomes.lean` forces the squared rule from three-outcome measurements at every angle. Here only fractions are used, and the proof is shorter.

**The rule** (`fractions_enough`). For each fraction `c` from `0` to `1` take the measurement with outcomes at `0` and `±φ`, where `φ` has the direction
`(−(1 − c²), 2c)/(1 + c²)`. Its unknown frequencies cancel and leave two facts: `E φ ≤ 0` and `E (2φ) = 2 (E φ)² − 1` (`sign_and_double`). So at every
fractional angle `E` has the sign of the cosine and doubles as it does. If the two differed, going to twice the angle would double the difference for
ever, and it has no room (`same_signs`). Frequencies are not assumed, and nothing is asked of `E` at any other angle but that it is the same either way round,
turns full circle and lies between `−1` and `1`.

**The measurements** (`Beside`, `seen_first`, `seen_second`, `seen_both`). `c` can be any fraction, so `s = √(1 − c²)` need not be one. In place of `s h` take a mixture `S` of up to four
distinctions perpendicular to `g` and to each other, with `S² = 1 − c²` (`mixture`). Four fractions always do, by Lagrange (`four_fractions`), and three ports
hold five such distinctions (`five_perpendicular`). The certain relation is `c g + S = 1` and the questions are `c g − a S` and `b g`.
-/

namespace CliffordMachine.Fractions

/-! ## The measurements, with fractions only -/

/-- A pair `a, b`, and beside it `g` and a step `S` perpendicular to `g`, of any size: `S² = 1 − c²`. -/
structure Beside {K A : Type*} [Field K] [Ring A] [Algebra K A] (c : K) (a b g S : A) : Prop where
  aa : a * a = 1
  bb : b * b = 1
  gg : g * g = 1
  SS : S * S = (1 - c ^ 2) • (1 : A)
  ba : b * a = -(a * b)
  Sg : S * g = -(g * S)
  ga : g * a = a * g
  gb : g * b = b * g
  Sa : S * a = a * S
  Sb : S * b = b * S

section
variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {a b g S : A} {c : K}

private theorem assoc' {x y z : A} (h : x * y = z) (w : A) : x * (y * w) = z * w := by rw [← mul_assoc, h]

local macro "words" t:term : tactic => `(tactic| (
  have H := $t
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_one, one_mul, mul_assoc, neg_mul, mul_neg, smul_neg, neg_neg,
    H.aa, H.bb, H.gg, H.SS, H.ba, H.Sg, H.ga, H.gb, H.Sa, H.Sb,
    assoc' H.aa, assoc' H.bb, assoc' H.gg, assoc' H.SS, assoc' H.ba, assoc' H.Sg, assoc' H.ga, assoc' H.gb,
    assoc' H.Sa, assoc' H.Sb]))

/-- **The first question, `c g − a S`, is a distinction**, and so is the certain relation's side `c g + S`. -/
theorem first_sq (H : Beside c a b g S) : (c • g - a * S) * (c • g - a * S) = 1 := by words H; match_scalars <;> grind
theorem given_sq (H : Beside c a b g S) : (c • g + S) * (c • g + S) = 1 := by words H; match_scalars <;> grind

/-- It commutes with the second, `b g`. -/
theorem first_second (H : Beside c a b g S) : (c • g - a * S) * (b * g) = (b * g) * (c • g - a * S) := by
  words H

/-- **What the pair sees**, given `c g + S = 1`: the outcomes point along `a` and along `(−(1 − c²), ±2c)/(1 + c²)`. The sizes are `4` times over. -/
theorem seen_first (H : Beside c a b g S) :
    (1 + (c • g + S)) * (c • g - a * S) * (1 + (c • g + S)) = (2 : K) • ((c ^ 2 • (1 : A) - (1 - c ^ 2) • a) * (1 + (c • g + S))) := by
  words H; match_scalars <;> grind
theorem seen_second (H : Beside c a b g S) :
    (1 + (c • g + S)) * (b * g) * (1 + (c • g + S)) = (2 * c) • (b * (1 + (c • g + S))) := by
  words H; match_scalars <;> grind
theorem seen_both (H : Beside c a b g S) :
    (1 + (c • g + S)) * ((c • g - a * S) * (b * g)) * (1 + (c • g + S)) = (2 * c) • (b * (1 + (c • g + S))) := by
  words H; match_scalars <;> grind
end


/-- **A mixture of four perpendicular distinctions**, each perpendicular to `g`, is such an `S`: its square is the sum of the four squares. -/
theorem mixture {K A : Type*} [Field K] [Ring A] [Algebra K A] {g h k l m : A} (hh : h * h = 1) (kk : k * k = 1) (ll : l * l = 1)
    (mm : m * m = 1) (kh : k * h = -(h * k)) (lh : l * h = -(h * l)) (mh : m * h = -(h * m)) (lk : l * k = -(k * l))
    (mk : m * k = -(k * m)) (ml : m * l = -(l * m)) (hg : h * g = -(g * h)) (kg : k * g = -(g * k)) (lg : l * g = -(g * l))
    (mg : m * g = -(g * m)) (p q r s : K) :
    (p • h + q • k + r • l + s • m) * (p • h + q • k + r • l + s • m) = (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) • (1 : A) ∧
      (p • h + q • k + r • l + s • m) * g = -(g * (p • h + q • k + r • l + s • m)) := by
  constructor <;>
  · simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul, hh, kk, ll, mm, kh, lh, mh, lk, mk, ml, hg, kg, lg, mg]
    module

/-- **Four fractions always do**: for a fraction `c` from `0` to `1`, `1 − c²` is a sum of four squares of fractions. -/
theorem four_fractions {c : ℚ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : ∃ p q r s : ℚ, p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 = 1 - c ^ 2 := by
  have hn : c.num ^ 2 ≤ (c.den : ℤ) ^ 2 := by
    have a : 0 ≤ c.num := Rat.num_nonneg.2 h0
    have b : c.num ≤ c.den := by
      have := (Rat.le_iff (a := c) (b := 1)).1 h1
      simpa using this
    nlinarith
  obtain ⟨p, q, r, s, h⟩ := Nat.sum_four_squares ((c.den : ℤ) ^ 2 - c.num ^ 2).toNat
  have hd : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_nz
  have e : (p : ℚ) ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 = (c.den : ℚ) ^ 2 - (c.num : ℚ) ^ 2 := by
    have : ((p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 : ℕ) : ℤ) = (c.den : ℤ) ^ 2 - c.num ^ 2 := by
      rw [h, Int.toNat_of_nonneg (by linarith)]
    exact_mod_cast this
  refine ⟨p / c.den, q / c.den, r / c.den, s / c.den, ?_⟩
  have hc : c = c.num / c.den := (Rat.num_div_den c).symm
  rw [show (p / c.den : ℚ) ^ 2 + (q / c.den) ^ 2 + (r / c.den) ^ 2 + (s / c.den) ^ 2 = (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) / c.den ^ 2 by ring, e]
  conv_rhs => rw [hc]
  field_simp

/-- Three ports: a table of `8` by `8`, from three of `2` by `2`. -/
def three (u v w : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 8) (Fin 8) ℤ := fun i j =>
  u ⟨i / 4, by omega⟩ ⟨j / 4, by omega⟩ * v ⟨i / 2 % 2, by omega⟩ ⟨j / 2 % 2, by omega⟩ * w ⟨i % 2, by omega⟩ ⟨j % 2, by omega⟩

/-- Five distinctions on three ports. -/
def five : Fin 5 → Matrix (Fin 8) (Fin 8) ℤ :=
  ![three !![1, 0; 0, -1] 1 1, three !![0, 1; 1, 0] 1 1, three !![0, 1; -1, 0] !![0, 1; -1, 0] !![0, 1; 1, 0],
    three !![0, 1; -1, 0] !![0, 1; -1, 0] !![1, 0; 0, -1], three !![0, 1; -1, 0] 1 !![0, 1; -1, 0]]

/-- **Three ports hold five distinctions, each perpendicular to the others**, so `g` and four more. -/
theorem five_perpendicular : ∀ i j, five i * five j = if i = j then 1 else -(five j * five i) := by decide +kernel

open Real

/-! ## The rule -/

/-- An angle whose direction is a fraction: both its cosine and its sine are. -/
def Frac (x : ℝ) : Prop := ∃ u v : ℚ, cos x = u ∧ sin x = v

theorem Frac.neg {x : ℝ} (h : Frac x) : Frac (-x) := by
  obtain ⟨u, v, hu, hv⟩ := h
  exact ⟨u, -v, by rw [cos_neg, hu], by rw [sin_neg, hv]; push_cast; ring⟩

theorem Frac.add_pi {x : ℝ} (h : Frac x) : Frac (x + π) := by
  obtain ⟨u, v, hu, hv⟩ := h
  exact ⟨-u, -v, by rw [cos_add_pi, hu]; push_cast; ring, by rw [sin_add_pi, hv]; push_cast; ring⟩

theorem Frac.double {x : ℝ} (h : Frac x) : Frac (2 * x) := by
  obtain ⟨u, v, hu, hv⟩ := h
  exact ⟨2 * u ^ 2 - 1, 2 * v * u, by rw [cos_two_mul, hu]; push_cast; ring, by rw [sin_two_mul, hu, hv]; push_cast; ring⟩

theorem frac_zero : Frac 0 := ⟨1, 0, by simp, by simp⟩

/-- Some frequencies of the outcomes at `0` and `±φ` keep the far list even at every fractional angle. -/
def KeepsEven (E : ℝ → ℝ) (φ : ℝ) : Prop :=
  ∃ t₁ t₂ t₃ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ 0 ≤ t₃ ∧ t₁ + t₂ + t₃ = 1 ∧
    ∀ β, Frac β → t₁ * E β + t₂ * E (β - φ) + t₃ * E (β + φ) = 0

/-- **What one measurement says**: the sign at `φ`, and the value at `2φ`. The frequencies cancel. -/
theorem sign_and_double {E : ℝ → ℝ} (hev : ∀ x, E (-x) = E x) (h0 : E 0 = 1) {φ : ℝ} (hφ : Frac φ) (h : KeepsEven E φ) :
    E φ ≤ 0 ∧ E (2 * φ) = 2 * E φ ^ 2 - 1 := by
  obtain ⟨t₁, t₂, t₃, p₁, p₂, p₃, hs, H⟩ := h
  have a := H 0 frac_zero
  have b := H φ hφ
  have c := H (-φ) hφ.neg
  rw [zero_sub, zero_add, hev, h0] at a
  rw [sub_self, h0, ← two_mul] at b
  rw [show -φ - φ = -(2 * φ) by ring, neg_add_cancel, hev, hev, h0] at c
  have hT : 0 < t₂ + t₃ := by
    rcases (add_nonneg p₂ p₃).lt_or_eq with h | h
    · exact h
    · have : t₁ = 0 := by linear_combination a + E φ * h
      linarith
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [mul_pos hT hc]
  · apply mul_left_cancel₀ hT.ne'
    linear_combination b + c - 2 * E φ * a

/-- **An error doubles.** Two values between `−1` and `1` that keep the same sign under `y ↦ 2 y² − 1` for ever are equal. -/
theorem same_signs {y z : ℕ → ℝ} (hy : ∀ n, y (n + 1) = 2 * y n ^ 2 - 1) (hz : ∀ n, z (n + 1) = 2 * z n ^ 2 - 1)
    (by1 : ∀ n, |y n| ≤ 1) (bz1 : ∀ n, |z n| ≤ 1) (hp : ∀ n, 0 ≤ z n → 0 ≤ y n) (hn : ∀ n, z n ≤ 0 → y n ≤ 0) : y 0 = z 0 := by
  have hpi := pi_pos
  have up : ∀ w : ℝ, |w| ≤ 1 → 0 ≤ w → arccos (2 * w ^ 2 - 1) = 2 * arccos w := by
    intro w hw h
    have hw := abs_le.1 hw
    rw [show 2 * w ^ 2 - 1 = cos (2 * arccos w) by rw [cos_two_mul, cos_arccos hw.1 hw.2]]
    exact arccos_cos (by linarith [arccos_nonneg w]) (by linarith [arccos_le_pi_div_two.2 h])
  have down : ∀ w : ℝ, |w| ≤ 1 → w ≤ 0 → arccos (2 * w ^ 2 - 1) = 2 * π - 2 * arccos w := by
    intro w hw h
    have e := up (-w) (by rwa [abs_neg]) (by linarith)
    rw [neg_sq, arccos_neg] at e
    rw [e]; ring
  have step : ∀ n, |arccos (y (n + 1)) - arccos (z (n + 1))| = 2 * |arccos (y n) - arccos (z n)| := by
    intro n
    rw [hy, hz]
    rcases le_total 0 (z n) with h | h
    · rw [up _ (by1 n) (hp n h), up _ (bz1 n) h, ← mul_sub, abs_mul, abs_two]
    · rw [down _ (by1 n) (hn n h), down _ (bz1 n) h,
        show 2 * π - 2 * arccos (y n) - (2 * π - 2 * arccos (z n)) = -(2 * (arccos (y n) - arccos (z n))) by ring,
        abs_neg, abs_mul, abs_two]
  have grow : ∀ n, |arccos (y n) - arccos (z n)| = 2 ^ n * |arccos (y 0) - arccos (z 0)| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [step, ih]; ring
  have zero : |arccos (y 0) - arccos (z 0)| = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne (abs_nonneg (arccos (y 0) - arccos (z 0))) (Ne.symm hne)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (π / |arccos (y 0) - arccos (z 0)|) (by norm_num : (1 : ℝ) < 2)
    rw [div_lt_iff₀ hpos, ← grow n] at hn
    have : |arccos (y n) - arccos (z n)| ≤ π := by
      rw [abs_le]; constructor <;> linarith [arccos_nonneg (y n), arccos_le_pi (y n), arccos_nonneg (z n), arccos_le_pi (z n)]
    linarith
  have e := sub_eq_zero.1 (abs_eq_zero.1 zero)
  have b1 := abs_le.1 (by1 0)
  have b2 := abs_le.1 (bz1 0)
  rw [← cos_arccos b1.1 b1.2, ← cos_arccos b2.1 b2.2, e]

/-- **Fractions are enough.** Let `E` be the correlation at each angle, between `−1` and `1`, the same either way round, with equal settings agreeing.
Suppose that for every fraction `c` from `0` to `1`, some frequencies keep the far list even for the measurement with outcomes at `0` and `±φ`,
where `φ` has the direction `(−(1 − c²), 2 c)/(1 + c²)`. Then `E` is the cosine at every fractional angle. -/
theorem fractions_enough {E : ℝ → ℝ} (hev : ∀ x, E (-x) = E x) (hper : ∀ x, E (x + 2 * π) = E x) (h0 : E 0 = 1)
    (hb : ∀ x, |E x| ≤ 1)
    (hE : ∀ (c : ℚ) (φ : ℝ), 0 ≤ c → c ≤ 1 → cos φ = -(1 - c ^ 2) / (1 + c ^ 2) → sin φ = 2 * c / (1 + c ^ 2) → KeepsEven E φ)
    {x : ℝ} (hx : Frac x) : E x = cos x := by
  have hpi := pi_pos
  -- the measurement with `c = 0` has two outcomes
  have opp : ∀ β, Frac β → E (β + π) = -E β := by
    intro β hβ
    obtain ⟨t₁, t₂, t₃, p₁, p₂, p₃, hs, H⟩ := hE 0 π le_rfl zero_le_one (by simp) (by simp)
    have w : ∀ y, E (y - π) = E (y + π) := fun y => by rw [← hper (y - π)]; congr 1; ring
    have a := H 0 frac_zero
    have b := H π (by simpa using frac_zero.add_pi)
    have c := H β hβ
    rw [w, zero_add, h0] at a
    rw [sub_self, h0, show π + π = 0 + 2 * π by ring, hper, h0] at b
    rw [w] at c
    have e : t₁ = t₂ + t₃ := by
      have : (t₁ - (t₂ + t₃)) * (t₁ + (t₂ + t₃)) = 0 := by linear_combination t₁ * a - (t₂ + t₃) * b
      rcases mul_eq_zero.1 this with h | h <;> linarith
    have hT : t₂ + t₃ = 1 / 2 := by linarith
    have : t₁ = 1 / 2 := by linarith
    linear_combination 2 * c - 2 * E β * this - 2 * E (β + π) * hT
  -- every fractional angle at or past a right angle is one of these, up to its sign
  have past : ∀ y, Frac y → cos y ≤ 0 → E y ≤ 0 ∧ E (2 * y) = 2 * E y ^ 2 - 1 := by
    have pos : ∀ y, Frac y → cos y ≤ 0 → 0 ≤ sin y → E y ≤ 0 ∧ E (2 * y) = 2 * E y ^ 2 - 1 := by
      intro y hy hc hs
      refine sign_and_double hev h0 hy ?_
      obtain ⟨u, v, hu, hv⟩ := hy
      have one : (u : ℝ) ^ 2 + (v : ℝ) ^ 2 = 1 := by rw [← hu, ← hv]; exact cos_sq_add_sin_sq y
      have oneQ : u ^ 2 + v ^ 2 = 1 := by exact_mod_cast one
      have u0 : u ≤ 0 := by rw [hu] at hc; exact_mod_cast hc
      have v0 : 0 ≤ v := by rw [hv] at hs; exact_mod_cast hs
      have hd : 0 < 1 - u := by linarith
      have hdR : (0 : ℝ) < 1 - u := by exact_mod_cast hd
      have key : 1 + (v / (1 - u)) ^ 2 = 2 / (1 - u) := by field_simp; linear_combination oneQ
      have keyR : 1 + ((v : ℝ) / (1 - u)) ^ 2 = 2 / (1 - u) := by exact_mod_cast key
      refine hE (v / (1 - u)) y (by positivity) ?_ ?_ ?_
      · rw [div_le_one hd]; nlinarith
      · push_cast
        rw [show -(1 - ((v : ℝ) / (1 - u)) ^ 2) = (1 + ((v : ℝ) / (1 - u)) ^ 2) - 2 by ring, keyR, hu]
        field_simp; ring
      · push_cast
        rw [keyR, hv]; field_simp
    intro y hy hc
    rcases le_total 0 (sin y) with h | h
    · exact pos y hy hc h
    · have := pos (-y) hy.neg (by rwa [cos_neg]) (by rw [sin_neg]; linarith)
      rwa [hev, show 2 * -y = -(2 * y) by ring, hev] at this
  have all : ∀ y, Frac y → (cos y ≤ 0 → E y ≤ 0) ∧ (0 ≤ cos y → 0 ≤ E y) ∧ E (2 * y) = 2 * E y ^ 2 - 1 := by
    intro y hy
    have q : 0 ≤ cos y → 0 ≤ E y ∧ E (2 * y) = 2 * E y ^ 2 - 1 := by
      intro h
      have := past (y + π) hy.add_pi (by rw [cos_add_pi]; linarith)
      rw [opp y hy, show 2 * (y + π) = 2 * y + 2 * π by ring, hper, neg_sq] at this
      exact ⟨by linarith [this.1], this.2⟩
    refine ⟨fun h => (past y hy h).1, fun h => (q h).1, ?_⟩
    rcases le_total 0 (cos y) with h | h
    · exact (q h).2
    · exact (past y hy h).2
  have fr : ∀ n : ℕ, Frac (2 ^ n * x) := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ, mul_comm (2 ^ n : ℝ) 2, mul_assoc]; exact ih.double
  have := same_signs (y := fun n => E (2 ^ n * x)) (z := fun n => cos (2 ^ n * x))
    (fun n => by rw [pow_succ, mul_comm (2 ^ n : ℝ) 2, mul_assoc]; exact (all _ (fr n)).2.2)
    (fun n => by rw [pow_succ, mul_comm (2 ^ n : ℝ) 2, mul_assoc, cos_two_mul])
    (fun n => hb _) (fun n => abs_cos_le_one _) (fun n => (all _ (fr n)).2.1) (fun n => (all _ (fr n)).1)
  simpa using this

end CliffordMachine.Fractions
