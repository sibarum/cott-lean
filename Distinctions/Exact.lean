import Distinctions.Tables
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Sign.Defs

/-!
# Comparing exactly

`Reals` in `cott-ledger` compares two values by the sign of their difference. It narrows bounds until they leave `0` out, or until what is left is nearer
to `0` than any value but `0` itself could be. Then the value is `0`.

* **That smallest gap is right** (`gap`). It is worked out from a polynomial that the value is a zero of, by its parts alone.
* **The polynomial is right** (`table_zero` and `rounds_right`, in `Tables.lean`).
* **The bounds are right.** Every step in `Interval.java` rounds outwards, so bounds always hold the value, and with more bits they close in on it
  (`closes_of`, `Closes.plus`, `Closes.negate`, `Closes.times`, `Closes.half`, `Closes.root`, `Closes.side`).
* **So the comparison ends, and what it tells is the sign** (`compare_exact`), the value `0` included. Nothing is ever taken for the same because it is
  close.

An entry that mentions itself gets its bounds from `RealRoots.lean`, which shows that they close in too.
-/

namespace Distinctions.Ledger.Exact

open Polynomial Matrix Filter Topology

/-! ## The smallest gap -/

/-- The largest part of `p` after the first that is not `0`, in size. -/
noncomputable def greatest (p : ℚ[X]) : ℚ := (Finset.Ioc p.natTrailingDegree p.natDegree).fold max 0 fun j => |p.coeff j|

/-- `leastSize` in `Reals.java`: the first part of `p` that is not `0`, over itself and the largest part after it. -/
noncomputable def least (p : ℚ[X]) : ℚ := |p.trailingCoeff| / (|p.trailingCoeff| + greatest p)

theorem greatest_nonneg (p : ℚ[X]) : 0 ≤ greatest p := (Finset.le_fold_max _).2 (.inl le_rfl)

theorem least_pos {p : ℚ[X]} (hp : p ≠ 0) : 0 < least p := by
  have : 0 < |p.trailingCoeff| := abs_pos.2 (trailingCoeff_nonzero_iff_nonzero.2 hp)
  exact div_pos this (add_pos_of_pos_of_nonneg this (greatest_nonneg p))

/-- **No zero of `p` but `0` itself is nearer to `0` than `least p`.** -/
theorem gap {p : ℚ[X]} (hp : p ≠ 0) {x : ℝ} (hx : aeval x p = 0) (x0 : x ≠ 0) : (least p : ℝ) ≤ |x| := by
  set k := p.natTrailingDegree with hk
  have a0 : 0 < |(p.trailingCoeff : ℝ)| := abs_pos.2 (by exact_mod_cast trailingCoeff_nonzero_iff_nonzero.2 hp)
  have M0 : (0 : ℝ) ≤ greatest p := by exact_mod_cast greatest_nonneg p
  rw [least]; push_cast
  rw [div_le_iff₀ (by positivity)]
  rcases le_or_gt 1 |x| with y1 | y1
  · nlinarith
  obtain ⟨q, hq⟩ : X ^ k ∣ p := X_pow_dvd_iff.2 fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd
  have co : ∀ i, q.coeff i = p.coeff (i + k) := fun i => by rw [hq, coeff_X_pow_mul]
  have qx : aeval x q = 0 := by
    rw [hq, map_mul, map_pow, aeval_X] at hx
    exact (mul_eq_zero.1 hx).resolve_left (pow_ne_zero _ x0)
  have q0 : q.coeff 0 = p.trailingCoeff := by rw [co, zero_add]; rfl
  have big : ∀ i, |((q.divX.coeff i : ℚ) : ℝ)| ≤ greatest p := fun i => by
    rw [coeff_divX, co]
    norm_cast
    by_cases h : i + 1 + k ≤ p.natDegree
    · exact (Finset.le_fold_max _).2 (.inr ⟨i + 1 + k, Finset.mem_Ioc.2 ⟨by omega, h⟩, le_rfl⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]; exact greatest_nonneg p
  rw [← divX_mul_X_add q, map_add, map_mul, aeval_X, aeval_C, q0] at qx
  have r : |aeval x q.divX| * (1 - |x|) ≤ greatest p := by
    rw [aeval_eq_sum_range]
    set n := q.divX.natDegree + 1
    have s1 : |∑ i ∈ Finset.range n, q.divX.coeff i • x ^ i| ≤ ∑ i ∈ Finset.range n, (greatest p : ℝ) * |x| ^ i := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Rat.smul_def, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_right (big i) (by positivity)
    have s2 : (∑ i ∈ Finset.range n, |x| ^ i) * (1 - |x|) = 1 - |x| ^ n := by linear_combination -geom_sum_mul |x| n
    calc _ ≤ (∑ i ∈ Finset.range n, (greatest p : ℝ) * |x| ^ i) * (1 - |x|) := mul_le_mul_of_nonneg_right s1 (by linarith)
      _ = greatest p * (1 - |x| ^ n) := by rw [← Finset.mul_sum, mul_assoc, s2]
      _ ≤ greatest p * 1 := mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (abs_nonneg x) n]) M0
      _ = greatest p := mul_one _
  have e : |(p.trailingCoeff : ℝ)| = |aeval x q.divX| * |x| := by
    rw [← abs_mul, ← abs_neg]
    congr 1
    have : (algebraMap ℚ ℝ) p.trailingCoeff = (p.trailingCoeff : ℝ) := rfl
    rw [this] at qx
    linear_combination -qx
  nlinarith [abs_nonneg x, abs_nonneg (aeval x q.divX), mul_le_mul_of_nonneg_right r (abs_nonneg x)]

/-! ## Bounds that close in -/

/-- Bounds in units of `1/2^b`, as in `Interval.java`. -/
structure Bounds where
  low : ℤ
  high : ℤ

/-- Division by `2^b`, rounded down and rounded up. -/
def down (n : ℤ) (b : ℕ) : ℤ := n / 2 ^ b
def up (n : ℤ) (b : ℕ) : ℤ := -(-n / 2 ^ b)

namespace Bounds

/-- Bounds on a fraction. -/
def of (r : ℚ) (b : ℕ) : Bounds := ⟨⌊r * 2 ^ b⌋, ⌈r * 2 ^ b⌉⟩
def plus (i j : Bounds) : Bounds := ⟨i.low + j.low, i.high + j.high⟩
def negate (i : Bounds) : Bounds := ⟨-i.high, -i.low⟩
def times (b : ℕ) (i j : Bounds) : Bounds :=
  ⟨down (min (min (i.low * j.low) (i.low * j.high)) (min (i.high * j.low) (i.high * j.high))) b,
    up (max (max (i.low * j.low) (i.low * j.high)) (max (i.high * j.low) (i.high * j.high))) b⟩
def half (i : Bounds) : Bounds := ⟨down i.low 1, up i.high 1⟩
def root (b : ℕ) (i : Bounds) : Bounds :=
  ⟨if i.low ≤ 0 then 0 else Nat.sqrt (i.low * 2 ^ b).toNat, if i.high ≤ 0 then 0 else Nat.sqrt (i.high * 2 ^ b).toNat + 1⟩

end Bounds

theorem down_le (n : ℤ) (b : ℕ) : (down n b : ℝ) ≤ n / 2 ^ b ∧ (n : ℝ) / 2 ^ b ≤ down n b + 1 := by
  have h2 : (0 : ℤ) < 2 ^ b := by positivity
  have p : (0 : ℝ) < 2 ^ b := by positivity
  have a := Int.ediv_mul_le n h2.ne'
  have c := Int.lt_ediv_add_one_mul_self n h2
  rw [le_div_iff₀ p, div_le_iff₀ p]
  exact ⟨by exact_mod_cast a, by exact_mod_cast c.le⟩

theorem le_up (n : ℤ) (b : ℕ) : (n : ℝ) / 2 ^ b ≤ up n b ∧ (up n b : ℝ) - 1 ≤ n / 2 ^ b := by
  have := down_le (-n) b
  simp only [up, down] at *
  push_cast at *
  rw [neg_div] at this
  constructor <;> linarith [this.1, this.2]

theorem near_down (n : ℤ) (b : ℕ) : |(down n b : ℝ) - n / 2 ^ b| ≤ 1 :=
  abs_le.2 ⟨by linarith [(down_le n b).2], by linarith [(down_le n b).1]⟩

theorem near_up (n : ℤ) (b : ℕ) : |(up n b : ℝ) - n / 2 ^ b| ≤ 1 :=
  abs_le.2 ⟨by linarith [(le_up n b).1], by linarith [(le_up n b).2]⟩

/-- Bounds, for each number of bits, that always hold `x` and close in on it. -/
structure Closes (i : ℕ → Bounds) (x : ℝ) : Prop where
  low : ∀ b, ((i b).low : ℝ) ≤ x * 2 ^ b
  high : ∀ b, x * 2 ^ b ≤ (i b).high
  low_near : Tendsto (fun b => ((i b).low : ℝ) / 2 ^ b) atTop (𝓝 x)
  high_near : Tendsto (fun b => ((i b).high : ℝ) / 2 ^ b) atTop (𝓝 x)

/-- Rounding to a whole number of units makes no difference in the end. -/
theorem rounded {r : ℕ → ℤ} {u : ℕ → ℝ} {x : ℝ} (h : ∀ b, |(r b : ℝ) - u b| ≤ 1) (hu : Tendsto (fun b => u b / 2 ^ b) atTop (𝓝 x)) :
    Tendsto (fun b => (r b : ℝ) / 2 ^ b) atTop (𝓝 x) := by
  have z : Tendsto (fun b : ℕ => ((r b : ℝ) - u b) / 2 ^ b) atTop (𝓝 0) := by
    refine squeeze_zero_norm (f := fun b : ℕ => ((r b : ℝ) - u b) / 2 ^ b) (a := fun b : ℕ => (1 / 2 : ℝ) ^ b) (fun b => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ b), one_div, inv_pow, ← one_div]
    exact div_le_div_of_nonneg_right (h b) (by positivity)
  have := z.add hu
  rw [zero_add] at this
  exact this.congr fun b => by ring

theorem closes_of (r : ℚ) : Closes (Bounds.of r) r := by
  have fl : ∀ b : ℕ, ((⌊r * 2 ^ b⌋ : ℤ) : ℝ) ≤ r * 2 ^ b ∧ (r : ℝ) * 2 ^ b < (⌊r * 2 ^ b⌋ : ℤ) + 1 := fun b =>
    ⟨by exact_mod_cast Int.floor_le (r * 2 ^ b), by exact_mod_cast Int.lt_floor_add_one (r * 2 ^ b)⟩
  have ce : ∀ b : ℕ, (r : ℝ) * 2 ^ b ≤ (⌈r * 2 ^ b⌉ : ℤ) ∧ ((⌈r * 2 ^ b⌉ : ℤ) : ℝ) < r * 2 ^ b + 1 := fun b =>
    ⟨by exact_mod_cast Int.le_ceil (r * 2 ^ b), by exact_mod_cast Int.ceil_lt_add_one (r * 2 ^ b)⟩
  have same : Tendsto (fun b : ℕ => (r : ℝ) * 2 ^ b / 2 ^ b) atTop (𝓝 r) := by
    refine tendsto_const_nhds.congr fun b => ?_
    field_simp
  exact ⟨fun b => (fl b).1, fun b => (ce b).1, rounded (fun b => by simp only [Bounds.of]; exact abs_le.2 ⟨by linarith [(fl b).2], by linarith [(fl b).1]⟩) same,
    rounded (fun b => by simp only [Bounds.of]; exact abs_le.2 ⟨by linarith [(ce b).1], by linarith [(ce b).2]⟩) same⟩

variable {i j : ℕ → Bounds} {x y : ℝ}

theorem Closes.plus (hi : Closes i x) (hj : Closes j y) : Closes (fun b => (i b).plus (j b)) (x + y) where
  low b := by simp only [Bounds.plus]; push_cast; linarith [hi.low b, hj.low b]
  high b := by simp only [Bounds.plus]; push_cast; linarith [hi.high b, hj.high b]
  low_near := (hi.low_near.add hj.low_near).congr fun b => by simp only [Bounds.plus]; push_cast; ring
  high_near := (hi.high_near.add hj.high_near).congr fun b => by simp only [Bounds.plus]; push_cast; ring

theorem Closes.negate (hi : Closes i x) : Closes (fun b => (i b).negate) (-x) where
  low b := by simp only [Bounds.negate]; push_cast; linarith [hi.high b]
  high b := by simp only [Bounds.negate]; push_cast; linarith [hi.low b]
  low_near := hi.high_near.neg.congr fun b => by simp only [Bounds.negate]; push_cast; ring
  high_near := hi.low_near.neg.congr fun b => by simp only [Bounds.negate]; push_cast; ring

theorem Closes.half (hi : Closes i x) : Closes (fun b => (i b).half) (x / 2) := by
  have l := fun b => down_le (i b).low 1
  have u := fun b => le_up (i b).high 1
  simp only [pow_one] at l u
  refine ⟨fun b => ?_, fun b => ?_, rounded (u := fun b => ((i b).low : ℝ) / 2) (fun b => ?_) ?_, rounded (u := fun b => ((i b).high : ℝ) / 2) (fun b => ?_) ?_⟩
  · simp only [Bounds.half]; linarith [(l b).1, hi.low b]
  · simp only [Bounds.half]; linarith [(u b).1, hi.high b]
  · simp only [Bounds.half]; exact abs_le.2 ⟨by linarith [(l b).2], by linarith [(l b).1]⟩
  · exact (hi.low_near.div_const 2).congr fun b => by ring
  · simp only [Bounds.half]; exact abs_le.2 ⟨by linarith [(u b).1], by linarith [(u b).2]⟩
  · exact (hi.high_near.div_const 2).congr fun b => by ring

theorem between_mul {a c x : ℝ} (h : a ≤ x) (h' : x ≤ c) (t : ℝ) : min (a * t) (c * t) ≤ x * t ∧ x * t ≤ max (a * t) (c * t) := by
  rcases le_total 0 t with t0 | t0
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h t0), (mul_le_mul_of_nonneg_right h' t0).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h' t0), (mul_le_mul_of_nonpos_right h t0).trans (le_max_left _ _)⟩

theorem Closes.times (hi : Closes i x) (hj : Closes j y) : Closes (fun b => (i b).times b (j b)) (x * y) := by
  have p : ∀ b : ℕ, (0 : ℝ) < 2 ^ b := fun b => by positivity
  have mul : ∀ {f g : ℕ → ℤ}, Tendsto (fun b => (f b : ℝ) / 2 ^ b) atTop (𝓝 x) → Tendsto (fun b => (g b : ℝ) / 2 ^ b) atTop (𝓝 y) →
      Tendsto (fun b => ((f b * g b : ℤ) : ℝ) / 2 ^ b / 2 ^ b) atTop (𝓝 (x * y)) := fun hf hg =>
    (hf.mul hg).congr fun b => by push_cast; field_simp
  have a1 := mul hi.low_near hj.low_near
  have a2 := mul hi.low_near hj.high_near
  have a3 := mul hi.high_near hj.low_near
  have a4 := mul hi.high_near hj.high_near
  have key : ∀ b, _ ∧ _ := fun b => by
    have h1 := between_mul (hi.low b) (hi.high b) (y * 2 ^ b)
    have h2 := between_mul (hj.low b) (hj.high b) ((i b).low : ℝ)
    have h3 := between_mul (hj.low b) (hj.high b) ((i b).high : ℝ)
    exact And.intro
      (show min (min ((i b).low * (j b).low : ℝ) ((i b).low * (j b).high)) (min ((i b).high * (j b).low) ((i b).high * (j b).high)) ≤
          x * 2 ^ b * (y * 2 ^ b) by
        refine le_trans (min_le_min ?_ ?_) h1.1
        · simpa [mul_comm] using h2.1
        · simpa [mul_comm] using h3.1)
      (show x * 2 ^ b * (y * 2 ^ b) ≤
          max (max ((i b).low * (j b).low : ℝ) ((i b).low * (j b).high)) (max ((i b).high * (j b).low) ((i b).high * (j b).high)) by
        refine h1.2.trans (max_le_max ?_ ?_)
        · simpa [mul_comm] using h2.2
        · simpa [mul_comm] using h3.2)
  refine ⟨fun b => ?_, fun b => ?_, rounded (fun b => near_down _ b) ?_, rounded (fun b => near_up _ b) ?_⟩
  · refine (down_le _ b).1.trans ?_
    rw [div_le_iff₀ (p b)]
    push_cast
    linarith [(key b).1]
  · refine le_trans ?_ (le_up _ b).1
    rw [le_div_iff₀ (p b)]
    push_cast
    linarith [(key b).2]
  · have := (a1.min a2).min (a3.min a4)
    simp only [min_self] at this
    refine this.congr fun b => ?_
    push_cast
    simp only [min_div_div_right (p b).le]
  · have := (a1.max a2).max (a3.max a4)
    simp only [max_self] at this
    refine this.congr fun b => ?_
    push_cast
    simp only [max_div_div_right (p b).le]

/-- The root of a number that is known not to be below `0`. -/
theorem Closes.root (hi : Closes i x) (x0 : 0 ≤ x) : Closes (fun b => (i b).root b) √x := by
  have p : ∀ b : ℕ, (0 : ℝ) < 2 ^ b := fun b => by positivity
  -- the root in units, before it is rounded
  have unit : ∀ (n : ℤ) (b : ℕ), √((max n 0 : ℤ) * 2 ^ b : ℝ) / 2 ^ b = √(max ((n : ℝ) / 2 ^ b) 0) := fun n b => by
    rw [div_eq_iff (p b).ne', ← Real.sqrt_sq (p b).le, ← Real.sqrt_mul (le_max_right _ _), Real.sqrt_sq (p b).le]
    congr 1
    have : max ((n : ℝ) / 2 ^ b) 0 = ((max n 0 : ℤ) : ℝ) / 2 ^ b := by
      push_cast; rw [← max_div_div_right (p b).le, zero_div]
    rw [this]; field_simp
  have near : ∀ {f : ℕ → ℤ}, Tendsto (fun b => (f b : ℝ) / 2 ^ b) atTop (𝓝 x) →
      Tendsto (fun b => √((max (f b) 0 : ℤ) * 2 ^ b : ℝ) / 2 ^ b) atTop (𝓝 √x) := fun {f} hf => by
    have := (hf.max (tendsto_const_nhds (x := (0 : ℝ)))).sqrt
    rw [max_eq_left x0] at this
    exact this.congr fun b => (unit _ b).symm
  have nat : ∀ (n : ℤ) (b : ℕ), 0 < n → (((n * 2 ^ b).toNat : ℕ) : ℝ) = (max n 0 : ℤ) * 2 ^ b := fun n b hn => by
    have : (((n * 2 ^ b).toNat : ℕ) : ℤ) = n * 2 ^ b := Int.toNat_of_nonneg (by positivity)
    rw [max_eq_left hn.le]; exact_mod_cast this
  have lo : ∀ b, (((i b).root b).low : ℝ) ≤ √((max (i b).low 0 : ℤ) * 2 ^ b : ℝ) ∧
      √((max (i b).low 0 : ℤ) * 2 ^ b : ℝ) ≤ ((i b).root b).low + 1 := fun b => by
    simp only [Bounds.root]
    split_ifs with h
    · simp [max_eq_right h]
    · rw [← nat _ b (not_le.1 h)]
      push_cast
      exact ⟨Real.nat_sqrt_le_real_sqrt, Real.real_sqrt_le_nat_sqrt_succ⟩
  have hi' : ∀ b, √((max (i b).high 0 : ℤ) * 2 ^ b : ℝ) ≤ ((i b).root b).high ∧
      (((i b).root b).high : ℝ) - 1 ≤ √((max (i b).high 0 : ℤ) * 2 ^ b : ℝ) := fun b => by
    simp only [Bounds.root]
    split_ifs with h
    · simp [max_eq_right h]
    · rw [← nat _ b (not_le.1 h)]
      push_cast
      exact ⟨Real.real_sqrt_le_nat_sqrt_succ, by linarith [Real.nat_sqrt_le_real_sqrt (a := ((i b).high * 2 ^ b).toNat)]⟩
  refine ⟨fun b => (lo b).1.trans ?_, fun b => le_trans ?_ (hi' b).1, rounded (fun b => abs_le.2 ⟨by linarith [(lo b).2], by linarith [(lo b).1]⟩)
    (near hi.low_near), rounded (fun b => abs_le.2 ⟨by linarith [(hi' b).1], by linarith [(hi' b).2]⟩) (near hi.high_near)⟩
  · rw [← div_le_iff₀ (p b), unit]
    refine Real.sqrt_le_sqrt (max_le ?_ x0)
    rw [div_le_iff₀ (p b)]; exact hi.low b
  · rw [← le_div_iff₀ (p b), unit]
    refine Real.sqrt_le_sqrt (le_trans ?_ (le_max_left _ _))
    rw [le_div_iff₀ (p b)]; exact hi.high b

/-- **The sides of a real pair**, the lesser and the greater, by its sum and product. The gap `s * s - 4 * p` is never below `0`. -/
theorem pair_sides {a c s p : ℝ} (hs : a + c = s) (hp : a * c = p) (le : a ≤ c) :
    0 ≤ s * s - 4 * p ∧ a = (s + -√(s * s - 4 * p)) / 2 ∧ c = (s + √(s * s - 4 * p)) / 2 := by
  have e : s * s - 4 * p = (c - a) ^ 2 := by rw [← hs, ← hp]; ring
  rw [e, Real.sqrt_sq (by linarith), ← hs]
  exact ⟨sq_nonneg _, by ring, by ring⟩

/-- So bounds on the sum and product of a pair give bounds on its sides, `up` for the greater. This is the pair in `bounds` in `Reals.java`. -/
theorem Closes.side {s p : ℝ} {u : ℕ → Bounds} (hs : Closes i s) (hu : Closes u (s * s - 4 * p)) (real : 0 ≤ s * s - 4 * p) :
    Closes (fun b => ((i b).plus ((u b).root b)).half) ((s + √(s * s - 4 * p)) / 2) ∧
      Closes (fun b => ((i b).plus ((u b).root b).negate).half) ((s + -√(s * s - 4 * p)) / 2) :=
  ⟨(hs.plus (hu.root real)).half, (hs.plus (hu.root real).negate).half⟩

/-! ## The comparison -/

/-- One look at the bounds, as in `sign` in `Reals.java`. `l` is the smallest gap. -/
def told (l : ℚ) (b : ℕ) (i : Bounds) : Option SignType :=
  if 0 < i.low then some 1 else if i.high < 0 then some (-1) else if ((max |i.low| |i.high| : ℤ) : ℚ) / 2 ^ b < l then some 0 else none

/-- **What is told is right**, however wide the bounds are. -/
theorem told_right {l : ℚ} (hi : Closes i x) (hl : x ≠ 0 → (l : ℝ) ≤ |x|) {b : ℕ} {s : SignType} (h : told l b (i b) = some s) : s = SignType.sign x := by
  have p : (0 : ℝ) < 2 ^ b := by positivity
  have lo := hi.low b
  have up := hi.high b
  unfold told at h
  split_ifs at h with h1 h2 h3 <;> cases h
  · have : (0 : ℝ) < (i b).low := by exact_mod_cast h1
    exact (sign_pos (pos_of_mul_pos_left (this.trans_le lo) p.le)).symm
  · have : ((i b).high : ℝ) < 0 := by exact_mod_cast h2
    exact (sign_neg (neg_of_mul_neg_left (up.trans_lt this) p.le)).symm
  · by_contra c
    have x0 : x ≠ 0 := fun e => c (by rw [e, sign_zero])
    have small : ((max |(i b).low| |(i b).high| : ℤ) : ℝ) / 2 ^ b < l := by exact_mod_cast (Rat.cast_lt (K := ℝ)).2 h3
    rw [div_lt_iff₀ p] at small
    push_cast at small
    have : |x| * 2 ^ b ≤ max |((i b).low : ℝ)| |((i b).high : ℝ)| := by
      have e : |x| * 2 ^ b = |x * 2 ^ b| := by rw [abs_mul, abs_of_pos p]
      rw [e]; exact abs_le_max_abs_abs lo up
    exact absurd (hl x0) (not_le.2 (lt_of_mul_lt_mul_right (this.trans_lt small) p.le))

/-- **And it is told in the end**, whatever the value, from some number of bits on. -/
theorem told_ends {l : ℚ} (hi : Closes i x) (l0 : 0 < l) : ∀ᶠ b in atTop, (told l b (i b)).isSome := by
  have p : ∀ b : ℕ, (0 : ℝ) < 2 ^ b := fun b => by positivity
  rcases lt_trichotomy x 0 with h | h | h
  · filter_upwards [hi.high_near.eventually_lt_const h] with b hb
    have : (i b).high < 0 := by
      have := (div_lt_iff₀ (p b)).1 hb
      rw [zero_mul] at this; exact_mod_cast this
    unfold told; split_ifs <;> rfl
  · have : Tendsto (fun b => max |((i b).low : ℝ) / 2 ^ b| |((i b).high : ℝ) / 2 ^ b|) atTop (𝓝 0) := by
      simpa [h] using hi.low_near.abs.max hi.high_near.abs
    filter_upwards [this.eventually_lt_const (show (0 : ℝ) < l by exact_mod_cast l0)] with b hb
    have : ((max |(i b).low| |(i b).high| : ℤ) : ℚ) / 2 ^ b < l := by
      rw [abs_div, abs_div, abs_of_pos (p b), max_div_div_right (p b).le] at hb
      rw [← Rat.cast_lt (K := ℝ)]; push_cast; exact hb
    unfold told; split_ifs <;> rfl
  · filter_upwards [hi.low_near.eventually_const_lt h] with b hb
    have : 0 < (i b).low := by
      have := (lt_div_iff₀ (p b)).1 hb
      rw [zero_mul] at this; exact_mod_cast this
    unfold told; split_ifs; rfl

/-- **The comparison is exact, and it always ends.** `x` is what an entry comes to under one choice of sides, `t` is its table, and `i` are bounds that
close in on it. Bits are doubled from `64`. Some look tells, and any that does tells the sign of `x`, `0` included. -/
theorem compare_exact {ι : Type*} [Fintype ι] [DecidableEq ι] (t : Matrix ι ι ℚ) {β : ι → ℝ} {i₀ : ι} (one : β i₀ = 1)
    (table : ∀ k, x * β k = ∑ n, (t n k : ℝ) * β n) (hi : Closes i x) :
    (∃ m, (told (least t.charpoly) (64 * 2 ^ m) (i (64 * 2 ^ m))).isSome) ∧
      ∀ b s, told (least t.charpoly) b (i b) = some s → s = SignType.sign x := by
  have ne := (charpoly_monic t).ne_zero
  refine ⟨?_, fun b s h => told_right hi (gap ne (table_zero t one table)) h⟩
  have far : Tendsto (fun m : ℕ => 64 * 2 ^ m) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2)).const_mul_atTop' (by norm_num)
  exact (far.eventually (told_ends hi (least_pos ne))).exists

/-- Worked through: `√2` against any fraction `r`. The products of sides are `1` and `√2`, and the table says what `√2 - r` times each comes to. -/
theorem root_two_told (r : ℚ) : let t : Matrix (Fin 2) (Fin 2) ℚ := !![-r, 2; 1, -r]
    let i : ℕ → Bounds := fun b => ((Bounds.of 2 b).root b).plus (Bounds.of r b).negate
    (∃ m, (told (least t.charpoly) (64 * 2 ^ m) (i (64 * 2 ^ m))).isSome) ∧
      ∀ b s, told (least t.charpoly) b (i b) = some s → s = SignType.sign (√2 - (r : ℝ)) := by
  intro t i
  have two : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have c2 : Closes (Bounds.of 2) 2 := by simpa using closes_of 2
  refine compare_exact t (β := ![1, √2]) (i₀ := 0) rfl (fun k => ?_) ((c2.root (by norm_num)).plus (closes_of r).negate)
  fin_cases k
  · simp [t, Fin.sum_univ_two]; ring
  · simp [t, Fin.sum_univ_two]; linear_combination two

end Distinctions.Ledger.Exact
