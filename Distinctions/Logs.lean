import Distinctions.Graph
import Distinctions.Wires
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# One graph run with either operation, and the logarithm

A number graph has one kind of joining node besides branch. Here that node is a parameter, `split` for `+` and
`polarize` for `*`. Run with `+` the graph multiplies, run with `*` it takes powers. Running one graph both ways, by
`+` from `1` and by `*` from a base, pairs each power with its exponent. That pairing is the logarithm, at every
fraction.
-/

namespace Distinctions

namespace Wiring

/-- The joining node of an operation. -/
def node : Op → Wiring (.both .line .line) .line
  | .split => plus
  | .polarize => times

/-- What the operation starts from: void or unit. -/
def start : Op → Wiring .none .line
  | .split => void
  | .polarize => unit

/-- `n` rounds: branch once per round, and join by the operation. -/
def rounds (o : Op) : ℕ → Wiring .line .line
  | 0 => drop.seq (start o)
  | n + 1 => (branch.seq ((rounds o n).beside (straight _))).seq (node o)

theorem rounds_split (n : ℕ) : rounds .split n = count n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rounds, count, ih, node]

section Ring

variable {K : Type*} [CommRing K]

theorem rounds_plus (n : ℕ) (x y : K) : (rounds .split n).Allows (· * ·) x y ↔ y = n * x := by
  rw [rounds_split, count_allows]

/-- **The same graph run with `*` takes powers.** -/
theorem rounds_times (n : ℕ) (x y : K) : (rounds .polarize n).Allows (· * ·) x y ↔ y = x ^ n := by
  induction n generalizing x y with
  | zero => simp [rounds, start, Allows]
  | succ n ih =>
    simp only [rounds, node, Allows, ih, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨c, d, ⟨h₁, h₂⟩, h₃, h₄⟩, h₅⟩
      subst h₁ h₂ h₃ h₄ h₅
      exact (pow_succ _ _).symm
    · rintro rfl
      exact ⟨x ^ n, x, ⟨x, x, ⟨rfl, rfl⟩, rfl, rfl⟩, (pow_succ _ _).symm⟩

/-! ## The mirror -/

/-- Exchange branch with the joining node of `o`, and a line that stops with a line that starts. -/
def mirror (o : Op) : {s t : Ends} → Wiring s t → Wiring s t
  | _, _, plus => branch.back
  | _, _, times => branch.back
  | _, _, branch => (node o).back
  | _, _, drop => (start o).back
  | _, _, void => drop.back
  | _, _, unit => drop.back
  | _, _, seq f g => (f.mirror o).seq (g.mirror o)
  | _, _, beside f g => (f.mirror o).beside (g.mirror o)
  | _, _, back f => (f.mirror o).back
  | _, _, straight s => straight s
  | _, _, swap s t => swap s t
  | _, _, regroup s t u => regroup s t u
  | _, _, pad s => pad s

/-- **A number graph is its own mirror image**, for either operation: exchanging branch with the joining node is the
same as reading the graph from the other end. -/
theorem mirror_rounds (o : Op) (n : ℕ) (x y : K) :
    ((rounds o n).mirror o).Allows (· * ·) x y ↔ (rounds o n).back.Allows (· * ·) x y := by
  induction n generalizing x y with
  | zero => cases o <;> simp [rounds, mirror, start, Allows]
  | succ n ih =>
    simp only [Allows] at ih
    cases o <;>
    · simp only [rounds, mirror, node, Allows, ih, Prod.exists]
      constructor
      · rintro ⟨a, b, ⟨c, d, h₁, h₂, h₃⟩, h₄, h₅⟩
        subst h₄ h₅ h₃
        exact ⟨c, _, ⟨_, _, ⟨rfl, rfl⟩, h₂, rfl⟩, h₁⟩
      · rintro ⟨a, b, ⟨c, d, ⟨h₁, h₂⟩, h₃, h₄⟩, h₅⟩
        subst h₁ h₂ h₄
        exact ⟨_, _, ⟨a, _, h₅, h₃, rfl⟩, rfl, rfl⟩

/-! ## Both sides of a foundation held equal -/

/-- Closing to void by `+` with both sides equal leaves only void. -/
theorem equal_sides_plus [NoZeroDivisors K] [CharZero K] (x : K) :
    (branch.seq (node .split)).Allows (· * ·) x 0 ↔ x = 0 := by
  simp only [node, Allows, Prod.exists]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩
    exact add_self_eq_zero.1 h
  · rintro rfl; exact ⟨0, 0, ⟨rfl, rfl⟩, add_zero 0⟩

/-- **Closing to unit by `*` with both sides equal leaves `1` and `-1`.** -/
theorem equal_sides_times [NoZeroDivisors K] (x : K) :
    (branch.seq (node .polarize)).Allows (· * ·) x 1 ↔ x = 1 ∨ x = -1 := by
  rw [node, square, eq_comm, mul_self_eq_one_iff]

/-! ## Every fraction as one graph -/

/-- `a` rounds forward, `b` rounds forward on the other side, `q` rounds backward: the fraction `(a - b) / q`. -/
def fraction (o : Op) (a b q : ℕ) : Wiring .line .line :=
  ((((branch.seq (((rounds o a).seq (node o).back).beside (rounds o b))).seq (regroup _ _ _)).seq
    ((straight _).beside (branch.back.seq drop))).seq (pad _).back).seq (rounds o q).back

theorem fraction_plus (a b q : ℕ) (x y : K) :
    (fraction .split a b q).Allows (· * ·) x y ↔ q * y + b * x = a * x := by
  simp only [fraction, Allows, rounds_plus, node, Prod.exists]
  constructor
  · rintro ⟨_, ⟨_, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, ⟨h₁, h₂⟩, ⟨_, h₃, h₄⟩, h₅⟩, h₆⟩, h₇, _, ⟨h₈, h₉⟩, _⟩, h₁₀⟩, h₁₁⟩
    simp only [Prod.mk.injEq] at h₆
    grind
  · intro h
    exact ⟨q * y, ⟨q * y, PUnit.unit, ⟨q * y, b * x, b * x,
      ⟨q * y, b * x, b * x, ⟨x, x, ⟨rfl, rfl⟩, ⟨a * x, rfl, h⟩, rfl⟩, rfl⟩,
      rfl, b * x, ⟨rfl, rfl⟩, trivial⟩, rfl⟩, rfl⟩

theorem fraction_times (a b q : ℕ) (x y : K) :
    (fraction .polarize a b q).Allows (· * ·) x y ↔ y ^ q * x ^ b = x ^ a := by
  simp only [fraction, Allows, rounds_times, node, Prod.exists]
  constructor
  · rintro ⟨_, ⟨_, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, ⟨h₁, h₂⟩, ⟨_, h₃, h₄⟩, h₅⟩, h₆⟩, h₇, _, ⟨h₈, h₉⟩, _⟩, h₁₀⟩, h₁₁⟩
    simp only [Prod.mk.injEq] at h₆
    grind
  · intro h
    exact ⟨y ^ q, ⟨y ^ q, PUnit.unit, ⟨y ^ q, x ^ b, x ^ b,
      ⟨y ^ q, x ^ b, x ^ b, ⟨x, x, ⟨rfl, rfl⟩, ⟨x ^ a, rfl, h⟩, rfl⟩, rfl⟩,
      rfl, x ^ b, ⟨rfl, rfl⟩, trivial⟩, rfl⟩, rfl⟩

end Ring

/-- **The mirror stops at fractions.** Two rounds forward and two backward, by `*`, allow `1` with `-1`. The mirror image
does not. -/
theorem mirror_not_fraction :
    ((rounds .polarize 2).seq (rounds .polarize 2).back).back.Allows (· * ·) (1 : ℝ) (-1 : ℝ) ∧
      ¬ (((rounds .polarize 2).seq (rounds .polarize 2).back).mirror .polarize).Allows (· * ·) (1 : ℝ) (-1 : ℝ) := by
  constructor
  · simp [Allows, rounds_times]
  · rintro ⟨z, -, h⟩
    have h' := (mirror_rounds .polarize 2 (-1 : ℝ) z).1 h
    simp only [Allows, rounds_times] at h'
    nlinarith [sq_nonneg z]

/-! ## The two runs -/

/-- By `+` from `1`, the graph of a fraction gives that fraction. -/
theorem run_plus (a b : ℕ) {q : ℕ} (hq : q ≠ 0) (l : ℝ) :
    (fraction .split a b q).Allows (· * ·) (1 : ℝ) l ↔ l = ((a : ℝ) - b) / q := by
  have : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq
  rw [fraction_plus, eq_div_iff this]
  constructor <;> intro h <;> linarith

/-- By `*` from a base, it gives the base to that power, and nothing else that is positive. Only the fraction matters,
not which graph was used for it. -/
theorem run_times {g : ℝ} (hg : 0 < g) (a b : ℕ) {q : ℕ} (hq : q ≠ 0) {y : ℝ} (hy : 0 < y) :
    (fraction .polarize a b q).Allows (· * ·) g y ↔ y = g ^ (((a : ℝ) - b) / q) := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hp : (g ^ (((a : ℝ) - b) / q)) ^ q = g ^ a / g ^ b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le, div_mul_cancel₀ _ hq', Real.rpow_sub hg, Real.rpow_natCast,
      Real.rpow_natCast]
  rw [fraction_times, ← eq_div_iff (pow_pos hg b).ne', ← hp]
  exact pow_left_inj₀ hy.le (Real.rpow_pos_of_pos hg _).le hq

/-- A half gives both square roots: the graph does not choose the sign. -/
theorem half_both_signs (y : ℝ) :
    (fraction .polarize 1 0 2).Allows (· * ·) (2 : ℝ) y ↔ y = √2 ∨ y = -√2 := by
  rw [fraction_times, pow_zero, mul_one, pow_one, ← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt (by norm_num)]

end Wiring

/-! ## The logarithm -/

open Wiring

/-- `x` and `l` are the results of one graph run both ways: by `*` from the base `g`, and by `+` from `1`. -/
def LogRow (g x l : ℝ) : Prop :=
  0 < x ∧ ∃ a b q : ℕ, q ≠ 0 ∧
    (fraction .polarize a b q).Allows (· * ·) g x ∧ (fraction .split a b q).Allows (· * ·) 1 l

theorem logRow_iff_rpow {g : ℝ} (hg : 0 < g) (x l : ℝ) : LogRow g x l ↔ ∃ r : ℚ, l = r ∧ x = g ^ (r : ℝ) := by
  constructor
  · rintro ⟨hx, a, b, q, hq, h₁, h₂⟩
    refine ⟨((a : ℚ) - b) / q, ?_, ?_⟩
    · rw [(run_plus a b hq l).1 h₂]; push_cast; rfl
    · rw [(run_times hg a b hq hx).1 h₁]; push_cast; rfl
  · rintro ⟨r, rfl, rfl⟩
    have hx := Real.rpow_pos_of_pos hg (r : ℝ)
    have hr : (r : ℝ) = ((r.num.toNat : ℝ) - ((-r.num).toNat : ℝ)) / r.den := by
      have h : ((r.num.toNat : ℤ) : ℝ) - (((-r.num).toNat : ℤ) : ℝ) = r.num := by
        rw [← Int.cast_sub, Int.toNat_sub_toNat_neg]
      rw [Int.cast_natCast, Int.cast_natCast] at h
      rw [h]; exact Rat.cast_def r
    exact ⟨hx, _, _, _, r.den_nz, (run_times hg _ _ r.den_nz hx).2 (by rw [← hr]), (run_plus _ _ r.den_nz _).2 hr⟩

/-- **The rows are the logarithm, exactly where it is a fraction.** -/
theorem logRow_iff_logb {g : ℝ} (hg : 0 < g) (hg1 : g ≠ 1) (x l : ℝ) :
    LogRow g x l ↔ 0 < x ∧ l = Real.logb g x ∧ ∃ r : ℚ, l = r := by
  rw [logRow_iff_rpow hg]
  constructor
  · rintro ⟨r, rfl, rfl⟩
    exact ⟨Real.rpow_pos_of_pos hg _, (Real.logb_rpow hg hg1).symm, r, rfl⟩
  · rintro ⟨hx, h, r, rfl⟩
    exact ⟨r, rfl, by rw [h, Real.rpow_logb hg hg1 hx]⟩

/-- **Every fraction has exactly one row.** -/
theorem logRow_complete {g : ℝ} (hg : 0 < g) (r : ℚ) : ∃! x, LogRow g x r := by
  refine ⟨g ^ (r : ℝ), (logRow_iff_rpow hg _ _).2 ⟨r, rfl, rfl⟩, fun x h => ?_⟩
  obtain ⟨s, hs, rfl⟩ := (logRow_iff_rpow hg _ _).1 h
  rw [hs]

/-- **No value has two logarithms.** -/
theorem logRow_unique {g : ℝ} (hg : 0 < g) (hg1 : g ≠ 1) {x l k : ℝ} (h : LogRow g x l) (h' : LogRow g x k) :
    l = k := by
  rw [((logRow_iff_logb hg hg1 _ _).1 h).2.1, ((logRow_iff_logb hg hg1 _ _).1 h').2.1]

/-- **The logarithm law**: multiplying on one side is adding on the other. -/
theorem logRow_mul {g : ℝ} (hg : 0 < g) {x y l k : ℝ} (h : LogRow g x l) (h' : LogRow g y k) :
    LogRow g (x * y) (l + k) := by
  rw [logRow_iff_rpow hg] at *
  obtain ⟨r, rfl, rfl⟩ := h
  obtain ⟨s, rfl, rfl⟩ := h'
  exact ⟨r + s, by push_cast; rfl, by rw [Rat.cast_add, Real.rpow_add hg]⟩

/-- Rows come as close as one likes to any positive value. -/
theorem logRow_dense {g : ℝ} (hg : 1 < g) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    ∃ z l, x < z ∧ z < y ∧ LogRow g z l := by
  have hg0 : 0 < g := one_pos.trans hg
  obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn (Real.logb_lt_logb hg hx hxy)
  exact ⟨g ^ (r : ℝ), r, (Real.logb_lt_iff_lt_rpow hg hx).1 h₁, (Real.lt_logb_iff_rpow_lt hg (hx.trans hxy)).1 h₂,
    (logRow_iff_rpow hg0 _ _).2 ⟨r, rfl, rfl⟩⟩

/-! ## Base two -/

/-- **The only fractions with a row in base two are the whole powers of two.** -/
theorem two_row_iff (x : ℚ) : (∃ l, LogRow 2 x l) ↔ ∃ n : ℤ, x = 2 ^ n := by
  constructor
  · rintro ⟨l, hx, a, b, q, hq, h, -⟩
    have hx0 : 0 < x := by exact_mod_cast hx
    rw [fraction_times] at h
    have h : x ^ q * 2 ^ b = 2 ^ a := by exact_mod_cast h
    refine ⟨padicValRat 2 x, ?_⟩
    have hv := congrArg (padicValRat 2) h
    have h2 : padicValRat 2 (2 : ℚ) = 1 := by exact_mod_cast padicValRat.self (p := 2) (by norm_num)
    rw [padicValRat.mul (pow_ne_zero _ hx0.ne') (by positivity), padicValRat.pow, padicValRat.pow,
      padicValRat.pow, h2] at hv
    refine (pow_left_inj₀ hx0.le (by positivity) hq).1 ?_
    have h3 : (2 : ℚ) ^ b ≠ 0 := by positivity
    apply mul_right_cancel₀ h3
    rw [h, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ two_ne_zero]
    congr 1
    linarith
  · rintro ⟨n, rfl⟩
    exact ⟨n, (logRow_iff_rpow two_pos _ _).2 ⟨n, by simp, by simp⟩⟩

/-- **The gap at three**: no row holds it. -/
theorem three_no_row : ¬ ∃ l, LogRow 2 3 l := by
  intro h
  obtain ⟨n, hn⟩ := (two_row_iff 3).1 (by exact_mod_cast h)
  rcases le_or_gt n 1 with h1 | h1
  · have := zpow_le_zpow_right₀ (one_le_two : (1 : ℚ) ≤ 2) h1
    rw [← hn] at this; norm_num at this
  · have := zpow_le_zpow_right₀ (one_le_two : (1 : ℚ) ≤ 2) (show (2 : ℤ) ≤ n by omega)
    rw [← hn] at this; norm_num at this

/-- So the values with rows are not closed under adding: `1` and `2` have rows and `1 + 2` does not. -/
theorem rows_not_add : LogRow 2 1 0 ∧ LogRow 2 2 1 ∧ ¬ ∃ l, LogRow 2 (1 + 2) l := by
  refine ⟨(logRow_iff_rpow two_pos _ _).2 ⟨0, by simp, by simp⟩,
    (logRow_iff_rpow two_pos _ _).2 ⟨1, by simp, by simp⟩, ?_⟩
  rw [show (1 : ℝ) + 2 = 3 by norm_num]
  exact three_no_row

end Distinctions
