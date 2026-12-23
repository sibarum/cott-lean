import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Directions as pairs, and full turns

A direction is a pair `(q, p)` that is not reduced. Pairs multiply, and that adds their turning. There are no angles here:
nothing in this file mentions or imports `π`, `sin`, `cos` or `exp`.

* The pair `1/1` is an eighth of a turn. Its powers lie on a spiral that never repeats, while their directions repeat every
  eight (`spiral_injective`, `spiral_sameWay`). What reducing throws away is a power of `16` for each full turn.
* The full turns can also be counted from outside, by noting each time a walk passes the starting direction, with sign
  tests alone. The two agree (`walk_agrees`), and a walk that comes back has size `16 ^ turns` (`walk_closes`).
* A full turn belongs to a loop and to no node on it. Every node of a loop can have a direction, but no labels count the
  turning all the way round (`ring_no_count`), though they do if one link is left out (`ring_but_one`).
* The square root shows the same thing with nothing put in by hand (`roots_twist`): each node has two roots, neighbours
  prefer the nearer one, and round zero the preferences cannot all be met.
* The spiral is not a general way to write directions. `3/4` is on it nowhere (`three_four_off`), and is no fraction of a
  turn at all (`three_four_never_back`).
-/

namespace Distinctions

namespace Spiral

/-- No fraction squares to `-1`, so every pair but `0/0` can be undone. -/
instance : Fact (∀ r : ℚ, r ^ 2 ≠ (-1) + 0 * r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩

/-- A pair `(q, p)`, opened with sum `0` and product `1`: the second side squares to `-1`. -/
abbrev Pair := QuadraticAlgebra ℚ (-1) 0

/-- Two pairs face the same way if one is a positive multiple of the other. Unlike equal slopes, this keeps `1/1` and
its opposite apart. -/
def SameWay (x y : Pair) : Prop := ∃ c : ℚ, 0 < c ∧ y = c • x

/-- `1/1`, an eighth of a turn. -/
def step : Pair := ⟨1, 1⟩

theorem step_ne : step ≠ 0 := fun h => one_ne_zero (congrArg QuadraticAlgebra.re h)

/-- The size, squared. It is a fraction, so no root is needed. -/
def size (x : Pair) : ℚ := QuadraticAlgebra.norm x

theorem size_eq (x : Pair) : size x = x.re * x.re + x.im * x.im := by
  simp [size, QuadraticAlgebra.norm_def]

theorem size_step : size step = 2 := by rw [size_eq]; norm_num [step]

/-- Sizes multiply, whichever way one turns. -/
theorem size_spiral (n : ℤ) : size (step ^ n) = 2 ^ n := by
  have h : step ^ n * step ^ (-n) = 1 := by rw [← zpow_add₀ step_ne]; simp
  have hp : ∀ n : ℕ, size (step ^ n) = 2 ^ n := fun n => by
    rw [← size_step]; exact map_pow QuadraticAlgebra.norm step n
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using hp m
  · have h' : size (step ^ (-(m : ℤ))) * size (step ^ m) = 1 := by
      have := congrArg QuadraticAlgebra.norm h
      rw [map_mul, map_one, neg_neg] at this
      simpa [size] using this
    rw [hp] at h'
    rw [zpow_neg (2 : ℚ), zpow_natCast]
    exact eq_inv_of_mul_eq_one_left h'

/-- **The spiral never repeats.** -/
theorem spiral_injective : Function.Injective fun n : ℤ => step ^ n := by
  intro m n h
  have h' := congrArg size h
  simp only [size_spiral] at h'
  exact zpow_right_injective₀ (by norm_num) (by norm_num) h'

/-- **One full turn is the number `16`.** -/
theorem step_eight : step ^ 8 = (16 : ℚ) • (1 : Pair) := by
  ext <;> norm_num [step, pow_succ] <;> rfl

/-- Going the other way by the mirrored pair `-1/1` ends in the same place, so only the inverse keeps count. -/
theorem mirrored_eight : (star step) ^ 8 = step ^ 8 := by
  ext <;> norm_num [step, pow_succ]

/-- The first eight powers. -/
def compass : ℕ → Pair
  | 0 => ⟨1, 0⟩ | 1 => ⟨1, 1⟩ | 2 => ⟨0, 2⟩ | 3 => ⟨-2, 2⟩
  | 4 => ⟨-4, 0⟩ | 5 => ⟨-4, -4⟩ | 6 => ⟨0, -8⟩ | _ => ⟨8, -8⟩

theorem compass_eq {r : ℕ} (h : r < 8) : step ^ r = compass r := by
  interval_cases r <;> ext <;> norm_num [step, pow_succ, compass] <;> rfl

/-- **Every power is a compass point, times `16` for each full turn.** -/
theorem spiral_eq (n : ℤ) : step ^ n = (16 : ℚ) ^ (n / 8) • compass (n % 8).toNat := by
  have h0 : 0 ≤ n % 8 := Int.emod_nonneg _ (by norm_num)
  have h8 : n % 8 < 8 := Int.emod_lt_of_pos _ (by norm_num)
  have e8 : (step ^ (8 : ℤ)) = algebraMap ℚ Pair 16 := by
    rw [Algebra.algebraMap_eq_smul_one, ← step_eight]; rfl
  rw [← compass_eq (by omega), ← zpow_natCast, Int.toNat_of_nonneg h0, Algebra.smul_def, map_zpow₀, ← e8, ← zpow_mul,
    ← zpow_add₀ step_ne, Int.mul_ediv_add_emod]

theorem sameWay_size {x y : Pair} (h : SameWay x y) : ∃ c : ℚ, 0 < c ∧ size y = c ^ 2 * size x := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, hc, by simp only [size_eq, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul]; ring⟩

/-- **Directions repeat every eight steps, and only then.** -/
theorem spiral_sameWay (n : ℤ) : SameWay 1 (step ^ n) ↔ 8 ∣ n := by
  constructor
  · rintro ⟨c, hc, h⟩
    rw [spiral_eq] at h
    have ht : (0 : ℚ) < 16 ^ (n / 8) := zpow_pos (by norm_num) _
    have hre := congrArg QuadraticAlgebra.re h
    have him := congrArg QuadraticAlgebra.im h
    have h0 : 0 ≤ n % 8 := Int.emod_nonneg _ (by norm_num)
    have h8 : n % 8 < 8 := Int.emod_lt_of_pos _ (by norm_num)
    refine Int.dvd_of_emod_eq_zero ?_
    generalize n % 8 = r at *
    interval_cases r <;> simp [compass] at hre him ⊢ <;> nlinarith
  · rintro ⟨k, rfl⟩
    refine ⟨16 ^ k, zpow_pos (by norm_num) _, ?_⟩
    rw [spiral_eq]
    simp only [Int.mul_ediv_cancel_left _ (by norm_num : (8 : ℤ) ≠ 0), Int.mul_emod_right]
    congr 1

/-! ## Counting full turns from outside -/

/-- Which way `y` lies from `x`: positive if ahead by less than half a turn, negative if behind. -/
def ahead (x y : Pair) : ℚ := x.re * y.im - x.im * y.re

/-- Whether going the short way from `x` to `y` passes the starting direction, and which way. It uses signs only, and
does not know about `step`. -/
def passed (x y : Pair) : ℤ :=
  if x.im < 0 ∧ 0 ≤ y.im ∧ 0 < ahead x y then 1 else if 0 ≤ x.im ∧ y.im < 0 ∧ ahead x y < 0 then -1 else 0

/-- Sizes make no difference to it. -/
theorem passed_smul {c d : ℚ} (hc : 0 < c) (hd : 0 < d) (x y : Pair) : passed (c • x) (d • y) = passed x y := by
  have e : ahead (c • x) (d • y) = c * d * ahead x y := by
    simp only [ahead, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul]; ring
  have hcd := mul_pos hc hd
  have hneg : ∀ {k : ℚ}, 0 < k → ∀ t, k * t < 0 ↔ t < 0 := fun hk t =>
    ⟨fun h => by by_contra h'; exact absurd (mul_nonneg hk.le (not_lt.1 h')) h.not_ge, mul_neg_of_pos_of_neg hk⟩
  simp only [passed, e, QuadraticAlgebra.im_smul, smul_eq_mul, mul_pos_iff_of_pos_left hcd, mul_nonneg_iff_of_pos_left hc,
    mul_nonneg_iff_of_pos_left hd, hneg hc, hneg hd, hneg hcd]

theorem passed_compass : ∀ r < 8, passed (compass r) (compass ((r + 1) % 8)) = if r = 7 then 1 else 0 := by
  decide +kernel

/-- One more step passes the start exactly when it completes a turn. -/
theorem passed_step (n : ℤ) : passed (step ^ n) (step ^ (n + 1)) = (n + 1) / 8 - n / 8 := by
  rw [spiral_eq n, spiral_eq (n + 1), passed_smul (zpow_pos (by norm_num) _) (zpow_pos (by norm_num) _),
    show ((n + 1) % 8).toNat = ((n % 8).toNat + 1) % 8 by omega, passed_compass _ (by omega)]
  split <;> omega

theorem passed_back (x y : Pair) : passed y x = - passed x y := by
  have e : ahead y x = - ahead x y := by simp only [ahead]; ring
  simp only [passed, e, neg_pos, neg_neg_iff_pos]
  by_cases h₁ : x.im < 0
  · simp [h₁, not_le.2 h₁, and_comm]
    split <;> rfl
  · have h₁' := not_lt.1 h₁
    simp [h₁, h₁']
    split <;> rfl

/-- A walk by eighth turns, `true` for forward and `false` for back: where it ends, starting from `x`. -/
def walk : List Bool → Pair → Pair
  | [], x => x
  | true :: l, x => walk l (x * step)
  | false :: l, x => walk l (x * step⁻¹)

/-- How often it passes the starting direction, forward less back. -/
def turns : List Bool → Pair → ℤ
  | [], _ => 0
  | true :: l, x => passed x (x * step) + turns l (x * step)
  | false :: l, x => passed x (x * step⁻¹) + turns l (x * step⁻¹)

theorem walk_from (l : List Bool) (n : ℤ) :
    ∃ m : ℤ, walk l (step ^ n) = step ^ m ∧ turns l (step ^ n) = m / 8 - n / 8 := by
  induction l generalizing n with
  | nil => exact ⟨n, rfl, by simp [turns]⟩
  | cons b l ih =>
    cases b
    · have e : step ^ n * step⁻¹ = step ^ (n - 1) := by rw [zpow_sub_one₀ step_ne]
      obtain ⟨m, h₁, h₂⟩ := ih (n - 1)
      refine ⟨m, by simp only [walk, e, h₁], ?_⟩
      have := passed_step (n - 1)
      rw [sub_add_cancel] at this
      simp only [turns, e, h₂]
      rw [passed_back, this]; ring
    · have e : step ^ n * step = step ^ (n + 1) := by rw [zpow_add_one₀ step_ne]
      obtain ⟨m, h₁, h₂⟩ := ih (n + 1)
      refine ⟨m, by simp only [walk, e, h₁], ?_⟩
      simp only [turns, e, h₂, passed_step]; ring

/-- **The two counts agree.** Wherever a walk ends, the turns counted by passing the start are the `16`s in the pair. -/
theorem walk_agrees (l : List Bool) : ∃ r < 8, walk l 1 = (16 : ℚ) ^ turns l 1 • compass r := by
  obtain ⟨m, h₁, h₂⟩ := walk_from l 0
  simp only [zpow_zero, Int.zero_ediv, sub_zero] at h₁ h₂
  exact ⟨(m % 8).toNat, by omega, by rw [h₁, h₂, spiral_eq]⟩

/-- **A walk that comes back to its direction is the number `16 ^ turns`.** So it is `1` exactly when it went round no
times on balance. -/
theorem walk_closes (l : List Bool) (h : SameWay 1 (walk l 1)) : walk l 1 = (16 : ℚ) ^ turns l 1 • (1 : Pair) := by
  obtain ⟨m, h₁, h₂⟩ := walk_from l 0
  simp only [zpow_zero, Int.zero_ediv, sub_zero] at h₁ h₂
  rw [h₁, spiral_sameWay] at h
  rw [h₁, h₂, spiral_eq, Int.emod_eq_zero_of_dvd h]
  rfl

/-- Once round, and there and back again. -/
example : turns (List.replicate 8 true) 1 = 1 ∧ turns (List.replicate 8 false) 1 = -1 ∧
    turns [true, true, false, false] 1 = 0 := by
  decide +kernel

/-! ## A full turn belongs to the loop -/

/-- Directions can be put on a ring of `n` nodes, each an eighth of a turn on from the last, exactly when `8` divides
`n`. -/
theorem ring_directions (n : ℕ) [NeZero n] :
    (∃ r : ZMod n → Pair, (∀ i, r i ≠ 0) ∧ ∀ i, SameWay (r i * step) (r (i + 1))) ↔ 8 ∣ n := by
  constructor
  · rintro ⟨r, h0, h⟩
    have hk : ∀ k : ℕ, SameWay (r 0 * step ^ k) (r k) := by
      intro k
      induction k with
      | zero => exact ⟨1, one_pos, by simp⟩
      | succ k ih =>
        obtain ⟨c, hc, e⟩ := ih
        obtain ⟨d, hd, e'⟩ := h k
        refine ⟨d * c, mul_pos hd hc, ?_⟩
        rw [Nat.cast_succ, e', e, pow_succ, smul_mul_assoc, smul_smul, mul_assoc]
    obtain ⟨c, hc, e⟩ := hk n
    rw [ZMod.natCast_self] at e
    have e1 : (1 : Pair) = c • step ^ n := by
      apply mul_left_cancel₀ (h0 0)
      rw [mul_one, mul_smul_comm]; exact e
    have : SameWay 1 (step ^ (n : ℤ)) := by
      refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
      rw [e1, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, zpow_natCast]
    exact_mod_cast (spiral_sameWay n).1 this
  · intro hn
    refine ⟨fun i => step ^ (i.val : ℤ), fun i => zpow_ne_zero _ step_ne, fun i => ?_⟩
    obtain ⟨j, hj⟩ : (8 : ℤ) ∣ ((i + 1).val : ℤ) - (i.val + 1) := by
      have h1 : (((i + 1).val : ℤ) : ZMod n) = ((i.val + 1 : ℤ) : ZMod n) := by simp
      have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
      have h3 : (8 : ℤ) ∣ n := by exact_mod_cast hn
      have h4 := h3.trans h2
      omega
    refine ⟨16 ^ j, zpow_pos (by norm_num) _, ?_⟩
    have e8 : (step ^ (8 : ℤ)) = algebraMap ℚ Pair 16 := by
      rw [Algebra.algebraMap_eq_smul_one, ← step_eight]; rfl
    change step ^ ((i + 1).val : ℤ) = _
    rw [show ((i + 1).val : ℤ) = 8 * j + (i.val + 1) by omega, zpow_add₀ step_ne, zpow_mul, e8, ← map_zpow₀,
      ← Algebra.smul_def, zpow_add_one₀ step_ne]

/-- **No labels count the turning all the way round**, on a ring of any length. -/
theorem ring_no_count (n : ℕ) [NeZero n] : ¬ ∃ l : ZMod n → ℤ, ∀ i, l (i + 1) = l i + 1 := by
  rintro ⟨l, h⟩
  have hk : ∀ k : ℕ, l k = l 0 + k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, h, ih]; push_cast; ring
  have := hk n
  rw [ZMod.natCast_self] at this
  have := NeZero.ne n
  omega

/-- Leave out one link and they do. So no link is to blame. -/
theorem ring_but_one (n : ℕ) [NeZero n] (j : ZMod n) : ∃ l : ZMod n → ℤ, ∀ i, i ≠ j → l (i + 1) = l i + 1 := by
  refine ⟨fun i => (i - (j + 1)).val, fun i hi => ?_⟩
  have h : (i - (j + 1)) + 1 ≠ 0 := fun h => hi (by linear_combination h)
  have e : i + 1 - (j + 1) = (i - (j + 1)) + 1 := by ring
  change ((i + 1 - (j + 1)).val : ℤ) = ((i - (j + 1)).val : ℤ) + 1
  rw [e]
  generalize i - (j + 1) = x at *
  have hlt : x.val + 1 < n := by
    refine lt_of_le_of_ne (ZMod.val_lt x) fun h' => h ?_
    have := congrArg (Nat.cast : ℕ → ZMod n) h'
    simpa using this
  have : (x + 1).val = x.val + 1 := by
    have := ZMod.val_natCast_of_lt hlt
    rwa [Nat.cast_succ, ZMod.natCast_zmod_val] at this
  rw [this]; push_cast; ring

/-! ## The square root twists with nothing put in by hand -/

/-- Less than a quarter turn apart. -/
def Near (x y : Pair) : Prop := 0 < x.re * y.re + x.im * y.im

/-- Four nodes round zero: `1/0` turned by quarters. -/
def around : ZMod 4 → Pair := ![⟨1, 0⟩, ⟨0, 2⟩, ⟨-4, 0⟩, ⟨0, -8⟩]

/-- Four nodes on a loop that misses zero. -/
def aside : ZMod 4 → Pair := ![⟨1, 0⟩, ⟨3, 4⟩, ⟨9, 0⟩, ⟨3, -4⟩]

theorem near_or (x y : Pair) (h : x.re * y.re + x.im * y.im ≠ 0) : Near x y ∨ Near x (-y) := by
  unfold Near
  rcases lt_or_gt_of_ne h with h | h
  · right; simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]; linarith
  · exact .inl h

/-- **Round zero, no choice of square roots keeps every neighbour near.** The nodes are plain values, and each has two
roots. -/
theorem roots_twist : ¬ ∃ r : ZMod 4 → Pair, (∀ i, r i * r i = around i) ∧ ∀ i, Near (r i) (r (i + 1)) := by
  rintro ⟨r, hr, hn⟩
  have root : ∀ i (s : Pair), s * s = around i → r i = s ∨ r i = -s := fun i s hs =>
    mul_self_eq_mul_self_iff.1 ((hr i).trans hs.symm)
  have h0 := root 0 ⟨1, 0⟩ (by decide +kernel)
  have h1 := root 1 ⟨1, 1⟩ (by decide +kernel)
  have h2 := root 2 ⟨0, 2⟩ (by decide +kernel)
  have h3 := root 3 ⟨-2, 2⟩ (by decide +kernel)
  have n0 : Near (r 0) (r 1) := hn 0
  have n1 : Near (r 1) (r 2) := hn 1
  have n2 : Near (r 2) (r 3) := hn 2
  have n3 : Near (r 3) (r 0) := hn 3
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rw [h0, h1] at n0 <;> rw [h1, h2] at n1 <;> rw [h2, h3] at n2 <;> rw [h3, h0] at n3 <;>
    simp only [Near, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg] at n0 n1 n2 n3 <;> linarith

/-- Leave out the last link and a choice exists, so again no single link is to blame. -/
theorem roots_but_one :
    ∃ r : ZMod 4 → Pair, (∀ i, r i * r i = around i) ∧ ∀ i, i ≠ 3 → Near (r i) (r (i + 1)) := by
  exact ⟨![⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 2⟩, ⟨-2, 2⟩], by decide +kernel, by unfold Near; decide +kernel⟩

/-- **On a loop that misses zero, a choice exists.** -/
theorem roots_settle : ∃ r : ZMod 4 → Pair, (∀ i, r i * r i = aside i) ∧ ∀ i, Near (r i) (r (i + 1)) := by
  exact ⟨![⟨1, 0⟩, ⟨2, 1⟩, ⟨3, 0⟩, ⟨2, -1⟩], by decide +kernel, by unfold Near; decide +kernel⟩

/-- The same sign tests count one turn for the first loop and none for the second. -/
theorem loops_counted : ∑ i, passed (around i) (around (i + 1)) = 1 ∧ ∑ i, passed (aside i) (aside (i + 1)) = 0 := by
  decide +kernel

/-! ## What the spiral cannot write -/

/-- The slope `3/4`. -/
def threeFour : Pair := ⟨4, 3⟩

/-- `3/4` never comes back, even to the opposite direction: its powers always have something in the second place. So it is
no fraction of a turn. -/
theorem three_four_never_back (n : ℕ) : (threeFour ^ (n + 1)).im ≠ 0 := by
  have h : ∃ a b : ℤ, (threeFour ^ (n + 1)).re = a ∧ (threeFour ^ (n + 1)).im = b ∧ a % 5 = (3 * b) % 5 ∧ b % 5 ≠ 0 := by
    induction n with
    | zero => exact ⟨4, 3, by simp [threeFour], by simp [threeFour], by norm_num, by norm_num⟩
    | succ n ih =>
      obtain ⟨a, b, h₁, h₂, h₃, h₄⟩ := ih
      refine ⟨4 * a - 3 * b, 3 * a + 4 * b, ?_, ?_, by omega, by omega⟩ <;>
        rw [pow_succ] <;> generalize threeFour ^ (n + 1) = z at * <;> simp [h₁, h₂, threeFour] <;> ring
  obtain ⟨a, b, _, h₂, _, h₄⟩ := h
  rw [h₂]
  intro h
  have : b = 0 := by exact_mod_cast h
  exact h₄ (by rw [this]; rfl)

/-- **`3/4` is nowhere on the spiral of `1/1`**, at any size. -/
theorem three_four_off (n : ℤ) : ¬ SameWay (step ^ n) threeFour := by
  rintro ⟨c, hc, h⟩
  rw [spiral_eq, smul_smul] at h
  have h0 : 0 ≤ n % 8 := Int.emod_nonneg _ (by norm_num)
  have h8 : n % 8 < 8 := Int.emod_lt_of_pos _ (by norm_num)
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul, threeFour] at hre him
  generalize c * 16 ^ (n / 8) = d at *
  generalize n % 8 = r at *
  interval_cases r <;> simp [compass] at hre him <;> linarith

end Spiral

end Distinctions
