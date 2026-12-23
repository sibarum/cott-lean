import Distinctions.Pairs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The pair `*` and `^`

The same graphs with `*` in the place of `+` and `^` in the place of `*`, and the related pair as a structure.

* **`OpPair`**: values that join, and numbers that act on them. Acting by a count is that many rounds of joining, so the
  second operation belongs to the first. `+` with `*`, and `*` with `^`, are both cases.
* The numbers and the values need not be the same kind of thing. Choosing a base makes them the same, and then every such
  pair is ordinary arithmetic (`OpPair.base_carries`).
* With no base chosen, `^` has an order. Void and unit are one value, rounds of `^` are towers, and the foundation's two
  sides can no longer change places.
* With void and unit exchanged, `1` and `0`, they are different again and the towers start one step earlier, but no two
  values are sides.
-/

namespace Distinctions

open Wiring

/-! ## The related pair -/

/-- Two related operations: `join` on values, and `act` by numbers. (In algebra this is a module, written without
favouring `+`.) -/
structure OpPair (S V : Type*) [CommSemiring S] where
  join : V → V → V
  nothing : V
  act : S → V → V
  join_comm : ∀ x y, join x y = join y x
  join_assoc : ∀ x y z, join (join x y) z = join x (join y z)
  nothing_join : ∀ x, join nothing x = x
  /-- The link: acting on a whole is acting on its parts. -/
  act_join : ∀ s x y, act s (join x y) = join (act s x) (act s y)
  act_add : ∀ s t x, act (s + t) x = join (act s x) (act t x)
  act_mul : ∀ s t x, act (s * t) x = act s (act t x)
  act_one : ∀ x, act 1 x = x
  act_zero : ∀ x, act 0 x = nothing

namespace OpPair

/-- `+` with `*`. The numbers are the values. -/
def addMul (S : Type*) [CommSemiring S] : OpPair S S where
  join := (· + ·)
  nothing := 0
  act := (· * ·)
  join_comm := add_comm
  join_assoc := add_assoc
  nothing_join := zero_add
  act_join := mul_add
  act_add := add_mul
  act_mul := mul_assoc
  act_one := one_mul
  act_zero := zero_mul

/-- `*` with `^`. The values are positive and the numbers are any reals. -/
noncomputable def mulPow : OpPair ℝ (Set.Ioi (0 : ℝ)) where
  join x y := ⟨x * y, Set.mem_Ioi.2 (mul_pos x.2 y.2)⟩
  nothing := ⟨1, Set.mem_Ioi.2 one_pos⟩
  act s x := ⟨(x : ℝ) ^ s, Set.mem_Ioi.2 (Real.rpow_pos_of_pos x.2 s)⟩
  join_comm x y := Subtype.ext (mul_comm _ _)
  join_assoc x y z := Subtype.ext (mul_assoc _ _ _)
  nothing_join x := Subtype.ext (one_mul _)
  act_join s x y := Subtype.ext (Real.mul_rpow (le_of_lt x.2) (le_of_lt y.2))
  act_add s t x := Subtype.ext (Real.rpow_add x.2 s t)
  act_mul s t x := Subtype.ext (by simp only []; rw [mul_comm, Real.rpow_mul (le_of_lt x.2)])
  act_one x := Subtype.ext (Real.rpow_one _)
  act_zero x := Subtype.ext (Real.rpow_zero _)

/-- **`1` changes its role**: it is what acts as nothing by `*`, and then it is the value that joins as nothing. -/
theorem one_changes_role : (∀ x, (addMul ℝ).act 1 x = x) ∧ (mulPow.nothing : ℝ) = 1 := ⟨one_mul, rfl⟩

variable {S V : Type*} [CommSemiring S] (P : OpPair S V)

/-- `n` rounds of joining. -/
def joins : ℕ → V → V
  | 0, _ => P.nothing
  | n + 1, x => P.join (joins n x) x

/-- **Acting by a count is that many rounds of joining.** -/
theorem act_count (n : ℕ) (x : V) : P.act n x = P.joins n x := by
  induction n with
  | zero => rw [Nat.cast_zero, P.act_zero]; rfl
  | succ n ih => rw [Nat.cast_succ, P.act_add, ih, P.act_one]; rfl

/-- Once numbers are matched with values by `e`, the pair is a pair of nodes. -/
def nodes (e : S ≃ V) : Nodes V where
  plus a b c := P.join a b = c
  times a b c := P.act (e.symm a) b = c
  void c := c = P.nothing
  unit c := c = e 1

/-- **Every related pair passes the linking rule**, however numbers and values are matched. -/
theorem nodes_linked (e : S ≃ V) : (P.nodes e).Linked := by
  rw [Nodes.linked_iff]
  intro a b c y
  simp only [nodes, exists_eq_left', P.act_join]
  exact ⟨fun h => ⟨_, _, rfl, rfl, h⟩, fun ⟨_, _, h₁, h₂, h⟩ => by rw [h₁, h₂]; exact h⟩

/-- **Choosing a base gives ordinary arithmetic.** If every value is the base acted on by exactly one number, matching
them that way makes the pair `+` and `*` on the numbers. -/
theorem base_carries (e : S ≃ V) (g : V) (he : ∀ s, e s = P.act s g) : Carries e.symm (P.nodes e) (arith S) where
  plus a b c := by
    change P.join a b = c ↔ e.symm a + e.symm b = e.symm c
    rw [← e.injective.eq_iff, he, P.act_add, ← he, ← he]; simp
  times a b c := by
    change P.act (e.symm a) b = c ↔ e.symm a * e.symm b = e.symm c
    rw [← e.injective.eq_iff, he, P.act_mul, ← he]; simp
  void c := by
    change c = P.nothing ↔ e.symm c = 0
    rw [← e.injective.eq_iff, he 0, P.act_zero]; simp
  unit c := by
    change c = e 1 ↔ e.symm c = 1
    rw [Equiv.symm_apply_eq]

end OpPair

/-- The commutative stand-in for `^` in `Pairs.lean` is `^` itself, with the exponent read through the base. -/
theorem ladder_times_iff {g : ℝ} (hg : 0 < g) (hg1 : g ≠ 1) (a b c : Set.Ioi (0 : ℝ)) :
    (ladder g).times a b c ↔ (b : ℝ) ^ Real.logb g a = c := by
  change Real.logb g a * Real.logb g b = Real.logb g c ↔ _
  rw [← Real.logb_rpow_eq_mul_logb_of_pos b.2]
  exact ⟨fun h => by
    rw [← Real.rpow_logb hg hg1 (Real.rpow_pos_of_pos b.2 _), h, Real.rpow_logb hg hg1 c.2], fun h => by rw [h]⟩

/-! ## The graphs, with no base chosen -/

/-- `*` and `^` on positive values, with the first line as the exponent. -/
noncomputable def powers : Nodes (Set.Ioi (0 : ℝ)) where
  plus a b c := (a : ℝ) * b = c
  times a b c := (b : ℝ) ^ (a : ℝ) = c
  void c := (c : ℝ) = 1
  unit c := (c : ℝ) = 1

/-- The other order: the second line is the exponent. -/
noncomputable def powersBack : Nodes (Set.Ioi (0 : ℝ)) :=
  { powers with times := fun a b c => (a : ℝ) ^ (b : ℝ) = c }

/-- **Void and unit are the same value**: `x * 1 = x` and `x ^ 1 = x`. -/
theorem powers_void_iff_unit (c : Set.Ioi (0 : ℝ)) : powers.void c ↔ powers.unit c := Iff.rfl

/-- **The order of `^` is seen by the linking rule.** With the exponent first it holds. -/
theorem powers_linked : powers.Linked := by
  rw [Nodes.linked_iff]
  intro a b c y
  simp only [powers]
  constructor
  · rintro ⟨s, h, h'⟩
    refine ⟨⟨(b : ℝ) ^ (a : ℝ), Set.mem_Ioi.2 (Real.rpow_pos_of_pos b.2 _)⟩,
      ⟨(c : ℝ) ^ (a : ℝ), Set.mem_Ioi.2 (Real.rpow_pos_of_pos c.2 _)⟩, rfl, rfl, ?_⟩
    rw [← h', ← h, Real.mul_rpow (le_of_lt b.2) (le_of_lt c.2)]
  · rintro ⟨u, v, h₁, h₂, h₃⟩
    refine ⟨⟨(b : ℝ) * c, Set.mem_Ioi.2 (mul_pos b.2 c.2)⟩, rfl, ?_⟩
    rw [← h₃, ← h₁, ← h₂, Real.mul_rpow (le_of_lt b.2) (le_of_lt c.2)]

/-- With the exponent second it fails: `2 ^ (1 * 1)` is not `2 ^ 1 * 2 ^ 1`. -/
theorem powersBack_not_linked : ¬ powersBack.Linked := by
  rw [Nodes.linked_iff]
  intro h
  obtain ⟨u, v, h₁, h₂, h₃⟩ := (h ⟨2, Set.mem_Ioi.2 two_pos⟩ ⟨1, Set.mem_Ioi.2 one_pos⟩ ⟨1, Set.mem_Ioi.2 one_pos⟩ ⟨2, Set.mem_Ioi.2 two_pos⟩).1
    ⟨⟨1, Set.mem_Ioi.2 one_pos⟩, mul_one (1 : ℝ), Real.rpow_one 2⟩
  change (2 : ℝ) ^ (1 : ℝ) = u at h₁
  change (2 : ℝ) ^ (1 : ℝ) = v at h₂
  change (u : ℝ) * v = 2 at h₃
  rw [← h₁, ← h₂, Real.rpow_one] at h₃
  norm_num at h₃

/-- Rounds of `*` are whole powers, as before. -/
theorem powers_count (n : ℕ) (x y : Set.Ioi (0 : ℝ)) : (rounds .split n).Runs powers x y ↔ (y : ℝ) = (x : ℝ) ^ n := by
  induction n generalizing y with
  | zero => simp [runs_rounds_zero, Nodes.start, powers]
  | succ n ih =>
    simp only [runs_rounds_succ, ih, pow_succ]
    constructor
    · rintro ⟨z, h₁, h₂⟩
      change (z : ℝ) * x = y at h₂
      rw [← h₂, h₁]
    · intro h; exact ⟨⟨(x : ℝ) ^ n, Set.mem_Ioi.2 (pow_pos x.2 n)⟩, rfl, h.symm⟩

/-- **So the pair has no numbers of its own**: counted out from unit, every number is `1`. -/
theorem powers_no_numbers (n : ℕ) (y : Set.Ioi (0 : ℝ)) :
    (rounds .split n).Runs powers ⟨1, Set.mem_Ioi.2 one_pos⟩ y ↔ (y : ℝ) = 1 := by
  rw [powers_count, one_pow]

/-- `x ^ (x ^ (x ^ …))`, `n` high. -/
noncomputable def tower : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x => x ^ tower n x

theorem tower_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < tower n x := by
  cases n with
  | zero => exact one_pos
  | succ n => exact Real.rpow_pos_of_pos hx _

/-- **Rounds of `^` are towers.** -/
theorem powers_tower (n : ℕ) (x y : Set.Ioi (0 : ℝ)) :
    (rounds .polarize n).Runs powers x y ↔ (y : ℝ) = tower n x := by
  induction n generalizing y with
  | zero => simp [runs_rounds_zero, Nodes.start, powers, tower]
  | succ n ih =>
    simp only [runs_rounds_succ, ih]
    constructor
    · rintro ⟨z, h₁, h₂⟩
      change (x : ℝ) ^ (z : ℝ) = y at h₂
      rw [← h₂, h₁]; rfl
    · intro h; exact ⟨⟨tower n x, Set.mem_Ioi.2 (tower_pos n x.2)⟩, rfl, h.symm⟩

/-- **In the other order nothing ever grows**: every round gives `1`. -/
theorem powersBack_stuck (n : ℕ) (x y : Set.Ioi (0 : ℝ)) :
    (rounds .polarize n).Runs powersBack x y ↔ (y : ℝ) = 1 := by
  induction n generalizing y with
  | zero => simp [runs_rounds_zero, Nodes.start, powersBack, powers]
  | succ n ih =>
    simp only [runs_rounds_succ, ih]
    constructor
    · rintro ⟨z, h₁, h₂⟩
      change (z : ℝ) ^ (x : ℝ) = y at h₂
      rw [← h₂, h₁, Real.one_rpow]
    · intro h
      refine ⟨⟨1, Set.mem_Ioi.2 one_pos⟩, rfl, ?_⟩
      change (1 : ℝ) ^ (x : ℝ) = y
      rw [Real.one_rpow, h]

/-- **Towers do not multiply when joined end to end.** Two and then two is `256`, and four is `65536`. For `+` and for `*`
joining end to end multiplies the counts, which is what lets rounds be read as fractions. -/
theorem tower_not_seq : tower 2 (tower 2 2) = 256 ∧ tower 4 2 = 65536 := by
  have h : tower 2 (2 : ℝ) = 4 := by simp only [tower, Real.rpow_one]; norm_num
  constructor
  · rw [h]; simp only [tower, Real.rpow_one]; norm_num
  · change (2 : ℝ) ^ ((2 : ℝ) ^ tower 2 2) = _
    rw [h]; norm_num

/-- Nor does the order of joining stop mattering: two after three is less than three after two. -/
theorem tower_order : tower 2 (tower 3 2) = 2 ^ 64 ∧ tower 3 (tower 2 2) = 4 ^ 256 := by
  have h : tower 2 (2 : ℝ) = 4 := by simp only [tower, Real.rpow_one]; norm_num
  have h' : tower 3 (2 : ℝ) = 16 := by change (2 : ℝ) ^ tower 2 2 = _; rw [h]; norm_num
  constructor
  · rw [h']; simp only [tower, Real.rpow_one]; norm_num
  · rw [h]; simp only [tower, Real.rpow_one]; norm_num

/-! ## Void and unit exchanged

`1` is the unit of `*`, and it is void once `*` is in the place of `+`. Above, unit stayed `1` as well, and the two fell
together. Here they change places instead: void is `1` and unit is `0`. -/

section Exchanged

open NNReal

/-- `*` and `^` with void `1` and unit `0`, the exponent first. -/
noncomputable def exchanged : Nodes ℝ≥0 where
  plus a b c := a * b = c
  times a b c := b ^ (a : ℝ) = c
  void c := c = 1
  unit c := c = 0

/-- Void and unit are different again. -/
theorem exchanged_void_ne_unit (c : ℝ≥0) : ¬ (exchanged.void c ∧ exchanged.unit c) := by
  rintro ⟨h, h'⟩
  exact one_ne_zero (h.symm.trans h')

/-- The opening rule for `+` holds as before: void joined with unit is unit. For `^` the order decides. With unit as the
exponent the result is void, as before. With void as the exponent it is unit. -/
theorem exchanged_opening :
    exchanged.plus 1 0 0 ∧ exchanged.times 0 1 1 ∧ exchanged.times 1 0 0 := by
  simp [exchanged]

/-- **Rounds of `^` now start one step earlier**: unit, then void, then `x`, then `x ^ x`. -/
theorem exchanged_tower (n : ℕ) (x y : ℝ≥0) :
    (rounds .polarize (n + 1)).Runs exchanged x y ↔ (y : ℝ) = tower n x := by
  induction n generalizing y with
  | zero =>
    rw [runs_rounds_succ]
    simp only [runs_rounds_zero]
    change (∃ z : ℝ≥0, z = 0 ∧ x ^ (z : ℝ) = y) ↔ (y : ℝ) = 1
    simp [eq_comm]
  | succ n ih =>
    rw [runs_rounds_succ]
    simp only [ih]
    constructor
    · rintro ⟨z, h₁, h₂⟩
      change x ^ (z : ℝ) = y at h₂
      rw [← h₂, h₁, NNReal.coe_rpow]; rfl
    · intro h
      have hpos : 0 ≤ tower n (x : ℝ) := by
        cases n with
        | zero => exact zero_le_one
        | succ n => exact Real.rpow_nonneg x.2 _
      refine ⟨⟨tower n x, hpos⟩, rfl, ?_⟩
      apply NNReal.coe_injective
      rw [h, NNReal.coe_rpow]; rfl

/-- Counted out from unit, the numbers are void and unit and no more. -/
theorem exchanged_numbers (n : ℕ) (y : ℝ≥0) : (rounds .split (n + 1)).Runs exchanged 0 y ↔ y = 0 := by
  rw [runs_rounds_succ]
  change (∃ z, _ ∧ z * 0 = y) ↔ _
  constructor
  · rintro ⟨z, -, h⟩; rw [← h, mul_zero]
  · rintro rfl
    have : ∀ n, ∃ z, (rounds .split n).Runs exchanged 0 z := by
      intro n
      induction n with
      | zero => exact ⟨1, (runs_rounds_zero _ _ _ _).2 rfl⟩
      | succ n ih => obtain ⟨z, hz⟩ := ih; exact ⟨z * 0, (runs_rounds_succ _ _ _ _ _).2 ⟨z, hz, rfl⟩⟩
    obtain ⟨z, hz⟩ := this n
    exact ⟨z, hz, mul_zero z⟩

/-- **No two values are sides of this foundation.** Closing to unit by `^` needs a base of `0`, which has no
reciprocal. -/
theorem exchanged_no_sides (a b : ℝ≥0) : ¬ (exchanged.plus a b 1 ∧ exchanged.times a b 0) := by
  rintro ⟨h₁, h₂⟩
  change a * b = 1 at h₁
  change b ^ (a : ℝ) = 0 at h₂
  have hb : b = 0 := (NNReal.rpow_eq_zero_iff.1 h₂).1
  rw [hb, mul_zero] at h₁
  exact zero_ne_one h₁

end Exchanged

/-! ## The foundation -/

/-- On positive values the two sides are both `1`: there is no distinction to see. -/
theorem powers_no_sides {a b : ℝ} (ha : 0 < a) (h₁ : a * b = 1) (h₂ : a ^ b = 1) : a = 1 ∧ b = 1 := by
  have hb : b ≠ 0 := by rintro rfl; simp at h₁
  have h : a = 1 := by rwa [← Real.one_rpow b, Real.rpow_left_inj ha.le one_pos.le hb] at h₂
  exact ⟨h, by rwa [h, one_mul] at h₁⟩

set_option linter.flexible false in
open Complex in
/-- **On the complex numbers there is a pair of different sides**: `a * b = 1` and `a ^ b = 1`, with neither side `1`. -/
theorem powers_sides : ∃ a b : ℂ, a * b = 1 ∧ a ^ b = 1 ∧ a ≠ b ∧ a ≠ 1 := by
  have hpi := Real.pi_pos
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  let f : ℝ → ℝ := fun t => 2 * Real.pi * Real.exp (-(t * Real.tan t)) * Real.cos t - t
  have hcos : ∀ t ∈ Set.Icc 0 (Real.pi / 3), 0 < Real.cos t := fun t ht =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hf : ContinuousOn f (Set.Icc 0 (Real.pi / 3)) := by
    have ht : ContinuousOn Real.tan (Set.Icc 0 (Real.pi / 3)) := fun t ht =>
      (Real.continuousAt_tan.2 (hcos t ht).ne').continuousWithinAt
    fun_prop
  have h0 : 0 ≤ f 0 := by simp [f, hpi.le]
  have h1 : f (Real.pi / 3) ≤ 0 := by
    have he : 3 ≤ Real.exp (Real.pi / 3 * √3) := by
      have h18 : (1.73 : ℝ) ≤ Real.pi / 3 * √3 := by
        have : (1.73 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
        nlinarith [Real.pi_gt_three]
      nlinarith [Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ Real.pi / 3 * √3 by positivity)]
    have he' : Real.exp (-(Real.pi / 3 * √3)) ≤ 1 / 3 := by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) he
    simp only [f, Real.tan_pi_div_three, Real.cos_pi_div_three]
    nlinarith
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (by positivity) hf ⟨h1, h0⟩
  have hc := hcos t ht
  have hft : 2 * Real.pi * Real.exp (-(t * Real.tan t)) * Real.cos t = t := sub_eq_zero.1 hft
  have ht0 : 0 < t := by rw [← hft]; positivity
  set r := Real.exp (-(t * Real.tan t)) with hr
  let w : ℂ := ⟨-(t * Real.tan t), t⟩
  have hw : w = 2 * Real.pi * I * exp w := by
    have hsin : t * Real.tan t = 2 * Real.pi * r * Real.sin t := by
      rw [Real.tan_eq_sin_div_cos]; field_simp; linear_combination (-Real.sin t) * hft
    apply Complex.ext
    · simp [w, exp_re, exp_im, ← hr]; linear_combination hsin
    · simp [w, exp_re, exp_im, ← hr]; linear_combination -hft
  have hlog : log (exp w) = w := log_exp (by change -Real.pi < t; linarith) (by change t ≤ Real.pi; linarith [ht.2])
  have hne : exp w ≠ 0 := exp_ne_zero w
  have hw0 : w ≠ 0 := fun h => ht0.ne' (congrArg Complex.im h)
  have h1' : exp w ≠ 1 := fun h => hw0 (by rw [← hlog, h, log_one])
  refine ⟨exp w, (exp w)⁻¹, mul_inv_cancel₀ hne, ?_, ?_, h1'⟩
  · rw [cpow_def_of_ne_zero hne, hlog]
    nth_rw 1 [hw]
    rw [mul_inv_cancel_right₀ hne, exp_two_pi_mul_I]
  · intro h
    have hsq : exp (2 * w) = 1 := by
      rw [two_mul, exp_add]; nth_rw 2 [h]; exact mul_inv_cancel₀ hne
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 hsq
    have hre := congrArg Complex.re hn
    simp [w] at hre
    rcases hre with hre | hre
    · exact ht0.ne' hre
    · rw [Real.tan_eq_sin_div_cos, div_eq_zero_iff] at hre
      exact hre.elim (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [ht.2])).ne' hc.ne'

set_option linter.flexible false in
open Complex in
/-- **And the sides cannot change places.** If a pair cancels in both orders of `^`, both sides are `1`. So a pair of
different sides comes with an order: which side is the exponent. -/
theorem powers_sides_ordered {a b : ℂ} (h₁ : a * b = 1) (h₂ : a ^ b = 1) (h₃ : b ^ a = 1) : a = 1 ∧ b = 1 := by
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one h₁
  have hb : b ≠ 0 := right_ne_zero_of_mul_eq_one h₁
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  rw [cpow_def_of_ne_zero ha, exp_eq_one_iff] at h₂
  rw [cpow_def_of_ne_zero hb, exp_eq_one_iff] at h₃
  obtain ⟨n, hn⟩ := h₂
  obtain ⟨m, hm⟩ := h₃
  have hla : log a = n * (2 * Real.pi * I) * a := by linear_combination a * hn - log a * h₁
  have hlb : log b = m * (2 * Real.pi * I) * b := by linear_combination b * hm - log b * h₁
  suffices h : a = 1 from ⟨h, by rwa [h, one_mul] at h₁⟩
  have hre := congrArg Complex.re hla
  have him := congrArg Complex.im hla
  simp [log_re, log_im] at hre him
  have hbinv : b = a⁻¹ := eq_inv_of_mul_eq_one_right h₁
  by_cases harg : a.arg = Real.pi
  · exfalso
    obtain ⟨har, hai⟩ := arg_eq_pi_iff.1 harg
    rw [hai, mul_zero, neg_zero] at hre
    have hnorm : ‖a‖ = 1 := Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 ha) hre
    have hre1 : a.re = -1 := by
      have : a = (a.re : ℂ) := Complex.ext rfl (by simp [hai])
      rw [this, norm_real, Real.norm_eq_abs, abs_of_neg har] at hnorm
      linarith
    rw [harg, hre1] at him
    have : (1 : ℝ) = -(2 * n) := mul_right_cancel₀ hpi (by linear_combination him)
    have : (1 : ℤ) = -(2 * n) := by exact_mod_cast this
    omega
  · have hinv : log b = -log a := by rw [hbinv, log_inv _ harg]
    have hsq : (n : ℂ) * (a * a) = -m := by
      have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero
      apply mul_left_cancel₀ h2
      rw [hlb, hla] at hinv
      linear_combination a * hinv - m * (2 * Real.pi * I) * h₁
    have himsq := congrArg Complex.im hsq
    simp at himsq
    rcases himsq with h0 | h0
    · subst h0
      have : log a = 0 := by simpa using hla
      rw [← exp_log ha, this, exp_zero]
    · have : a.re * a.im = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · exfalso
        rw [h0, mul_zero] at him
        have := (arg_eq_zero_iff.1 him)
        exact ha (Complex.ext h0 this.2)
      · rw [h0, mul_zero, neg_zero] at hre
        have hnorm : ‖a‖ = 1 := Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 ha) hre
        have har : a = (a.re : ℂ) := Complex.ext rfl (by simp [h0])
        rw [har, norm_real, Real.norm_eq_abs] at hnorm
        rcases eq_or_eq_neg_of_abs_eq hnorm with e | e
        · rw [har, e, ofReal_one]
        · exact (harg (arg_eq_pi_iff.2 ⟨by rw [e]; norm_num, h0⟩)).elim

end Distinctions
