import Distinctions.Logs
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# One graph, other operation pairs

`Wires.lean` fixes what `+` does and leaves `*` open. Here both are open, with void and unit: `Nodes` says which values
may meet at each node. Everything is a relation, so an operation with several answers or none is allowed.

* A one-to-one map that carries one pair of operations to another carries every graph with it (`runs_carry`). So no
  graph can tell the two apart.
* Power sums, the parallel sum and the pair whose `+` is multiplication are ordinary arithmetic in this sense. In the
  last, the unit is the base of the logarithm.
* `max` and the geometric mean are not, though `*` distributes over both.
-/

namespace Distinctions

/-- What the nodes do: which values may meet at each. -/
structure Nodes (K : Type*) where
  plus : K → K → K → Prop
  times : K → K → K → Prop
  void : K → Prop
  unit : K → Prop

/-- The joining node of an operation. -/
def Nodes.join {K : Type*} (N : Nodes K) : Op → K → K → K → Prop
  | .split => N.plus
  | .polarize => N.times

/-- What an operation starts from. -/
def Nodes.start {K : Type*} (N : Nodes K) : Op → K → Prop
  | .split => N.void
  | .polarize => N.unit

/-- Ordinary arithmetic. -/
def arith (K : Type*) [CommSemiring K] : Nodes K where
  plus a b c := a + b = c
  times a b c := a * b = c
  void c := c = 0
  unit c := c = 1

/-- Apply a map to every line at one end. -/
def Ends.map {K L : Type*} (φ : K → L) : (s : Ends) → s.Val K → s.Val L
  | .none => fun _ => PUnit.unit
  | .line => φ
  | .both s t => Prod.map (s.map φ) (t.map φ)

theorem Ends.map_bijective {K L : Type*} {φ : K → L} (h : φ.Bijective) (s : Ends) : (s.map φ).Bijective := by
  induction s with
  | none => exact ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩
  | line => exact h
  | both s t hs ht => exact ⟨hs.1.prodMap ht.1, hs.2.prodMap ht.2⟩

/-- `φ` carries the nodes `N` to the nodes `M`: values meet in `N` exactly when their images meet in `M`. -/
structure Carries {K L : Type*} (φ : K → L) (N : Nodes K) (M : Nodes L) : Prop where
  plus : ∀ a b c, N.plus a b c ↔ M.plus (φ a) (φ b) (φ c)
  times : ∀ a b c, N.times a b c ↔ M.times (φ a) (φ b) (φ c)
  void : ∀ c, N.void c ↔ M.void (φ c)
  unit : ∀ c, N.unit c ↔ M.unit (φ c)

namespace Wiring

/-- The values a graph allows at its two ends, for any nodes. -/
def Runs {K : Type*} (N : Nodes K) : {s t : Ends} → Wiring s t → s.Val K → t.Val K → Prop
  | _, _, plus => fun x y => N.plus x.1 x.2 y
  | _, _, times => fun x y => N.times x.1 x.2 y
  | _, _, branch => fun x y => y.1 = x ∧ y.2 = x
  | _, _, drop => fun _ _ => True
  | _, _, void => fun _ y => N.void y
  | _, _, unit => fun _ y => N.unit y
  | _, _, seq f g => fun x z => ∃ y, f.Runs N x y ∧ g.Runs N y z
  | _, _, beside f g => fun x y => f.Runs N x.1 y.1 ∧ g.Runs N x.2 y.2
  | _, _, back f => fun x y => f.Runs N y x
  | _, _, straight _ => fun x y => y = x
  | _, _, swap _ _ => fun x y => y = (x.2, x.1)
  | _, _, regroup _ _ _ => fun x y => y = (x.1.1, x.1.2, x.2)
  | _, _, pad _ => fun x y => y.1 = x

/-- On ordinary nodes this is what `Wires.lean` uses. -/
theorem runs_arith {K : Type*} [CommRing K] {s t : Ends} (w : Wiring s t) (x : s.Val K) (y : t.Val K) :
    w.Runs (arith K) x y ↔ w.Allows (· * ·) x y := by
  induction w with
  | seq f g hf hg => simp only [Runs, Allows, hf, hg]
  | beside f g hf hg => simp only [Runs, Allows, hf, hg]
  | back f hf => simp only [Runs, Allows, hf]
  | _ => rfl

/-! ## Carrying across -/

/-- **Every graph is carried with its nodes.** If a one-to-one map carries one pair of operations to another, a graph
allows two values exactly when it allows their images. -/
theorem runs_carry {K L : Type*} {φ : K → L} {N : Nodes K} {M : Nodes L} (h : Carries φ N M) (hφ : φ.Bijective)
    {s t : Ends} (w : Wiring s t) (x : s.Val K) (y : t.Val K) :
    w.Runs N x y ↔ w.Runs M (s.map φ x) (t.map φ y) := by
  induction w with
  | plus => exact h.plus _ _ _
  | times => exact h.times _ _ _
  | void => exact h.void _
  | unit => exact h.unit _
  | drop => exact Iff.rfl
  | branch => exact and_congr hφ.1.eq_iff.symm hφ.1.eq_iff.symm
  | @seq s t u f g hf hg =>
    simp only [Runs, hf, hg]
    exact ((Ends.map_bijective hφ t).2.exists (p := fun z => f.Runs M _ z ∧ g.Runs M z _)).symm
  | beside f g hf hg => simp only [Runs, hf, hg]; rfl
  | back f hf => exact hf _ _
  | straight s => exact (Ends.map_bijective hφ s).1.eq_iff.symm
  | swap s t => exact (Ends.map_bijective hφ (.both t s)).1.eq_iff.symm
  | regroup s t u => exact (Ends.map_bijective hφ (.both s (.both t u))).1.eq_iff.symm
  | pad s => exact (Ends.map_bijective hφ s).1.eq_iff.symm

/-- If the map is not one-to-one, whatever a graph allows still has its image allowed. The other direction can fail,
since a branch asks for equal values and not only for equal images. -/
theorem runs_push {K L : Type*} {φ : K → L} {N : Nodes K} {M : Nodes L} (h : Carries φ N M)
    {s t : Ends} (w : Wiring s t) {x : s.Val K} {y : t.Val K} (hw : w.Runs N x y) :
    w.Runs M (s.map φ x) (t.map φ y) := by
  induction w with
  | plus => exact (h.plus _ _ _).1 hw
  | times => exact (h.times _ _ _).1 hw
  | void => exact (h.void _).1 hw
  | unit => exact (h.unit _).1 hw
  | drop => trivial
  | branch => exact ⟨congrArg φ hw.1, congrArg φ hw.2⟩
  | seq f g hf hg => obtain ⟨z, h₁, h₂⟩ := hw; exact ⟨_, hf h₁, hg h₂⟩
  | beside f g hf hg => exact ⟨hf hw.1, hg hw.2⟩
  | back f hf => exact hf hw
  | straight s => exact congrArg _ hw
  | swap s t => exact congrArg (Ends.map φ (.both t s)) hw
  | regroup s t u => exact congrArg (Ends.map φ (.both s (.both t u))) hw
  | pad s => exact congrArg (Ends.map φ s) hw

/-! ## Rounds and fractions, for any nodes -/

section Any

variable {K : Type*} (N : Nodes K)

theorem runs_rounds_zero (o : Op) (x y : K) : (rounds o 0).Runs N x y ↔ N.start o y := by
  cases o <;> simp [rounds, start, Runs, Nodes.start]

theorem runs_rounds_succ (o : Op) (n : ℕ) (x y : K) :
    (rounds o (n + 1)).Runs N x y ↔ ∃ z, (rounds o n).Runs N x z ∧ N.join o z x y := by
  cases o <;>
  · simp only [rounds, node, Runs, Prod.exists, Nodes.join]
    constructor
    · rintro ⟨a, b, ⟨c, d, ⟨h₁, h₂⟩, h₃, h₄⟩, h₅⟩
      subst h₁ h₂ h₄
      exact ⟨a, h₃, h₅⟩
    · rintro ⟨z, h₁, h₂⟩
      exact ⟨z, x, ⟨x, x, ⟨rfl, rfl⟩, h₁, rfl⟩, h₂⟩

theorem runs_fraction (o : Op) (a b q : ℕ) (x y : K) :
    (fraction o a b q).Runs N x y ↔
      ∃ u v w, (rounds o a).Runs N x w ∧ (rounds o b).Runs N x v ∧ N.join o u v w ∧ (rounds o q).Runs N y u := by
  have hn : ∀ u v w, (node o).Runs N (u, v) w ↔ N.join o u v w := by intros; cases o <;> rfl
  simp only [fraction, Runs, Prod.exists]
  constructor
  · rintro ⟨_, ⟨_, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, ⟨h₁, h₂⟩, ⟨_, h₃, h₄⟩, h₅⟩, h₆⟩, h₇, _, ⟨h₈, h₉⟩, _⟩, h₁₀⟩, h₁₁⟩
    simp only [Prod.mk.injEq] at h₆
    obtain ⟨rfl, rfl, rfl⟩ := h₆
    subst h₁ h₂ h₇ h₁₀
    rw [h₈] at *
    subst h₉
    exact ⟨_, _, _, h₃, h₅, (hn _ _ _).1 h₄, h₁₁⟩
  · rintro ⟨u, v, w, h₁, h₂, h₃, h₄⟩
    exact ⟨u, ⟨u, PUnit.unit, ⟨u, v, v, ⟨u, v, v, ⟨x, x, ⟨rfl, rfl⟩, ⟨w, h₁, (hn _ _ _).2 h₃⟩, h₂⟩, rfl⟩,
      rfl, v, ⟨rfl, rfl⟩, trivial⟩, rfl⟩, h₄⟩

end Any

theorem arith_split {K : Type*} [CommSemiring K] (a b c : K) : (arith K).join .split a b c ↔ a + b = c := Iff.rfl

theorem rounds_arith {K : Type*} [CommSemiring K] (n : ℕ) (x y : K) :
    (rounds .split n).Runs (arith K) x y ↔ y = n * x := by
  induction n generalizing y with
  | zero => simp [runs_rounds_zero, Nodes.start, arith]
  | succ n ih =>
    simp only [runs_rounds_succ, ih, arith_split, exists_eq_left]
    simp only [Nat.cast_succ, add_mul, one_mul, eq_comm]

theorem fraction_arith {K : Type*} [CommSemiring K] (a b q : ℕ) (x y : K) :
    (fraction .split a b q).Runs (arith K) x y ↔ q * y + b * x = a * x := by
  simp only [runs_fraction, rounds_arith, arith_split]
  constructor
  · rintro ⟨_, _, _, rfl, rfl, h, rfl⟩; exact h
  · intro h; exact ⟨_, _, _, rfl, rfl, h, rfl⟩

end Wiring

open Wiring

/-! ## Power sums -/

section Power

open ENNReal

/-- The power sum `(xᵏ + yᵏ)^(1/k)` with multiplication, on `[0, ∞]`. The parallel sum is `k = -1`. -/
noncomputable def power (k : ℝ) : Nodes ℝ≥0∞ where
  plus a b c := a ^ k + b ^ k = c ^ k
  times a b c := a ^ k * b ^ k = c ^ k
  void c := c ^ k = 0
  unit c := c ^ k = 1

theorem rpow_bijective {k : ℝ} (hk : k ≠ 0) : Function.Bijective fun x : ℝ≥0∞ => x ^ k :=
  Function.bijective_iff_has_inverse.2 ⟨fun x => x ^ k⁻¹, fun x => rpow_rpow_inv hk x, fun x => rpow_inv_rpow hk x⟩

/-- **A power sum is ordinary `+` under another name.** -/
theorem power_carries (k : ℝ) : Carries (fun x : ℝ≥0∞ => x ^ k) (power k) (arith ℝ≥0∞) :=
  ⟨fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- So a graph cannot tell which power sum it is run with. -/
theorem power_runs {k : ℝ} (hk : k ≠ 0) (w : Wiring .line .line) (x y : ℝ≥0∞) :
    w.Runs (power k) x y ↔ w.Runs (arith ℝ≥0∞) (x ^ k) (y ^ k) :=
  runs_carry (power_carries k) (rpow_bijective hk) w x y

/-- Its `*` is ordinary multiplication, except where a negative `k` meets `0 * ∞`. -/
theorem power_times {k : ℝ} (hk : k ≠ 0) {a b : ℝ≥0∞} (h : 0 < k ∨ (a ≠ 0 ∧ b ≠ 0) ∨ (a ≠ ∞ ∧ b ≠ ∞)) (c : ℝ≥0∞) :
    (power k).times a b c ↔ a * b = c := by
  have : a ^ k * b ^ k = (a * b) ^ k := by
    rcases h with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact (mul_rpow_of_nonneg _ _ h.le).symm
    · exact (mul_rpow_of_ne_zero h₁ h₂ _).symm
    · exact (mul_rpow_of_ne_top h₁ h₂ _).symm
  change a ^ k * b ^ k = c ^ k ↔ _
  rw [this]
  exact (rpow_bijective hk).1.eq_iff

/-- There void absorbs, as always, but void is `∞`. So for the parallel sum `0 * ∞` is `∞` and not `0`. -/
theorem parallel_zero_top (c : ℝ≥0∞) : (power (-1)).times 0 ∞ c ↔ c = ∞ := by
  change (0 : ℝ≥0∞) ^ (-1 : ℝ) * ∞ ^ (-1 : ℝ) = c ^ (-1 : ℝ) ↔ _
  simp [rpow_neg_one, eq_comm (a := (0 : ℝ≥0∞))]

/-- Void is `0` for a positive `k` and `∞` for a negative one. -/
theorem power_void (k : ℝ) (c : ℝ≥0∞) : (power k).void c ↔ c = 0 ∧ 0 < k ∨ c = ∞ ∧ k < 0 := rpow_eq_zero_iff

/-- **The count `n` reads as `n^(1/k)`.** -/
theorem power_count {k : ℝ} (hk : k ≠ 0) (n : ℕ) (y : ℝ≥0∞) :
    (rounds .split n).Runs (power k) 1 y ↔ y = (n : ℝ≥0∞) ^ k⁻¹ := by
  rw [power_runs hk, rounds_arith, one_rpow, mul_one]
  constructor
  · intro h; rw [← h, rpow_rpow_inv hk]
  · rintro rfl; rw [rpow_inv_rpow hk]

/-- By the parallel sum, two rounds give one half. -/
theorem parallel_two (y : ℝ≥0∞) : (rounds .split 2).Runs (power (-1)) 1 y ↔ y = 2⁻¹ := by
  rw [power_count (by norm_num)]
  norm_num [rpow_neg_one]

/-- The graph of a fraction gives that fraction to the power `1 / k`. -/
theorem power_fraction {k : ℝ} (hk : k ≠ 0) (a b q : ℕ) (y : ℝ≥0∞) :
    (fraction .split a b q).Runs (power k) 1 y ↔ q * y ^ k + b = a := by
  rw [power_runs hk, fraction_arith, one_rpow, mul_one, mul_one]

end Power

/-! ## Power sums where there are negatives -/

section Complex

open Complex

/-- The power sum on the complex numbers, as a relation: a sum has several values. -/
def powerRel (k : ℕ) : Nodes ℂ where
  plus a b c := a ^ k + b ^ k = c ^ k
  times a b c := a * b = c
  void c := c = 0
  unit c := c = 1

/-- **For squares, the negative of `1` is `i` or `-i`.** -/
theorem completes_two (y : ℂ) : (powerRel 2).plus 1 y 0 ↔ y = I ∨ y = -I := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, I_sq]
  change (1 : ℂ) ^ 2 + y ^ 2 = 0 ^ 2 ↔ _
  constructor <;> intro h <;> linear_combination h

/-- **The foundation, for the `k`-th power sum**: two sides cancel both ways exactly when `aᵏ` is `i` or `-i`. -/
theorem power_sides {k : ℕ} (hk : k ≠ 0) (a b : ℂ) :
    (powerRel k).plus a b 0 ∧ (powerRel k).times a b 1 ↔ (a ^ k = I ∨ a ^ k = -I) ∧ b = a⁻¹ := by
  change a ^ k + b ^ k = 0 ^ k ∧ a * b = 1 ↔ _
  rw [zero_pow hk, ← sq_eq_sq_iff_eq_or_eq_neg, I_sq]
  constructor
  · rintro ⟨h₁, h₂⟩
    have h₃ : a ^ k * b ^ k = 1 := by rw [← mul_pow, h₂, one_pow]
    exact ⟨by linear_combination a ^ k * h₁ - h₃, eq_inv_of_mul_eq_one_right h₂⟩
  · rintro ⟨h, rfl⟩
    have ha : a ≠ 0 := by rintro rfl; simp [zero_pow hk] at h
    have hak := pow_ne_zero k ha
    refine ⟨?_, mul_inv_cancel₀ ha⟩
    rw [inv_pow]; field_simp; linear_combination h

/-- For squares they are eighth roots of `1`, and not fourth roots. -/
theorem power_sides_two {a b : ℂ} (h : (powerRel 2).plus a b 0 ∧ (powerRel 2).times a b 1) :
    a ^ 8 = 1 ∧ a ^ 4 ≠ 1 := by
  have h₁ := ((power_sides two_ne_zero a b).1 h).1
  rw [← sq_eq_sq_iff_eq_or_eq_neg, I_sq] at h₁
  have h₂ : a ^ 4 = -1 := by linear_combination h₁
  exact ⟨by linear_combination (a ^ 4 - 1) * h₂, by rw [h₂]; norm_num⟩

/-- **Adding void no longer leaves a value alone**: for squares it forgets the sign. -/
theorem void_forgets (x y : ℂ) : (powerRel 2).plus x 0 y ↔ y = x ∨ y = -x := by
  change x ^ 2 + 0 ^ 2 = y ^ 2 ↔ _
  rw [zero_pow two_ne_zero, add_zero, eq_comm, sq_eq_sq_iff_eq_or_eq_neg]

end Complex

/-! ## The base of a logarithm is a unit -/

section Ladder

/-- The next pair up: `*` is in the place of `+`, and what distributes over it is in the place of `*`. -/
noncomputable def ladder (g : ℝ) : Nodes (Set.Ioi (0 : ℝ)) where
  plus a b c := (a : ℝ) * b = c
  times a b c := Real.logb g a * Real.logb g b = Real.logb g c
  void c := (c : ℝ) = 1
  unit c := (c : ℝ) = g

theorem logb_bijective {g : ℝ} (hg : 0 < g) (hg1 : g ≠ 1) :
    Function.Bijective fun x : Set.Ioi (0 : ℝ) => Real.logb g x :=
  Function.bijective_iff_has_inverse.2 ⟨fun l => ⟨g ^ l, Real.rpow_pos_of_pos hg l⟩,
    fun x => Subtype.ext (Real.rpow_logb hg hg1 x.2), fun _ => Real.logb_rpow hg hg1⟩

/-- **The logarithm carries this pair to ordinary arithmetic.** -/
theorem ladder_carries {g : ℝ} (hg : 0 < g) (hg1 : g ≠ 1) :
    Carries (fun x : Set.Ioi (0 : ℝ) => Real.logb g x) (ladder g) (arith ℝ) where
  plus a b c := by
    change (a : ℝ) * b = c ↔ Real.logb g a + Real.logb g b = Real.logb g c
    rw [← Real.logb_mul (ne_of_gt a.2) (ne_of_gt b.2)]
    exact ⟨fun h => by rw [h], fun h => by
      rw [← Real.rpow_logb hg hg1 (mul_pos a.2 b.2), h, Real.rpow_logb hg hg1 c.2]⟩
  times _ _ _ := Iff.rfl
  void c := by
    change (c : ℝ) = 1 ↔ Real.logb g c = 0
    exact ⟨fun h => by rw [h, Real.logb_one], fun h => by rw [← Real.rpow_logb hg hg1 c.2, h, Real.rpow_zero]⟩
  unit c := by
    change (c : ℝ) = g ↔ Real.logb g c = 1
    exact ⟨fun h => by rw [h, Real.logb_self_eq_one_iff.2 ⟨hg.ne', hg1, by linarith⟩],
      fun h => by rw [← Real.rpow_logb hg hg1 c.2, h, Real.rpow_one]⟩

theorem ladder_split (g : ℝ) (a b c : Set.Ioi (0 : ℝ)) : (ladder g).join .split a b c ↔ (a : ℝ) * b = c := Iff.rfl

/-- Running a graph by `*` from the base is running it by this pair's `+` from this pair's unit. -/
theorem ladder_run {g : ℝ} (hg : 0 < g) (a b q : ℕ) (x : Set.Ioi (0 : ℝ)) :
    (fraction .split a b q).Runs (ladder g) ⟨g, hg⟩ x ↔ (fraction .polarize a b q).Allows (· * ·) g (x : ℝ) := by
  have hr : ∀ (n : ℕ) (x y : Set.Ioi (0 : ℝ)), (rounds .split n).Runs (ladder g) x y ↔ (y : ℝ) = (x : ℝ) ^ n := by
    intro n x y
    induction n generalizing y with
    | zero => simp [runs_rounds_zero, Nodes.start, ladder]
    | succ n ih =>
      simp only [runs_rounds_succ, ih, ladder_split, pow_succ]
      constructor
      · rintro ⟨z, h₁, h₂⟩; rw [← h₂, h₁]
      · intro h; exact ⟨⟨(x : ℝ) ^ n, Set.mem_Ioi.2 (pow_pos x.2 n)⟩, rfl, h.symm⟩
  rw [runs_fraction, fraction_times]
  simp only [hr, ladder_split]
  constructor
  · rintro ⟨u, v, w, h₁, h₂, h₃, h₄⟩; rw [← h₁, ← h₂, ← h₄, h₃]
  · intro h
    exact ⟨⟨(x : ℝ) ^ q, Set.mem_Ioi.2 (pow_pos x.2 q)⟩, ⟨g ^ b, Set.mem_Ioi.2 (pow_pos hg b)⟩,
      ⟨g ^ a, Set.mem_Ioi.2 (pow_pos hg a)⟩, rfl, rfl, h, rfl⟩

/-- **The logarithm rows are one graph run in two pairs, each from its own unit.** By carrying across, the second run is
the first with the logarithm applied, and that is the whole of the logarithm. -/
theorem logRow_iff_units {g : ℝ} (hg : 0 < g) (hg1 : g ≠ 1) (x : Set.Ioi (0 : ℝ)) (l : ℝ) :
    LogRow g x l ↔ ∃ a b q : ℕ, q ≠ 0 ∧ (fraction .split a b q).Runs (arith ℝ) 1 (Real.logb g x) ∧
      (fraction .split a b q).Runs (arith ℝ) 1 l := by
  have h : ∀ a b q, (fraction .polarize a b q).Allows (· * ·) g (x : ℝ) ↔
      (fraction .split a b q).Runs (arith ℝ) 1 (Real.logb g x) := by
    intro a b q
    rw [← ladder_run hg, runs_carry (ladder_carries hg hg1) (logb_bijective hg hg1)]
    simp only [Ends.map, Real.logb_self_eq_one_iff.2 ⟨hg.ne', hg1, by linarith⟩]
  simp only [LogRow, h, runs_arith]
  exact and_iff_right x.2

/-- **The base cannot be void or unit.** Whatever carries `+` to `*` one-to-one takes `1` to something else. So the next
pair needs a value that the present pair's void and unit do not supply. -/
theorem base_new {R K : Type*} [Ring R] [Nontrivial R] [Field K] {φ : R → K} (hφ : φ.Injective)
    (h : ∀ a b, φ (a + b) = φ a * φ b) : φ 1 ≠ 0 ∧ φ 1 ≠ 1 := by
  have h0 : φ 0 * φ 0 = φ 0 := by rw [← h, add_zero]
  have hne : φ 0 ≠ 0 := fun e => zero_ne_one (α := R) (hφ (by
    rw [e, ← add_zero (1 : R), h, e, mul_zero]))
  have h1 : φ 0 = 1 := mul_right_cancel₀ hne (by rw [h0, one_mul])
  refine ⟨fun e => hne ?_, fun e => one_ne_zero (α := R) (hφ (e.trans h1.symm))⟩
  rw [← add_neg_cancel (1 : R), h, e, zero_mul]

end Ladder

/-! ## The linking rule, for any nodes -/

/-- Swapping the middle two of four lines does not depend on the nodes. -/
theorem Wiring.runs_cross {K : Type*} (N : Nodes K) (a b c d : K)
    (y : (Ends.both (.both .line .line) (.both .line .line)).Val K) :
    cross.Runs N ((a, b), (c, d)) y ↔ y = ((a, c), (b, d)) := by
  obtain ⟨⟨e, f⟩, g, h⟩ := y
  constructor
  · simp only [cross, Runs, Prod.exists, Prod.mk.injEq]
    rintro ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, _, _, _, _, ⟨h₁, _, _, _, ⟨_, _, _, h₂, h₃, h₄⟩, h₅⟩, h₆⟩
    simp_all
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
    exact ⟨(e, g, f, h), rfl, (e, f, g, h), ⟨rfl, ((f, g), h), ⟨((g, f), h), rfl, rfl, rfl⟩, rfl⟩, rfl⟩

/-- It does not matter whether one closes by `+` or by `*` first. -/
def Nodes.Linked {K : Type*} (N : Nodes K) : Prop := ∀ x (y : K), addFirst.Runs N x y ↔ addLast.Runs N x y

theorem Nodes.linked_iff {K : Type*} (N : Nodes K) :
    N.Linked ↔ ∀ a b c y, (∃ s, N.plus b c s ∧ N.times a s y) ↔
      ∃ u v, N.times a b u ∧ N.times a c v ∧ N.plus u v y := by
  have h₁ : ∀ a b c y, addFirst.Runs N (a, b, c) y ↔ ∃ s, N.plus b c s ∧ N.times a s y := by
    intro a b c y
    simp only [addFirst, Runs, Prod.exists]
    constructor
    · rintro ⟨_, s, ⟨rfl, h⟩, h'⟩; exact ⟨s, h, h'⟩
    · rintro ⟨s, h, h'⟩; exact ⟨a, s, ⟨rfl, h⟩, h'⟩
  have h₂ : ∀ a b c y, addLast.Runs N (a, b, c) y ↔ ∃ u v, N.times a b u ∧ N.times a c v ∧ N.plus u v y := by
    intro a b c y
    simp only [addLast, Runs, Prod.exists]
    constructor
    · rintro ⟨_, _, ⟨_, _, _, _, ⟨_, _, _, _, ⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅, h₆⟩, h₇⟩
      rw [runs_cross] at h₄
      simp_all only [Prod.mk.injEq]
      exact ⟨_, _, h₅, h₆, h₇⟩
    · rintro ⟨u, v, h₅, h₆, h₇⟩
      exact ⟨_, _, ⟨a, b, a, c, ⟨a, a, b, c, ⟨⟨rfl, rfl⟩, rfl⟩, (runs_cross _ _ _ _ _ _).2 rfl⟩, h₅, h₆⟩, h₇⟩
  exact ⟨fun h a b c y => by rw [← h₁, ← h₂]; exact h _ _, fun h ⟨a, b, c⟩ y => by rw [h₁, h₂]; exact h a b c y⟩

/-! ## Where the graph notices -/

section Notices

open NNReal

/-- The greater of two, with multiplication. -/
def greater : Nodes ℝ≥0 where
  plus a b c := max a b = c
  times a b c := a * b = c
  void c := c = 0
  unit c := c = 1

theorem greater_split (a b c : ℝ≥0) : greater.join .split a b c ↔ max a b = c := Iff.rfl

/-- The linking rule holds for `max`. -/
theorem greater_linked : greater.Linked := by
  rw [Nodes.linked_iff]
  intro a b c y
  simp only [greater, exists_eq_left', mul_max]
  exact ⟨fun h => ⟨_, _, rfl, rfl, h⟩, fun ⟨_, _, h₁, h₂, h⟩ => by rw [h₁, h₂]; exact h⟩

/-- **Every count from one up is the same.** -/
theorem greater_count (n : ℕ) (x y : ℝ≥0) : (rounds .split (n + 1)).Runs greater x y ↔ y = x := by
  induction n generalizing y with
  | zero => simp [runs_rounds_succ, runs_rounds_zero, Nodes.start, Nodes.join, greater, eq_comm]
  | succ n ih =>
    rw [runs_rounds_succ]
    simp only [ih, exists_eq_left, greater_split, max_self]
    exact eq_comm

/-- Only void completes to void. -/
theorem greater_no_negative (x : ℝ≥0) : (∃ y, greater.plus x y 0) ↔ x = 0 := by
  constructor
  · rintro ⟨y, h⟩; exact le_antisymm (h ▸ le_max_left x y) bot_le
  · rintro rfl; exact ⟨0, max_self 0⟩

/-- **The exponents are gone.** A fraction with something to subtract allows everything up to `1`, whatever its
numbers are, so a row no longer settles its logarithm. -/
theorem greater_fraction (a b q : ℕ) (l : ℝ≥0) :
    (fraction .split (a + 1) (b + 1) (q + 1)).Runs greater 1 l ↔ l ≤ 1 := by
  simp only [runs_fraction, greater_count, greater_split]
  constructor
  · rintro ⟨_, _, _, rfl, rfl, h, rfl⟩; exact h ▸ le_max_left _ _
  · intro h; exact ⟨l, 1, 1, rfl, rfl, max_eq_right h, rfl⟩

/-- With nothing to subtract, it allows `1` alone. -/
theorem greater_fraction_zero (a q : ℕ) (l : ℝ≥0) :
    (fraction .split (a + 1) 0 (q + 1)).Runs greater 1 l ↔ l = 1 := by
  simp only [runs_fraction, greater_count, runs_rounds_zero, greater_split]
  constructor
  · rintro ⟨u, v, w, rfl, hv, h, rfl⟩
    have hv : v = 0 := hv
    simpa [hv] using h
  · rintro rfl; exact ⟨1, 0, 1, rfl, rfl, by simp, rfl⟩

/-- **No `+` where `x + x = x` is a ring's `+` under another name.** This covers `max` and the geometric mean. -/
theorem idempotent_not_ring {K R : Type*} [Nontrivial K] [Ring R] {N : Nodes K} (hN : ∀ x, N.plus x x x)
    {φ : K → R} (hφ : φ.Injective) : ¬ ∀ a b c, N.plus a b c ↔ φ a + φ b = φ c := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne K
  have h0 : ∀ x, φ x = 0 := fun x => add_eq_left.1 ((h x x x).1 (hN x))
  exact hxy (hφ ((h0 x).trans (h0 y).symm))

theorem greater_idempotent (x : ℝ≥0) : greater.plus x x x := max_self x

/-- The geometric mean, with multiplication: `c` is the mean of `a` and `b` when `a * b = c * c`. It has no void. -/
def geometric : Nodes ℝ≥0 where
  plus a b c := a * b = c * c
  times a b c := a * b = c
  void _ := False
  unit c := c = 1

theorem geometric_idempotent (x : ℝ≥0) : geometric.plus x x x := rfl

/-- The linking rule holds for the geometric mean as well. -/
theorem geometric_linked : geometric.Linked := by
  rw [Nodes.linked_iff]
  intro a b c y
  simp only [geometric]
  constructor
  · rintro ⟨s, h, rfl⟩
    exact ⟨_, _, rfl, rfl, by rw [mul_mul_mul_comm, h]; ring⟩
  · rintro ⟨_, _, rfl, rfl, h⟩
    refine ⟨NNReal.sqrt (b * c), (NNReal.mul_self_sqrt _).symm, ?_⟩
    refine (mul_self_inj bot_le bot_le).1 ?_
    rw [← h, mul_mul_mul_comm, NNReal.mul_self_sqrt]; ring

/-- **Nothing can serve as its void.** -/
theorem geometric_no_void : ¬ ∃ e, ∀ x, geometric.plus e x x := by
  rintro ⟨e, h⟩
  have h1 : e * 1 = 1 * 1 := h 1
  have h2 : e * 2 = 2 * 2 := h 2
  rw [mul_one, mul_one] at h1
  rw [h1] at h2
  norm_num at h2

/-- **Grouping matters**: `1`, `1` and `16` give `2` one way and `4` the other. -/
theorem geometric_grouping :
    (geometric.plus 1 1 1 ∧ geometric.plus 1 16 4) ∧ (geometric.plus 1 16 4 ∧ geometric.plus 1 4 2) := by
  simp only [geometric]; norm_num

end Notices

/-! ## One `+`, many products -/

/-- **Only one of the quadratic products has a square root of `-1`.** Every pair `x + y·ω`, with `ω * ω = a + b·ω`,
adds the same way and passes the linking rule. `x * x = -1` can be solved only when `b² + 4a = -4`, which is the
Gaussian integers. -/
theorem quadratic_neg_one (a b : ℤ) : (∃ x : QuadraticAlgebra ℤ a b, x * x = -1) ↔ b ^ 2 + 4 * a = -4 := by
  have e₁ : (1 : QuadraticAlgebra ℤ a b).re = 1 := rfl
  have e₂ : (1 : QuadraticAlgebra ℤ a b).im = 0 := rfl
  constructor
  · rintro ⟨⟨p, q⟩, h⟩
    rw [QuadraticAlgebra.ext_iff] at h
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, e₁,
      e₂] at h
    obtain ⟨h₁, h₂⟩ := h
    have hq : q ≠ 0 := by rintro rfl; nlinarith [mul_self_nonneg p]
    have h₃ : 2 * p + b * q = 0 := by
      have : q * (2 * p + b * q) = 0 := by linear_combination h₂
      exact (mul_eq_zero.1 this).resolve_left hq
    have h₄ : q ^ 2 * (b ^ 2 + 4 * a) = -4 := by linear_combination 4 * h₁ - (2 * p - b * q) * h₃
    have hq2 : 0 < q ^ 2 := by positivity
    have hle : q ^ 2 ≤ 4 := Int.le_of_dvd (by norm_num) ⟨-(b ^ 2 + 4 * a), by linear_combination h₄⟩
    have hq3 : q ^ 2 = 1 ∨ q ^ 2 = 4 := by
      have : -2 ≤ q := by nlinarith
      have : q ≤ 2 := by nlinarith
      interval_cases q <;> simp_all
    rcases hq3 with e | e <;> rw [e] at h₄
    · linarith
    · exfalso
      have h₅ : b ^ 2 + 4 * a = -1 := by linarith
      rcases Int.even_or_odd' b with ⟨c, rfl | rfl⟩ <;> ring_nf at h₅ <;> omega
  · intro h
    obtain ⟨c, rfl | rfl⟩ := Int.even_or_odd' b
    · refine ⟨⟨-c, 1⟩, ?_⟩
      rw [QuadraticAlgebra.ext_iff]
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
        e₁, e₂]
      constructor <;> linarith
    · exfalso; ring_nf at h; omega

end Distinctions
