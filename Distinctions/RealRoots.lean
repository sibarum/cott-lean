import Distinctions.Sturm
import Distinctions.Exact

/-!
# Finding the real zeros

`Sturm.lean` counts the zeros between two places. This is how `RealRoots` in `cott-ledger` uses it to give each real zero bounds as close as asked for.

* **Far enough out, all zeros are inside**, and the signs in front say when that is so (`far_ends`, `far_all`).
* **Cutting always ends**, with each zero alone between two places, in order (`found_ends`, `found_right`). So "the third zero" has a meaning.
* **Narrowing keeps the zero and closes in on it** (`round_right`, `narrowed_closes`), also where the sign does not change because the zero is repeated.
* **Together** (`real_roots`): every real zero is found, once, and gets bounds that `compare_exact` can use.
-/

namespace Distinctions.Ledger.Sturm

open Polynomial Filter Topology Exact

variable {p f : ℝ[X]} {t : List ℝ[X]}

/-- How many zeros there are between two places, each once. -/
noncomputable def inside (p : ℝ[X]) (x y : ℝ) : ℕ := (p.roots.toFinset.filter fun r => x < r ∧ r < y).card

/-! ## Far out -/

/-- The changes of sign further out than any zero, from what stands in front. `way` is `1` to the right and `-1` to the left. -/
noncomputable def farChanges (l : List ℝ[X]) (way : SignType) : ℕ :=
  go 0 (l.map fun q => SignType.sign q.leadingCoeff * if Odd q.natDegree then way else 1)

theorem sign_far (q : ℝ[X]) : ∀ᶠ x in atTop, SignType.sign (q.eval x) = SignType.sign q.leadingCoeff := by
  rcases Nat.eq_zero_or_pos q.natDegree with d | d
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 d
    simp
  · have d' := natDegree_pos_iff_degree_pos.1 d
    have l0 : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_degree_gt d')
    rcases lt_or_gt_of_ne l0 with h | h
    · filter_upwards [(q.tendsto_atBot_of_leadingCoeff_nonpos d' h.le).eventually_lt_atBot 0] with x hx
      rw [sign_neg hx, sign_neg h]
    · filter_upwards [(q.tendsto_atTop_of_leadingCoeff_nonneg d' h.le).eventually_gt_atTop 0] with x hx
      rw [sign_pos hx, sign_pos h]

theorem sign_far_left (q : ℝ[X]) :
    ∀ᶠ x in atTop, SignType.sign (q.eval (-x)) = SignType.sign q.leadingCoeff * if Odd q.natDegree then -1 else 1 := by
  filter_upwards [sign_far (q.comp (-X))] with x hx
  rw [eval_comp, eval_neg, eval_X] at hx
  rw [hx, leadingCoeff_comp (by simp), leadingCoeff_neg, leadingCoeff_X, sign_mul]
  split_ifs with h
  · rw [h.neg_one_pow, sign_neg (by norm_num : (-1 : ℝ) < 0)]
  · rw [(Nat.not_odd_iff_even.1 h).neg_one_pow, sign_one]

theorem changes_far (l : List ℝ[X]) : ∀ᶠ x in atTop, changes l x = farChanges l 1 ∧ changes l (-x) = farChanges l (-1) := by
  have all : ∀ᶠ x in atTop, ∀ q ∈ l.toFinset, SignType.sign (q.eval x) = SignType.sign q.leadingCoeff ∧
      SignType.sign (q.eval (-x)) = SignType.sign q.leadingCoeff * if Odd q.natDegree then -1 else 1 :=
    (eventually_all_finset _).2 fun q _ => (sign_far q).and (sign_far_left q)
  filter_upwards [all] with x hx
  constructor
  · refine congrArg (go 0) (List.map_congr_left fun q hq => ?_)
    rw [(hx q (List.mem_toFinset.2 hq)).1]; simp
  · exact congrArg (go 0) (List.map_congr_left fun q hq => (hx q (List.mem_toFinset.2 hq)).2)

theorem outside (p : ℝ[X]) : ∀ᶠ x in atTop, ∀ r ∈ p.roots.toFinset, -x < r ∧ r < x :=
  (eventually_all_finset _).2 fun r _ => by
    filter_upwards [eventually_gt_atTop |r|] with x hx
    exact abs_lt.1 hx

theorem out_ne (h0 : p ≠ 0) {x : ℝ} (hx : ∀ r ∈ p.roots.toFinset, -x < r ∧ r < x) : p.eval x ≠ 0 ∧ p.eval (-x) ≠ 0 := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · exact lt_irrefl _ (hx x (by simp [h0, e])).2
  · exact lt_irrefl _ (hx (-x) (by simp [h0, e])).1

theorem far_total (h : Chain p f t) : farChanges (p :: f :: t) (-1) = farChanges (p :: f :: t) 1 + p.roots.toFinset.card := by
  obtain ⟨x, ⟨c1, c2⟩, hx, x0⟩ := ((changes_far (p :: f :: t)).and ((outside p).and (eventually_ge_atTop 0))).exists
  obtain ⟨n1, n2⟩ := out_ne h.ne hx
  rw [← c1, ← c2, sturm h (by linarith) n2 n1, Finset.filter_true_of_mem hx]

/-- **Going out ends.** From some place on, neither place is a zero and the signs show all the changes there are. -/
theorem far_ends (h : Chain p f t) : ∀ᶠ x in atTop, p.eval x ≠ 0 ∧ p.eval (-x) ≠ 0 ∧
    farChanges (p :: f :: t) (-1) - farChanges (p :: f :: t) 1 ≤ changes (p :: f :: t) (-x) - changes (p :: f :: t) x := by
  filter_upwards [changes_far (p :: f :: t), outside p] with x ⟨c1, c2⟩ hx
  exact ⟨(out_ne h.ne hx).1, (out_ne h.ne hx).2, by rw [c1, c2]⟩

/-- **And when it does, all the zeros are inside.** -/
theorem far_all (h : Chain p f t) {x : ℝ} (x0 : 0 ≤ x) (h1 : p.eval x ≠ 0) (h2 : p.eval (-x) ≠ 0)
    (all : farChanges (p :: f :: t) (-1) - farChanges (p :: f :: t) 1 ≤ changes (p :: f :: t) (-x) - changes (p :: f :: t) x) :
    ∀ r ∈ p.roots.toFinset, -x < r ∧ r < x := by
  rw [far_total h, sturm h (by linarith) h2 h1, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at all
  exact Finset.filter_eq_self.1 (Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) all)

/-! ## Cutting -/

/-- A way of cutting: at the middle or a little beside it, and never at a zero. -/
def Fair (p : ℝ[X]) (cut : ℚ → ℚ → ℚ) : Prop :=
  ∀ a b, a < b → a + (b - a) / 2 ≤ cut a b ∧ cut a b ≤ a + (b - a) * (9 / 16) ∧ p.eval (cut a b : ℝ) ≠ 0

/-- The way `RealRoots.java` cuts ends: some place `1/2^k` of the way beside the middle, with `k` from `4`, is not a zero. -/
theorem cut_exists (h0 : p ≠ 0) {a b : ℚ} (hab : a < b) : ∃ k, 4 ≤ k ∧ p.eval ((a + (b - a) / 2 + (b - a) / 2 ^ k : ℚ) : ℝ) ≠ 0 := by
  by_contra no
  push Not at no
  have inj : Function.Injective fun k : ℕ => ((a + (b - a) / 2 + (b - a) / 2 ^ (k + 4) : ℚ) : ℝ) := by
    intro k m e
    have e := Rat.cast_injective e
    have e' : (b - a) / 2 ^ (k + 4) = (b - a) / 2 ^ (m + 4) := by linarith
    rw [div_eq_mul_inv, div_eq_mul_inv] at e'
    have e2 : (2 : ℚ) ^ (k + 4) = 2 ^ (m + 4) := inv_injective (mul_left_cancel₀ (by linarith) e')
    have := Nat.pow_right_injective le_rfl (by exact_mod_cast e2 : 2 ^ (k + 4) = 2 ^ (m + 4))
    omega
  refine (Set.infinite_range_of_injective inj) (p.roots.toFinset.finite_toSet.subset ?_)
  rintro _ ⟨k, rfl⟩
  simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots h0, IsRoot]
  exact no (k + 4) (by omega)

theorem fair_exists (h0 : p ≠ 0) : ∃ cut, Fair p cut := by
  classical
  have each : ∀ a b : ℚ, ∃ c, a < b → a + (b - a) / 2 ≤ c ∧ c ≤ a + (b - a) * (9 / 16) ∧ p.eval (c : ℝ) ≠ 0 := fun a b => by
    by_cases hab : a < b
    · obtain ⟨k, hk, hp⟩ := cut_exists h0 hab
      have w : 0 < b - a := by linarith
      have small : (b - a) / 2 ^ k ≤ (b - a) / 16 :=
        div_le_div_of_nonneg_left w.le (by norm_num) (by calc (16 : ℚ) = 2 ^ 4 := by norm_num
                                                             _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk)
      have pos : 0 < (b - a) / 2 ^ k := by positivity
      exact ⟨_, fun _ => ⟨by linarith, by linarith, hp⟩⟩
    · exact ⟨0, fun c => absurd c hab⟩
  choose cut h using each
  exact ⟨cut, h⟩

/-- What `find` does with the zeros between `a` and `b`: nothing if there are none, keep it if there is one, and otherwise cut and do both parts. -/
inductive Found (l : List ℝ[X]) (cut : ℚ → ℚ → ℚ) : ℚ → ℚ → List (ℚ × ℚ) → Prop
  | none {a b : ℚ} (h : changes l a = changes l b) : Found l cut a b []
  | one {a b : ℚ} (h : changes l a = changes l b + 1) : Found l cut a b [(a, b)]
  | more {a b : ℚ} {l₁ l₂ : List (ℚ × ℚ)} (h : changes l b + 1 < changes l a) (h₁ : Found l cut a (cut a b) l₁) (h₂ : Found l cut (cut a b) b l₂) :
      Found l cut a b (l₁ ++ l₂)

/-- `x` is alone between two places that are not zeros. -/
structure Alone (p : ℝ[X]) (q : ℚ × ℚ) (x : ℝ) : Prop where
  zero : p.eval x = 0
  low : (q.1 : ℝ) < x
  high : x < q.2
  only : ∀ r, p.eval r = 0 → (q.1 : ℝ) < r → r < q.2 → r = x
  low_ne : p.eval (q.1 : ℝ) ≠ 0
  high_ne : p.eval (q.2 : ℝ) ≠ 0

/-- **What is found is right**: each keeps one zero, they are in order, and none is missing. -/
theorem found_right (h : Chain p f t) {cut : ℚ → ℚ → ℚ} (hc : Fair p cut) {a b : ℚ} {L : List (ℚ × ℚ)} (hL : Found (p :: f :: t) cut a b L)
    (hab : a < b) (ha : p.eval (a : ℝ) ≠ 0) (hb : p.eval (b : ℝ) ≠ 0) :
    (∀ q ∈ L, a ≤ q.1 ∧ q.2 ≤ b ∧ ∃ x, Alone p q x) ∧ L.Pairwise (fun q q' => q.2 ≤ q'.1) ∧
      (∀ r, p.eval r = 0 → (a : ℝ) < r → r < b → ∃ q ∈ L, Alone p q r) ∧ L.length = inside p a b := by
  have mem : ∀ {a b : ℚ} {r : ℝ}, r ∈ (p.roots.toFinset.filter fun r => (a : ℝ) < r ∧ r < b) ↔ p.eval r = 0 ∧ (a : ℝ) < r ∧ r < b := fun {a b r} => by
    simp [h.ne]
  induction hL with
  | @none a b e =>
    have s := sturm h (by exact_mod_cast hab.le) ha hb
    have z : (p.roots.toFinset.filter fun r => (a : ℝ) < r ∧ r < b).card = 0 := by omega
    refine ⟨by simp, .nil, fun r r0 r1 r2 => ?_, z.symm⟩
    have := mem.2 ⟨r0, r1, r2⟩
    rw [Finset.card_eq_zero.1 z] at this
    exact absurd this (Finset.notMem_empty _)
  | @one a b e =>
    have s := sturm h (by exact_mod_cast hab.le) ha hb
    have z : (p.roots.toFinset.filter fun r => (a : ℝ) < r ∧ r < b).card = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 z
    have all : ∀ r, p.eval r = 0 → (a : ℝ) < r → r < b → r = x := fun r r0 r1 r2 => by
      have := mem.2 ⟨r0, r1, r2⟩
      rw [hx] at this; exact Finset.mem_singleton.1 this
    obtain ⟨x0, x1, x2⟩ := mem.1 (hx ▸ Finset.mem_singleton_self x)
    have al : Alone p (a, b) x := ⟨x0, x1, x2, all, ha, hb⟩
    refine ⟨fun q hq => ?_, List.pairwise_singleton _ _, fun r r0 r1 r2 => ⟨_, List.mem_singleton_self _, all r r0 r1 r2 ▸ al⟩, z.symm⟩
    rw [List.mem_singleton.1 hq]; exact ⟨le_rfl, le_rfl, x, al⟩
  | @more a b l₁ l₂ e _ _ ih₁ ih₂ =>
    obtain ⟨c1, c2, c0⟩ := hc a b hab
    have ac : a < cut a b := by linarith
    have cb : cut a b < b := by linarith
    obtain ⟨p1, p2, p3, p4⟩ := ih₁ ac ha c0
    obtain ⟨q1, q2, q3, q4⟩ := ih₂ cb c0 hb
    refine ⟨fun q hq => ?_, List.pairwise_append.2 ⟨p2, q2, fun q hq q' hq' => (p1 q hq).2.1.trans (q1 q' hq').1⟩, fun r r0 r1 r2 => ?_, ?_⟩
    · rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨u1, u2, u3⟩ := p1 q hq
        exact ⟨u1, u2.trans cb.le, u3⟩
      · obtain ⟨u1, u2, u3⟩ := q1 q hq
        exact ⟨ac.le.trans u1, u2, u3⟩
    · rcases lt_trichotomy r (cut a b : ℝ) with lt | eq | gt
      · obtain ⟨q, hq, al⟩ := p3 r r0 r1 lt
        exact ⟨q, List.mem_append_left _ hq, al⟩
      · exact absurd (eq ▸ r0) c0
      · obtain ⟨q, hq, al⟩ := q3 r r0 gt r2
        exact ⟨q, List.mem_append_right _ hq, al⟩
    · have s1 := sturm h (by exact_mod_cast ac.le) ha c0
      have s2 := sturm h (by exact_mod_cast cb.le) c0 hb
      have s3 := sturm h (by exact_mod_cast hab.le) ha hb
      rw [List.length_append, p4, q4]
      simp only [inside]
      omega

/-- **Cutting always ends**, since the zeros are some way apart. -/
theorem found_ends (h : Chain p f t) {cut : ℚ → ℚ → ℚ} (hc : Fair p cut) {a b : ℚ} (hab : a < b) (ha : p.eval (a : ℝ) ≠ 0)
    (hb : p.eval (b : ℝ) ≠ 0) : ∃ L, Found (p :: f :: t) cut a b L := by
  obtain ⟨δ, far, δ0⟩ : ∃ δ : ℝ, (∀ q ∈ p.roots.toFinset.offDiag, δ < |q.1 - q.2|) ∧ 0 < δ := by
    have : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ q ∈ p.roots.toFinset.offDiag, δ < |q.1 - q.2| := by
      refine (eventually_all_finset _).2 fun q hq => ?_
      have : 0 < |q.1 - q.2| := abs_pos.2 (sub_ne_zero.2 (Finset.mem_offDiag.1 hq).2.2)
      exact mem_nhdsWithin_of_mem_nhds (gt_mem_nhds this)
    exact (this.and self_mem_nhdsWithin).exists
  have narrow : ∀ {a b : ℚ}, (b : ℝ) - a < δ → inside p a b ≤ 1 := fun {a b} w => by
    refine Finset.card_le_one.2 fun r hr r' hr' => ?_
    by_contra ne
    obtain ⟨r1, r2, r3⟩ := Finset.mem_filter.1 hr
    obtain ⟨s1, s2, s3⟩ := Finset.mem_filter.1 hr'
    have := far (r, r') (Finset.mem_offDiag.2 ⟨r1, s1, ne⟩)
    have : |r - r'| < b - a := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ((b : ℝ) - a) * (9 / 16) ^ n < δ := by
    have : Tendsto (fun n : ℕ => ((b : ℝ) - a) * (9 / 16) ^ n) atTop (𝓝 (((b : ℝ) - a) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at this
    exact (this.eventually_lt_const δ0).exists
  induction n generalizing a b with
  | zero =>
    have := narrow (by simpa using hn)
    have s := sturm h (by exact_mod_cast hab.le) ha hb
    change _ = _ + inside p a b at s
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with z | z
    · exact ⟨_, .none (by omega)⟩
    · exact ⟨_, .one (by omega)⟩
  | succ n ih =>
    have s := sturm h (by exact_mod_cast hab.le) ha hb
    change _ = _ + inside p a b at s
    rcases Nat.lt_or_ge 1 (inside p a b) with big | small
    swap
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 small with z | z
      · exact ⟨_, .none (by omega)⟩
      · exact ⟨_, .one (by omega)⟩
    obtain ⟨c1, c2, c0⟩ := hc a b hab
    have c1' : (a : ℝ) + (b - a) / 2 ≤ cut a b := by exact_mod_cast c1
    have c2' : (cut a b : ℝ) ≤ a + (b - a) * (9 / 16) := by
      have := (Rat.cast_le (K := ℝ)).2 c2
      push_cast at this; exact this
    have w : (0 : ℝ) < b - a := by have : (a : ℝ) < b := by exact_mod_cast hab
                                   linarith
    have pw : (0 : ℝ) ≤ (9 / 16) ^ n := by positivity
    rw [pow_succ, ← mul_assoc, mul_right_comm] at hn
    obtain ⟨L₁, h₁⟩ := ih (a := a) (b := cut a b) (by linarith) ha c0 (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) pw) hn)
    obtain ⟨L₂, h₂⟩ := ih (a := cut a b) (b := b) (by linarith) c0 hb (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) pw) hn)
    exact ⟨_, .more (by omega) h₁ h₂⟩

/-! ## Narrowing -/

/-- With no zero from `u` to `w`, the sign is the same at both. -/
theorem same_sign {u w : ℝ} (uw : u ≤ w) (no : ∀ r, u ≤ r → r ≤ w → p.eval r ≠ 0) : SignType.sign (p.eval u) = SignType.sign (p.eval w) := by
  have c : ContinuousOn (fun x => p.eval x) (Set.Icc u w) := p.continuous.continuousOn
  have hu := no u le_rfl uw
  have hw := no w uw le_rfl
  rcases lt_or_gt_of_ne hu with h | h <;> rcases lt_or_gt_of_ne hw with h' | h'
  · rw [sign_neg h, sign_neg h']
  · obtain ⟨r, ⟨r1, r2⟩, r0⟩ := intermediate_value_Icc uw c ⟨h.le, h'.le⟩
    exact absurd r0 (no r r1 r2)
  · obtain ⟨r, ⟨r1, r2⟩, r0⟩ := intermediate_value_Icc' uw c ⟨h'.le, h.le⟩
    exact absurd r0 (no r r1 r2)
  · rw [sign_pos h, sign_pos h']

open Classical in
/-- One round of `bounds` in `RealRoots.java`. If the sign differs at the two ends, the sign at the cut says which side the zero is on. If not, only
counting tells. -/
noncomputable def round (p : ℝ[X]) (l : List ℝ[X]) (cut : ℚ → ℚ → ℚ) (q : ℚ × ℚ) : ℚ × ℚ :=
  if (if SignType.sign (p.eval (q.1 : ℝ)) ≠ SignType.sign (p.eval (q.2 : ℝ))
      then SignType.sign (p.eval (cut q.1 q.2 : ℝ)) = SignType.sign (p.eval (q.1 : ℝ)) else changes l q.1 = changes l (cut q.1 q.2))
  then (cut q.1 q.2, q.2) else (q.1, cut q.1 q.2)

/-- **A round keeps the zero**, and the signs at the ends, and leaves at most `9/16` of the way. -/
theorem round_right (h : Chain p f t) {cut : ℚ → ℚ → ℚ} (hc : Fair p cut) {q : ℚ × ℚ} {x : ℝ} (hq : Alone p q x) :
    let q' := round p (p :: f :: t) cut q
    Alone p q' x ∧ SignType.sign (p.eval (q'.1 : ℝ)) = SignType.sign (p.eval (q.1 : ℝ)) ∧
      SignType.sign (p.eval (q'.2 : ℝ)) = SignType.sign (p.eval (q.2 : ℝ)) ∧ (q'.2 - q'.1 : ℝ) ≤ (q.2 - q.1) * (9 / 16) := by
  intro q'
  have ab : q.1 < q.2 := by exact_mod_cast hq.low.trans hq.high
  obtain ⟨c1, c2, c0⟩ := hc _ _ ab
  set c := cut q.1 q.2 with hcdef
  have ac : q.1 < c := by linarith
  have cb : c < q.2 := by linarith
  have ac' : (q.1 : ℝ) < c := by exact_mod_cast ac
  have cb' : (c : ℝ) < q.2 := by exact_mod_cast cb
  have c1' : (q.1 : ℝ) + (q.2 - q.1) / 2 ≤ c := by exact_mod_cast c1
  have c2' : (c : ℝ) ≤ q.1 + (q.2 - q.1) * (9 / 16) := by
    have := (Rat.cast_le (K := ℝ)).2 c2
    push_cast at this; exact this
  have w : (q.1 : ℝ) < q.2 := by exact_mod_cast ab
  have cx : (c : ℝ) ≠ x := fun e => c0 (e ▸ hq.zero)
  rcases lt_or_gt_of_ne cx with lt | gt
  · -- the zero is above the cut
    have sg : SignType.sign (p.eval (c : ℝ)) = SignType.sign (p.eval (q.1 : ℝ)) :=
      (same_sign ac'.le fun r r1 r2 r0 => by
        rcases r1.lt_or_eq with r1 | r1
        · exact absurd (hq.only r r0 r1 (r2.trans_lt cb')) (r2.trans_lt lt).ne
        · exact hq.low_ne (r1 ▸ r0)).symm
    have ch : changes (p :: f :: t) q.1 = changes (p :: f :: t) c := by
      have s := sturm h ac'.le hq.low_ne c0
      rwa [Finset.card_eq_zero.2, add_zero] at s
      refine Finset.filter_eq_empty_iff.2 fun r hr ⟨r1, r2⟩ => ?_
      exact absurd (hq.only r ((mem_roots h.ne).1 (Multiset.mem_toFinset.1 hr)) r1 (r2.trans cb')) (r2.trans lt).ne
    have e : q' = (c, q.2) := if_pos (by split_ifs <;> assumption)
    rw [e]
    exact ⟨⟨hq.zero, lt, hq.high, fun r r0 r1 r2 => hq.only r r0 (ac'.trans r1) r2, c0, hq.high_ne⟩, sg, rfl, by simp only; linarith⟩
  · have sg : SignType.sign (p.eval (c : ℝ)) = SignType.sign (p.eval (q.2 : ℝ)) :=
      same_sign cb'.le fun r r1 r2 r0 => by
        rcases r2.lt_or_eq with r2 | r2
        · exact absurd (hq.only r r0 (ac'.trans_le r1) r2) (gt.trans_le r1).ne'
        · exact hq.high_ne (r2 ▸ r0)
    have ch : changes (p :: f :: t) q.1 ≠ changes (p :: f :: t) c := by
      have s := sturm h ac'.le hq.low_ne c0
      have : 0 < (p.roots.toFinset.filter fun r => (q.1 : ℝ) < r ∧ r < c).card :=
        Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 ((mem_roots h.ne).2 hq.zero), hq.low, gt⟩⟩
      omega
    have e : q' = (q.1, c) := if_neg (by
      split_ifs with d
      · rw [← hcdef, sg]; exact fun e => d e.symm
      · exact ch)
    rw [e]
    exact ⟨⟨hq.zero, hq.low, gt, fun r r0 r1 r2 => hq.only r r0 r1 (r2.trans cb'), hq.low_ne, c0⟩, rfl, sg, by simp only; linarith⟩

/-- After any number of rounds the zero is still there, and what is left is as small as wanted. -/
theorem rounds_right (h : Chain p f t) {cut : ℚ → ℚ → ℚ} (hc : Fair p cut) {q : ℚ × ℚ} {x : ℝ} (hq : Alone p q x) (n : ℕ) :
    Alone p ((round p (p :: f :: t) cut)^[n] q) x ∧
      ((((round p (p :: f :: t) cut)^[n] q).2 : ℝ) - ((round p (p :: f :: t) cut)^[n] q).1) ≤ (q.2 - q.1) * (9 / 16) ^ n := by
  induction n with
  | zero => simpa using hq
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨r1, -, -, r4⟩ := round_right h hc ih.1
    refine ⟨r1, r4.trans ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ih.2 (by norm_num)

/-- Fractions on both sides of `x`, within `1/2^b` of each other, give bounds that close in once they are rounded outwards. -/
theorem narrowed_closes {q : ℕ → ℚ × ℚ} {x : ℝ} (lo : ∀ b, ((q b).1 : ℝ) < x) (hi : ∀ b, x < (q b).2)
    (w : ∀ b, ((q b).2 : ℝ) - (q b).1 ≤ 1 / 2 ^ b) : Closes (fun b => ⟨(Bounds.of (q b).1 b).low, (Bounds.of (q b).2 b).high⟩) x := by
  have small : Tendsto (fun b : ℕ => (1 : ℝ) / 2 ^ b) atTop (𝓝 0) := by
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have near : ∀ {u : ℕ → ℝ}, (∀ b, |u b - x| ≤ 1 / 2 ^ b) → Tendsto (fun b => u b * 2 ^ b / 2 ^ b) atTop (𝓝 x) := fun {u} hu => by
    have : Tendsto u atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun b => by rw [Real.dist_eq]; exact hu b) small)
    exact this.congr fun b => by field_simp
  refine ⟨fun b => ((closes_of (q b).1).low b).trans (mul_le_mul_of_nonneg_right (lo b).le (by positivity)),
    fun b => (mul_le_mul_of_nonneg_right (hi b).le (by positivity)).trans ((closes_of (q b).2).high b),
    rounded (u := fun b => ((q b).1 : ℝ) * 2 ^ b) (fun b => ?_) (near fun b => abs_le.2 ⟨by linarith [hi b, w b], by
      have : (0 : ℝ) < 1 / 2 ^ b := by positivity
      linarith [lo b]⟩),
    rounded (u := fun b => ((q b).2 : ℝ) * 2 ^ b) (fun b => ?_) (near fun b => abs_le.2 ⟨by
      have : (0 : ℝ) < 1 / 2 ^ b := by positivity
      linarith [hi b], by linarith [lo b, w b]⟩)⟩
  · simp only [Bounds.of]
    have h1 : ((⌊(q b).1 * 2 ^ b⌋ : ℤ) : ℝ) ≤ (q b).1 * 2 ^ b := by exact_mod_cast Int.floor_le ((q b).1 * 2 ^ b)
    have h2 : ((q b).1 : ℝ) * 2 ^ b < (⌊(q b).1 * 2 ^ b⌋ : ℤ) + 1 := by exact_mod_cast Int.lt_floor_add_one ((q b).1 * 2 ^ b)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp only [Bounds.of]
    have h1 : ((q b).2 : ℝ) * 2 ^ b ≤ (⌈(q b).2 * 2 ^ b⌉ : ℤ) := by exact_mod_cast Int.le_ceil ((q b).2 * 2 ^ b)
    have h2 : ((⌈(q b).2 * 2 ^ b⌉ : ℤ) : ℝ) < (q b).2 * 2 ^ b + 1 := by exact_mod_cast Int.ceil_lt_add_one ((q b).2 * 2 ^ b)
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## Together -/

/-- **Every real zero is found, once and in order, and can be closed in on.** `2 ^ k` is how far out to start. For each number of bits, enough rounds
bring a zero within `1/2^b`, and the bounds that gives are what `compare_exact` needs. -/
theorem real_roots (h : Chain p f t) {cut : ℚ → ℚ → ℚ} (hc : Fair p cut) :
    ∃ (k : ℕ) (L : List (ℚ × ℚ)), Found (p :: f :: t) cut (-2 ^ k) (2 ^ k) L ∧ L.Pairwise (fun q q' => q.2 ≤ q'.1) ∧
      L.length = p.roots.toFinset.card ∧ (∀ q ∈ L, ∃ x, Alone p q x) ∧ ∀ x, p.eval x = 0 → ∃ q ∈ L, Alone p q x ∧
        ∃ n : ℕ → ℕ, Closes (fun b => ⟨(Bounds.of ((round p (p :: f :: t) cut)^[n b] q).1 b).low,
          (Bounds.of ((round p (p :: f :: t) cut)^[n b] q).2 b).high⟩) x := by
  have out : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨k, n1, n2, all⟩ := (out.eventually (far_ends h)).exists
  have ins := far_all h (by positivity) n1 n2 all
  have hab : (-2 ^ k : ℚ) < 2 ^ k := by have : (0 : ℚ) < 2 ^ k := by positivity
                                        linarith
  have ha : p.eval ((-2 ^ k : ℚ) : ℝ) ≠ 0 := by push_cast; exact n2
  have hb : p.eval ((2 ^ k : ℚ) : ℝ) ≠ 0 := by push_cast; exact n1
  obtain ⟨L, hL⟩ := found_ends h hc hab ha hb
  obtain ⟨r1, r2, r3, r4⟩ := found_right h hc hL hab ha hb
  refine ⟨k, L, hL, r2, ?_, fun q hq => (r1 q hq).2.2, fun x x0 => ?_⟩
  · rw [r4, inside, Finset.filter_true_of_mem]; push_cast; exact ins
  · obtain ⟨i1, i2⟩ := ins x (Multiset.mem_toFinset.2 ((mem_roots h.ne).2 x0))
    obtain ⟨q, hq, al⟩ := r3 x x0 (by push_cast; exact i1) (by push_cast; exact i2)
    have enough : ∀ b : ℕ, ∃ n : ℕ, ((q.2 : ℝ) - q.1) * (9 / 16) ^ n ≤ 1 / 2 ^ b := fun b => by
      have : Tendsto (fun n : ℕ => ((q.2 : ℝ) - q.1) * (9 / 16) ^ n) atTop (𝓝 (((q.2 : ℝ) - q.1) * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
      rw [mul_zero] at this
      exact (this.eventually_le_const (by positivity)).exists
    choose n hn using enough
    exact ⟨q, hq, al, n, narrowed_closes (fun b => (rounds_right h hc al (n b)).1.low) (fun b => (rounds_right h hc al (n b)).1.high)
      fun b => (rounds_right h hc al (n b)).2.trans (hn b)⟩

end Distinctions.Ledger.Sturm
