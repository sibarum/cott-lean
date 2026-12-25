import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Debts that move along links

What nodes have to spare, or below zero are owed, moves along links. A link delivers what was sent times its rate, which
can be undone: `1` for a plain link, `-1` for one that flips. This is `Debts` in `cott-ledger`.

* Whether everything can settle is decided by the loops alone (`settles_iff`): bring every debt to one node, and the total has
  to be made of what loops change. In fractions that is all or nothing (`settles_all_iff`), and in whole amounts, with a
  loop that flips, it is odd or even (`settles_int_iff`).
* Every flow is a part that runs downhill and a part that circles, in one way (`split`), and the two are perpendicular.
* What is left when all has settled is fixed by what there was (`settled`).
-/

set_option linter.unusedFintypeInType false

namespace Distinctions.Debts
open Finset Matrix

/-- Links between nodes. What enters at `src` leaves at `dst` times `rate`, which is never a zero: it can be undone. -/
structure Links (N L K : Type*) [Monoid K] where
  src : L → N
  dst : L → N
  rate : L → Kˣ

variable {N L K : Type*} [Fintype N] [Fintype L] [DecidableEq N]

/-! ## Moving, and moving back -/

section Ring
variable [CommRing K] (G : Links N L K)

/-- What a flow brings to every node, less what it takes away. -/
def arrive : (L → K) →ₗ[K] (N → K) where
  toFun f := ∑ l, (Pi.single (G.dst l) (G.rate l * f l) - Pi.single (G.src l) (f l))
  map_add' f g := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    simp only [Pi.add_apply, mul_add, Pi.single_add]
    abel
  map_smul' c f := by
    rw [RingHom.id_apply, smul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [smul_sub, ← Pi.single_smul, ← Pi.single_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm]

/-- What every node has to spare once the flow has run. -/
def after (s : N → K) (f : L → K) : N → K := s + arrive G f

omit [Fintype N] in
/-- **A flow is the record of the move**: the same flow the other way undoes it. -/
theorem after_back (s : N → K) (f : L → K) : after G (after G s f) (-f) = s := by simp [after]

/-- A flow circles if it leaves every node as it found it. -/
def Circles (f : L → K) : Prop := arrive G f = 0

omit [Fintype N] in
/-- **Two ways to settle the same differ by what circles**, and by nothing else. -/
theorem same_iff_circles (s : N → K) (f g : L → K) : after G s f = after G s g ↔ Circles G (f - g) := by
  simp [after, Circles, sub_eq_zero]

/-- Some flow leaves nothing owed and nothing to spare. -/
def Settles (s : N → K) : Prop := ∃ f, after G s f = 0

omit [Fintype N] in
theorem settles_iff_range (s : N → K) : Settles G s ↔ s ∈ LinearMap.range (arrive G) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨-f, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hf).symm⟩
  · rintro ⟨f, rfl⟩
    exact ⟨-f, by simp [after]⟩

omit [Fintype N] in
theorem arrive_single [DecidableEq L] (l : L) (x : K) :
    arrive G (Pi.single l x) = Pi.single (G.dst l) (G.rate l * x) - Pi.single (G.src l) x := by
  change ∑ k, _ = _
  rw [sum_eq_single l]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

/-! ## Walks, and what decides whether a debt settles -/

/-- `1` carried from the first node reaches the second as so much. Links are followed as written or backwards. -/
inductive Walk : N → N → Kˣ → Prop
  | stay (n : N) : Walk n n 1
  | along {a : N} {u : Kˣ} (l : L) (h : Walk a (G.src l) u) : Walk a (G.dst l) (u * G.rate l)
  | back {a : N} {u : Kˣ} (l : L) (h : Walk a (G.dst l) u) : Walk a (G.src l) (u * (G.rate l)⁻¹)

variable {G}

omit [Fintype N] [Fintype L] [DecidableEq N] in
theorem Walk.trans {a b c : N} {u v : Kˣ} (h : Walk G a b u) (h' : Walk G b c v) : Walk G a c (u * v) := by
  induction h' with
  | stay => simpa using h
  | along l _ ih => rw [← mul_assoc]; exact .along l ih
  | back l _ ih => rw [← mul_assoc]; exact .back l ih

omit [Fintype N] [Fintype L] [DecidableEq N] in
theorem Walk.symm {a b : N} {u : Kˣ} (h : Walk G a b u) : Walk G b a u⁻¹ := by
  induction h with
  | stay => simpa using Walk.stay (G := G) a
  | along l _ ih =>
    rw [_root_.mul_inv_rev]
    simpa using (Walk.back l (.stay (G.dst l))).trans ih
  | back l _ ih =>
    rw [_root_.mul_inv_rev, inv_inv]
    simpa using (Walk.along l (.stay (G.src l))).trans ih

omit [Fintype N] [Fintype L] [DecidableEq N] in
/-- What a loop does to an amount does not depend on where it is joined. -/
theorem Walk.loop_at {a b : N} {g u : Kˣ} (h : Walk G a a g) (w : Walk G a b u) : Walk G b b g := by
  have := (w.symm.trans h).trans w
  rwa [mul_right_comm, inv_mul_cancel, one_mul] at this

omit [Fintype N] in
/-- What a walk carries is a flow: it takes `1` from where it starts and brings what it says to where it ends. -/
theorem Walk.flow {a b : N} {u : Kˣ} (h : Walk G a b u) :
    ∃ f, arrive G f = Pi.single b (u : K) - Pi.single a 1 := by
  classical
  induction h with
  | stay => exact ⟨0, by simp⟩
  | @along u l _ ih =>
    obtain ⟨f, hf⟩ := ih
    refine ⟨f + Pi.single l (u : K), ?_⟩
    rw [map_add, hf, arrive_single, Units.val_mul, mul_comm (u : K)]
    abel
  | @back u l _ ih =>
    obtain ⟨f, hf⟩ := ih
    refine ⟨f - Pi.single l ((u * (G.rate l)⁻¹ : Kˣ) : K), ?_⟩
    have : (G.rate l : K) * ((u * (G.rate l)⁻¹ : Kˣ) : K) = u := by
      rw [← Units.val_mul, mul_left_comm, mul_inv_cancel, mul_one]
    rw [map_sub, hf, arrive_single, this]
    abel

variable (G) in
/-- What loops through `r` can change an amount by: every sum of multiples of `g - 1`, where a loop multiplies by `g`. -/
def changes (r : N) : Ideal K := Ideal.span {x | ∃ g : Kˣ, Walk G r r g ∧ x = g - 1}

/-- **What can settle.** Bring everything to one node `r`, each debt times what the way there does to it. All of it settles
exactly when that total is made of what loops through `r` change. The amounts can be fractions or whole. -/
theorem settles_iff {r : N} {w : N → Kˣ} (hw : ∀ n, Walk G n r (w n)) (s : N → K) :
    Settles G s ↔ ∑ n, w n * s n ∈ changes G r := by
  classical
  rw [settles_iff_range]
  constructor
  · rintro ⟨f, rfl⟩
    have key : ∑ n, w n * arrive G f n = ∑ l, ((w (G.dst l) : K) * G.rate l - w (G.src l)) * f l := by
      change ∑ n, w n * (∑ l, _ : N → K) n = _
      simp_rw [Finset.sum_apply, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, Pi.single_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
      ring
    rw [key]
    refine Submodule.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ ?_
    have loop : Walk G r r ((w (G.src l))⁻¹ * G.rate l * w (G.dst l)) := (Walk.along l (hw (G.src l)).symm).trans (hw _)
    have := Ideal.mul_mem_left (changes G r) (w (G.src l) : K) (Ideal.subset_span ⟨_, loop, rfl⟩)
    convert this using 1
    rw [mul_sub, mul_one, ← Units.val_mul, ← Units.val_mul, mul_assoc, mul_inv_cancel_left, mul_comm (G.rate l)]
  · intro h
    have base : ∀ x ∈ changes G r, Pi.single r x ∈ LinearMap.range (arrive G) := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨g, hg, rfl⟩
        obtain ⟨f, hf⟩ := hg.flow
        exact ⟨f, by rw [hf, Pi.single_sub]⟩
      · simp
      · intro x y _ _ hx hy
        rw [Pi.single_add]
        exact add_mem hx hy
      · intro a x _ hx
        rw [Pi.single_smul]
        exact Submodule.smul_mem _ a hx
    have moved : Pi.single r (∑ n, w n * s n) - s ∈ LinearMap.range (arrive G) := by
      have : Pi.single r (∑ n, w n * s n) - s = ∑ n, s n • (Pi.single r (w n : K) - Pi.single n 1) := by
        funext m
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib]
        rw [show ∑ n, s n * (Pi.single n (1 : K) : N → K) m = s m by simp [Pi.single_apply]]
        congr 1
        by_cases hm : m = r
        · subst hm; simp [mul_comm]
        · simp [Pi.single_eq_of_ne hm]
      rw [this]
      exact sum_mem fun n _ => Submodule.smul_mem _ _ (LinearMap.mem_range.2 (hw n).flow)
    have := sub_mem (base _ h) moved
    simpa using this

/-- **Where every loop comes home unchanged, one number is stuck**, the total, and nothing else is. -/
theorem settles_iff_total {r : N} {w : N → Kˣ} (hw : ∀ n, Walk G n r (w n)) (h : ∀ g, Walk G r r g → g = 1) (s : N → K) :
    Settles G s ↔ ∑ n, w n * s n = 0 := by
  have : changes G r = ⊥ := by
    rw [changes, Ideal.span_eq_bot]
    rintro _ ⟨g, hg, rfl⟩
    simp [h g hg]
  rw [settles_iff hw, this, Ideal.mem_bot]

/-! ## One loop -/

/-- One node with a loop that multiplies by `g`, and a lone `1` there. **What settles it is the value of `x = 1 + g * x`.** -/
theorem loop_value (g : Kˣ) (x : K) :
    after (⟨id, id, fun _ => g⟩ : Links Unit Unit K) (fun _ => 1) (fun _ => x) = 0 ↔ x = 1 + g * x := by
  rw [funext_iff]
  simp only [after, arrive, LinearMap.coe_mk, AddHom.coe_mk, univ_unique, sum_singleton, id, Pi.add_apply, Pi.sub_apply,
    Pi.single_apply, Pi.zero_apply, if_true, forall_const]
  constructor <;> intro h <;> linear_combination -h

end Ring

/-- That value is `1 / (1 - g)`. -/
theorem loop_value_eq [Field K] {g x : K} (hg : g ≠ 1) : x = 1 + g * x ↔ x = 1 / (1 - g) := by
  rw [eq_div_iff (sub_ne_zero.2 hg.symm)]
  constructor <;> intro h <;> linear_combination h

/-- **A drift never settles**: at `g = 1` nothing fits. -/
theorem drift_no_value [Ring K] [Nontrivial K] (x : K) : x ≠ 1 + 1 * x := by simp

/-- **The chase and the answer.** Send the `1` round `n` times. What has been sent misses the answer by exactly `g ^ n`
times the answer, whether the rounds shrink, grow or flip. -/
theorem chase [Field K] {g : K} (hg : g ≠ 1) (n : ℕ) : ∑ i ∈ range n, g ^ i - 1 / (1 - g) = -(g ^ n * (1 / (1 - g))) := by
  have h : 1 - g ≠ 0 := sub_ne_zero.2 hg.symm
  have h' : g - 1 ≠ 0 := sub_ne_zero.2 hg
  rw [geom_sum_eq hg]
  field_simp
  ring

/-- **A flow does not count rounds.** Twice round a loop that flips is a flow of nothing, however often it is done. -/
theorem rounds_hidden [Ring K] (n : ℕ) : ∑ i ∈ range (2 * n), (-1 : K) ^ i = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, pow_succ]; simp

/-! ## Fractions: all or nothing -/

section Field
variable [Field K] {G : Links N L K}

/-- **Everything settles exactly when some loop comes home changed.** One such loop is enough for all that is joined to it. -/
theorem settles_all_iff [Nonempty N] (joined : ∀ a b, ∃ u, Walk G a b u) :
    (∀ s, Settles G s) ↔ ∃ n g, Walk G n n g ∧ g ≠ 1 := by
  obtain ⟨r⟩ := ‹Nonempty N›
  choose w hw using fun n => joined n r
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have := (settles_iff_total hw (hne r) (Pi.single r 1)).1 (h _)
    simp [Pi.single_apply] at this
  · rintro ⟨n, g, hg, hne⟩ s
    rw [settles_iff hw]
    have hu : ((g : K) - 1) ∈ changes G r := Ideal.subset_span ⟨g, hg.loop_at (hw n), rfl⟩
    have h0 : (g : K) - 1 ≠ 0 := sub_ne_zero.2 fun h => hne (Units.ext h)
    rw [Ideal.eq_top_of_isUnit_mem _ hu h0.isUnit]
    trivial

end Field

/-! ## Whole amounts: odd or even -/

/-- **In whole amounts, a loop that flips leaves odd or even.** A `2` settles there and a lone `1` never does. -/
theorem settles_int_iff {G : Links N L ℤ} (joined : ∀ a b, ∃ u, Walk G a b u) {n : N} {g : ℤˣ} (hg : Walk G n n g)
    (hne : g ≠ 1) (s : N → ℤ) : Settles G s ↔ Even (∑ n, s n) := by
  choose w hw using fun m => joined m n
  have hI : changes G n = Ideal.span {(2 : ℤ)} := by
    apply le_antisymm
    · rw [changes, Ideal.span_le]
      rintro _ ⟨u, _, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
    · rw [Ideal.span_singleton_le_iff_mem]
      have hm : ((g : ℤ) - 1) ∈ changes G n := Ideal.subset_span ⟨g, hg, rfl⟩
      rcases Int.units_eq_one_or g with rfl | rfl
      · exact absurd rfl hne
      · simpa using neg_mem hm
  rw [settles_iff hw, hI, Ideal.mem_span_singleton, even_iff_two_dvd]
  have : (2 : ℤ) ∣ ∑ m, w m * s m - ∑ m, s m := by
    rw [← sum_sub_distrib]
    refine dvd_sum fun m _ => ?_
    rcases Int.units_eq_one_or (w m) with h | h <;> rw [h]
    · simp
    · exact ⟨-s m, by push_cast; ring⟩
  exact (dvd_iff_dvd_of_dvd_sub this)

/-! ## What runs downhill, and what circles -/

section Downhill
variable [CommRing K] (G : Links N L K)

/-- The flow that runs down from these heights: by as much as the ends of each link differ. -/
def downhill : (N → K) →ₗ[K] (L → K) where
  toFun h l := h (G.src l) - G.rate l * h (G.dst l)
  map_add' g h := by funext l; simp only [Pi.add_apply]; ring
  map_smul' c h := by funext l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Running down and arriving are one relation, read from the links or from the nodes. -/
theorem downhill_arrive (h : N → K) (f : L → K) : downhill G h ⬝ᵥ f = h ⬝ᵥ (-arrive G f) := by
  change _ = ∑ n, h n * (-(∑ l, _ : N → K) n)
  simp_rw [Finset.sum_apply, ← sum_neg_distrib, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  simp only [downhill, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.single_apply, neg_sub, mul_sub, mul_ite, mul_zero,
    sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
  ring

/-- **The two parts are perpendicular.** -/
theorem downhill_perp (h : N → K) {c : L → K} (hc : Circles G c) : downhill G h ⬝ᵥ c = 0 := by
  rw [downhill_arrive, show arrive G c = 0 from hc]; simp

end Downhill

section Split
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- For two maps that are one relation read from its two ends, everything is something reached and something forgotten. -/
theorem reached_or_forgotten {M P : Type*} [Fintype M] [Fintype P] (D : (M → K) →ₗ[K] (P → K)) (A : (P → K) →ₗ[K] (M → K))
    (adj : ∀ h f, D h ⬝ᵥ f = h ⬝ᵥ A f) (f : P → K) : ∃ h c, A c = 0 ∧ f = D h + c := by
  classical
  have hD : ∀ h, LinearMap.toMatrix' D *ᵥ h = D h := fun h => LinearMap.toMatrix'_mulVec D h
  have hA : ∀ f, (LinearMap.toMatrix' D)ᵀ *ᵥ f = A f := by
    intro f
    refine dotProduct_eq _ _ fun h => ?_
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hD, adj, dotProduct_comm]
  set M' := LinearMap.toMatrix' D
  have hr : LinearMap.range (M'ᵀ * M').mulVecLin = LinearMap.range M'ᵀ.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · change (M'ᵀ * M').rank = M'ᵀ.rank
      rw [Matrix.rank_transpose_mul_self, Matrix.rank_transpose]
  have : M'ᵀ.mulVecLin f ∈ LinearMap.range (M'ᵀ * M').mulVecLin := hr ▸ LinearMap.mem_range_self _ f
  obtain ⟨h, hh⟩ := this
  refine ⟨h, f - D h, ?_, by abel⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, hD, hA, hA] at hh
  rw [map_sub, hh, sub_self]

variable (G : Links N L K)

/-- **Every flow is what runs downhill and what circles, in exactly one way.** Links may flip or multiply. -/
theorem split (f : L → K) : ∃! p : (L → K) × (L → K), p.1 ∈ LinearMap.range (downhill G) ∧ Circles G p.2 ∧ f = p.1 + p.2 := by
  obtain ⟨h, c, hc, hf⟩ := reached_or_forgotten (downhill G) (-arrive G) (downhill_arrive G) f
  have hc' : Circles G c := by simpa [Circles] using hc
  refine ⟨(downhill G h, c), ⟨⟨h, rfl⟩, hc', hf⟩, ?_⟩
  rintro ⟨_, c'⟩ ⟨⟨h', rfl⟩, hc'', hf'⟩
  dsimp only at hc'' hf'
  have e : downhill G (h' - h) = c - c' := by
    rw [map_sub, sub_eq_sub_iff_add_eq_add, ← hf', hf, add_comm]
  have hz : Circles G (c - c') := by rw [Circles, map_sub, hc', hc'', sub_zero]
  have z : c - c' = 0 := by
    have := downhill_perp G (h' - h) hz
    rw [e] at this
    exact dotProduct_self_eq_zero.1 this
  rw [z, map_sub, sub_eq_zero] at e
  rw [e, sub_eq_zero.1 z]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The sizes add as squares. -/
theorem split_size (h : N → K) {c : L → K} (hc : Circles G c) :
    (downhill G h + c) ⬝ᵥ (downhill G h + c) = downhill G h ⬝ᵥ downhill G h + c ⬝ᵥ c := by
  have := downhill_perp G h hc
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm c, this]
  ring

/-- So **of all ways to settle the same, the one that only runs downhill is the smallest**, and any other is larger by what circles in it. -/
theorem downhill_least (s : N → K) (h : N → K) {f : L → K} (hf : after G s f = after G s (downhill G h)) :
    downhill G h ⬝ᵥ downhill G h ≤ f ⬝ᵥ f := by
  have hc := (same_iff_circles G s f _).1 hf
  have := split_size G h hc
  rw [add_sub_cancel] at this
  rw [this]
  have : 0 ≤ (f - downhill G h) ⬝ᵥ (f - downhill G h) := sum_nonneg fun i _ => mul_self_nonneg _
  linarith

/-- **What is left is fixed by what there was.** Exactly one state is level, so that nothing runs downhill from it, and can be
reached. -/
theorem settled (s : N → K) : ∃! left, downhill G left = 0 ∧ ∃ f, after G s f = left := by
  obtain ⟨f, left, hl, hs⟩ := reached_or_forgotten (-arrive G) (downhill G)
    (fun f h => by rw [dotProduct_comm, dotProduct_comm f]; exact (downhill_arrive G h f).symm) s
  have hs' : after G s f = left := by rw [after, hs]; simp
  refine ⟨left, ⟨hl, f, hs'⟩, ?_⟩
  rintro left' ⟨hl', f', hf'⟩
  have e : left' - left = arrive G (f' - f) := by rw [← hf', ← hs', map_sub, after, after]; abel
  have : downhill G (left' - left) = 0 := by rw [map_sub, hl, hl', sub_zero]
  have z := downhill_arrive G (left' - left) (f' - f)
  rw [this, ← e] at z
  simp only [zero_dotProduct, dotProduct_neg, zero_eq_neg] at z
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 z)

end Split

/-! ## The triangle -/

/-- Three nodes in a ring, with plain links. -/
def triangle : Links (Fin 3) (Fin 3) ℚ := ⟨id, (· + 1), fun _ => 1⟩

/-- `1` goes from node `0` to node `1`. **Two thirds go straight and one third the long way**, and that runs downhill. Sent
in one piece, a third circles. -/
theorem triangle_split : downhill triangle ![1/3, -1/3, 0] = ![2/3, -1/3, -1/3] ∧ Circles triangle ![1/3, 1/3, 1/3] ∧
    (![1, 0, 0] : Fin 3 → ℚ) = ![2/3, -1/3, -1/3] + ![1/3, 1/3, 1/3] := by
  refine ⟨?_, ?_, ?_⟩
  · funext i; fin_cases i <;> simp [downhill, triangle] <;> norm_num
  · funext i
    fin_cases i <;> simp [arrive, triangle, Fin.sum_univ_three]
  · funext i; fin_cases i <;> norm_num

end Distinctions.Debts
