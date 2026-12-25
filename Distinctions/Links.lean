import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.LinearCombination

/-!
# Links

A link says how the place of one node is turned into the place of the next. It never asks what a node comes to. What a place is depends
on who reads: a direction, a direction with full turns counted, an orientation. This is what `LinkReading`, `CoupledLoops` and `Together`
do in `cott-ledger`; counting full turns is in `Turns.lean`.

* **Places that meet every link exist exactly when the loops allow it** (`labels_iff`): each node needs a place that every loop through it
  brings back. The graph can have any size and any number of parts.
* **It does not matter which path is found first** (`first_path`): place the nodes along any paths, and if anything meets every link, that
  does.
* **Where the places are the steps themselves, up to some that are not told apart, every loop has to be one of those** (`labels_mod`).
* **Values for steps clash for one reason only** (`together_iff`): some of the loops use every step an even number of times and
  still ask for a `-1`. Nothing smaller hides such a clash (`clash_least`).
-/

namespace Distinctions.Links

variable {N L X Γ : Type*} [Group Γ]

/-- Links between nodes, each with a step. -/
structure Net (N L Γ : Type*) where
  src : L → N
  dst : L → N
  step : L → Γ

/-- What is done on the way from one node to another. Links are followed as written, or backwards and then undone. -/
inductive Walk (G : Net N L Γ) : N → N → Γ → Prop
  | stay (n : N) : Walk G n n 1
  | along {a : N} {g : Γ} (l : L) (h : Walk G a (G.src l) g) : Walk G a (G.dst l) (G.step l * g)
  | back {a : N} {g : Γ} (l : L) (h : Walk G a (G.dst l) g) : Walk G a (G.src l) ((G.step l)⁻¹ * g)

variable {G : Net N L Γ}

theorem Walk.trans {a b c : N} {g h : Γ} (w : Walk G a b g) (w' : Walk G b c h) : Walk G a c (h * g) := by
  induction w' with
  | stay => simpa using w
  | along l _ ih => rw [mul_assoc]; exact .along l ih
  | back l _ ih => rw [mul_assoc]; exact .back l ih

theorem Walk.symm {a b : N} {g : Γ} (w : Walk G a b g) : Walk G b a g⁻¹ := by
  induction w with
  | stay => simpa using Walk.stay (G := G) a
  | along l _ ih =>
    rw [mul_inv_rev]
    simpa using (Walk.back l (.stay (G.dst l))).trans ih
  | back l _ ih =>
    rw [mul_inv_rev, inv_inv]
    simpa using (Walk.along l (.stay (G.src l))).trans ih

section Labels
variable [MulAction Γ X]

/-- A place for every node, so that every link leads to the place of its end. -/
def Meets (G : Net N L Γ) (f : N → X) : Prop := ∀ l, f (G.dst l) = G.step l • f (G.src l)

/-- Then so does every walk. -/
theorem Meets.walk {f : N → X} (hf : Meets G f) {a b : N} {g : Γ} (w : Walk G a b g) : f b = g • f a := by
  induction w with
  | stay => simp
  | along l _ ih => rw [hf l, ih, mul_smul]
  | back l _ ih => rw [mul_smul, ← ih, hf l, inv_smul_smul]

/-- **Which path was found first does not matter.** Give one node a place and every other the one that some path to it leads to. If
any places at all agree with that one node and meet every link, these do, and they are the same. -/
theorem first_path {r : N} {f g : N → X} (hf : ∀ n, ∃ γ, Walk G r n γ ∧ f n = γ • f r) (hg : Meets G g) (h : g r = f r) :
    f = g := by
  funext n
  obtain ⟨γ, w, e⟩ := hf n
  rw [e, ← h, hg.walk w]

/-- **Every link can be met exactly when each node has a place that all loops through it bring back.** -/
theorem labels_iff : (∃ f : N → X, Meets G f) ↔ ∀ n, ∃ x : X, ∀ γ, Walk G n n γ → γ • x = x := by
  constructor
  · rintro ⟨f, hf⟩ n
    exact ⟨f n, fun γ w => (hf.walk w).symm⟩
  · intro h
    choose x hx using h
    let joined : Setoid N := ⟨fun a b => ∃ γ, Walk G a b γ, fun n => ⟨1, .stay n⟩, fun ⟨_, w⟩ => ⟨_, w.symm⟩,
      fun ⟨_, w⟩ ⟨_, w'⟩ => ⟨_, w.trans w'⟩⟩
    let r : N → N := fun n => (Quotient.mk joined n).out
    have hr : ∀ n, ∃ γ, Walk G (r n) n γ := fun n => Quotient.exact (Quotient.out_eq (Quotient.mk joined n))
    choose γ hγ using hr
    have same : ∀ l, r (G.src l) = r (G.dst l) := fun l =>
      congrArg Quotient.out (Quotient.sound (s := joined) ⟨_, .along l (.stay _)⟩)
    refine ⟨fun n => γ n • x (r n), fun l => ?_⟩
    have w1 := Walk.along l (hγ (G.src l))
    have w2 := hγ (G.dst l)
    rw [← same l] at w2
    have fix := hx _ _ (w1.trans w2.symm)
    change γ (G.dst l) • x (r (G.dst l)) = G.step l • γ (G.src l) • x (r (G.src l))
    rw [← same l, ← mul_smul]
    rwa [mul_smul, inv_smul_eq_iff, eq_comm] at fix

end Labels

/-- **Where a place is a step, up to those in `H` that are not told apart, every loop has to be in `H`.** With `H` the steps that keep an
orientation this asks for orientations. With fewer in it more is kept, and a loop that is in the first and not in the
second is a twist: every link is good, and the loop still does not undo itself. -/
theorem labels_mod (H : Subgroup Γ) [H.Normal] : (∃ f : N → Γ ⧸ H, Meets G f) ↔ ∀ n γ, Walk G n n γ → γ ∈ H := by
  have key : ∀ (γ : Γ) (x : Γ ⧸ H), γ • x = x ↔ γ ∈ H := by
    intro γ x
    induction x using QuotientGroup.induction_on with
    | H x =>
      rw [← QuotientGroup.mk_mul_of_mem x H.one_mem, mul_one, MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm,
        QuotientGroup.eq]
      constructor
      · intro h
        have := ‹H.Normal›.conj_mem _ h x
        simpa [mul_assoc] using this
      · intro h
        have := ‹H.Normal›.conj_mem _ h x⁻¹
        simpa [mul_assoc] using this
  rw [labels_iff]
  constructor
  · intro h n γ w
    obtain ⟨x, hx⟩ := h n
    exact (key γ x).1 (hx γ w)
  · exact fun h n => ⟨((1 : Γ) : Γ ⧸ H), fun γ w => (key γ _).2 (h n γ w)⟩

/-- With all told apart, every loop has to undo itself. -/
theorem labels_exact : (∃ f : N → Γ, Meets G f) ↔ ∀ n γ, Walk G n n γ → γ = 1 := by
  rw [labels_iff]
  constructor
  · intro h n γ w
    obtain ⟨x, hx⟩ := h n
    simpa using hx γ w
  · exact fun h n => ⟨1, fun γ w => by rw [h n γ w, one_smul]⟩

/-! ## Values for all steps at once -/

section Together
open Finset

variable {T I K : Type*} [Fintype T] [Fintype I] [Field K]

/-- Demands on steps, each step taking one of two sides, can be met together unless **some of them add up to asking for an odd number
of nothing**. -/
theorem demands_iff (e : I → T → ZMod 2) (odd : I → ZMod 2) : (∃ x : T → ZMod 2, ∀ i, ∑ t, e i t * x t = odd i) ↔
    ¬ ∃ y : I → ZMod 2, (∀ t, ∑ i, y i * e i t = 0) ∧ ∑ i, y i * odd i = 1 := by
  classical
  let A : (T → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2) :=
    { toFun := fun x i => ∑ t, e i t * x t
      map_add' := fun x y => by funext i; simp [mul_add, sum_add_distrib]
      map_smul' := fun c x => by funext i; simp [mul_sum, mul_left_comm] }
  constructor
  · rintro ⟨x, hx⟩ ⟨y, h0, h1⟩
    have : ∑ i, y i * odd i = 0 := by
      simp_rw [← hx, mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun t _ => ?_
      simp_rw [← mul_assoc]
      rw [← sum_mul, h0, zero_mul]
    rw [this] at h1
    exact zero_ne_one h1
  · intro h
    by_contra hn
    have : odd ∉ LinearMap.range A := fun ⟨x, hx⟩ => hn ⟨x, fun i => congrFun hx i⟩
    obtain ⟨f, hf, hr⟩ := Submodule.exists_le_ker_of_notMem this
    have rep : ∀ v : I → ZMod 2, f v = ∑ i, f (Pi.single i 1) * v i := by
      intro v
      conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [show (Pi.single i (v i) : I → ZMod 2) = v i • Pi.single i 1 by rw [← Pi.single_smul]; simp, map_smul,
        smul_eq_mul, mul_comm]
    refine h ⟨fun i => f (Pi.single i 1), fun t => ?_, ?_⟩
    · have := LinearMap.mem_ker.1 (hr (LinearMap.mem_range_self A (Pi.single t 1)))
      rw [rep] at this
      simpa [A, Pi.single_apply] using this
    · rw [← rep]
      have two : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact two _ hf

/-- `1` for one side and `-1` for the other. -/
def side (K : Type*) [Field K] (x : ZMod 2) : K := if x = 0 then 1 else -1

theorem side_add (x y : ZMod 2) : side K (x + y) = side K x * side K y := by
  have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases this x with rfl | rfl <;> rcases this y with rfl | rfl <;> simp [side, show (1 : ZMod 2) + 1 = 0 by decide]

theorem side_sum {J : Type*} (s : Finset J) (x : J → ZMod 2) : side K (∑ j ∈ s, x j) = ∏ j ∈ s, side K (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [side]
  | insert j s hj ih => rw [sum_insert hj, prod_insert hj, side_add, ih]

theorem side_zpow (n : ℤ) (x : ZMod 2) : side K (n * x) = side K x ^ n := by
  have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases this x with rfl | rfl
  · simp [side]
  · rcases Int.even_or_odd n with h | h
    · have : ((n : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).2 (even_iff_two_dvd.1 h)
      simp [side, this, h.neg_one_zpow]
    · have : ((n : ℤ) : ZMod 2) = 1 := by
        obtain ⟨k, rfl⟩ := h
        push_cast
        rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
      simp [side, this, h.neg_one_zpow]

/-- **When steps can all have values.** A value for a step is one side of its own pair, `r t` or `-r t`. Each loop uses each step so many times, less
those backwards, and asks for a product `want i`, which it gets up to sign. All loops can be met at once unless **some of them together use
every step an even number of times and an odd number of them get the wrong sign**. -/
theorem together_iff (h2 : (1 : K) ≠ -1) {r : T → K} (hr : ∀ t, r t ≠ 0) (uses : I → T → ℤ) {want : I → K} {wrong : I → ZMod 2}
    (hw : ∀ i, want i = side K (wrong i) * ∏ t, r t ^ uses i t) :
    (∃ v : T → K, (∀ t, v t = r t ∨ v t = -r t) ∧ ∀ i, ∏ t, v t ^ uses i t = want i) ↔
      ¬ ∃ y : I → ZMod 2, (∀ t, ∑ i, y i * (uses i t : ZMod 2) = 0) ∧ ∑ i, y i * wrong i = 1 := by
  classical
  rw [← demands_iff]
  have inj : ∀ x y : ZMod 2, side K x = side K y → x = y := by
    have two : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    intro x y h
    rcases two x with rfl | rfl <;> rcases two y with rfl | rfl
    · rfl
    · exact absurd (by simpa [side] using h) h2
    · exact absurd (by simpa [side] using h.symm) h2
    · rfl
  have value : ∀ (x : T → ZMod 2) i, ∏ t, (side K (x t) * r t) ^ uses i t =
      side K (∑ t, (uses i t : ZMod 2) * x t) * ∏ t, r t ^ uses i t := by
    intro x i
    rw [side_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun t _ => by rw [mul_zpow, side_zpow]
  have p0 : ∀ i, ∏ t, r t ^ uses i t ≠ 0 := fun i => prod_ne_zero_iff.2 fun t _ => zpow_ne_zero _ (hr t)
  constructor
  · rintro ⟨v, hv, hi⟩
    refine ⟨fun t => if v t = r t then 0 else 1, fun i => ?_⟩
    have e : v = fun t => side K (if v t = r t then 0 else 1) * r t := by
      funext t
      by_cases h : v t = r t
      · simp [h, side]
      · simp [side, (hv t).resolve_left h]
    have := hi i
    rw [e, value, hw i] at this
    exact inj _ _ (mul_right_cancel₀ (p0 i) this)
  · rintro ⟨x, hx⟩
    refine ⟨fun t => side K (x t) * r t, fun t => ?_, fun i => ?_⟩
    · by_cases h : x t = 0 <;> simp [side, h]
    · rw [value, hx, hw]

/-- **Loops that clash for no smaller reason can be met if any one is left out**, which is what the ledger names as the reason. -/
theorem clash_least (e : I → T → ZMod 2) (odd : I → ZMod 2) (J : Finset I)
    (least : ∀ y : I → ZMod 2, (∀ i, i ∉ J → y i = 0) → (∀ t, ∑ i, y i * e i t = 0) → ∑ i, y i * odd i = 1 → ∀ i ∈ J, y i = 1)
    {j : I} (hj : j ∈ J) : ∃ x : T → ZMod 2, ∀ i ∈ J, i ≠ j → ∑ t, e i t * x t = odd i := by
  classical
  have := (demands_iff (fun i t => if i ∈ J ∧ i ≠ j then e i t else 0) (fun i => if i ∈ J ∧ i ≠ j then odd i else 0)).2 ?_
  · obtain ⟨x, hx⟩ := this
    exact ⟨x, fun i hi hne => by simpa [hi, hne] using hx i⟩
  · rintro ⟨y, h0, h1⟩
    let z : I → ZMod 2 := fun i => if i ∈ J ∧ i ≠ j then y i else 0
    have := least z (fun i hi => by simp [z, hi]) (fun t => ?_) ?_ j hj
    · simp [z] at this
    · rw [← h0 t]
      exact sum_congr rfl fun i _ => by simp only [z]; split_ifs <;> simp
    · rw [← h1]
      exact sum_congr rfl fun i _ => by simp only [z]; split_ifs <;> simp

end Together

end Distinctions.Links
