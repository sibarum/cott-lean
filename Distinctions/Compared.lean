import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith

/-!
# What is above what

`x < 1` and `0 <= x` say what is above what, and `Above` in `cott-ledger` answers `x <? 1` by adding up what was said until the opposite cannot
be so. A fact is something not below zero, or above it. Facts are added, multiplied by numbers that are not below zero, and by each other.

* **If a sum of facts cancels, nothing fits** (`cancels`). This holds in any algebra, also where order matters, since what is compared is a number
  in it (`Over`). Such numbers go past everything (`real_past`), and what they make together is one again (`real_made`).
* **So the answers are right** (`below_right`, `same_right`). Two things are the same if each is certainly at most the other. That it is only
  *possible* for one of them is not enough: `rushed_wrong` has the line `x >= 0`, after which `x` need not be `0`, and no answer but
  "not settled" is right (`one_side_open`).
* **Without products nothing is missed** (`numbers_fit`): either some sum of the facts cancels, or there are numbers that fit them all. So there
  "not settled" means that it can be either (`truly_open`). This is Farkas' lemma with strict facts, which is known. The proof uses no limits, so it holds
  in fractions as well.
* What is in some facts but never with both signs cannot cancel, so those facts can be left out (`one_sign`).

Not covered: which products are enough, where they are needed; that the simplex method in the Java finds the sum if there is one, or stops before its
limit; and whether its code does what these rules say.
-/

namespace Distinctions.Compared

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A : Type*} [Ring A] [Algebra K A]

/-! ## Numbers in an algebra where order may matter -/

variable (K) in
/-- It is one of the numbers that are compared. -/
def IsNumber (a : A) : Prop := ∃ r : K, algebraMap K A r = a

variable (K) in
/-- A fact: a number that is not below zero, and not zero either if it is `strict`. -/
def Over (strict : Bool) (a : A) : Prop := ∃ r : K, algebraMap K A r = a ∧ 0 ≤ r ∧ (strict = true → r ≠ 0)

variable (K) in
/-- A claim: both are numbers, and the first is at most the second, and not the same if it is `strict`. -/
def Below (strict : Bool) (a b : A) : Prop :=
  ∃ r s : K, algebraMap K A r = a ∧ algebraMap K A s = b ∧ r ≤ s ∧ (strict = true → r ≠ s)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Numbers go past everything. -/
theorem real_past {a : A} (h : IsNumber K a) (b : A) : a * b = b * a := by
  obtain ⟨r, rfl⟩ := h
  exact Algebra.commutes r b

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- What is made of numbers by adding and multiplying is a number. -/
theorem real_made {S : Set A} (h : ∀ a ∈ S, IsNumber K a) {a : A} (ha : a ∈ Algebra.adjoin K S) : IsNumber K a := by
  have : Algebra.adjoin K S ≤ ⊥ := Algebra.adjoin_le fun b hb => Algebra.mem_bot.2 (h b hb)
  exact Algebra.mem_bot.1 (this ha)

/-- What a claim says is a fact about the difference. -/
theorem Below.over {s : Bool} {a b : A} (h : Below K s a b) : Over K s (b - a) := by
  obtain ⟨r, t, rfl, rfl, le, ne⟩ := h
  exact ⟨t - r, map_sub _ _ _, sub_nonneg.2 le, fun hs => sub_ne_zero.2 (ne hs).symm⟩

theorem Over.add {s t : Bool} {a b : A} (ha : Over K s a) (hb : Over K t b) : Over K (s || t) (a + b) := by
  obtain ⟨r, rfl, hr, sr⟩ := ha
  obtain ⟨q, rfl, hq, sq⟩ := hb
  refine ⟨r + q, map_add _ _ _, add_nonneg hr hq, fun h e => ?_⟩
  obtain ⟨r0, q0⟩ := (add_eq_zero_iff_of_nonneg hr hq).1 e
  rcases (by simpa using h : s = true ∨ t = true) with h | h
  · exact sr h r0
  · exact sq h q0

/-- A product is above zero if both are. -/
theorem Over.mul {s t : Bool} {a b : A} (ha : Over K s a) (hb : Over K t b) : Over K (s && t) (a * b) := by
  obtain ⟨r, rfl, hr, sr⟩ := ha
  obtain ⟨q, rfl, hq, sq⟩ := hb
  refine ⟨r * q, map_mul _ _ _, mul_nonneg hr hq, fun h => ?_⟩
  obtain ⟨h, h'⟩ : s = true ∧ t = true := by simpa using h
  exact mul_ne_zero (sr h) (sq h')

/-- A square of a number is not below zero. -/
theorem over_square {a : A} (h : IsNumber K a) : Over K false (a * a) := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨r * r, map_mul _ _ _, mul_self_nonneg r, by simp⟩

variable (K A) in
/-- `1` is always one of the facts. -/
theorem over_one : Over K true (1 : A) := ⟨1, map_one _, zero_le_one, fun _ => one_ne_zero⟩

/-- **If facts, each taken some number of times that is not below zero, come to zero though a strict one is among them, they do not all hold.** The
sum is taken in the algebra, so everything the lines say may be used to see that it is zero. -/
theorem cancels [Nontrivial A] {ι : Type*} [Fintype ι] {f : ι → A} {s : ι → Bool} {c : ι → K} (hc : ∀ i, 0 ≤ c i)
    (sum : ∑ i, c i • f i = 0) {i : ι} (hs : s i = true) (hi : c i ≠ 0) : ¬ ∀ i, Over K (s i) (f i) := by
  intro h
  choose r e pos strict using h
  have zero : ∑ i, c i * r i = 0 := by
    apply (algebraMap K A).injective
    rw [map_zero, ← sum, map_sum]
    exact sum_congr rfl fun j _ => by rw [map_mul, e, Algebra.smul_def]
  have := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hc j) (pos j)).1 zero i (mem_univ i)
  exact mul_ne_zero hi (strict i hs) this

/-! ## Answers -/

/-- What can be answered. -/
inductive Answer
  | yes
  | no
  | unsettled
  deriving DecidableEq

/-- An answer is right about something if that is as it says. "Not settled" claims nothing. -/
def Answer.Right : Answer → Prop → Prop
  | yes, p => p
  | no, p => ¬ p
  | unsettled, _ => True

/-- How `isBelow` answers: no if the claim clashes, and yes if both are numbers and the opposite clashes. -/
def below (clashes opposite numbers : Bool) : Answer :=
  if clashes then .no else if numbers && opposite then .yes else .unsettled

omit [IsStrictOrderedRing K] in
/-- **The answer to `a <? b` is right wherever the lines hold.** `Ω` is every way they can. -/
theorem below_right {Ω : Type*} {a b : Ω → A} {s clashes opposite numbers : Bool}
    (h : clashes = true → ∀ w, ¬ Below K s (a w) (b w)) (h' : opposite = true → ∀ w, ¬ Below K (!s) (b w) (a w))
    (n : numbers = true → ∀ w, IsNumber K (a w) ∧ IsNumber K (b w)) (w : Ω) :
    (below clashes opposite numbers).Right (Below K s (a w) (b w)) := by
  unfold below
  split_ifs with c o
  · exact h c w
  · obtain ⟨hn, ho⟩ : numbers = true ∧ opposite = true := by simpa using o
    obtain ⟨⟨r, hr⟩, ⟨q, hq⟩⟩ := n hn w
    have not := h' ho w
    by_contra now
    rcases lt_trichotomy r q with l | l | l
    · exact now ⟨r, q, hr, hq, l.le, fun _ => l.ne⟩
    · cases s
      · exact now ⟨r, q, hr, hq, l.le, by simp⟩
      · exact not ⟨q, r, hq, hr, l.ge, by simp⟩
    · exact not ⟨q, r, hq, hr, l.le, fun _ => l.ne⟩
  · trivial

/-- How `same` answers from whether each is at most the other. `number` is whether one of them is known to be a number. -/
def same (up down : Answer) (number : Bool) : Answer :=
  match up, down with
  | .yes, .yes => .yes
  | .no, _ | _, .no => if number then .no else .unsettled
  | _, _ => .unsettled

omit [IsStrictOrderedRing K] in
/-- **The answer to `a =? b` is right**, if those it is made from are. -/
theorem same_right {a b : A} {up down : Answer} {number : Bool} (hu : up.Right (Below K false a b)) (hd : down.Right (Below K false b a))
    (n : number = true → IsNumber K a ∨ IsNumber K b) : (same up down number).Right (a = b) := by
  have apart : number = true → (¬ Below K false a b ∨ ¬ Below K false b a) → a ≠ b := by
    rintro hn h rfl
    obtain ⟨r, hr⟩ : IsNumber K a := (n hn).elim id id
    have : Below K false a a := ⟨r, r, hr, hr, le_rfl, by simp⟩
    exact h.elim (· this) (· this)
  have both : Below K false a b → Below K false b a → a = b := by
    rintro ⟨r, q, rfl, rfl, le, -⟩ ⟨q', r', hq, hr, le', -⟩
    rcases subsingleton_or_nontrivial A with _ | _
    · exact Subsingleton.elim _ _
    · rw [(algebraMap K A).injective hq, (algebraMap K A).injective hr] at le'
      rw [le_antisymm le le']
  cases up <;> cases down <;> cases number <;> simp_all [same, Answer.Right]

/-- What was answered before: "not settled" was taken for a yes, as long as the other way was settled. -/
def rushed (up down : Answer) (number : Bool) : Answer :=
  match up, down with
  | .unsettled, .unsettled => .unsettled
  | .no, _ | _, .no => if number then .no else .unsettled
  | _, _ => .yes

/-- The ways in which `x >= 0` can hold. -/
abbrev NotBelowZero := {x : ℝ // 0 ≤ x}

/-- **After `x >= 0`, only "not settled" is a right answer to `x =? 0`.** -/
theorem one_side_open {answer : Answer} (h : ∀ x : NotBelowZero, answer.Right (x.1 = 0)) : answer = .unsettled := by
  cases answer
  · exact absurd (h ⟨1, zero_le_one⟩) one_ne_zero
  · exact absurd rfl (h ⟨0, le_rfl⟩)
  · rfl

/-- **So taking "not settled" for a yes was wrong**: both answers it was made from are right, and it is not. -/
theorem rushed_wrong :
    (∀ x : NotBelowZero, Answer.unsettled.Right (Below ℝ false x.1 0) ∧ Answer.yes.Right (Below ℝ false 0 x.1)) ∧
      ¬ ∀ x : NotBelowZero, (rushed .unsettled .yes true).Right (x.1 = 0) :=
  ⟨fun x => ⟨trivial, 0, x.1, rfl, rfl, x.2, by simp⟩, fun h => absurd (one_side_open h) (by decide)⟩

/-! ## Nothing is missed without products -/

section Exact
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- **Farkas' lemma**, by taking one vector after another out along itself: what is no sum of some vectors, each taken some number of times that is
not below zero, is on the other side of zero from all of them, by some reading. -/
theorem farkas {n : ℕ} (f : Fin n → V) (x : V) (h : ¬ ∃ c : Fin n → K, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • f i = x) :
    ∃ φ : V →ₗ[K] K, (∀ i, 0 ≤ φ (f i)) ∧ φ x < 0 := by
  induction n generalizing x with
  | zero =>
    have ne : x ≠ 0 := fun e => h ⟨0, fun i => i.elim0, by simp [e]⟩
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K V, φ x ≠ 0 := by
      by_contra! all
      exact ne ((Module.forall_dual_apply_eq_zero_iff K x).1 all)
    rcases lt_or_gt_of_ne hφ with l | l
    · exact ⟨φ, fun i => i.elim0, l⟩
    · exact ⟨-φ, fun i => i.elim0, by simpa using l⟩
  | succ n ih =>
    obtain ⟨φ, pos, neg⟩ := ih (fun i => f i.succ) x fun ⟨c, hc, e⟩ =>
      h ⟨Fin.cons 0 c, Fin.cases le_rfl hc, by simp [Fin.sum_univ_succ, e]⟩
    rcases le_or_gt 0 (φ (f 0)) with g | g
    · exact ⟨φ, Fin.cases g pos, neg⟩
    · set g₀ := f 0 with hg
      obtain ⟨ψ, pos', neg'⟩ := ih (fun i => f i.succ - (φ (f i.succ) / φ g₀) • g₀) (x - (φ x / φ g₀) • g₀) fun ⟨c, hc, e⟩ => by
        have least : 0 ≤ φ x / φ g₀ - ∑ i, c i * (φ (f i.succ) / φ g₀) := by
          have a : 0 ≤ φ x / φ g₀ := (div_pos_of_neg_of_neg neg g).le
          have b : ∑ i, c i * (φ (f i.succ) / φ g₀) ≤ 0 :=
            sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hc i) (div_nonpos_of_nonneg_of_nonpos (pos i) g.le)
          linarith
        refine h ⟨Fin.cons (φ x / φ g₀ - ∑ i, c i * (φ (f i.succ) / φ g₀)) c, fun i => Fin.cases least hc i, ?_⟩
        simp only [smul_sub, sum_sub_distrib, smul_smul, ← sum_smul] at e
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← hg, sub_smul]
        rw [sub_eq_iff_eq_add.1 e]
        abel
      have out : ∀ y, (ψ - (ψ g₀ / φ g₀) • φ) y = ψ (y - (φ y / φ g₀) • g₀) := fun y => by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul]
        ring
      have first : 0 ≤ (ψ - (ψ g₀ / φ g₀) • φ) (f 0) := by rw [← hg, out, div_self g.ne, one_smul, sub_self, map_zero]
      have others : ∀ i : Fin n, 0 ≤ (ψ - (ψ g₀ / φ g₀) • φ) (f i.succ) := fun i => by rw [out]; exact pos' i
      exact ⟨ψ - (ψ g₀ / φ g₀) • φ, fun i => Fin.cases first others i, by rw [out]; exact neg'⟩

variable {ι : Type*} [Fintype ι]

variable (K) in
/-- Some of these, each taken some number of times that is not below zero, come to zero, and a strict one is among them. -/
def Cancels (f : ι → V) (s : ι → Bool) : Prop := ∃ c : ι → K, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • f i = 0 ∧ ∃ i, s i = true ∧ c i ≠ 0

/-- **Either they cancel, or some reading puts them all where they were said to be.** -/
theorem cancel_or_fit (f : ι → V) (s : ι → Bool) : ¬ Cancels K f s ↔ ∃ φ : V →ₗ[K] K, ∀ i, Over K (s i) (φ (f i)) := by
  classical
  constructor
  · intro none
    have each : ∀ j, ∃ φ : V →ₗ[K] K, (∀ i, 0 ≤ φ (f i)) ∧ (s j = true → φ (f j) ≠ 0) := by
      intro j
      by_cases hj : s j = true
      · obtain ⟨φ, pos, neg⟩ := farkas (K := K) (f ∘ (Fintype.equivFin ι).symm) (-f j) fun ⟨c, hc, e⟩ => by
          refine none ⟨fun i => c (Fintype.equivFin ι i) + if i = j then 1 else 0, fun i => ?_, ?_, j, hj, ?_⟩
          · have := hc (Fintype.equivFin ι i)
            dsimp only
            split_ifs <;> linarith
          · have : ∑ i, c (Fintype.equivFin ι i) • f i = -f j := by
              rw [← e, ← (Fintype.equivFin ι).sum_comp]
              simp
            simp [add_smul, sum_add_distrib, this]
          · have := hc (Fintype.equivFin ι j)
            simp only [if_true]
            linarith
        refine ⟨φ, fun i => by simpa using pos (Fintype.equivFin ι i), fun _ => ?_⟩
        rw [map_neg] at neg
        linarith
      · exact ⟨0, by simp, fun h => absurd h hj⟩
    choose φ pos ne using each
    refine ⟨∑ j, φ j, fun i => ?_⟩
    rw [LinearMap.sum_apply]
    exact ⟨_, rfl, sum_nonneg fun j _ => pos j i, fun hs e =>
      ne i hs ((sum_eq_zero_iff_of_nonneg fun j _ => pos j i).1 e i (mem_univ i))⟩
  · rintro ⟨φ, h⟩ ⟨c, hc, e, i, hs, hi⟩
    refine cancels (f := fun i => φ (f i)) hc ?_ hs hi h
    simpa using congrArg φ e

/-- A fact with no products in it: a number, and so many of each unknown. `none` is the fact that `1` is above zero. -/
def withOne {κ : Type*} (b : ι → K) (a : ι → κ → K) : Option ι → K × (κ → K) := fun o => o.elim (1, 0) fun i => (b i, a i)

/-- `1` is above zero, and the others as they were said. -/
def strictOne (s : ι → Bool) : Option ι → Bool := fun o => o.elim true s

/-- **Without products nothing is missed**: there are numbers that fit all the facts exactly when no sum of them, with `1` among them, cancels. -/
theorem numbers_fit {κ : Type*} [Fintype κ] (b : ι → K) (a : ι → κ → K) (s : ι → Bool) :
    (∃ x : κ → K, ∀ i, Over K (s i) (b i + ∑ k, a i k * x k)) ↔ ¬ Cancels K (withOne b a) (strictOne s) := by
  classical
  rw [cancel_or_fit]
  constructor
  · rintro ⟨x, h⟩
    refine ⟨LinearMap.fst K K (κ → K) + (∑ k, x k • LinearMap.proj k) ∘ₗ LinearMap.snd K K (κ → K), fun o => ?_⟩
    cases o with
    | none => simpa [withOne, strictOne] using over_one K K
    | some i => simpa [withOne, strictOne, mul_comm] using h i
  · rintro ⟨φ, h⟩
    obtain ⟨r, hr, pos, ne⟩ := h none
    have one : 0 < φ (1, 0) := by
      have : r = φ (1, 0) := hr
      exact this ▸ lt_of_le_of_ne pos (ne rfl).symm
    have split : ∀ (q : K) (l : κ → K), φ (q, l) = q * φ (1, 0) + ∑ k, l k * φ (0, Pi.single k 1) := by
      intro q l
      have : ((q, l) : K × (κ → K)) = q • (1, 0) + ∑ k, l k • ((0, Pi.single k 1) : K × (κ → K)) := by
        ext j
        · simp [Prod.fst_sum]
        · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [this]
      simp only [map_add, map_smul, map_sum, smul_eq_mul]
    refine ⟨fun k => φ (0, Pi.single k 1) / φ (1, 0), fun i => ?_⟩
    obtain ⟨r, hr, pos, ne⟩ := h (some i)
    have hr : r = φ (b i, a i) := hr
    have e : b i + ∑ k, a i k * (φ (0, Pi.single k 1) / φ (1, 0)) = r / φ (1, 0) := by
      rw [hr, split (b i) (a i), add_div, mul_div_cancel_right₀ _ one.ne', sum_div]
      simp only [mul_div_assoc]
    exact ⟨r / φ (1, 0), e.symm, div_nonneg pos one.le, fun hs => div_ne_zero (ne hs) one.ne'⟩

/-- **There "not settled" means that it can be either.** If neither what is asked nor its opposite cancels with the facts, some numbers fit the
facts and make it so, and others fit them and do not. -/
theorem truly_open {κ : Type*} [Fintype κ] (b : ι → K) (a : ι → κ → K) (s : ι → Bool) (b' : K) (a' : κ → K) (s' : Bool)
    (h : ¬ Cancels K (withOne (fun o : Option ι => o.elim b' b) fun o => o.elim a' a) (strictOne fun o => o.elim s' s))
    (h' : ¬ Cancels K (withOne (fun o : Option ι => o.elim (-b') b) fun o => o.elim (-a') a) (strictOne fun o => o.elim (!s') s)) :
    (∃ x : κ → K, (∀ i, Over K (s i) (b i + ∑ k, a i k * x k)) ∧ Over K s' (b' + ∑ k, a' k * x k)) ∧
      ∃ x : κ → K, (∀ i, Over K (s i) (b i + ∑ k, a i k * x k)) ∧ ¬ Over K s' (b' + ∑ k, a' k * x k) := by
  obtain ⟨x, hx⟩ := (numbers_fit _ _ _).2 h
  obtain ⟨y, hy⟩ := (numbers_fit _ _ _).2 h'
  refine ⟨⟨x, fun i => hx (some i), hx none⟩, y, fun i => hy (some i), ?_⟩
  rintro ⟨r, hr, pos, ne⟩
  obtain ⟨q, hq, pos', ne'⟩ := hy none
  have e : q = -r := by
    have hr : r = b' + ∑ k, a' k * y k := hr
    have hq : q = -b' + ∑ k, (-a') k * y k := hq
    simp only [Pi.neg_apply, neg_mul, sum_neg_distrib] at hq
    rw [hq, hr]; ring
  have zero : r = 0 := le_antisymm (by linarith) pos
  cases s'
  · exact ne' rfl (by rw [e, zero, neg_zero])
  · exact ne rfl zero

/-- **What is never there with both signs cannot cancel.** If a reading `φ` puts no fact below zero, those it puts above zero are taken no times. -/
theorem one_sign {f : ι → V} {c : ι → K} (hc : ∀ i, 0 ≤ c i) (e : ∑ i, c i • f i = 0) (φ : V →ₗ[K] K) (pos : ∀ i, 0 ≤ φ (f i))
    {i : ι} (hi : φ (f i) ≠ 0) : c i = 0 := by
  have zero : ∑ i, c i * φ (f i) = 0 := by simpa using congrArg φ e
  have := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hc j) (pos j)).1 zero i (mem_univ i)
  exact (mul_eq_zero.1 this).resolve_right hi

end Exact

end Distinctions.Compared
