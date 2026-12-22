import Distinctions.Models
import Distinctions.Rationals
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Localization.Rat
import Mathlib.Analysis.Complex.Basic

/-!
# The core: one relation, used three ways

`Closes A a b s p` says that the pair `{a, b}` closes to `s` by `split` and to `p` by `polarize`. Nothing in it is
an input or an output. Knowing some of its places and asking for the rest gives three moves:

* **close**: from both sides, what they close to;
* **complete**: from one closing and one side, the other side;
* **open**: from both closings, the two sides.

`Reach` is everything the allowed moves arrive at, starting from void and unit.
-/

namespace Distinctions

/-- The pair `{a, b}` closes to `s` one way and to `p` the other. -/
def Closes {V : Type*} (A : Reading V) (a b s p : V) : Prop :=
  A.join .split a b = s ∧ A.join .polarize a b = p

/-- The foundation is a pair of different sides that closes to void and to unit. -/
theorem valuePair_iff_closes {V : Type*} {A : Reading V} {a b : V} :
    ValuePair A a b ↔ a ≠ b ∧ Closes A a b A.void A.unit :=
  ⟨fun h => ⟨h.distinct, h.cancel .split, h.cancel .polarize⟩,
    fun h => ⟨h.1, fun o => by cases o; exacts [h.2.1, h.2.2]⟩⟩

/-- The sides are unordered. -/
theorem Closes.symm {V : Type*} {A : Reading V} {a b s p : V} (h : Closes A a b s p) : Closes A b a s p :=
  ⟨by rw [A.join_comm, h.1], by rw [A.join_comm, h.2]⟩

/-- The ways to use a pair. -/
inductive Move
  | close
  | complete (o : Op)
  | opening
  deriving DecidableEq

/-- What the moves in `M` arrive at from void and unit. Completing counts only when the answer is settled: `0`
times anything is `0`, so completing `{0, ?}` to `0` by `*` gives nothing. -/
inductive Reach {V : Type*} (A : Reading V) (M : Set Move) : V → Prop
  | void : Reach A M A.void
  | unit : Reach A M A.unit
  | close (o : Op) {a b : V} : Move.close ∈ M → Reach A M a → Reach A M b → Reach A M (A.join o a b)
  | complete (o : Op) {a b x : V} : Move.complete o ∈ M → Reach A M x → Reach A M a → A.join o a b = x →
      (∀ c, A.join o a c = x → c = b) → Reach A M b
  | opening {a b s p : V} : Move.opening ∈ M → Reach A M s → Reach A M p → Closes A a b s p → Reach A M a

theorem Reach.mono {V : Type*} {A : Reading V} {M N : Set Move} (h : M ⊆ N) {x : V} (hx : Reach A M x) :
    Reach A N x := by
  induction hx with
  | void => exact .void
  | unit => exact .unit
  | close o m _ _ iha ihb => exact .close o (h m) iha ihb
  | complete o m _ _ e u ihx iha => exact .complete o (h m) ihx iha e u
  | opening m _ _ e ihs ihp => exact .opening (h m) ihs ihp e

section Field

variable {K : Type*} [Field K] {M : Set Move}

/-- **Opening settles the pair, but not which side is which.** -/
theorem opening_settled {a b a' b' s p : K} (h : Closes (ring K) a b s p) (h' : Closes (ring K) a' b' s p) :
    (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) := by
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨h₃, h₄⟩ := h'
  change a + b = s at h₁
  change a * b = p at h₂
  change a' + b' = s at h₃
  change a' * b' = p at h₄
  have : (a' - a) * (a' - b) = 0 := by linear_combination a' * h₃ - h₄ - a' * h₁ + h₂
  rcases mul_eq_zero.1 this with e | e
  · have e := sub_eq_zero.1 e
    exact .inl ⟨e, by linear_combination h₃ - h₁ - e⟩
  · have e := sub_eq_zero.1 e
    exact .inr ⟨e, by linear_combination h₃ - h₁ - e⟩

namespace Reach

theorem add (m : Move.close ∈ M) {a b : K} (ha : Reach (ring K) M a) (hb : Reach (ring K) M b) :
    Reach (ring K) M (a + b) := .close .split m ha hb

theorem mul (m : Move.close ∈ M) {a b : K} (ha : Reach (ring K) M a) (hb : Reach (ring K) M b) :
    Reach (ring K) M (a * b) := .close .polarize m ha hb

theorem zero : Reach (ring K) M (0 : K) := .void

theorem one : Reach (ring K) M (1 : K) := .unit

/-- The negative is what completes a pair to void. -/
theorem neg (m : Move.complete .split ∈ M) {a : K} (ha : Reach (ring K) M a) : Reach (ring K) M (-a) :=
  .complete .split m zero ha (add_neg_cancel a) fun _ h => (neg_eq_of_add_eq_zero_right h).symm

/-- The reciprocal is what completes a pair to unit. -/
theorem inv (m : Move.complete .polarize ∈ M) {a : K} (ha : Reach (ring K) M a) : Reach (ring K) M a⁻¹ := by
  by_cases h : a = 0
  · rw [h, inv_zero]; exact zero
  · exact .complete .polarize m one ha (mul_inv_cancel₀ h) fun _ e => eq_inv_of_mul_eq_one_right e

theorem natCast (m : Move.close ∈ M) (n : ℕ) : Reach (ring K) M (n : K) := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact zero
  | succ n ih => rw [Nat.cast_succ]; exact ih.add m one

/-- Opening gives square roots: `{y, -y}` closes to `0` and `-y²`. -/
theorem sqrt (m : Move.opening ∈ M) {y : K} (hy : Reach (ring K) M (-(y ^ 2))) : Reach (ring K) M y :=
  .opening (b := -y) m zero hy ⟨add_neg_cancel y, by change y * -y = _; ring⟩

theorem complete_split_eq {a b x : K} (h : (ring K).join .split a b = x) : b = x - a := by
  change a + b = x at h
  linear_combination h

theorem complete_polarize_eq {a b x : K} (h : (ring K).join .polarize a b = x)
    (u : ∀ c, (ring K).join .polarize a c = x → c = b) : a ≠ 0 ∧ b = x / a := by
  change a * b = x at h
  have ha : a ≠ 0 := by
    rintro rfl
    have := u (b + 1) (by change 0 * (b + 1) = x; rw [← h, zero_mul, zero_mul])
    exact one_ne_zero (α := K) (by linear_combination this)
  exact ⟨ha, by rw [← h]; field_simp⟩

end Reach

/-! ## What each choice of moves reaches -/

/-- **Closing alone: the natural numbers.** -/
theorem reach_close {x : K} : Reach (ring K) {.close} x ↔ ∃ n : ℕ, (n : K) = x := by
  constructor
  · intro h
    induction h with
    | void => exact ⟨0, Nat.cast_zero⟩
    | unit => exact ⟨1, Nat.cast_one⟩
    | close o _ _ _ iha ihb =>
      obtain ⟨m, rfl⟩ := iha
      obtain ⟨n, rfl⟩ := ihb
      cases o
      · exact ⟨m + n, Nat.cast_add m n⟩
      · exact ⟨m * n, Nat.cast_mul m n⟩
    | complete o m => simp at m
    | opening m => simp at m
  · rintro ⟨n, rfl⟩; exact Reach.natCast (Set.mem_singleton _) n

/-- **Also completing by `+`: the integers.** -/
theorem reach_complete_split {x : K} :
    Reach (ring K) {.close, .complete .split} x ↔ ∃ n : ℤ, (n : K) = x := by
  constructor
  · intro h
    induction h with
    | void => exact ⟨0, Int.cast_zero⟩
    | unit => exact ⟨1, Int.cast_one⟩
    | close o _ _ _ iha ihb =>
      obtain ⟨m, rfl⟩ := iha
      obtain ⟨n, rfl⟩ := ihb
      cases o
      · exact ⟨m + n, Int.cast_add m n⟩
      · exact ⟨m * n, Int.cast_mul m n⟩
    | complete o m _ _ e _ ihx iha =>
      obtain rfl : o = .split := by simpa using m
      obtain ⟨m, rfl⟩ := ihx
      obtain ⟨n, rfl⟩ := iha
      exact ⟨m - n, by rw [Reach.complete_split_eq e, Int.cast_sub]⟩
    | opening m => simp at m
  · rintro ⟨n, rfl⟩
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [Int.cast_natCast]; exact .natCast (by simp) n
    · rw [Int.cast_neg, Int.cast_natCast]; exact (Reach.natCast (by simp) n).neg (by simp)

/-- Closing and completing, both ways. -/
def Move.settled : Set Move := {.close, .complete .split, .complete .polarize}

/-- **Also completing by `*`: the rationals.** -/
theorem reach_settled [CharZero K] {x : K} : Reach (ring K) Move.settled x ↔ ∃ q : ℚ, (q : K) = x := by
  constructor
  · intro h
    induction h with
    | void => exact ⟨0, Rat.cast_zero⟩
    | unit => exact ⟨1, Rat.cast_one⟩
    | close o _ _ _ iha ihb =>
      obtain ⟨m, rfl⟩ := iha
      obtain ⟨n, rfl⟩ := ihb
      cases o
      · exact ⟨m + n, Rat.cast_add m n⟩
      · exact ⟨m * n, Rat.cast_mul m n⟩
    | complete o _ _ _ e u ihx iha =>
      obtain ⟨m, rfl⟩ := ihx
      obtain ⟨n, rfl⟩ := iha
      cases o
      · exact ⟨m - n, by rw [Reach.complete_split_eq e, Rat.cast_sub]⟩
      · exact ⟨m / n, by rw [(Reach.complete_polarize_eq e u).2, Rat.cast_div]⟩
    | opening m => simp [Move.settled] at m
  · rintro ⟨q, rfl⟩
    have hz : ∀ n : ℤ, Reach (ring K) Move.settled (n : K) := fun n =>
      (reach_complete_split.2 ⟨n, rfl⟩).mono (by simp [Move.settled, Set.insert_subset_iff])
    rw [Rat.cast_def, div_eq_mul_inv]
    exact (hz _).mul (by simp [Move.settled]) ((Reach.natCast (by simp [Move.settled]) _).inv (by simp [Move.settled]))

/-- **Without completing by `*` there are no fractions**, however many pairs are opened: everything reached is
integral, that is, a root of a whole-number polynomial starting with `1`. -/
theorem reach_integral (hM : Move.complete .polarize ∉ M) {x : K} (h : Reach (ring K) M x) : IsIntegral ℤ x := by
  induction h with
  | void => exact isIntegral_zero
  | unit => exact isIntegral_one
  | close o _ _ _ iha ihb => cases o; exacts [iha.add ihb, iha.mul ihb]
  | complete o m _ _ e _ ihx iha =>
    cases o
    · rw [Reach.complete_split_eq e]; exact ihx.sub iha
    · exact absurd m hM
  | @opening a b s p _ _ _ e ihs ihp =>
    obtain ⟨h₁, h₂⟩ := e
    change a + b = s at h₁
    change a * b = p at h₂
    let S := integralClosure ℤ K
    have : IsIntegral S a := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨s, ihs⟩ * Polynomial.X + Polynomial.C ⟨p, ihp⟩, ?_, ?_⟩
      · monicity!
      · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_C]
        change a ^ 2 - s * a + p = 0
        rw [← h₁, ← h₂]; ring
    exact isIntegral_trans a this

theorem half_not_reached [CharZero K] (hM : Move.complete .polarize ∉ M) : ¬ Reach (ring K) M (1 / 2 : K) := by
  intro h
  have hi := reach_integral hM h
  have e : (1 / 2 : K) = algebraMap ℚ K (1 / 2) := by simp
  rw [e, isIntegral_algebraMap_iff (algebraMap ℚ K).injective] at hi
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  have hn : (n : ℚ) = 1 / 2 := by simpa using hn
  have : (2 * n : ℤ) = 1 := by
    have : (2 * n : ℚ) = 1 := by rw [hn]; norm_num
    exact_mod_cast this
  omega

/-- **All three moves: what arithmetic and square roots give**, and no more. -/
theorem reach_all [CharZero K] {x : K} :
    Reach (ring K) Set.univ x ↔ ∀ L : Subfield K, (∀ y, y ^ 2 ∈ L → y ∈ L) → x ∈ L := by
  constructor
  · intro h L hL
    induction h with
    | void => exact L.zero_mem
    | unit => exact L.one_mem
    | close o _ _ _ iha ihb => cases o; exacts [L.add_mem iha ihb, L.mul_mem iha ihb]
    | complete o _ _ _ e u ihx iha =>
      cases o
      · rw [Reach.complete_split_eq e]; exact L.sub_mem ihx iha
      · rw [(Reach.complete_polarize_eq e u).2]; exact L.div_mem ihx iha
    | @opening a b s p _ _ _ e ihs ihp =>
      obtain ⟨h₁, h₂⟩ := e
      change a + b = s at h₁
      change a * b = p at h₂
      have h4 : (4 : K) ∈ L := by exact_mod_cast natCast_mem L 4
      have h2 : (2 : K) ∈ L := by exact_mod_cast natCast_mem L 2
      have hd : 2 * a - s ∈ L := hL _ (by
        rw [show (2 * a - s) ^ 2 = s ^ 2 - 4 * p by rw [← h₁, ← h₂]; ring]
        exact L.sub_mem (L.pow_mem ihs 2) (L.mul_mem h4 ihp))
      have := L.div_mem (L.add_mem hd ihs) h2
      rwa [show (2 * a - s + s) / 2 = a by ring] at this
  · intro h
    refine h
      { carrier := {x | Reach (ring K) Set.univ x}
        mul_mem' := fun a b => a.mul (Set.mem_univ _) b
        one_mem' := .one
        add_mem' := fun a b => a.add (Set.mem_univ _) b
        zero_mem' := .zero
        neg_mem' := fun a => a.neg (Set.mem_univ _)
        inv_mem' := fun _ a => a.inv (Set.mem_univ _) } fun y hy => ?_
    exact .sqrt (Set.mem_univ _) (Reach.neg (Set.mem_univ _) hy)

end Field

/-! ## Joined to the numbers built from graphs -/

/-- **Every fraction built from graphs is reached by closing and completing.** -/
theorem fraction_reached (x : Fraction) : Reach (ring Fraction) Move.settled x := by
  obtain ⟨q, rfl⟩ := rat_bijective.2 x
  exact reach_settled.2 ⟨q, rfl⟩

/-- No fraction built from graphs squares to `2`, but opening a pair with sum `0` and product `-2` would. -/
theorem fraction_no_sqrt_two (x : Fraction) : x ^ 2 ≠ 2 := by
  obtain ⟨q, rfl⟩ := rat_bijective.2 x
  intro h
  have h : q ^ 2 = 2 := by
    have : ((q ^ 2 : ℚ) : Fraction) = ((2 : ℚ) : Fraction) := by rw [Rat.cast_pow, Rat.cast_ofNat]; exact h
    exact Rat.cast_injective this
  have hs : IsSquare (2 : ℚ) := ⟨q, by rw [← h, pow_two]⟩
  rw [Rat.isSquare_iff] at hs
  have h2 : IsSquare (2 : ℤ) := hs.1
  obtain ⟨n, hn⟩ := h2
  have h₁ : n < 2 := by nlinarith
  have h₂ : -2 < n := by nlinarith
  interval_cases n <;> omega

/-- Among the real numbers, the square root of `2` is reached by opening. -/
theorem reach_sqrt_two : Reach (ring ℝ) Set.univ √2 := by
  refine .sqrt (Set.mem_univ _) (.neg (Set.mem_univ _) ?_)
  rw [Real.sq_sqrt (by norm_num)]
  exact_mod_cast Reach.natCast (K := ℝ) (Set.mem_univ _) 2

/-- In the complex numbers `i` needs only one opening: it is a side of the foundation. -/
theorem reach_I : Reach (ring ℂ) {.opening} Complex.I :=
  .opening (b := -Complex.I) rfl .void .unit
    ⟨add_neg_cancel _, by change Complex.I * -Complex.I = 1; simp⟩

end Distinctions
