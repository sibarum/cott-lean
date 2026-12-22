import Distinctions.Logs
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Logarithms that branch off the counting numbers

`Logs.lean` takes its base from outside. Here the base is itself a count of `+` from unit. The counting numbers are a
trunk, and each of them starts a branch of its own, on which the same rounds are run by `*`. One unit line then
gives everything: the base, the power and the exponent.

Two branches can hold the same numbers. This says exactly when, and that each number from two on belongs to one
first base.
-/

namespace Distinctions

open Wiring

/-- One unit line, branched. One side counts up the trunk to `n` and then runs a fraction by `*`. The other runs the
same fraction by `+`. -/
def grown (n a b q : ℕ) : Wiring .none (.both .line .line) :=
  (unit.seq branch).seq (((count n).seq (fraction .polarize a b q)).beside (fraction .split a b q))

/-- **Every logarithm to a counting base grows from one unit.** -/
theorem grown_iff_logRow (n : ℕ) (x l : ℝ) :
    LogRow n x l ↔ 0 < x ∧ ∃ a b q : ℕ, q ≠ 0 ∧ (grown n a b q).Allows (· * ·) PUnit.unit (x, l) := by
  have h : ∀ a b q, (grown n a b q).Allows (· * ·) PUnit.unit (x, l) ↔
      (fraction .polarize a b q).Allows (· * ·) (n : ℝ) x ∧ (fraction .split a b q).Allows (· * ·) 1 l := by
    intro a b q
    simp only [grown, Allows, count_allows, Prod.exists]
    constructor
    · rintro ⟨_, _, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, h₁⟩, h₂⟩
      rw [mul_one] at h₁
      exact ⟨h₁, h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨1, 1, ⟨1, rfl, rfl, rfl⟩, ⟨_, rfl, by rwa [mul_one]⟩, h₂⟩
  simp only [LogRow, h]

/-- On the branch of unit nothing grows: every row holds `1`. -/
theorem unit_branch {x l : ℝ} (h : LogRow (1 : ℕ) x l) : x = 1 := by
  obtain ⟨r, -, rfl⟩ := (logRow_iff_rpow (by norm_num) _ _).1 h
  simp

/-- **Changing the base multiplies the logarithm** by one fixed amount. -/
theorem logRow_change {g h x k l : ℝ} (hg : 0 < g) (hb : LogRow g h k) (hx : LogRow h x l) : LogRow g x (k * l) := by
  have hh := hb.1
  rw [logRow_iff_rpow hg] at *
  rw [logRow_iff_rpow hh] at hx
  obtain ⟨r, rfl, rfl⟩ := hb
  obtain ⟨s, rfl, rfl⟩ := hx
  exact ⟨r * s, by push_cast; rfl, by rw [Rat.cast_mul, Real.rpow_mul hg.le]⟩

/-! ## When two branches are one -/

/-- **One base has a row on another's branch exactly when both are whole powers of one number.** -/
theorem same_branch_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (∃ l, LogRow m n l) ↔ ∃ d i j : ℕ, m = d ^ i ∧ n = d ^ j := by
  constructor
  · rintro ⟨l, -, a, b, q, hq, h, -⟩
    rw [fraction_times] at h
    have h : n ^ q * m ^ b = m ^ a := by exact_mod_cast h
    have hba : b ≤ a := by
      refine (Nat.pow_le_pow_iff_right (show 1 < m by omega)).1 ?_
      rw [← h]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have h' : n ^ q = m ^ (a - b) := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < m ^ b by positivity)
      rw [h, ← pow_add, Nat.sub_add_cancel hba]
    obtain ⟨d, h₁, h₂⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hq) h'
    exact ⟨d, _, _, h₂, h₁⟩
  · rintro ⟨d, i, j, rfl, rfl⟩
    have hi : i ≠ 0 := by rintro rfl; simp at hm
    refine ⟨((j : ℝ) - (0 : ℕ)) / i, by positivity, j, 0, i, hi, ?_, (run_plus j 0 hi _).2 rfl⟩
    rw [fraction_times]
    push_cast
    ring

/-- A number that starts a branch: it is no power of a smaller one. -/
def First (d : ℕ) : Prop := 2 ≤ d ∧ ∀ e i : ℕ, d = e ^ i → i = 1

/-- **Every number from two on is a power of exactly one first base.** -/
theorem first_unique {n : ℕ} (hn : 2 ≤ n) : ∃! d, First d ∧ ∃ i, n = d ^ i := by
  have hex : ∀ n : ℕ, 2 ≤ n → ∃ d, First d ∧ ∃ i, n = d ^ i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hf : First n
      · exact ⟨n, hf, 1, (pow_one n).symm⟩
      · simp only [First, not_and, not_forall] at hf
        obtain ⟨e, i, he, hi⟩ := hf hn
        have hi0 : i ≠ 0 := by rintro rfl; simp at he; omega
        have he2 : 2 ≤ e := by
          by_contra hlt
          have : e = 0 ∨ e = 1 := by omega
          rcases this with rfl | rfl <;> simp [hi0] at he <;> omega
        have hlt : e < n := by
          rw [he]
          exact lt_self_pow₀ (by omega) (by omega)
        obtain ⟨d, hd, j, hj⟩ := ih e hlt he2
        exact ⟨d, hd, j * i, by rw [he, hj, pow_mul]⟩
  obtain ⟨d, hd, i, hi⟩ := hex n hn
  refine ⟨d, ⟨hd, i, hi⟩, ?_⟩
  rintro e ⟨he, j, hj⟩
  have hi0 : i ≠ 0 := by rintro rfl; simp at hi; omega
  obtain ⟨c, h₁, h₂⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hi0) (hi.symm.trans hj)
  have h₃ := hd.2 _ _ h₁
  have h₄ := he.2 _ _ h₂
  rw [h₃, pow_one] at h₁
  rw [h₄, pow_one] at h₂
  rw [h₁, h₂]

/-- **Different first bases never meet**: neither has a row on the other's branch. -/
theorem first_apart {d e : ℕ} (hd : First d) (he : First e) (hne : d ≠ e) : ¬ ∃ l, LogRow d e l := by
  rw [same_branch_iff hd.1 he.1]
  rintro ⟨c, i, j, h₁, h₂⟩
  have hi := hd.2 _ _ h₁
  have hj := he.2 _ _ h₂
  subst hi hj
  exact hne (h₁.trans h₂.symm)

/-- Every prime is a first base. -/
theorem prime_first {p : ℕ} (hp : p.Prime) : First p :=
  ⟨hp.two_le, fun _ _ h => (Nat.Prime.eq_one_of_pow (h ▸ hp))⟩

/-- **First bases are more than the primes.** Six starts a branch, though it is two times three. -/
theorem six_first : First 6 ∧ ¬ Nat.Prime 6 := by
  refine ⟨⟨by norm_num, fun e i h => ?_⟩, by decide⟩
  rcases i with _ | _ | i
  · simp at h
  · rfl
  · exfalso
    have he : e ∣ 6 := h ▸ dvd_pow_self e (by omega)
    have h2 : e ^ 2 ∣ 6 := h ▸ pow_dvd_pow e (by omega)
    have := Nat.le_of_dvd (by norm_num) he
    interval_cases e <;> revert h2 <;> first | decide | (intro _; simp at h)

end Distinctions
