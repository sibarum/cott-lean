import CliffordMachine.Fractions
import Distinctions.Reading
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The squared rule for a shared port, with everything it assumes in one place

`F u v` is how often the two ends of a shared port give the values `u` and `v`, when one end is asked "`u` or its opposite?" and the other "`v` or its
opposite?". A value is a pair `(p, q)` of fractions, read as `p/q`, and its opposite is `(−q, p)`. The table of a shared port reads `p s − q r`
(`Ports.equal`).

**Assumed:**

* `Odds`: a frequency belongs to the value and not to the size of the pair; it is not negative; exactly one answer occurs at each end; and it does not
  change when both ends are turned or mirrored alike, which leaves the table as it is up to size (`Ports.shared`).
* `ZeroNever`: where the table reads `0`, the two values never occur together.
* `Asks`: a question with three outcomes, put to one end and three more ports, has *some* frequencies. They send no message to the other end, and an
  outcome that comes to "the near value is `u`", once the certain relation on the other ports is used, leaves the far end as `u` does.

**Then** `F u v = (p s − q r)² / (2 (p² + q²) (r² + s²))` for every two values (`squared_rule`): the reading squared, as a share of the four squares
(`share_of_squares`).

Nothing else goes in. That the questions exist for every fraction is proved (`question`), with outcomes at the values `1/0`, `c` and `−c`. The squared rule
does meet all the assumptions (`squared_odds`, `squared_zero`, `squared_asks`), so they do not contradict each other. Neither of the last two can be left
out: equal frequencies break only `ZeroNever` (`zero_needed`), and a cube in place of the cosine breaks only `Asks` (`asks_needed`).
-/

namespace Distinctions.SquaredRule

open Matrix Real Kronecker Distinctions.Ports Distinctions.Reading CliffordMachine.Fractions

/-- A value, as a pair of fractions `(p, q)` read as `p/q`. -/
abbrev Val := Fin 2 → ℚ

/-- The other answer to "is it `u`?". -/
def opp (u : Val) : Val := ![-u 1, u 0]

/-- `p² + q²`. -/
def size (u : Val) : ℚ := u 0 ^ 2 + u 1 ^ 2

/-- What a shared port reads, `p s − q r`. -/
def reads (u v : Val) : ℚ := at' (equal ℚ) u v

/-- The step that keeps only the part along `u`, times `p² + q²`. -/
def keep (u : Val) : Matrix (Fin 2) (Fin 2) ℚ := !![u 0 ^ 2, u 0 * u 1; u 0 * u 1, u 1 ^ 2]

/-- One port, and three more beside it. -/
abbrev Steps := Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) ℚ

/-- A question with three outcomes about one port and three more, where a relation `P` on the three is certain. -/
structure Question where
  /-- The certain relation, as the step that keeps only where it holds. -/
  P : Matrix (Fin 8) (Fin 8) ℚ
  P_sq : P * P = P
  P_symm : Pᵀ = P
  P_ne : P ≠ 0
  /-- The three outcomes. -/
  O : Fin 3 → Steps
  O_sq : ∀ i, O i * O i = O i
  O_symm : ∀ i, (O i)ᵀ = O i
  /-- They are all there is. -/
  total : ∑ i, O i = 1
  /-- What each outcome says about the first port. -/
  u : Fin 3 → Val
  u_ne : ∀ i, u i ≠ 0
  /-- The number in front. No frequency is read from it. -/
  w : Fin 3 → ℚ
  w_ne : ∀ i, w i ≠ 0
  /-- Given the certain relation, outcome `i` is "the first port has the value `u i`". -/
  seen : ∀ i, (1 ⊗ₖ P) * O i * (1 ⊗ₖ P) = w i • (keep (u i) ⊗ₖ P)

/-! ## The assumptions -/

/-- **Frequencies that belong to the relation.** -/
structure Odds (F : Val → Val → ℝ) : Prop where
  /-- They belong to the value, not to the size of the pair. -/
  value_left : ∀ (k : ℚ) (u v : Val), k ≠ 0 → u ≠ 0 → v ≠ 0 → F (k • u) v = F u v
  value_right : ∀ (k : ℚ) (u v : Val), k ≠ 0 → u ≠ 0 → v ≠ 0 → F u (k • v) = F u v
  nonneg : ∀ u v, u ≠ 0 → v ≠ 0 → 0 ≤ F u v
  /-- Exactly one of the two answers occurs at each end. -/
  one : ∀ u v, u ≠ 0 → v ≠ 0 → F u v + F u (opp v) + F (opp u) v + F (opp u) (opp v) = 1
  /-- Turning or mirroring both ends alike changes nothing. -/
  alike : ∀ (S : Matrix (Fin 2) (Fin 2) ℚ) (z : ℚ) (u v : Val), z ≠ 0 → Sᵀ * S = z • 1 → u ≠ 0 → v ≠ 0 → F (S *ᵥ u) (S *ᵥ v) = F u v

/-- **A reading of `0` never occurs.** -/
def ZeroNever (F : Val → Val → ℝ) : Prop := ∀ u v, u ≠ 0 → v ≠ 0 → reads u v = 0 → F u v = 0

/-- **Three outcomes occur with some frequencies, and send no message.** `G i v` is how often outcome `i` occurs with the far value `v`. -/
def Asks (F : Val → Val → ℝ) : Prop := ∀ Q : Question, ∃ G : Fin 3 → Val → ℝ,
  (∀ i v, v ≠ 0 → 0 ≤ G i v) ∧
  -- the far end cannot tell whether this question was asked, or "is it `x`?"
  (∀ x v, x ≠ 0 → v ≠ 0 → ∑ i, G i v = F x v + F (opp x) v) ∧
  -- an outcome that says `u i` leaves the far end as the value `u i` does
  (∀ i, ∃ t : ℝ, ∀ v, v ≠ 0 → G i v = t * F (Q.u i) v)

/-! ## Values and angles -/

theorem reads_eq (u v : Val) : reads u v = u 0 * v 1 - u 1 * v 0 := by simp [reads, at', equal]; ring

theorem size_pos {u : Val} (h : u ≠ 0) : 0 < size u := by
  by_contra hc
  apply h
  have a : u 0 = 0 := by unfold size at hc; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have b : u 1 = 0 := by unfold size at hc; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  ext i; fin_cases i <;> simp [a, b]

theorem ne_of_size {u : Val} (h : size u ≠ 0) : u ≠ 0 := by rintro rfl; simp [size] at h

theorem size_opp (u : Val) : size (opp u) = size u := by simp [size, opp]; ring

theorem opp_ne {u : Val} (h : u ≠ 0) : opp u ≠ 0 := ne_of_size (by rw [size_opp]; exact (size_pos h).ne')

theorem opp_opp (u : Val) : opp (opp u) = (-1 : ℚ) • u := by ext i; fin_cases i <;> simp [opp]

/-- The value `u` belongs to the angle `x`. -/
def At (u : Val) (x : ℝ) : Prop :=
  u ≠ 0 ∧ (u 0 : ℝ) ^ 2 - (u 1 : ℝ) ^ 2 = cos x * size u ∧ 2 * (u 0 : ℝ) * u 1 = sin x * size u

theorem exists_at {x : ℝ} (h : Frac x) : ∃ u, At u x := by
  obtain ⟨c, s, hc, hs⟩ := h
  have one : c ^ 2 + s ^ 2 = 1 := by
    have := cos_sq_add_sin_sq x
    rw [hc, hs] at this; exact_mod_cast this
  have oneR : (c : ℝ) ^ 2 + (s : ℝ) ^ 2 = 1 := by exact_mod_cast one
  by_cases h1 : 1 + c = 0
  · have c1 : c = -1 := by linarith
    have s0 : s = 0 := by rw [c1] at one; nlinarith
    exact ⟨![0, 1], ne_of_size (by simp [size]), by simp [size, hc, c1], by simp [hs, s0]⟩
  · refine ⟨![1 + c, s], ne_of_size ?_, ?_, ?_⟩
    · have : 0 < (1 + c) ^ 2 := by positivity
      simp only [size, Matrix.cons_val_zero, Matrix.cons_val_one]; positivity
    · simp [size, hc]; linear_combination (-1 - (c : ℝ)) * oneR
    · simp [size, hs]; linear_combination -(s : ℝ) * oneR

theorem exists_angle {u : Val} (h : u ≠ 0) : ∃ x, At u x := by
  have hs := size_pos h
  have hsR : (0 : ℝ) < size u := by exact_mod_cast hs
  set z : ℂ := ⟨u 0, u 1⟩ with hz
  have n : ‖z‖ ^ 2 = size u := by rw [Complex.sq_norm, Complex.normSq_mk]; simp [size]; ring
  have a : ‖z‖ * cos (Complex.arg z) = u 0 := Complex.norm_mul_cos_arg z
  have b : ‖z‖ * sin (Complex.arg z) = u 1 := Complex.norm_mul_sin_arg z
  refine ⟨2 * Complex.arg z, h, ?_, ?_⟩
  · rw [cos_two_mul, ← n, ← a, ← b]; linear_combination -‖z‖ ^ 2 * sin_sq_add_cos_sq (Complex.arg z)
  · rw [sin_two_mul, ← n, ← a, ← b]; ring

theorem At.frac {u : Val} {x : ℝ} (h : At u x) : Frac x := by
  obtain ⟨h0, a, b⟩ := h
  have hs : (size u : ℝ) ≠ 0 := by exact_mod_cast (size_pos h0).ne'
  exact ⟨(u 0 ^ 2 - u 1 ^ 2) / size u, 2 * u 0 * u 1 / size u, by push_cast; rw [a]; field_simp, by push_cast; rw [b]; field_simp⟩

/-- Two pairs at one angle are one value. -/
theorem At.unique {u v : Val} {x : ℝ} (hu : At u x) (hv : At v x) : ∃ k : ℚ, k ≠ 0 ∧ v = k • u := by
  obtain ⟨u0, a, b⟩ := hu
  obtain ⟨v0, c, d⟩ := hv
  have key : ((u 0 * v 1 - u 1 * v 0 : ℚ) : ℝ) ^ 2 = 0 := by
    have hu' : (size u : ℝ) = (u 0 : ℝ) ^ 2 + (u 1 : ℝ) ^ 2 := by simp [size]
    have hv' : (size v : ℝ) = (v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2 := by simp [size]
    have e : ((u 0 : ℝ) ^ 2 - (u 1 : ℝ) ^ 2) * ((v 0 : ℝ) ^ 2 - (v 1 : ℝ) ^ 2) + (2 * (u 0 : ℝ) * u 1) * (2 * (v 0 : ℝ) * v 1) =
        ((u 0 : ℝ) ^ 2 + (u 1 : ℝ) ^ 2) * ((v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2) := by
      rw [a, b, c, d, ← hu', ← hv']; linear_combination (size u : ℝ) * size v * cos_sq_add_sin_sq x
    push_cast; linear_combination -e / 2
  have z : u 0 * v 1 - u 1 * v 0 = 0 := by exact_mod_cast pow_eq_zero_iff (two_ne_zero) |>.1 key
  have hs := size_pos u0
  have ht := size_pos v0
  refine ⟨(u 0 * v 0 + u 1 * v 1) / size u, ?_, ?_⟩
  · intro h
    have h := (div_eq_zero_iff.1 h).resolve_right hs.ne'
    have : size u * size v = 0 := by
      simp only [size]; linear_combination (u 0 * v 0 + u 1 * v 1) * h + (u 0 * v 1 - u 1 * v 0) * z
    exact (mul_pos hs ht).ne' this
  · ext i; fin_cases i <;> simp <;> field_simp <;> simp only [size]
    · linear_combination -u 1 * z
    · linear_combination u 0 * z

theorem At.opp {u : Val} {x : ℝ} (h : At u x) : At (opp u) (x + π) := by
  obtain ⟨h0, a, b⟩ := h
  refine ⟨opp_ne h0, ?_, ?_⟩
  · rw [size_opp, cos_add_pi]; simp [SquaredRule.opp]; linear_combination -a
  · rw [size_opp, sin_add_pi]; simp [SquaredRule.opp]; linear_combination b

theorem at_zero : At ![1, 0] 0 := ⟨ne_of_size (by simp [size]), by simp [size], by simp⟩

/-! ## The questions exist -/

/-- The five perpendicular distinctions on three ports, as fractions. -/
def d (i : Fin 5) : Matrix (Fin 8) (Fin 8) ℚ := (Int.castRingHom ℚ).mapMatrix (five i)

theorem d_mul (i j : Fin 5) : d i * d j = if i = j then 1 else -(d j * d i) := by
  simp only [d, ← map_mul]
  rw [five_perpendicular i j]
  split_ifs
  · rw [map_one]
  · rw [map_neg]

theorem five_symm : ∀ i, (five i)ᵀ = five i := by decide +kernel

theorem d_symm (i : Fin 5) : (d i)ᵀ = d i := by
  ext a b
  have e := congrFun (congrFun (five_symm i) a) b
  simp [d, Matrix.transpose_apply] at e ⊢
  rw [e]

/-- For a fraction `c` below `1`, a step of size `1 − c²` perpendicular to the first. -/
theorem beside {c : ℚ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : ∃ S : Matrix (Fin 8) (Fin 8) ℚ,
    S * S = (1 - c ^ 2) • 1 ∧ S * d 0 = -(d 0 * S) ∧ Sᵀ = S := by
  obtain ⟨p, q, r, s, h⟩ := four_fractions h0 h1
  have m := mixture (K := ℚ) (g := d 0) (h := d 1) (k := d 2) (l := d 3) (m := d 4)
    (by simp [d_mul]) (by simp [d_mul]) (by simp [d_mul]) (by simp [d_mul])
    (by rw [d_mul 2 1]; simp) (by rw [d_mul 3 1]; simp) (by rw [d_mul 4 1]; simp) (by rw [d_mul 3 2]; simp)
    (by rw [d_mul 4 2]; simp) (by rw [d_mul 4 3]; simp) (by rw [d_mul 1 0]; simp) (by rw [d_mul 2 0]; simp)
    (by rw [d_mul 3 0]; simp) (by rw [d_mul 4 0]; simp) p q r s
  exact ⟨_, by rw [m.1, h], m.2, by simp [Matrix.transpose_add, Matrix.transpose_smul, d_symm]⟩

section
variable {A : Type*} [Ring A] [Algebra ℚ A] {M W : A}

/-- One outcome from a first answer `−1`, and two from a first answer `1` and a second question. -/
def outcome (M W : A) : Fin 3 → A := ![(1 / 2 : ℚ) • (1 - M), (1 / 4 : ℚ) • ((1 + M) * (1 + W)), (1 / 4 : ℚ) • ((1 + M) * (1 - W))]

theorem outcome_sq (hM : M * M = 1) (hW : W * W = 1) (h : M * W = W * M) (i : Fin 3) : outcome M W i * outcome M W i = outcome M W i := by
  have a : ∀ x, M * (M * x) = x := fun x => by rw [← mul_assoc, hM, one_mul]
  have b : ∀ x, W * (M * x) = M * (W * x) := fun x => by rw [← mul_assoc, ← h, mul_assoc]
  fin_cases i <;> simp only [outcome, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc,
    mul_smul_comm, mul_one, one_mul, mul_assoc, hM, hW, ← h, a, b] <;> module

theorem outcome_total (M W : A) : ∑ i, outcome M W i = 1 := by
  simp only [Fin.sum_univ_three, outcome, Matrix.cons_val, mul_add, add_mul, mul_sub, mul_one, one_mul]
  module
end

/-- Exchanging the two ends of a step on both parts at once. -/
theorem both_symm (x : Matrix (Fin 2) (Fin 2) ℚ) (y : Matrix (Fin 8) (Fin 8) ℚ) : (x ⊗ₖ y)ᵀ = xᵀ ⊗ₖ yᵀ := by
  ext i j; simp [Matrix.kroneckerMap_apply]

/-- **For every fraction `c` from `0` up to `1` there is a question whose outcomes say `1/0`, `c` and `−c`.** -/
theorem question {c : ℚ} (h0 : 0 ≤ c) (h1 : c < 1) : ∃ Q : Question, Q.u = ![![1, 0], ![c, 1], ![c, -1]] := by
  obtain ⟨S, SS, Sg, St⟩ := beside h0 h1.le
  have gg : d 0 * d 0 = 1 := by simp [d_mul]
  set g := d 0 with hg
  let a : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1]
  let b : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]
  have aa : a * a = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [a, Matrix.mul_apply, Fin.sum_univ_two]
  have bb : b * b = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [b, Matrix.mul_apply, Fin.sum_univ_two]
  have ba : b * a = -(a * b) := by ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, Matrix.mul_apply, Fin.sum_univ_two]
  have at' : aᵀ = a := by ext i j; fin_cases i <;> fin_cases j <;> simp [a]
  have bt : bᵀ = b := by ext i j; fin_cases i <;> fin_cases j <;> simp [b]
  have gt : gᵀ = g := d_symm 0
  have neg_l : ∀ (x : Matrix (Fin 2) (Fin 2) ℚ) (y : Matrix (Fin 8) (Fin 8) ℚ), (-x) ⊗ₖ y = -(x ⊗ₖ y) := fun x y => by
    ext i j; simp [Matrix.kroneckerMap_apply]
  have neg_r : ∀ (x : Matrix (Fin 2) (Fin 2) ℚ) (y : Matrix (Fin 8) (Fin 8) ℚ), x ⊗ₖ (-y) = -(x ⊗ₖ y) := fun x y => by
    ext i j; simp [Matrix.kroneckerMap_apply]
  have H : Beside (K := ℚ) c (a ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℚ)) (b ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℚ))
      ((1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ g) ((1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ S) := by
    constructor <;> simp only [← Matrix.mul_kronecker_mul, mul_one, one_mul, aa, bb, gg, SS, ba, Sg, neg_l, neg_r, Matrix.kronecker_smul,
      Matrix.one_kronecker_one]
  let P : Matrix (Fin 8) (Fin 8) ℚ := (1 / 2 : ℚ) • (1 + (c • g + S))
  have CC : (c • g + S) * (c • g + S) = 1 := by
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, gg, SS, Sg]; module
  have PP : (1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ P =
      (1 / 2 : ℚ) • (1 + (c • ((1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ g) + (1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ S)) := by
    simp only [P, Matrix.kronecker_smul, Matrix.kronecker_add, Matrix.one_kronecker_one]
  have keeps : ∀ (u : Val), keep u ⊗ₖ P = ((size u / 2) • (1 : Steps) + ((u 0 ^ 2 - u 1 ^ 2) / 2) • (a ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℚ)) +
      (u 0 * u 1) • (b ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℚ))) * ((1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ P) := by
    intro u
    have e : keep u = (size u / 2) • (1 : Matrix (Fin 2) (Fin 2) ℚ) + ((u 0 ^ 2 - u 1 ^ 2) / 2) • a + (u 0 * u 1) • b := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [keep, a, b, size] <;> ring
    simp only [add_mul, smul_mul_assoc, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
    rw [e]; simp only [Matrix.add_kronecker, Matrix.smul_kronecker]
  have f1 := seen_first H
  have f2 := seen_second H
  have f3 := seen_both H
  have g2 := given_sq H
  have m1 := first_sq H
  have m2 := first_second H
  have w1 : ((b ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℚ)) * ((1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ g)) *
      ((b ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℚ)) * ((1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ g)) = 1 := by
    simp only [← Matrix.mul_kronecker_mul, mul_one, one_mul, bb, gg, Matrix.one_kronecker_one]
  have t1 : (c • ((1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ g) - (a ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℚ)) * ((1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ S))ᵀ =
      c • ((1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ g) - (a ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℚ)) * ((1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ S) := by
    simp only [← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.transpose_sub, Matrix.transpose_smul, both_symm, at', gt, St,
      Matrix.transpose_one]
  have t2 : ((b ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℚ)) * ((1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ g))ᵀ =
      (b ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℚ)) * ((1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ g) := by
    simp only [← Matrix.mul_kronecker_mul, mul_one, one_mul, both_symm, bt, gt]
  have P_sq : P * P = P := by
    simp only [P]
    generalize c • g + S = C at CC
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one, one_mul, CC]; module
  have P_symm : Pᵀ = P := by simp only [P, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, gt, St]
  have P_ne : P ≠ 0 := by
    intro h
    have e : c • g + S = -1 := by
      have : (1 : Matrix (Fin 8) (Fin 8) ℚ) + (c • g + S) = 0 := (smul_eq_zero.1 h).resolve_left (by norm_num)
      exact eq_neg_of_add_eq_zero_right this
    have e2 : g * (c • g + S) * g = -1 := by rw [e]; simp [gg]
    have e3 : g * (c • g + S) * g = c • g - S := by
      have : g * S * g = -S := by rw [mul_assoc, Sg, mul_neg, ← mul_assoc, gg, one_mul]
      rw [mul_add, add_mul, this, mul_smul_comm, gg, smul_mul_assoc, one_mul, sub_eq_add_neg]
    have e4 : c • g = -1 := by
      have : (2 : ℚ) • (c • g) = (2 : ℚ) • (-1) := by
        calc (2 : ℚ) • (c • g) = (c • g + S) + (c • g - S) := by module
          _ = (2 : ℚ) • (-1) := by rw [← e3, e2, e]; module
      exact smul_right_injective _ (by norm_num : (2 : ℚ) ≠ 0) this
    have e5 : (c * c) • (1 : Matrix (Fin 8) (Fin 8) ℚ) = 1 := by
      rw [← gg, ← smul_smul, ← smul_mul_assoc c, ← mul_smul_comm, e4, gg]; simp
    have := congrFun (congrFun e5 0) 0
    simp at this
    nlinarith
  generalize hMM : c • ((1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ g) - (a ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℚ)) * ((1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ S) = M at *
  generalize hWW : (b ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℚ)) * ((1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ g) = W at *
  generalize hCC : c • ((1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ g) + (1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ S = C at *
  have f0 : (1 + C) * (1 + C) = (2 : ℚ) • (1 + C) := by
    simp only [mul_add, add_mul, mul_one, one_mul, g2]; module
  refine ⟨{ P := P, P_sq := P_sq, P_symm := P_symm, P_ne := P_ne, O := outcome M W, O_sq := outcome_sq m1 w1 m2, O_symm := ?_,
            total := outcome_total M W, u := ![![1, 0], ![c, 1], ![c, -1]], u_ne := ?_, w := ![1 - c ^ 2, 1 / 2, 1 / 2], w_ne := ?_, seen := ?_ }, rfl⟩
  · intro i
    fin_cases i <;> simp only [outcome, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one, t1, t2] <;> congr 1 <;>
      simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, m2] <;> abel
  · intro i; fin_cases i <;> exact ne_of_size (by simp [size] <;> positivity)
  · intro i; fin_cases i
    · have : 0 < 1 - c ^ 2 := by nlinarith
      simpa using this.ne'
    · simp
    · simp
  · intro i
    rw [keeps, PP]
    fin_cases i <;>
      simp only [outcome, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, size, smul_mul_assoc, mul_smul_comm, smul_smul]
    · rw [show (1 + C) * (1 - M) * (1 + C) = (1 + C) * (1 + C) - (1 + C) * M * (1 + C) by noncomm_ring, f1, f0]
      simp only [add_mul, sub_mul, smul_mul_assoc, one_mul]; module
    · rw [show (1 + C) * ((1 + M) * (1 + W)) * (1 + C) = (1 + C) * (1 + C) + (1 + C) * M * (1 + C) + (1 + C) * W * (1 + C) + (1 + C) * (M * W) * (1 + C) by
        noncomm_ring, f1, f0, f2, f3]
      simp only [add_mul, sub_mul, smul_mul_assoc, one_mul]; module
    · rw [show (1 + C) * ((1 + M) * (1 - W)) * (1 + C) = (1 + C) * (1 + C) + (1 + C) * M * (1 + C) - (1 + C) * W * (1 + C) - (1 + C) * (M * W) * (1 + C) by
        noncomm_ring, f1, f0, f2, f3]
      simp only [add_mul, sub_mul, smul_mul_assoc, one_mul]; module

/-! ## The rule -/

section
variable {F : Val → Val → ℝ} (O : Odds F)
include O

theorem quarter (u v : Val) (hu : u ≠ 0) (hv : v ≠ 0) : F (opp u) (opp v) = F u v := by
  have := O.alike !![0, -1; 1, 0] 1 u v one_ne_zero
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]) hu hv
  have e : ∀ x : Val, !![0, -1; 1, 0] *ᵥ x = opp x := fun x => by
    ext i; fin_cases i <;> simp [opp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rwa [e, e] at this

/-- Whatever one end is asked, each answer at the other occurs half the time. -/
theorem half (u v : Val) (hu : u ≠ 0) (hv : v ≠ 0) : F u v + F u (opp v) = 1 / 2 ∧ F u v + F (opp u) v = 1 / 2 := by
  have a := quarter O u v hu hv
  have b := quarter O u (opp v) hu (opp_ne hv)
  rw [opp_opp, O.value_right _ _ _ (by norm_num) (opp_ne hu) hv] at b
  have c := O.one u v hu hv
  constructor <;> linarith

open Classical in
/-- The correlation at an angle, with one end's answers exchanged. -/
noncomputable def corr (F : Val → Val → ℝ) (x : ℝ) : ℝ := if h : Frac x then 1 - 4 * F ![1, 0] (exists_at h).choose else 0

theorem corr_at {v : Val} {x : ℝ} (h : At v x) : corr F x = 1 - 4 * F ![1, 0] v := by
  rw [corr, dif_pos h.frac]
  obtain ⟨k, hk, e⟩ := h.unique (exists_at h.frac).choose_spec
  rw [e, O.value_right _ _ _ hk at_zero.1 h.1]

/-- **Only the angle between the two matters.** -/
theorem between {u v : Val} {x y : ℝ} (hu : At u x) (hv : At v y) : F u v = (1 - corr F (y - x)) / 4 := by
  have hs := size_pos hu.1
  have ht := size_pos hv.1
  have e := O.alike !![u 0, u 1; -u 1, u 0] (size u) u v hs.ne'
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, size] <;> ring) hu.1 hv.1
  have e1 : !![u 0, u 1; -u 1, u 0] *ᵥ u = size u • ![1, 0] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, size] <;> ring
  have e2 : !![u 0, u 1; -u 1, u 0] *ᵥ v = ![u 0 * v 0 + u 1 * v 1, u 0 * v 1 - u 1 * v 0] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have sz : size ![u 0 * v 0 + u 1 * v 1, u 0 * v 1 - u 1 * v 0] = size u * size v := by simp [size]; ring
  have w0 : (![u 0 * v 0 + u 1 * v 1, u 0 * v 1 - u 1 * v 0] : Val) ≠ 0 := ne_of_size (by rw [sz]; positivity)
  have w : At ![u 0 * v 0 + u 1 * v 1, u 0 * v 1 - u 1 * v 0] (y - x) := by
    obtain ⟨-, a, b⟩ := hu
    obtain ⟨-, c, d⟩ := hv
    refine ⟨w0, ?_, ?_⟩
    · rw [sz, cos_sub]; push_cast
      calc _ = ((v 0 : ℝ) ^ 2 - (v 1 : ℝ) ^ 2) * ((u 0 : ℝ) ^ 2 - (u 1 : ℝ) ^ 2) + (2 * (v 0 : ℝ) * v 1) * (2 * (u 0 : ℝ) * u 1) := by ring
        _ = _ := by rw [a, b, c, d]; ring
    · rw [sz, sin_sub]; push_cast
      calc _ = (2 * (v 0 : ℝ) * v 1) * ((u 0 : ℝ) ^ 2 - (u 1 : ℝ) ^ 2) - ((v 0 : ℝ) ^ 2 - (v 1 : ℝ) ^ 2) * (2 * (u 0 : ℝ) * u 1) := by ring
        _ = _ := by rw [a, b, c, d]; ring
  rw [e1, e2, O.value_left _ _ _ hs.ne' at_zero.1 w0] at e
  rw [corr_at O w, ← e]; ring

theorem corr_congr {x y : ℝ} (hc : cos x = cos y) (hs : sin x = sin y) : corr F x = corr F y := by
  by_cases h : Frac x
  · obtain ⟨v, hv⟩ := exists_at h
    rw [corr_at O hv, corr_at O (x := y) ⟨hv.1, by rw [← hc]; exact hv.2.1, by rw [← hs]; exact hv.2.2⟩]
  · have h' : ¬ Frac y := fun ⟨a, b, ha, hb⟩ => h ⟨a, b, by rw [hc, ha], by rw [hs, hb]⟩
    rw [corr, corr, dif_neg h, dif_neg h']

theorem corr_even (x : ℝ) : corr F (-x) = corr F x := by
  by_cases h : Frac x
  · obtain ⟨v, hv⟩ := exists_at h
    have m : At ![v 0, -v 1] (-x) := by
      have sz : size ![v 0, -v 1] = size v := by simp [size]
      refine ⟨ne_of_size (by rw [sz]; exact (size_pos hv.1).ne'), ?_, ?_⟩
      · rw [sz, cos_neg, ← hv.2.1]; simp
      · rw [sz, sin_neg]; simp; linear_combination hv.2.2
    have e := O.alike !![1, 0; 0, -1] 1 ![1, 0] v one_ne_zero
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]) at_zero.1 hv.1
    have e1 : !![1, 0; 0, -1] *ᵥ (![1, 0] : Val) = ![1, 0] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have e2 : !![1, 0; 0, -1] *ᵥ v = ![v 0, -v 1] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [e1, e2] at e
    rw [corr_at O hv, corr_at O m, e]
  · have h' : ¬ Frac (-x) := fun h' => h (by simpa using h'.neg)
    rw [corr, corr, dif_neg h, dif_neg h']

theorem corr_bound (x : ℝ) : |corr F x| ≤ 1 := by
  by_cases h : Frac x
  · obtain ⟨v, hv⟩ := exists_at h
    have a := O.nonneg _ v at_zero.1 hv.1
    have b := O.nonneg _ _ at_zero.1 (opp_ne hv.1)
    have c := (half O _ v at_zero.1 hv.1).1
    rw [corr_at O hv, abs_le]; constructor <;> linarith
  · rw [corr, dif_neg h]; simp

/-- **A question with three outcomes keeps the far list even**, with the frequencies it has. -/
theorem keeps_even (H : Asks F) {c : ℚ} {φ : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (hc : cos φ = -(1 - c ^ 2) / (1 + c ^ 2))
    (hs : sin φ = 2 * c / (1 + c ^ 2)) : KeepsEven (corr F) φ := by
  rcases h1.eq_or_lt with rfl | h1
  · have hc : cos φ = 0 := by rw [hc]; norm_num
    have hs : sin φ = 1 := by rw [hs]; norm_num
    refine ⟨0, 1 / 2, 1 / 2, le_rfl, by norm_num, by norm_num, by norm_num, fun β hβ => ?_⟩
    have fr : Frac (β - φ) := by
      obtain ⟨x, y, hx, hy⟩ := hβ
      exact ⟨y, -x, by rw [cos_sub, hc, hs, hy]; ring, by rw [sin_sub, hc, hs, hx]; push_cast; ring⟩
    obtain ⟨v, hv⟩ := exists_at fr
    have e : corr F (β + φ) = corr F (β - φ + π) := corr_congr O (by rw [cos_add_pi, cos_add, cos_sub, hc]; ring) (by rw [sin_add_pi, sin_add, sin_sub, hc]; ring)
    have := (half O _ v at_zero.1 hv.1).1
    rw [e, corr_at O hv, corr_at O hv.opp]; linarith
  · obtain ⟨Q, hQ⟩ := question h0 h1
    obtain ⟨G, G0, Gm, Gt⟩ := H Q
    choose t ht using Gt
    have hd : (0 : ℝ) < 1 + (c : ℝ) ^ 2 := by positivity
    have a1 : At ![1, 0] 0 := at_zero
    have a2 : At ![c, 1] φ := ⟨ne_of_size (by simp [size]; positivity), by rw [hc]; simp [size]; field_simp; ring, by rw [hs]; simp [size]; field_simp; ring⟩
    have a3 : At ![c, -1] (-φ) := ⟨ne_of_size (by simp [size]; positivity), by rw [cos_neg, hc]; simp [size]; field_simp; ring,
      by rw [sin_neg, hs]; simp [size]; field_simp; ring⟩
    have q0 : Q.u 0 = ![1, 0] := by rw [hQ]; rfl
    have q1 : Q.u 1 = ![c, 1] := by rw [hQ]; rfl
    have q2 : Q.u 2 = ![c, -1] := by rw [hQ]; rfl
    have tn : ∀ i, 0 ≤ t i := by
      intro i
      have x := G0 i _ at_zero.1
      have y := G0 i _ (opp_ne at_zero.1)
      rw [ht i _ at_zero.1] at x
      rw [ht i _ (opp_ne at_zero.1)] at y
      have := (half O (Q.u i) _ (Q.u_ne i) at_zero.1).1
      nlinarith
    have sum : ∀ v, v ≠ 0 → t 0 * F ![1, 0] v + t 1 * F ![c, 1] v + t 2 * F ![c, -1] v = 1 / 2 := by
      intro v hv
      have := Gm _ v at_zero.1 hv
      rw [(half O _ v at_zero.1 hv).2, Fin.sum_univ_three, ht 0 v hv, ht 1 v hv, ht 2 v hv, q0, q1, q2] at this
      exact this
    refine ⟨t 0 / 2, t 1 / 2, t 2 / 2, by linarith [tn 0], by linarith [tn 1], by linarith [tn 2], ?_, fun β hβ => ?_⟩
    · have x := sum _ at_zero.1
      have y := sum _ (opp_ne at_zero.1)
      have h1 := (half O _ _ a1.1 at_zero.1).1
      have h2 := (half O _ _ a2.1 at_zero.1).1
      have h3 := (half O _ _ a3.1 at_zero.1).1
      linear_combination x + y - t 0 * h1 - t 1 * h2 - t 2 * h3
    · obtain ⟨v, hv⟩ := exists_at hβ
      have x := sum v hv.1
      have y := sum _ (opp_ne hv.1)
      have h1 := (half O _ v a1.1 hv.1).1
      have h2 := (half O _ v a2.1 hv.1).1
      have h3 := (half O _ v a3.1 hv.1).1
      have b1 := between O a1 hv
      have b2 := between O a2 hv
      have b3 := between O a3 hv
      rw [sub_zero] at b1
      rw [sub_neg_eq_add] at b3
      have tot : t 0 + t 1 + t 2 = 2 := by linear_combination 2 * x + 2 * y - 2 * t 0 * h1 - 2 * t 1 * h2 - 2 * t 2 * h3
      linear_combination tot / 2 - 2 * x + 2 * t 0 * b1 + 2 * t 1 * b2 + 2 * t 2 * b3

/-- **The squared rule for a shared port.** With the assumptions `Odds`, `ZeroNever` and `Asks`, two values occur together as often as the square of what the
port reads for them, over twice the two sizes. -/
theorem squared_rule (Z : ZeroNever F) (H : Asks F) (u v : Val) (hu : u ≠ 0) (hv : v ≠ 0) :
    F u v = (reads u v : ℝ) ^ 2 / (2 * size u * size v) := by
  obtain ⟨x, hx⟩ := exists_angle hu
  obtain ⟨y, hy⟩ := exists_angle hv
  have fr : Frac (y - x) := by
    obtain ⟨a, b, ha, hb⟩ := hx.frac
    obtain ⟨c, d, hc, hd⟩ := hy.frac
    exact ⟨c * a + d * b, d * a - c * b, by rw [cos_sub, ha, hb, hc, hd]; push_cast; ring, by rw [sin_sub, ha, hb, hc, hd]; push_cast; ring⟩
  have zero : corr F 0 = 1 := by rw [corr_at O at_zero, Z _ _ at_zero.1 at_zero.1 (by simp [reads_eq])]; ring
  have rule := fractions_enough (E := corr F) (corr_even O)
    (fun x => corr_congr O (by rw [cos_add_two_pi]) (by rw [sin_add_two_pi])) zero (corr_bound O)
    (fun c φ h0 h1 hc hs => keeps_even O H h0 h1 hc hs) fr
  rw [between O hx hy, rule, cos_sub, reads_eq]
  have su : (0 : ℝ) < size u := by exact_mod_cast size_pos hu
  have sv : (0 : ℝ) < size v := by exact_mod_cast size_pos hv
  obtain ⟨-, a, b⟩ := hx
  obtain ⟨-, c, d⟩ := hy
  have hu' : (size u : ℝ) = (u 0 : ℝ) ^ 2 + (u 1 : ℝ) ^ 2 := by simp [size]
  have hv' : (size v : ℝ) = (v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2 := by simp [size]
  rw [eq_div_iff (by positivity)]
  have key : (size u : ℝ) * size v * (cos y * cos x + sin y * sin x) =
      ((v 0 : ℝ) ^ 2 - (v 1 : ℝ) ^ 2) * ((u 0 : ℝ) ^ 2 - (u 1 : ℝ) ^ 2) + (2 * (v 0 : ℝ) * v 1) * (2 * (u 0 : ℝ) * u 1) := by rw [a, b, c, d]; ring
  push_cast
  linear_combination -key / 2 + ((size v : ℝ) * hu' + ((u 0 : ℝ) ^ 2 + (u 1 : ℝ) ^ 2) * hv') / 2
end

/-- **The square of the reading, as a share of the four squares.** -/
theorem share_of_squares {F : Val → Val → ℝ} (O : Odds F) (Z : ZeroNever F) (H : Asks F) (u v : Val) (hu : u ≠ 0) (hv : v ≠ 0) :
    F u v = (reads u v : ℝ) ^ 2 /
      ((reads u v : ℝ) ^ 2 + (reads u (opp v) : ℝ) ^ 2 + (reads (opp u) v : ℝ) ^ 2 + (reads (opp u) (opp v) : ℝ) ^ 2) := by
  rw [squared_rule O Z H u v hu hv]
  congr 1
  simp [reads_eq, opp, size]; ring

/-! ## The assumptions do not contradict each other, and which are needed -/

/-- The squared rule. -/
noncomputable def squared (u v : Val) : ℝ := (reads u v : ℝ) ^ 2 / (2 * size u * size v)

/-- `1 − 4 F`, the cosine of the angle between two values, as a fraction. -/
def level (u v : Val) : ℚ := 1 - 2 * reads u v ^ 2 / (size u * size v)

theorem level_left (k : ℚ) (u v : Val) (hk : k ≠ 0) : level (k • u) v = level u v := by
  simp only [level, reads_eq, size, Pi.smul_apply, smul_eq_mul]
  rw [show 2 * (k * u 0 * v 1 - k * u 1 * v 0) ^ 2 = k ^ 2 * (2 * (u 0 * v 1 - u 1 * v 0) ^ 2) by ring,
    show ((k * u 0) ^ 2 + (k * u 1) ^ 2) * (v 0 ^ 2 + v 1 ^ 2) = k ^ 2 * ((u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hk)]

theorem level_right (k : ℚ) (u v : Val) (hk : k ≠ 0) : level u (k • v) = level u v := by
  simp only [level, reads_eq, size, Pi.smul_apply, smul_eq_mul]
  rw [show 2 * (u 0 * (k * v 1) - u 1 * (k * v 0)) ^ 2 = k ^ 2 * (2 * (u 0 * v 1 - u 1 * v 0) ^ 2) by ring,
    show (u 0 ^ 2 + u 1 ^ 2) * ((k * v 0) ^ 2 + (k * v 1) ^ 2) = k ^ 2 * ((u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hk)]

theorem level_opp (u v : Val) (hu : u ≠ 0) (hv : v ≠ 0) : level u (opp v) = -level u v ∧ level (opp u) v = -level u v := by
  have a := (size_pos hu).ne'
  have b := (size_pos hv).ne'
  simp only [level, reads_eq, size_opp]
  constructor <;> field_simp <;> simp [opp, size] <;> ring

theorem level_bound (u v : Val) (hu : u ≠ 0) (hv : v ≠ 0) : -1 ≤ level u v ∧ level u v ≤ 1 := by
  have a := size_pos hu
  have b := size_pos hv
  have up : ∀ w, w ≠ 0 → level u w ≤ 1 := fun w hw => by
    have := size_pos hw
    have : 0 ≤ 2 * reads u w ^ 2 / (size u * size w) := by positivity
    unfold level; linarith
  exact ⟨by have := up _ (opp_ne hv); rw [(level_opp u v hu hv).1] at this; linarith, up v hv⟩

theorem level_alike (S : Matrix (Fin 2) (Fin 2) ℚ) (z : ℚ) (u v : Val) (hz : z ≠ 0) (h : Sᵀ * S = z • 1) :
    level (S *ᵥ u) (S *ᵥ v) = level u v := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
  have sz : ∀ x, size (S *ᵥ x) = z * size x := fun x => by
    simp [size, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination x 0 ^ 2 * h00 + 2 * x 0 * x 1 * h01 + x 1 ^ 2 * h11
  have dt : (S 0 0 * S 1 1 - S 0 1 * S 1 0) ^ 2 = z ^ 2 := by
    linear_combination (S 0 1 * S 0 1 + S 1 1 * S 1 1) * h00 + z * h11 - (S 0 0 * S 0 1 + S 1 0 * S 1 1) * h01
  have rd : reads (S *ᵥ u) (S *ᵥ v) ^ 2 = z ^ 2 * reads u v ^ 2 := by
    rw [← dt]; simp [reads_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  unfold level
  rw [sz, sz, rd, show 2 * (z ^ 2 * reads u v ^ 2) = z ^ 2 * (2 * reads u v ^ 2) by ring,
    show z * size u * (z * size v) = z ^ 2 * (size u * size v) by ring, mul_div_mul_left _ _ (pow_ne_zero 2 hz)]

/-- Any odd function of the level, between `−1` and `1`, gives such frequencies. -/
theorem odds_of_level (f : ℝ → ℝ) (odd : ∀ x, f (-x) = -f x) (le : ∀ x, -1 ≤ x → x ≤ 1 → f x ≤ 1) :
    Odds (fun u v => (1 - f (level u v)) / 4) where
  value_left k u v hk _ _ := by simp only [level_left k u v hk]
  value_right k u v hk _ _ := by simp only [level_right k u v hk]
  nonneg u v hu hv := by
    have b := level_bound u v hu hv
    have := le (level u v) (by exact_mod_cast b.1) (by exact_mod_cast b.2)
    linarith
  one u v hu hv := by
    simp only [(level_opp u v hu hv).1, (level_opp u v hu hv).2, (level_opp (opp u) v (opp_ne hu) hv).1]
    push_cast; simp only [odd]; ring
  alike S z u v hz h _ _ := by simp only [level_alike S z u v hz h]

theorem squared_level (u v : Val) (hu : u ≠ 0) (hv : v ≠ 0) : squared u v = (1 - (level u v : ℝ)) / 4 := by
  have a : (size u : ℝ) ≠ 0 := by exact_mod_cast (size_pos hu).ne'
  have b : (size v : ℝ) ≠ 0 := by exact_mod_cast (size_pos hv).ne'
  simp only [squared, level]; push_cast; field_simp; ring

theorem squared_odds : Odds squared := by
  have h := odds_of_level (fun x => x) (fun _ => rfl) (fun _ _ h => h)
  have smul_ne : ∀ (k : ℚ) (x : Val), k ≠ 0 → x ≠ 0 → k • x ≠ 0 := fun k x hk hx => smul_ne_zero hk hx
  refine ⟨fun k u v hk hu hv => ?_, fun k u v hk hu hv => ?_, fun u v hu hv => ?_, fun u v hu hv => ?_, fun S z u v hz hS hu hv => ?_⟩
  · rw [squared_level _ _ (smul_ne k u hk hu) hv, squared_level _ _ hu hv]; exact h.value_left k u v hk hu hv
  · rw [squared_level _ _ hu (smul_ne k v hk hv), squared_level _ _ hu hv]; exact h.value_right k u v hk hu hv
  · rw [squared_level _ _ hu hv]; exact h.nonneg u v hu hv
  · rw [squared_level _ _ hu hv, squared_level _ _ hu (opp_ne hv), squared_level _ _ (opp_ne hu) hv, squared_level _ _ (opp_ne hu) (opp_ne hv)]
    exact h.one u v hu hv
  · have ne : ∀ x : Val, x ≠ 0 → S *ᵥ x ≠ 0 := fun x hx e => by
      have : z • x = 0 := by
        rw [← Matrix.one_mulVec x, ← Matrix.smul_mulVec, ← hS, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_zero]
      exact (smul_ne z x hz hx) this
    rw [squared_level _ _ (ne u hu) (ne v hv), squared_level _ _ hu hv]; exact h.alike S z u v hz hS hu hv

theorem squared_zero : ZeroNever squared := fun u v _ _ h => by simp [squared, h]

/-- The three numbers in front are not negative, and the outcomes together keep everything. -/
theorem Question.weights (Q : Question) : (∀ i, 0 < Q.w i) ∧ ∑ i, Q.w i • keep (Q.u i) = 1 := by
  obtain ⟨j, k, hjk⟩ : ∃ j k, Q.P j k ≠ 0 := by
    by_contra h
    push Not at h
    exact Q.P_ne (by ext i j; exact h i j)
  have pos : 0 < Q.P k k := by
    have e : Q.P k k = ∑ l, Q.P l k * Q.P l k := by
      have : (Q.Pᵀ * Q.P) k k = Q.P k k := by rw [Q.P_symm, Q.P_sq]
      rw [← this]; simp [Matrix.mul_apply]
    rw [e]
    exact Finset.sum_pos' (fun l _ => mul_self_nonneg _) ⟨j, Finset.mem_univ _, mul_self_pos.2 hjk⟩
  constructor
  · intro i
    refine lt_of_le_of_ne ?_ (Q.w_ne i).symm
    have sq : ((Q.O i) * (1 ⊗ₖ Q.P))ᵀ * ((Q.O i) * (1 ⊗ₖ Q.P)) = Q.w i • (keep (Q.u i) ⊗ₖ Q.P) := by
      rw [← Q.seen i, Matrix.transpose_mul, Q.O_symm, both_symm, Q.P_symm, Matrix.transpose_one,
        mul_assoc, ← mul_assoc (Q.O i) (Q.O i), Q.O_sq, mul_assoc]
    have diag : ∀ m, 0 ≤ Q.w i * (keep (Q.u i) m m * Q.P k k) := fun m => by
      have e := congrFun (congrFun sq (m, k)) (m, k)
      rw [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul] at e
      rw [← e, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_self_nonneg _
    have s : 0 ≤ Q.w i * (size (Q.u i) * Q.P k k) := by
      have a := diag 0
      have b := diag 1
      simp [keep] at a b
      unfold size; linarith
    exact nonneg_of_mul_nonneg_left s (mul_pos (size_pos (Q.u_ne i)) pos)
  · have e : (∑ i, Q.w i • keep (Q.u i)) ⊗ₖ Q.P = (1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ Q.P := by
      calc (∑ i, Q.w i • keep (Q.u i)) ⊗ₖ Q.P = ∑ i, (1 ⊗ₖ Q.P) * Q.O i * (1 ⊗ₖ Q.P) := by
            simp only [Q.seen, Fin.sum_univ_three, Matrix.add_kronecker, Matrix.smul_kronecker]
        _ = (1 ⊗ₖ Q.P) * (∑ i, Q.O i) * (1 ⊗ₖ Q.P) := by rw [Finset.mul_sum, Finset.sum_mul]
        _ = _ := by rw [Q.total, mul_one, ← Matrix.mul_kronecker_mul, one_mul, Q.P_sq]
    ext m n
    have := congrFun (congrFun e (m, k)) (n, k)
    rw [Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply] at this
    exact mul_right_cancel₀ pos.ne' this

/-- What the outcomes read together, for any value at the far end. -/
theorem Question.level_sum (Q : Question) (v : Val) :
    ∑ i, Q.w i * size (Q.u i) = 2 ∧ ∑ i, Q.w i * reads (Q.u i) v ^ 2 = size v := by
  have h := Q.weights.2
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  simp [Fin.sum_univ_three, keep, Matrix.add_apply] at h00 h01 h11
  simp only [Fin.sum_univ_three, reads_eq, size]
  constructor
  · linear_combination h00 + h11
  · linear_combination v 1 ^ 2 * h00 - 2 * v 0 * v 1 * h01 + v 0 ^ 2 * h11

/-- **The squared rule meets the last assumption too**, with the number in front as the frequency. -/
theorem squared_asks : Asks squared := by
  intro Q
  refine ⟨fun i v => (Q.w i * size (Q.u i) : ℚ) * squared (Q.u i) v, fun i v hv => ?_, fun x v hx hv => ?_, fun i => ⟨_, fun v _ => rfl⟩⟩
  · have a := Q.weights.1 i
    have b := size_pos (Q.u_ne i)
    have : (0 : ℝ) ≤ (Q.w i * size (Q.u i) : ℚ) := by exact_mod_cast (mul_pos a b).le
    exact mul_nonneg this (squared_odds.nonneg _ _ (Q.u_ne i) hv)
  · rw [(half squared_odds x v hx hv).2]
    have sv : (size v : ℝ) ≠ 0 := by exact_mod_cast (size_pos hv).ne'
    have e : ∀ i, ((Q.w i * size (Q.u i) : ℚ) : ℝ) * squared (Q.u i) v = ((Q.w i * reads (Q.u i) v ^ 2 : ℚ) : ℝ) / (2 * size v) := fun i => by
      have : (size (Q.u i) : ℝ) ≠ 0 := by exact_mod_cast (size_pos (Q.u_ne i)).ne'
      simp only [squared]; push_cast; field_simp
    simp only [e]
    rw [← Finset.sum_div, ← Rat.cast_sum, (Q.level_sum v).2]; field_simp

/-- **`ZeroNever` cannot be left out**: equal frequencies for everything meet the other assumptions. -/
theorem zero_needed : ∃ F, Odds F ∧ Asks F ∧ ¬ ZeroNever F := by
  refine ⟨fun _ _ => 1 / 4, ⟨by simp, by simp, by intros; norm_num, by intros; norm_num, by simp⟩, fun Q => ?_, fun h => ?_⟩
  · refine ⟨fun i _ => (Q.w i * size (Q.u i) : ℚ) * (1 / 4), fun i v _ => ?_, fun x v _ hv => ?_, fun i => ⟨_, fun v _ => rfl⟩⟩
    · have : (0 : ℝ) ≤ (Q.w i * size (Q.u i) : ℚ) := by exact_mod_cast (mul_pos (Q.weights.1 i) (size_pos (Q.u_ne i))).le
      positivity
    · rw [← Finset.sum_mul, ← Rat.cast_sum, (Q.level_sum v).1]; norm_num
  · have := h ![1, 0] ![1, 0] at_zero.1 at_zero.1 (by simp [reads_eq])
    norm_num at this

/-- **`Asks` cannot be left out**: the cube of the cosine in place of the cosine meets the other assumptions. -/
theorem asks_needed : ∃ F, Odds F ∧ ZeroNever F ∧ ¬ Asks F := by
  have O := odds_of_level (fun x => x ^ 3) (fun x => by ring) (fun x a b => by nlinarith [sq_nonneg x, sq_nonneg (x + 1), mul_nonneg (sub_nonneg.2 b) (sq_nonneg (x + 1))])
  have Z : ZeroNever (fun u v => (1 - (level u v : ℝ) ^ 3) / 4) := fun u v _ _ h => by simp [level, h]
  refine ⟨_, O, Z, fun H => ?_⟩
  have n : (![2, 1] : Val) ≠ 0 := ne_of_size (by norm_num [size])
  have := squared_rule O Z H ![1, 0] ![2, 1] at_zero.1 n
  norm_num [level, reads_eq, size] at this

end Distinctions.SquaredRule
