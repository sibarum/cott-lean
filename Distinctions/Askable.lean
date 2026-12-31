import Distinctions.Record

/-!
# Which graphs can be asked

`Record.lean` assumes that one `×` can be joined to the near end and asked, and shows that plain `y + z = v` cannot. Here every graph without loops with three ports is sorted, given the squared rule.

**A graph can be asked exactly when it keeps the sum of squares** (`asked_iff`): add the squares of what it reads over a value and its opposite at both near ports, and what comes out is the sum of
squares at the far end, up to one size. Nothing is put in about how often each answer occurs. That comes out as well.

**`+` is not shut out, only `+` with those numbers.** `a y + b z = v` can be asked exactly when `a² + b² = 1` (`weighted_iff`). So `3/5` and `4/5` do, and equal parts need `1/√2`, which no graph without loops
makes from fractions.

**What a graph can be asked is about opposites, not about its shape** (`made_askable`). If a graph rules out no value at its far end by itself, then after a renaming of the far end it can be asked. The
renaming changes which values are opposite there.

**Askable graphs grow** (`grows`): join one behind any graph without loops, and its two new ports carry the squares of the port they took the place of.

Not shown: anything about graphs with loops, and why a graph that forms would be one that can be asked.
-/

namespace Distinctions.Askable

open Matrix Real Distinctions.Joining Distinctions.Chains Distinctions.TwoAnswers Distinctions.Record
open Distinctions.Filter (dot)

/-! ## The numbers of a graph -/

/-- What eight numbers read for `y`, `z` and `v`. -/
def rd (t : Fin 2 → Fin 2 → Fin 2 → ℝ) (y z v : Fin 2 → ℝ) : ℝ := ∑ i, ∑ j, ∑ k, t i j k * y i * z j * v k

theorem rd_eq (t : Fin 2 → Fin 2 → Fin 2 → ℝ) (y z v : Fin 2 → ℝ) : rd t y z v =
    t 0 0 0 * y 0 * z 0 * v 0 + t 0 0 1 * y 0 * z 0 * v 1 + t 0 1 0 * y 0 * z 1 * v 0 + t 0 1 1 * y 0 * z 1 * v 1 +
    t 1 0 0 * y 1 * z 0 * v 0 + t 1 0 1 * y 1 * z 0 * v 1 + t 1 1 0 * y 1 * z 1 * v 0 + t 1 1 1 * y 1 * z 1 * v 1 := by
  simp [rd, Fin.sum_univ_two]; ring

/-- The graph holds exactly where the numbers read `0`. -/
def Says (G : Tree ℝ Three) (t : Fin 2 → Fin 2 → Fin 2 → ℝ) : Prop := ∀ y z v, left G y z v ↔ rd t y z v = 0

/-- Every graph without loops has such numbers. -/
theorem numbers (G : Tree ℝ Three) : ∃ t, Says G t := by
  classical
  obtain ⟨T, hT⟩ := tree_table G
  have s : ∀ (U : MultilinearMap ℝ (fun _ : Unit => Fin 2 → ℝ) ℝ) (v : Fin 2 → ℝ), U (fun _ => v) = v 0 * U (fun _ => ![1, 0]) + v 1 * U (fun _ => ![0, 1]) := fun U v => by
    have u : ∀ c : Fin 2 → ℝ, (fun _ : Unit => c) = Function.update (fun _ => 0) () c := fun c => by funext i; simp
    have e : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by ext i; fin_cases i <;> simp
    conv_lhs => rw [e, u, U.map_update_add, U.map_update_smul, U.map_update_smul, ← u, ← u]
    simp
  let b : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
  refine ⟨fun i j k => T (at_ (b i) (at_ (b j) fun _ => b k)), fun y z v => ?_⟩
  have two : ∀ p w : Fin 2 → ℝ, T (at_ p (at_ z fun _ => w)) = z 0 * T (at_ p (at_ ![1, 0] fun _ => w)) + z 1 * T (at_ p (at_ ![0, 1] fun _ => w)) := fun p w => by
    simpa only [fixed_apply] using split (fixed T p) z fun _ => w
  have three : ∀ p q : Fin 2 → ℝ, T (at_ p (at_ q fun _ => v)) = v 0 * T (at_ p (at_ q fun _ => ![1, 0])) + v 1 * T (at_ p (at_ q fun _ => ![0, 1])) := fun p q => by
    simpa only [fixed_apply] using s (fixed (fixed T p) q) v
  rw [left, hT, split T y, two, two, three, three, three, three, rd_eq]
  simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> linear_combination h

/-- It is enough to look at values. The pair `(0, 0)` is no value, and fits everything. -/
theorem says_of_values {G : Tree ℝ Three} {t} (h : ∀ y z v, y ≠ 0 → z ≠ 0 → v ≠ 0 → (left G y z v ↔ rd t y z v = 0)) : Says G t := fun y z v => by
  obtain ⟨t', ht'⟩ := numbers G
  by_cases c : y ≠ 0 ∧ z ≠ 0 ∧ v ≠ 0
  · exact h y z v c.1 c.2.1 c.2.2
  · have zero : ∀ t, rd t y z v = 0 := fun t => by
      by_cases a : y = 0
      · simp [rd_eq, a]
      · by_cases b : z = 0
        · simp [rd_eq, b]
        · have d : v = 0 := by by_contra d; exact c ⟨a, b, d⟩
          simp [rd_eq, d]
    rw [ht', zero, zero]

/-- The squares at the far end, with `y` at the first near port. -/
def row (t : Fin 2 → Fin 2 → Fin 2 → ℝ) (y v : Fin 2 → ℝ) : ℝ := rd t y ![1, 0] v ^ 2 + rd t y ![0, 1] v ^ 2

/-- The squares of everything the graph reads at `v`. -/
def all (t : Fin 2 → Fin 2 → Fin 2 → ℝ) (v : Fin 2 → ℝ) : ℝ := row t ![1, 0] v + row t ![0, 1] v

/-- **The sum of squares is kept**, up to one size. -/
def KeepsSquares (t : Fin 2 → Fin 2 → Fin 2 → ℝ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ v, all t v = c * (v 0 ^ 2 + v 1 ^ 2)

theorem sq_opp (y : Fin 2 → ℝ) : (opp y) 0 ^ 2 + (opp y) 1 ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by simp [opp]; ring

theorem row_any (t : Fin 2 → Fin 2 → Fin 2 → ℝ) (y z v : Fin 2 → ℝ) : rd t y z v ^ 2 + rd t y (opp z) v ^ 2 = (z 0 ^ 2 + z 1 ^ 2) * row t y v := by
  simp [row, rd_eq, opp]; ring

theorem all_any (t : Fin 2 → Fin 2 → Fin 2 → ℝ) (y v : Fin 2 → ℝ) : row t y v + row t (opp y) v = (y 0 ^ 2 + y 1 ^ 2) * all t v := by
  simp [all, row, rd_eq, opp]; ring

theorem rd_far (t : Fin 2 → Fin 2 → Fin 2 → ℝ) (y z v : Fin 2 → ℝ) : rd t y z v = v 0 * rd t y z ![1, 0] + v 1 * rd t y z ![0, 1] := by
  simp [rd_eq]; ring

/-- If two parts are even once weighted, and the whole is across from their difference, the whole is even. -/
theorem level {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ T₁ T₂ T₃ T₄ n m s : ℝ} (a : n * a₁ + m * b₁ = (1 ^ 2 + 0 ^ 2) / 2) (b : n * a₂ + m * b₂ = (0 ^ 2 + 1 ^ 2) / 2)
    (c : n * a₃ + m * b₃ = (1 ^ 2 + 1 ^ 2) / 2) (d : n * a₄ + m * b₄ = ((-1) ^ 2 + 1 ^ 2) / 2) (e₁ : a₁ + b₁ = s * T₁) (e₂ : a₂ + b₂ = s * T₂) (e₃ : a₃ + b₃ = s * T₃) (e₄ : a₄ + b₄ = s * T₄)
    (cross : (T₁ - T₂) * ((a₁ - a₂) - (b₁ - b₂)) + (T₃ - T₄) * ((a₃ - a₄) - (b₃ - b₄)) = 0) : (n + m) * s * ((T₁ - T₂) ^ 2 + (T₃ - T₄) ^ 2) = 0 := by
  linear_combination (m - n) * cross + 2 * (T₁ - T₂) * (a - b) + 2 * (T₃ - T₄) * (c - d) - (n + m) * ((T₁ - T₂) * (e₁ - e₂) + (T₃ - T₄) * (e₃ - e₄))

/-! ## The test -/

section
variable {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ} (O : Odds D A) (H : Asks D A)
include O H

/-- The odds behind a graph whose near ports hold `y` and `z`. -/
theorem behind {G : Tree ℝ Three} {t} (hG : Says G t) {y z : Fin 2 → ℝ} (hy : y ≠ 0) (hz : z ≠ 0) (n : rd t y z ![1, 0] ^ 2 + rd t y z ![0, 1] ^ 2 ≠ 0) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    D (left G y z) v = rd t y z v ^ 2 / ((rd t y z ![1, 0] ^ 2 + rd t y z ![0, 1] ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) := by
  have L := left_says G hy hz
  have w0 : (![rd t y z ![0, 1], -rd t y z ![1, 0]] : Fin 2 → ℝ) ≠ 0 := fun e => n (by
    have a := congrFun e 0
    have b := congrFun e 1
    simp at a b
    rw [a, b]; ring)
  rw [← L, squared_rule_of_chains O H w0 (fun v => by
    rw [L, hG y z v, rd_far, Same]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> intro h <;> linear_combination h) hv, rd_far t y z v]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1 <;> ring

/-- What is found occurs as often as a square, up to a number that does not depend on the far end. -/
theorem found_as {G : Tree ℝ Three} {t} (hG : Says G t) {K J} (Q : Asked D A G K J) {y z : Fin 2 → ℝ} (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ l : ℝ, 0 ≤ l ∧ ∀ v, v ≠ 0 → J y z v * (v 0 ^ 2 + v 1 ^ 2) = l * rd t y z v ^ 2 := by
  by_cases n : rd t y z ![1, 0] ^ 2 + rd t y z ![0, 1] ^ 2 = 0
  · have a : rd t y z ![1, 0] = 0 := by nlinarith [sq_nonneg (rd t y z ![1, 0]), sq_nonneg (rd t y z ![0, 1])]
    have b : rd t y z ![0, 1] = 0 := by nlinarith [sq_nonneg (rd t y z ![1, 0]), sq_nonneg (rd t y z ![0, 1])]
    refine ⟨0, le_rfl, fun v hv => ?_⟩
    rw [Q.never y z v hy hz hv ((hG y z v).2 (by rw [rd_far, a, b]; ring))]; ring
  · have ex : ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ ¬ left G y z u := by
      by_contra h
      push Not at h
      have a := (hG y z _).1 (h ![1, 0] (ne_left one_ne_zero))
      have b := (hG y z _).1 (h ![0, 1] (ne_right one_ne_zero))
      exact n (by rw [a, b]; ring)
    obtain ⟨p, p0, hp⟩ := Q.found y z hy hz ex
    refine ⟨p / (rd t y z ![1, 0] ^ 2 + rd t y z ![0, 1] ^ 2), by positivity, fun v hv => ?_⟩
    have := (sq_pos hv).ne'
    rw [hp v hv, behind O H hG hy hz n hv]
    field_simp

/-- **The second port has no say in it**: after `y` the far end is as the squares have it, up to one number. -/
theorem first_as {G : Tree ℝ Three} {t} (hG : Says G t) {K J} (Q : Asked D A G K J) {y : Fin 2 → ℝ} (hy : y ≠ 0) :
    ∃ n : ℝ, 0 ≤ n ∧ ∀ v, v ≠ 0 → K y v * (v 0 ^ 2 + v 1 ^ 2) = n * row t y v := by
  obtain ⟨a, a0, ha⟩ := found_as O H hG Q hy (ne_left one_ne_zero : (![1, 0] : Fin 2 → ℝ) ≠ 0)
  obtain ⟨b, b0, hb⟩ := found_as O H hG Q hy (ne_right one_ne_zero : (![0, 1] : Fin 2 → ℝ) ≠ 0)
  obtain ⟨c, c0, hc⟩ := found_as O H hG Q hy (ne_left one_ne_zero : (![1, 1] : Fin 2 → ℝ) ≠ 0)
  obtain ⟨d, d0, hd⟩ := found_as O H hG Q hy (ne_right one_ne_zero : (![-1, 1] : Fin 2 → ℝ) ≠ 0)
  set p₀ := rd t y ![1, 0] ![1, 0] with hp₀
  set p₁ := rd t y ![1, 0] ![0, 1] with hp₁
  set q₀ := rd t y ![0, 1] ![1, 0] with hq₀
  set q₁ := rd t y ![0, 1] ![0, 1] with hq₁
  have P : ∀ v, rd t y ![1, 0] v = v 0 * p₀ + v 1 * p₁ := fun v => rd_far t y _ v
  have R : ∀ v, rd t y ![0, 1] v = v 0 * q₀ + v 1 * q₁ := fun v => rd_far t y _ v
  have S : ∀ v, rd t y ![1, 1] v = rd t y ![1, 0] v + rd t y ![0, 1] v := fun v => by simp [rd_eq]; ring
  have M : ∀ v, rd t y ![-1, 1] v = rd t y ![0, 1] v - rd t y ![1, 0] v := fun v => by simp [rd_eq]; ring
  have one : ∀ v, v ≠ 0 → K y v * (v 0 ^ 2 + v 1 ^ 2) = a * (v 0 * p₀ + v 1 * p₁) ^ 2 + b * (v 0 * q₀ + v 1 * q₁) ^ 2 := fun v hv => by
    have := Q.one_second y _ v hy (ne_left one_ne_zero : (![1, 0] : Fin 2 → ℝ) ≠ 0) hv
    rw [opp_far] at this
    rw [← P, ← R, ← ha v hv, ← hb v hv, ← this]; ring
  have two : ∀ v, v ≠ 0 → K y v * (v 0 ^ 2 + v 1 ^ 2) =
      c * ((v 0 * p₀ + v 1 * p₁) + (v 0 * q₀ + v 1 * q₁)) ^ 2 + d * ((v 0 * q₀ + v 1 * q₁) - (v 0 * p₀ + v 1 * p₁)) ^ 2 := fun v hv => by
    have := Q.one_second y _ v hy (ne_left one_ne_zero : (![1, 1] : Fin 2 → ℝ) ≠ 0) hv
    rw [opp_one] at this
    rw [← P, ← R, ← S, ← M, ← hc v hv, ← hd v hv, ← this]; ring
  have eq : p₀ * q₁ - p₁ * q₀ = 0 ∨ a = b := by
    by_cases e : p₀ * q₁ - p₁ * q₀ = 0
    · exact .inl e
    · right
      have v1 : (![q₁, -q₀] : Fin 2 → ℝ) ≠ 0 := fun h => e (by
        have x := congrFun h 0
        have z := congrFun h 1
        simp at x z
        rw [x, z]; ring)
      have v2 : (![-p₁, p₀] : Fin 2 → ℝ) ≠ 0 := fun h => e (by
        have x := congrFun h 0
        have z := congrFun h 1
        simp at x z
        rw [x, z]; ring)
      have x := (one _ v1).symm.trans (two _ v1)
      have z := (one _ v2).symm.trans (two _ v2)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at x z
      refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (a - b) * (p₀ * q₁ - p₁ * q₀) ^ 2 = 0)).resolve_right (pow_ne_zero 2 e))
      linear_combination x - z
  by_cases z : p₀ ^ 2 + p₁ ^ 2 + (q₀ ^ 2 + q₁ ^ 2) = 0
  · have e1 : p₀ = 0 := by nlinarith [sq_nonneg p₀, sq_nonneg p₁, sq_nonneg q₀, sq_nonneg q₁]
    have e2 : p₁ = 0 := by nlinarith [sq_nonneg p₀, sq_nonneg p₁, sq_nonneg q₀, sq_nonneg q₁]
    have e3 : q₀ = 0 := by nlinarith [sq_nonneg p₀, sq_nonneg p₁, sq_nonneg q₀, sq_nonneg q₁]
    have e4 : q₁ = 0 := by nlinarith [sq_nonneg p₀, sq_nonneg p₁, sq_nonneg q₀, sq_nonneg q₁]
    refine ⟨0, le_rfl, fun v hv => ?_⟩
    rw [one v hv, e1, e2, e3, e4]; ring
  · refine ⟨(a * (p₀ ^ 2 + p₁ ^ 2) + b * (q₀ ^ 2 + q₁ ^ 2)) / (p₀ ^ 2 + p₁ ^ 2 + (q₀ ^ 2 + q₁ ^ 2)), by positivity, fun v hv => ?_⟩
    rw [one v hv, row, P, R, div_mul_eq_mul_div, eq_div_iff z]
    rcases eq with e | e
    · linear_combination (a - b) * ((p₀ * q₁ + p₁ * q₀) * (v 0 ^ 2 - v 1 ^ 2) + 2 * (p₁ * q₁ - p₀ * q₀) * v 0 * v 1) * e
    · rw [e]; ring

/-- **What can be asked keeps the sum of squares.** -/
theorem keeps_of_asked {G : Tree ℝ Three} {t} (hG : Says G t) {K J} (Q : Asked D A G K J) : KeepsSquares t := by
  -- how far the squares are from even, in two ways
  set p : (Fin 2 → ℝ) → ℝ := fun y => row t y ![1, 0] - row t y ![0, 1] with hp
  set q : (Fin 2 → ℝ) → ℝ := fun y => row t y ![1, 1] - row t y ![-1, 1] with hq
  set P := all t ![1, 0] - all t ![0, 1] with hP
  set R := all t ![1, 1] - all t ![-1, 1] with hR
  -- a first answer for which these are across from `P` and `R`
  obtain ⟨y, hy, cross⟩ : ∃ y : Fin 2 → ℝ, y ≠ 0 ∧ P * (p y - p (opp y)) + R * (q y - q (opp y)) = 0 := by
    set U := P * (p ![1, 0] - p ![0, 1]) + R * (q ![1, 0] - q ![0, 1]) with hU
    set V := (P * (p ![1, 1] - p ![-1, 1]) + R * (q ![1, 1] - q ![-1, 1])) / 2 with hV
    have form : ∀ y, P * (p y - p (opp y)) + R * (q y - q (opp y)) = U * (y 0 ^ 2 - y 1 ^ 2) + V * (2 * y 0 * y 1) := fun y => by
      rw [hU, hV]; generalize P = P'; generalize R = R'
      simp [hp, hq, row, rd_eq, opp]; ring
    by_cases u : U = 0
    · exact ⟨![1, 0], ne_left one_ne_zero, by rw [form, u]; simp⟩
    · refine ⟨![-V + √(U ^ 2 + V ^ 2), U], ne_right u, ?_⟩
      have s := Real.sq_sqrt (by positivity : 0 ≤ U ^ 2 + V ^ 2)
      rw [form]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination U * s
  obtain ⟨n, n0, hn⟩ := first_as O H hG Q hy
  obtain ⟨m, m0, hm⟩ := first_as O H hG Q (Polarizers.opp_ne hy)
  have sum : ∀ v, v ≠ 0 → n * row t y v + m * row t (opp y) v = (v 0 ^ 2 + v 1 ^ 2) / 2 := fun v hv => by
    have := Q.one_first y v hy hv
    rw [half O hv] at this
    rw [← hn v hv, ← hm v hv]; linear_combination (v 0 ^ 2 + v 1 ^ 2) * this
  have a := sum _ (ne_left one_ne_zero : (![1, 0] : Fin 2 → ℝ) ≠ 0)
  have b := sum _ (ne_right one_ne_zero : (![0, 1] : Fin 2 → ℝ) ≠ 0)
  have c := sum _ (ne_left one_ne_zero : (![1, 1] : Fin 2 → ℝ) ≠ 0)
  have d := sum _ (ne_right one_ne_zero : (![-1, 1] : Fin 2 → ℝ) ≠ 0)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at a b c d
  have e1 := all_any t y ![1, 0]
  have e2 := all_any t y ![0, 1]
  have e3 := all_any t y ![1, 1]
  have e4 := all_any t y ![-1, 1]
  have qy := sq_pos hy
  have nm : 0 < n + m := by
    rcases (add_nonneg n0 m0).lt_or_eq with h | h
    · exact h
    · have x : n = 0 := by linarith
      have z : m = 0 := by linarith
      rw [x, z] at a; norm_num at a
  have zero : (n + m) * (y 0 ^ 2 + y 1 ^ 2) * (P ^ 2 + R ^ 2) = 0 :=
    level a b c d e1 e2 e3 e4 cross
  have PR : P ^ 2 + R ^ 2 = 0 := (mul_eq_zero.1 zero).resolve_left (mul_ne_zero nm.ne' qy.ne')
  have both := (add_eq_zero_iff_of_nonneg (sq_nonneg P) (sq_nonneg R)).1 PR
  have P0 : P = 0 := pow_eq_zero_iff two_ne_zero |>.1 both.1
  have R0 : R = 0 := pow_eq_zero_iff two_ne_zero |>.1 both.2
  have r0 : ∀ y v, 0 ≤ row t y v := fun y v => by unfold row; positivity
  have even : ∀ v, all t v = all t ![1, 0] * (v 0 ^ 2 + v 1 ^ 2) := fun v => by
    have x : all t v = all t ![1, 0] * v 0 ^ 2 + R / 2 * (v 0 * v 1) + all t ![0, 1] * v 1 ^ 2 := by
      rw [hR]; simp [all, row, rd_eq]; ring
    rw [x, R0]; linear_combination -v 1 ^ 2 * (P0.symm.trans hP).symm
  refine ⟨all t ![1, 0], (add_nonneg (r0 _ _) (r0 _ _)).lt_of_ne fun h => ?_, even⟩
  change 0 = all t ![1, 0] at h
  rw [← h, mul_zero] at e1
  have x := r0 y ![1, 0]
  have z := r0 (opp y) ![1, 0]
  rw [show row t y ![1, 0] = 0 by linarith, show row t (opp y) ![1, 0] = 0 by linarith] at a
  norm_num at a

/-- **What keeps the sum of squares can be asked**, with its squares as odds. -/
theorem asked_squares {G : Tree ℝ Three} {t} (hG : Says G t) {c : ℝ} (c0 : 0 < c) (hc : ∀ v, all t v = c * (v 0 ^ 2 + v 1 ^ 2)) : Asked D A G
    (fun y v => row t y v / (2 * c * ((y 0 ^ 2 + y 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2))))
    (fun y z v => rd t y z v ^ 2 / (2 * c * ((y 0 ^ 2 + y 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y v hy hv
    have a := (sq_pos hy).ne'
    have b := (sq_pos hv).ne'
    rw [sq_opp, ← add_div, all_any, hc, half O hv]; field_simp
  · intro y z v hy hz hv
    have a := (sq_pos hy).ne'
    have b := (sq_pos hv).ne'
    have d := (sq_pos hz).ne'
    rw [sq_opp, ← add_div, row_any]; field_simp
  · intro y z v _ _ _ l
    simp only [(hG y z v).1 l]; simp
  · rintro y z hy hz ⟨u, u0, hu⟩
    have a := sq_pos hy
    have d := sq_pos hz
    have n : rd t y z ![1, 0] ^ 2 + rd t y z ![0, 1] ^ 2 ≠ 0 := fun e => hu ((hG y z u).2 (by
      have x : rd t y z ![1, 0] = 0 := by nlinarith [sq_nonneg (rd t y z ![1, 0]), sq_nonneg (rd t y z ![0, 1])]
      have w : rd t y z ![0, 1] = 0 := by nlinarith [sq_nonneg (rd t y z ![1, 0]), sq_nonneg (rd t y z ![0, 1])]
      rw [rd_far, x, w]; ring))
    refine ⟨(rd t y z ![1, 0] ^ 2 + rd t y z ![0, 1] ^ 2) / (2 * c * ((y 0 ^ 2 + y 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2))), by positivity, fun v hv => ?_⟩
    have b := (sq_pos hv).ne'
    rw [behind O H hG hy hz n hv]; field_simp

theorem asked_of_keeps {G : Tree ℝ Three} {t} (hG : Says G t) (h : KeepsSquares t) : ∃ K J, Asked D A G K J := by
  obtain ⟨c, c0, hc⟩ := h
  exact ⟨_, _, asked_squares O H hG c0 hc⟩

/-- **A graph without loops can be asked exactly when it keeps the sum of squares.** -/
theorem asked_iff {G : Tree ℝ Three} {t} (hG : Says G t) : (∃ K J, Asked D A G K J) ↔ KeepsSquares t :=
  ⟨fun ⟨_, _, Q⟩ => keeps_of_asked O H hG Q, asked_of_keeps O H hG⟩

/-! ## What that says about `+` -/

/-- **`a y + b z = v` can be asked exactly when `a² + b² = 1`.** -/
theorem weighted_iff {a b : ℝ} {G : Tree ℝ Three} (hG : ∀ y z v, left G y z v ↔ (a * y 0 * z 1 + b * y 1 * z 0) * v 1 - y 1 * z 1 * v 0 = 0) :
    (∃ K J, Asked D A G K J) ↔ a ^ 2 + b ^ 2 = 1 := by
  have h : Says G ![![![0, 0], ![0, a]], ![![0, b], ![-1, 0]]] := fun y z v => by
    rw [hG, rd_eq]; simp
    constructor <;> intro h <;> linear_combination h
  rw [asked_iff O H h]
  have e : ∀ v, all ![![![0, 0], ![0, a]], ![![0, b], ![-1, 0]]] v = v 0 ^ 2 + (a ^ 2 + b ^ 2) * v 1 ^ 2 := fun v => by simp [all, row, rd_eq]; ring
  constructor
  · rintro ⟨c, -, hc⟩
    have x := (e _).symm.trans (hc ![1, 0])
    have z := (e _).symm.trans (hc ![0, 1])
    simp at x z
    rw [z, ← x]
  · exact fun s => ⟨1, one_pos, fun v => by rw [e, s]; ring⟩
end

/-- There is such a graph without loops, for any `a` and `b` that are not `0`. -/
theorem weighted {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : ∃ G : Tree ℝ Three, ∀ y z v,
    left G y z v ↔ (a * y 0 * z 1 + b * y 1 * z 0) * v 1 - y 1 * z 1 * v 0 = 0 := by
  obtain ⟨G, hG⟩ := rename_three .plus (L := !![a, 0; 0, 1]) (M := !![b, 0; 0, 1]) (N := 1) (by simpa [Matrix.det_fin_two] using ha) (by simpa [Matrix.det_fin_two] using hb) (by simp)
  have e : ∀ y z v, rd ![![![0, 0], ![0, a]], ![![0, b], ![-1, 0]]] y z v = (a * y 0 * z 1 + b * y 1 * z 0) * v 1 - y 1 * z 1 * v 0 := fun y z v => by
    rw [rd_eq]; simp; ring
  refine ⟨G, fun y z v => ?_⟩
  rw [← e]
  refine says_of_values (fun y z v hy hz hv => ?_) y z v
  rw [hG y z v hy hz hv, plus_left, e]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor <;> intro h <;> linear_combination h

/-! ## Opposites decide, not the shape -/

/-- The numbers of a graph whose far end is renamed. -/
def renamed (t : Fin 2 → Fin 2 → Fin 2 → ℝ) (N : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i j k => t i j 0 * N 0 k + t i j 1 * N 1 k

theorem renamed_rd (t : Fin 2 → Fin 2 → Fin 2 → ℝ) (N : Matrix (Fin 2) (Fin 2) ℝ) (y z v : Fin 2 → ℝ) : rd (renamed t N) y z v = rd t y z (N *ᵥ v) := by
  simp [rd_eq, renamed, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- **Some renaming of the far end makes any graph keep the sum of squares**, unless the graph by itself rules out a value there. -/
theorem made_askable (t : Fin 2 → Fin 2 → Fin 2 → ℝ) (free : ∀ v, v ≠ 0 → ∃ y z, rd t y z v ≠ 0) :
    ∃ N : Matrix (Fin 2) (Fin 2) ℝ, N.det ≠ 0 ∧ KeepsSquares (renamed t N) := by
  have pos : ∀ v, v ≠ 0 → 0 < all t v := fun v hv => by
    refine (by unfold all row; positivity : 0 ≤ all t v).lt_of_ne fun h => ?_
    obtain ⟨y, z, hyz⟩ := free v hv
    apply hyz
    have a := row_any t y z v
    have b := all_any t y v
    have r : ∀ y, 0 ≤ row t y v := fun y => by unfold row; positivity
    rw [← h, mul_zero] at b
    have c : row t y v = 0 := by linarith [r y, r (opp y)]
    rw [c, mul_zero] at a
    exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (rd t y z v), sq_nonneg (rd t y (opp z) v)])
  set α := all t ![1, 0] with hα
  set γ := all t ![0, 1] with hγ
  set β := (all t ![1, 1] - all t ![-1, 1]) / 4 with hβ
  have form : ∀ v, all t v = α * v 0 ^ 2 + 2 * β * (v 0 * v 1) + γ * v 1 ^ 2 := fun v => by
    rw [hα, hβ, hγ]; simp [all, row, rd_eq]; ring
  have a0 : 0 < α := pos _ (ne_left one_ne_zero)
  have d0 : 0 < α * γ - β ^ 2 := by
    have x := pos ![-β, α] (ne_right a0.ne')
    rw [form] at x
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at x
    have : 0 < α * (α * γ - β ^ 2) := by linarith
    exact (mul_pos_iff_of_pos_left a0).1 this
  set s := √(α * γ - β ^ 2) with hs
  have s2 : s ^ 2 = α * γ - β ^ 2 := Real.sq_sqrt d0.le
  have s0 : s ≠ 0 := (Real.sqrt_pos.2 d0).ne'
  refine ⟨!![s, -β; 0, α], by simpa [Matrix.det_fin_two] using ⟨s0, a0.ne'⟩, α * (α * γ - β ^ 2), mul_pos a0 d0, fun v => ?_⟩
  have e : all (renamed t !![s, -β; 0, α]) v = all t (!![s, -β; 0, α] *ᵥ v) := by simp only [all, row, renamed_rd]
  rw [e, form]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination α * v 0 ^ 2 * s2

/-- So the renamed graph, which is again without loops, can be asked. -/
theorem asked_renamed {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ} (O : Odds D A) (H : Asks D A) {G : Tree ℝ Three} {t} (hG : Says G t)
    (free : ∀ v, v ≠ 0 → ∃ y z, ¬ left G y z v) :
    ∃ (N : Matrix (Fin 2) (Fin 2) ℝ) (G' : Tree ℝ Three), N.det ≠ 0 ∧ (∀ y z v, left G' y z v ↔ left G y z (N *ᵥ v)) ∧ ∃ K J, Asked D A G' K J := by
  obtain ⟨N, d, h⟩ := made_askable t fun v hv => by
    obtain ⟨y, z, n⟩ := free v hv
    exact ⟨y, z, fun e => n ((hG y z v).2 e)⟩
  obtain ⟨G', hG'⟩ := rename_three G (L := 1) (M := 1) (N := N) (by simp) (by simp) d
  have S : Says G' (renamed t N) := says_of_values fun y z v hy hz hv => by
    rw [hG' y z v hy hz hv, Matrix.one_mulVec, Matrix.one_mulVec, hG, renamed_rd]
  exact ⟨N, G', d, fun y z v => by rw [S, renamed_rd, hG], asked_of_keeps O H S h⟩

/-! ## Growing -/

/-- **An askable graph can be joined behind any graph without loops, and its two new ports carry the squares of the port they took the place of.** `light x` is what comes out of `T` when its other
ports hold `x`. -/
theorem grows {ι : Type} (T : Tree ℝ (Option ι)) (light : (ι → Fin 2 → ℝ) → Fin 2 → ℝ) (hT : ∀ z x, z ≠ 0 → (T.fits (at_ z x) ↔ dot z (light x) = 0))
    {G : Tree ℝ Three} {t} (hG : Says G t) :
    ∃ T' : Tree ℝ (Option (Option ι)), (∀ y z x, T'.fits (at_ y (at_ z x)) ↔ rd t y z (opp (light x)) = 0) ∧
      ∀ c : ℝ, (∀ v, all t v = c * (v 0 ^ 2 + v 1 ^ 2)) → ∀ x, all t (opp (light x)) = c * Filter.sq (light x) := by
  refine ⟨.name (two ι) (.join T (turned G)), fun y z x => ?_, fun c h x => by rw [h, sq_opp]; rfl⟩
  have l : (at_ y (at_ z x) ∘ two ι) ∘ Sum.inl = x := rfl
  have r : (at_ y (at_ z x) ∘ two ι) ∘ Sum.inr = at_ z fun _ => y := by funext o; rcases o with _ | _ <;> rfl
  simp only [Tree.fits, l, r]
  have p := fits_pair ![light x 0, light x 1] ![rd t y z ![1, 0], rd t y z ![0, 1]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at p
  rw [rd_far t y z (opp (light x)), show (opp (light x)) 0 * rd t y z ![1, 0] + (opp (light x)) 1 * rd t y z ![0, 1] = 0 ↔
    light x 0 * rd t y z ![0, 1] - light x 1 * rd t y z ![1, 0] = 0 by simp [opp]; constructor <;> intro e <;> linear_combination e, ← p]
  refine exists_congr fun w => and_congr_right fun w0 => and_congr ?_ ?_
  · rw [hT w x w0, dot]; constructor <;> intro e <;> linear_combination e
  · rw [turned_fits]
    change left G y z w ↔ _
    rw [hG, rd_far]

end Distinctions.Askable
