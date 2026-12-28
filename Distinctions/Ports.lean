import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Loops and shared ports of + and ×

Make every `+` and every `×` a node with three ports, and let a port hold a pair `(p, q)`, read as `p/q`.

**Passing a node is a step.** Past a `+` with `c` in its big port, `x` goes to `c − x` (`pastPlus`). Past a `×` with `d` there, it goes to
`d/x` (`pastTimes`). On pairs, `a² = 1`, `b² = d` and `a b + b a = c` (`pastPlus_sq`, `pastTimes_sq`, `third_sum`), so the big port of the `+` says how
the two are placed, and `e = a b` obeys `e² = c e − d` (`rule`). With four nodes round a gap and `1` in each `×`, a walk that restores every value has
`0` in each `+` and turns the pair into minus itself (`four_forced`). Six close with `1` (`six`), eight when `c² = 2` (`eight`).

**Ordinary numbers give two perpendicular directions and no third** (`no_three`): over an ordered field no two steps of this size have `A² = B² = (A B)² = −1`.

**A shared port is an entangled pair.** Let a step be made at both ends of one port, where the relation is `x = y`. The relation is multiplied by the step's
determinant (`shared`). A distinction that is not `±1` has determinant `−1` (`distinction_det`), so *every* distinction disagrees with itself at the two
ends (`shared_distinction`): it is the singlet's relation, and nothing is chosen. Steps at the two ends commute, since one multiplies on the left and the
other on the right (`ends_commute`). The relations `x + y = 0`, `x y = 1` and `x y = −1` give the other three signs (`sum_zero`, `product_one`,
`product_neg_one`).

**A port that holds a number is a certain relation** (`holds`): the mixture `((k² − 1) g + 2k h)/(k² + 1)` leaves the pair `(k, 1)` as it is, so whole
numbers in ports give the mixtures that are fractions, and `2` gives `(3/5, 4/5)`.

Known: with ports as two-state systems, `+` and `×` are the W and GHZ states (Coecke, Kissinger, Merry and Roy, "The GHZ/W-calculus contains rational
arithmetic"), and graphs of them reach every state of such systems (Hadzihasanovic's ZW calculus).
-/

namespace Distinctions.Ports

open Matrix

variable {R : Type*} [CommRing R]

/-- Past a `+` with `c` in its big port: `x ↦ c − x`. -/
def pastPlus (c : R) : Matrix (Fin 2) (Fin 2) R := !![-1, c; 0, 1]

/-- Past a `×` with `d` in its big port: `x ↦ d / x`. -/
def pastTimes (d : R) : Matrix (Fin 2) (Fin 2) R := !![0, d; 1, 0]

/-! ## Loops -/

theorem pastPlus_sq (c : R) : pastPlus c * pastPlus c = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pastPlus, Matrix.mul_apply, Fin.sum_univ_two]

theorem pastTimes_sq (d : R) : pastTimes d * pastTimes d = d • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pastTimes, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The big port of the `+` says how the two steps are placed.** -/
theorem third_sum (c d : R) : pastPlus c * pastTimes d + pastTimes d * pastPlus c = c • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pastPlus, pastTimes, Matrix.mul_apply, Fin.sum_univ_two]

/-- **One `+` then one `×` obeys the rule of a pair** with sum `c` and product `d`. -/
theorem rule (c d : R) : (pastPlus c * pastTimes d) * (pastPlus c * pastTimes d) = c • (pastPlus c * pastTimes d) - d • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pastPlus, pastTimes, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- **Four nodes**: if the walk restores every value, each `+` holds `0`, and the pair is turned into minus itself. -/
theorem four_forced {c c' k : R} (h : pastPlus c * pastTimes 1 * (pastPlus c' * pastTimes 1) = k • 1) :
    c = 0 ∧ c' = 0 ∧ k = -1 := by
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [pastPlus, pastTimes, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10 h11
  exact ⟨h01, h10, h11.symm⟩

theorem four : pastPlus (0 : R) * pastTimes 1 * (pastPlus 0 * pastTimes 1) = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pastPlus, pastTimes, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Six nodes** close with a minus sign when each `+` holds `1`. -/
theorem six : (pastPlus (1 : R) * pastTimes 1) ^ 3 = -1 := by
  have h := rule (1 : R) 1
  rw [one_smul, one_smul] at h
  rw [pow_succ, pow_two, h, sub_mul, h]; noncomm_ring

/-- **Eight nodes** close with a minus sign when each `+` holds a root of `2`. -/
theorem eight {c : R} (hc : c ^ 2 = 2) : (pastPlus c * pastTimes 1) ^ 4 = -1 := by
  have h := rule c 1
  rw [one_smul] at h
  have h2 : (pastPlus c * pastTimes 1) ^ 4 = (c • (pastPlus c * pastTimes 1) - 1) * (c • (pastPlus c * pastTimes 1) - 1) := by
    rw [← h]; noncomm_ring
  rw [h2]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, h, mul_one, one_mul, smul_sub]
  rw [← pow_two, hc]; module

/-- **No third direction** with ordinary numbers. -/
theorem no_three {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (A B : Matrix (Fin 2) (Fin 2) F) :
    ¬ (A * A = -1 ∧ B * B = -1 ∧ (A * B) * (A * B) = -1) := by
  rintro ⟨ha, hb, hab⟩
  have flip : A * B + B * A = 0 := by
    have e : A * (A * B * (A * B)) * B = B * A := by
      calc A * (A * B * (A * B)) * B = (A * A) * (B * A) * (B * B) := by noncomm_ring
        _ = B * A := by rw [ha, hb]; noncomm_ring
    rw [hab] at e
    rw [← e]; noncomm_ring
  have a00 := congrFun (congrFun ha 0) 0
  have a01 := congrFun (congrFun ha 0) 1
  have a10 := congrFun (congrFun ha 1) 0
  have a11 := congrFun (congrFun ha 1) 1
  have b00 := congrFun (congrFun hb 0) 0
  have b01 := congrFun (congrFun hb 0) 1
  have b10 := congrFun (congrFun hb 1) 0
  have b11 := congrFun (congrFun hb 1) 1
  have f00 := congrFun (congrFun flip 0) 0
  have f11 := congrFun (congrFun flip 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a00 a01 a10 a11 b00 b01 b10 b11 f00 f11
  -- a step whose square is `-1` has no trace
  have ta : A 0 0 + A 1 1 = 0 := by
    by_contra ht
    have z : A 0 1 = 0 := (mul_eq_zero.1 (show A 0 1 * (A 0 0 + A 1 1) = 0 by linear_combination a01)).resolve_right ht
    rw [z] at a00; nlinarith [mul_self_nonneg (A 0 0)]
  have tb : B 0 0 + B 1 1 = 0 := by
    by_contra ht
    have z : B 0 1 = 0 := (mul_eq_zero.1 (show B 0 1 * (B 0 0 + B 1 1) = 0 by linear_combination b01)).resolve_right ht
    rw [z] at b00; nlinarith [mul_self_nonneg (B 0 0)]
  set p := A 0 0; set q := A 0 1; set r := A 1 0; set u := B 0 0; set v := B 0 1; set w := B 1 0
  have hq : q ≠ 0 := by rintro h; rw [h] at a00; nlinarith [mul_self_nonneg p]
  have key : 2 * (p * u) + q * w + r * v = 0 := by linear_combination f00
  -- (q u - p v)² = - q² - v², which no ordinary numbers allow
  have : (q * u - p * v) ^ 2 + q ^ 2 + v ^ 2 = 0 := by linear_combination q ^ 2 * b00 + v ^ 2 * a00 - q * v * key
  have : 0 < q ^ 2 := by positivity
  nlinarith [sq_nonneg (q * u - p * v), sq_nonneg v]

/-! ## Shared ports -/

/-- The relation `x = y` between the two ends of one port, `p s − q r = 0`. -/
def equal (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0, 1; -1, 0]

/-- Make the step `S` at one end and `S'` at the other. -/
def atEnds (S S' K : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R := Sᵀ * K * S'

/-- **Steps at the two ends commute.** -/
theorem ends_commute (S S' K : Matrix (Fin 2) (Fin 2) R) : atEnds S 1 (atEnds 1 S' K) = atEnds 1 S' (atEnds S 1 K) := by
  simp [atEnds, Matrix.mul_assoc]

/-- **The same step at both ends multiplies the relation by its determinant.** -/
theorem shared (S : Matrix (Fin 2) (Fin 2) R) : atEnds S S (equal R) = S.det • equal R := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [atEnds, equal, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

/-- A distinction that is not a plain `1` or `−1` has determinant `−1`. -/
theorem distinction_det {F : Type*} [Field F] {S : Matrix (Fin 2) (Fin 2) F} (h : S * S = 1) (h1 : S ≠ 1) (h2 : S ≠ -1) :
    S.det = -1 := by
  have a := congrFun (congrFun h 0) 0
  have b := congrFun (congrFun h 0) 1
  have c := congrFun (congrFun h 1) 0
  have d := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a b c d
  rw [Matrix.det_fin_two]
  by_cases t : S 0 0 + S 1 1 = 0
  · linear_combination S 0 0 * t - a
  · exfalso
    have z1 : S 0 1 = 0 := (mul_eq_zero.1 (show S 0 1 * (S 0 0 + S 1 1) = 0 by linear_combination b)).resolve_right t
    have z2 : S 1 0 = 0 := (mul_eq_zero.1 (show S 1 0 * (S 0 0 + S 1 1) = 0 by linear_combination c)).resolve_right t
    rw [z1] at a d
    have e : S 0 0 = S 1 1 := by
      have : (S 0 0 - S 1 1) * (S 0 0 + S 1 1) = 0 := by linear_combination a - d
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right t)
    have f : (S 0 0 - 1) * (S 0 0 + 1) = 0 := by linear_combination a
    rcases mul_eq_zero.1 f with g | g
    · apply h1; ext i j; fin_cases i <;> fin_cases j <;> simp [z1, z2, ← e, sub_eq_zero.1 g]
    · apply h2; ext i j; fin_cases i <;> fin_cases j <;> simp [z1, z2, ← e, eq_neg_of_add_eq_zero_left g]

/-- **Every distinction disagrees with itself at the two ends of a shared port.** -/
theorem shared_distinction {F : Type*} [Field F] {S : Matrix (Fin 2) (Fin 2) F} (h : S * S = 1) (h1 : S ≠ 1) (h2 : S ≠ -1) :
    atEnds S S (equal F) = -equal F := by
  rw [shared, distinction_det h h1 h2, neg_one_smul]

/-- `x + y = 0`: negations disagree and reciprocals agree. -/
theorem sum_zero : atEnds (pastPlus 0) (pastPlus 0) !![0, 1; 1, 0] = -(!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) R) ∧
    atEnds (pastTimes 1) (pastTimes 1) !![0, 1; 1, 0] = (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) R) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [atEnds, pastPlus, pastTimes, Matrix.mul_apply, Fin.sum_univ_two]

/-- `x y = 1`: negations agree and reciprocals disagree. -/
theorem product_one : atEnds (pastPlus 0) (pastPlus 0) !![1, 0; 0, -1] = (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) R) ∧
    atEnds (pastTimes 1) (pastTimes 1) !![1, 0; 0, -1] = -(!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) R) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [atEnds, pastPlus, pastTimes, Matrix.mul_apply, Fin.sum_univ_two]

/-- `x y = −1`: both agree. -/
theorem product_neg_one : atEnds (pastPlus 0) (pastPlus 0) !![1, 0; 0, 1] = (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) ∧
    atEnds (pastTimes 1) (pastTimes 1) !![1, 0; 0, 1] = (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [atEnds, pastPlus, pastTimes, Matrix.mul_apply, Fin.sum_univ_two]

/-- **A port that holds `k` is a certain relation**: this mixture of `g`, which negates the bottom, and `h`, the reciprocal, leaves `(k, 1)` as it is. -/
theorem holds {F : Type*} [Field F] {k : F} (hk : k ^ 2 + 1 ≠ 0) :
    (((k ^ 2 - 1) / (k ^ 2 + 1)) • !![1, 0; 0, -1] + ((2 * k) / (k ^ 2 + 1)) • pastTimes 1) *ᵥ ![k, 1] = ![k, 1] := by
  ext i; fin_cases i <;> simp [pastTimes, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring

end Distinctions.Ports
