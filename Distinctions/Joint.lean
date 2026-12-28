import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# A joint question from + and ×

The questions `M = c g − s a h` and `W = b g` (`CliffordMachine/ThreeOutcomes.lean`) are about two ports at once, `x = p/q` and `t = r/s`. A joint
state or outcome of the two is a table of four numbers, one for each of `p r`, `p s`, `q r`, `q s`. Let `c : s` be `k² − 1 : 2 k`, so that a
port `t` which holds `k` is the certain relation (`Ports.holds`).

* **Two of the outcomes are relations made by a chain of `+` and `×`** (`chain`): `t × k = τ`, `v + 1 = τ`, `v × w = 2`, `w + 1 = x`. The chain says
  `x (k t − 1) = k t + 1`. Its table and that with `−x` are the outcomes `M = 1`, `W = ∓1` (`related_first`, `related_second`, `opposite_first`,
  `opposite_second`). The other two, with `M = −1`, are plain values at each port (`apart_first`, `never_first`).
* **With `k` in the port `t`** the four read `2 k p`, `(k² − 1) p ± (k² + 1) q` and `0` off the pair `(p, q)` (`read_apart`, `read_related`,
  `read_opposite`, `read_never`): three outcomes, and one that never occurs. For `2` they are `4 p` and `3 p ± 5 q`.
* **Two relations exclude each other when the loop through both is a distinction**: go out by one and back by the other, and the step has trace `0`
  exactly when, not being a plain number, it returns after two rounds (`returns_iff`). No tables are added.
* **That the four are all there is does add tables** (`complete`): every table is the sum of its parts along the four. This is where adding comes in.
-/

namespace Distinctions.Joint

open Matrix

variable {R : Type*} [CommRing R]

/-- `g`, and also `a` for the other port: it negates the bottom of the pair. -/
def neg (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, -1]

/-- `h`, and also `b` for the other port: it exchanges top and bottom. -/
def swap (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0, 1; 1, 0]

/-- `M` on a table, times `k² + 1`: `(k² − 1) g − 2 k a h`. The left index is the port `x`, the right the port `t`. -/
def first (k : R) (K : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  (k ^ 2 - 1) • (K * neg R) - (2 * k) • (neg R * K * swap R)

/-- `W = b g` on a table. -/
def second (K : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R := swap R * K * neg R

/-- `x (k t − 1) − (k t + 1)`. -/
def related (k : R) : Matrix (Fin 2) (Fin 2) R := !![k, -1; -k, -1]

/-- The same with `−x`. -/
def opposite (k : R) : Matrix (Fin 2) (Fin 2) R := !![k, -1; k, 1]

/-- A plain value at each port. -/
def apart (k : R) : Matrix (Fin 2) (Fin 2) R := !![1, k; 0, 0]

/-- The other one. -/
def never (k : R) : Matrix (Fin 2) (Fin 2) R := !![0, 0; 1, -k]

local macro "table" : tactic => `(tactic| (
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [first, second, related, opposite, apart, never, neg, swap, Matrix.mul_apply, Fin.sum_univ_two] <;> ring))

/-- **The chain of `×`, `+`, `×`, `+`**, with `k`, `1`, `2`, `1` at its free ports. -/
theorem chain {k t τ v w x : R} (h1 : t * k = τ) (h2 : v + 1 = τ) (h3 : v * w = 2) (h4 : w + 1 = x) :
    x * (k * t - 1) = k * t + 1 := by
  subst h4; linear_combination h3 + w * h1 - w * h2

theorem related_first (k : R) : first k (related k) = (k ^ 2 + 1) • related k := by table
theorem opposite_first (k : R) : first k (opposite k) = (k ^ 2 + 1) • opposite k := by table
theorem apart_first (k : R) : first k (apart k) = -((k ^ 2 + 1) • apart k) := by table
theorem never_first (k : R) : first k (never k) = -((k ^ 2 + 1) • never k) := by table
theorem related_second (k : R) : second (related k) = -related k := by table
theorem opposite_second (k : R) : second (opposite k) = opposite k := by table

/-- What a table reads off the pair `(p, q)` when the port `t` holds `k`. -/
def read (k : R) (K : Matrix (Fin 2) (Fin 2) R) (p q : R) : R := p * (K 0 0 * k + K 0 1) + q * (K 1 0 * k + K 1 1)

theorem read_apart (k p q : R) : read k (apart k) p q = 2 * k * p := by simp [read, apart]; ring
theorem read_related (k p q : R) : read k (related k) p q = (k ^ 2 - 1) * p - (k ^ 2 + 1) * q := by simp [read, related]; ring
theorem read_opposite (k p q : R) : read k (opposite k) p q = (k ^ 2 - 1) * p + (k ^ 2 + 1) * q := by simp [read, opposite]; ring

/-- **The fourth never occurs.** -/
theorem read_never (k p q : R) : read k (never k) p q = 0 := by simp [read, never]

/-- **A step that is not a plain number has trace `0` exactly when it returns after two rounds**, up to size. -/
theorem returns_iff {F : Type*} [Field F] (S : Matrix (Fin 2) (Fin 2) F) (hS : ∀ z : F, S ≠ z • 1) :
    S.trace = 0 ↔ ∃ z : F, S * S = z • 1 := by
  rw [Matrix.trace_fin_two]
  constructor
  · intro h
    refine ⟨-S.det, ?_⟩
    have e : S 1 1 = -S 0 0 := by linear_combination h
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, e] <;> ring
  · rintro ⟨z, h⟩
    by_contra t
    have b := congrFun (congrFun h 0) 1
    have c := congrFun (congrFun h 1) 0
    have a := congrFun (congrFun h 0) 0
    have d := congrFun (congrFun h 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at a b c d
    have z1 : S 0 1 = 0 := (mul_eq_zero.1 (show S 0 1 * (S 0 0 + S 1 1) = 0 by linear_combination b)).resolve_right t
    have z2 : S 1 0 = 0 := (mul_eq_zero.1 (show S 1 0 * (S 0 0 + S 1 1) = 0 by linear_combination c)).resolve_right t
    have e : S 0 0 = S 1 1 := by
      have : (S 0 0 - S 1 1) * (S 0 0 + S 1 1) = 0 := by linear_combination a - d
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right t)
    exact hS (S 0 0) (by ext i j; fin_cases i <;> fin_cases j <;> simp [z1, z2, ← e])

/-- **The four exclude each other**: out by one and back by another, the step has trace `0`. -/
theorem exclude (k : R) : ((related k)ᵀ * opposite k).trace = 0 ∧ ((related k)ᵀ * apart k).trace = 0 ∧
    ((opposite k)ᵀ * apart k).trace = 0 ∧ ((related k)ᵀ * never k).trace = 0 ∧ ((opposite k)ᵀ * never k).trace = 0 ∧
    ((apart k)ᵀ * never k).trace = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.trace_fin_two, related, opposite, apart, never, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **The four are all there is**: every table is the sum of its parts along them. Here tables are added. -/
theorem complete (k : R) (K : Matrix (Fin 2) (Fin 2) R) : (2 * (k ^ 2 + 1)) • K =
    ((related k)ᵀ * K).trace • related k + ((opposite k)ᵀ * K).trace • opposite k +
      (2 * ((apart k)ᵀ * K).trace) • apart k + (2 * ((never k)ᵀ * K).trace) • never k := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace_fin_two, related, opposite, apart, never, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end Distinctions.Joint
