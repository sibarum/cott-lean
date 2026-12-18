import Mathlib.Tactic

/-!
# Twisted pairs: four integers that turn three-dimensional space

The family every candidate here is measured against. Four integers `w + x·i + y·j + z·k` with

```
i² = a,   j² = b,   k = i·j = −j·i
```

for integer parameters `a` and `b`. `(a, b) = (−1, −1)` is Hamilton's quaternions. Each member is a pair of
elements of the quadratic ring `ℤ[√a]`, `(w + x·i) + (y + z·i)·j`, multiplied with `j·u = conj u · j`: the
product is *twisted* by the conjugation. That twist is the whole source of non-commutativity: the quadratic
ring commutes, and the pairs do not.

Nothing is divided. The inverse of `q` is taken as its conjugate `q̄`, and `q·q̄` is the integer `N(q)`, kept
as a scale beside the turn rather than divided out.

## What is proved

* `mul_assoc'`, `star_mul`, `mul_star`, `star_mul_self`, `nrm_mul`: the product is associative, the conjugate
  reverses it, `q·q̄ = q̄·q = N(q)` with `N = w² − a·x² − b·y² + a·b·z²`, and `N` is multiplicative, for every
  `(a, b)`.
* `turn q v = q·v·q̄`, the sandwich. It keeps vectors vectors (`turn_w`), multiplies the norm of a vector by
  `N(q)²` (`nrm_turn`), and composes as the product does: `turn (p·q) = turn p ∘ turn q` (`turn_mul`). So the
  turns compose in order, and order matters (`hamilton_order`, `eisenstein_order`).
* `turn_star_turn`: turning by `q̄` after `q` gives `N(q)²` times what was there. **This is the undo**, with
  the scale kept.
* `turn_injective`: where `N(q) ≠ 0` the turn loses nothing.
* **A chart without singularities** (`definite_nrm_eq_zero`, `definite_turn_injective`). When `a < 0` and
  `b < 0` the only element of norm `0` is `0` itself, so every nonzero quadruple turns space and loses
  nothing. There is no gimbal lock and no excluded angle: the only element left out is `0`.
* **A chart with singularities** (`split_null`, `split_collapse`). At `(a, b) = (−1, 1)`, the split
  quaternions, `1 + j` has norm `0` and its turn sends `j` to `0`. These are Lorentz maps of 2+1, not rotations,
  and their null cone is where the chart collapses.
* **Exact turns** (`hamilton_quarter`, `eisenstein_sixth`, `eisenstein_turn_j`). In Hamilton's integers
  `1 + k` is a quarter turn about `k`: `(1 + k)⁴ = −4`. In the Eisenstein member `(−3, −1)`, `3 + i` is a
  sixth of a turn about `i`: `(3 + i)⁶ = −1728`, and it carries `j` to `(6·j + 6·k)/12`, which is
  `cos 60°·j + sin 60°·k/√3`, `k/√3` being the unit along `k` there.
-/

namespace OrientationAlgebras

/-- `w + x·i + y·j + z·k`, with `i² = a`, `j² = b` and `k = i·j = −j·i`. -/
@[ext] structure Quat (a b : ℤ) where
  w : ℤ
  x : ℤ
  y : ℤ
  z : ℤ
deriving DecidableEq, Repr

namespace Quat

variable {a b : ℤ}

/-- The product, from `i² = a`, `j² = b`, `k = i·j = −j·i`. Then `k² = −a·b`, `j·k = −b·i`, `k·j = b·i`,
`k·i = −a·j` and `i·k = a·j`. -/
def mul (p q : Quat a b) : Quat a b :=
  ⟨p.w * q.w + a * p.x * q.x + b * p.y * q.y - a * b * p.z * q.z,
   p.w * q.x + p.x * q.w - b * p.y * q.z + b * p.z * q.y,
   p.w * q.y + p.y * q.w + a * p.x * q.z - a * p.z * q.x,
   p.w * q.z + p.z * q.w + p.x * q.y - p.y * q.x⟩

/-- The conjugate, which negates `i`, `j` and `k`. -/
def star (q : Quat a b) : Quat a b := ⟨q.w, -q.x, -q.y, -q.z⟩

/-- The norm `q·q̄`. -/
def nrm (q : Quat a b) : ℤ := q.w ^ 2 - a * q.x ^ 2 - b * q.y ^ 2 + a * b * q.z ^ 2

/-- An integer as an element. -/
def scalar (n : ℤ) : Quat a b := ⟨n, 0, 0, 0⟩

/-- Scaling by an integer. -/
def smul (n : ℤ) (q : Quat a b) : Quat a b := ⟨n * q.w, n * q.x, n * q.y, n * q.z⟩

/-! ## The algebra -/

theorem mul_assoc' (p q r : Quat a b) : mul (mul p q) r = mul p (mul q r) := by
  ext <;> simp only [mul] <;> ring

theorem star_star (q : Quat a b) : star (star q) = q := by
  ext <;> simp [star]

theorem star_mul (p q : Quat a b) : star (mul p q) = mul (star q) (star p) := by
  ext <;> simp only [star, mul] <;> ring

theorem mul_star (q : Quat a b) : mul q (star q) = scalar (nrm q) := by
  ext <;> simp only [mul, star, scalar, nrm] <;> ring

theorem star_mul_self (q : Quat a b) : mul (star q) q = scalar (nrm q) := by
  ext <;> simp only [mul, star, scalar, nrm] <;> ring

/-- **The norm is multiplicative**, for every `(a, b)`. -/
theorem nrm_mul (p q : Quat a b) : nrm (mul p q) = nrm p * nrm q := by
  simp only [nrm, mul]; ring

theorem mul_scalar (q : Quat a b) (n : ℤ) : mul q (scalar n) = smul n q := by
  ext <;> simp only [mul, scalar, smul] <;> ring

theorem scalar_mul (q : Quat a b) (n : ℤ) : mul (scalar n) q = smul n q := by
  ext <;> simp only [mul, scalar, smul] <;> ring

theorem smul_mul (n : ℤ) (p q : Quat a b) : mul (smul n p) q = smul n (mul p q) := by
  ext <;> simp only [mul, smul] <;> ring

theorem smul_smul' (m n : ℤ) (q : Quat a b) : smul m (smul n q) = smul (m * n) q := by
  ext <;> simp only [smul] <;> ring

/-! ## Turning by a sandwich -/

/-- The turn by `q`: `v ↦ q·v·q̄`. -/
def turn (q v : Quat a b) : Quat a b := mul (mul q v) (star q)

/-- The scalar part is only scaled, so a vector (scalar part `0`) stays a vector. -/
theorem turn_w (q v : Quat a b) : (turn q v).w = nrm q * v.w := by
  simp only [turn, mul, star, nrm]; ring

/-- **The norm of a turned vector is multiplied by `N(q)²`.** -/
theorem nrm_turn (q v : Quat a b) : nrm (turn q v) = nrm q ^ 2 * nrm v := by
  rw [turn, nrm_mul, nrm_mul]
  simp only [nrm, star]; ring

/-- **Turns compose as the product does**, in order. -/
theorem turn_mul (p q v : Quat a b) : turn (mul p q) v = turn p (turn q v) := by
  simp only [turn, star_mul, mul_assoc']

/-- **The undo**: turning by `q̄` after `q` gives back `N(q)²` times the original. -/
theorem turn_star_turn (q v : Quat a b) : turn (star q) (turn q v) = smul (nrm q ^ 2) v := by
  ext <;> simp only [turn, mul, star, smul, nrm] <;> ring

theorem smul_cancel {n : ℤ} (hn : n ≠ 0) {u v : Quat a b} (h : smul n u = smul n v) : u = v := by
  simp only [smul, mk.injEq] at h
  ext
  · exact mul_left_cancel₀ hn h.1
  · exact mul_left_cancel₀ hn h.2.1
  · exact mul_left_cancel₀ hn h.2.2.1
  · exact mul_left_cancel₀ hn h.2.2.2

/-- **Where `N(q) ≠ 0` the turn loses nothing.** -/
theorem turn_injective {q : Quat a b} (hq : nrm q ≠ 0) {u v : Quat a b} (h : turn q u = turn q v) :
    u = v := by
  have := congrArg (turn (star q)) h
  rw [turn_star_turn, turn_star_turn] at this
  exact smul_cancel (pow_ne_zero 2 hq) this

/-! ## No singularities when the form is definite -/

/-- **When `a < 0` and `b < 0`, only `0` has norm `0`.** -/
theorem definite_nrm_eq_zero (ha : a < 0) (hb : b < 0) {q : Quat a b} (h : nrm q = 0) :
    q = ⟨0, 0, 0, 0⟩ := by
  simp only [nrm] at h
  have hx : 0 ≤ (-a - 1) * q.x ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
  have hy : 0 ≤ (-b - 1) * q.y ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
  have hab : 1 ≤ a * b := by nlinarith
  have hz : 0 ≤ (a * b - 1) * q.z ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
  have hw2 := sq_nonneg q.w
  have hx2 := sq_nonneg q.x
  have hy2 := sq_nonneg q.y
  have hz2 := sq_nonneg q.z
  ext
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- **A chart without singularities**: in a definite member every nonzero quadruple turns space and loses
nothing. -/
theorem definite_turn_injective (ha : a < 0) (hb : b < 0) {q : Quat a b} (hq : q ≠ ⟨0, 0, 0, 0⟩)
    {u v : Quat a b} (h : turn q u = turn q v) : u = v :=
  turn_injective (fun h0 => hq (definite_nrm_eq_zero ha hb h0)) h

end Quat

open Quat

/-! ## Three members -/

/-- Hamilton's quaternions. -/
abbrev Hamilton := Quat (-1) (-1)

/-- The Eisenstein member: `i² = −3`, the `√−3` of the hexagonal lattice, and `j² = −1`. -/
abbrev Eisenstein := Quat (-3) (-1)

/-- The split quaternions, `i² = −1`, `j² = 1`: indefinite. -/
abbrev Split := Quat (-1) 1

/-- **Order matters** in Hamilton's integers: a quarter turn about `i` and one about `j`, applied to `i`. -/
theorem hamilton_order :
    turn (⟨1, 1, 0, 0⟩ : Hamilton) (turn ⟨1, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩) ≠
      turn (⟨1, 0, 1, 0⟩ : Hamilton) (turn ⟨1, 1, 0, 0⟩ ⟨0, 1, 0, 0⟩) := by
  decide

/-- **Order matters** in the Eisenstein member too. -/
theorem eisenstein_order :
    turn (⟨3, 1, 0, 0⟩ : Eisenstein) (turn ⟨1, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩) ≠
      turn (⟨1, 0, 1, 0⟩ : Eisenstein) (turn ⟨3, 1, 0, 0⟩ ⟨0, 1, 0, 0⟩) := by
  decide

/-- In Hamilton's integers `1 + k` is a quarter turn: its fourth power is a scalar. -/
theorem hamilton_quarter :
    let q : Hamilton := ⟨1, 0, 0, 1⟩
    mul q (mul q (mul q q)) = scalar (-4) := by
  decide

/-- In the Eisenstein member `3 + i` is a sixth of a turn: its sixth power is a scalar. -/
theorem eisenstein_sixth :
    let q : Eisenstein := ⟨3, 1, 0, 0⟩
    mul q (mul q (mul q (mul q (mul q q)))) = scalar (-1728) := by
  decide

/-- `3 + i` carries `j` to `6·j + 6·k`, with scale `N = 12`: `cos 60°·j + sin 60°·(k/√3)`. -/
theorem eisenstein_turn_j :
    turn (⟨3, 1, 0, 0⟩ : Eisenstein) ⟨0, 0, 1, 0⟩ = ⟨0, 0, 6, 6⟩ ∧ nrm (⟨3, 1, 0, 0⟩ : Eisenstein) = 12 := by
  decide

/-- In the split quaternions `1 + j` has norm `0`. -/
theorem split_null : nrm (⟨1, 0, 1, 0⟩ : Split) = 0 := by decide

/-- **A singularity**: the turn by `1 + j` sends the nonzero vector `j` to `0`. -/
theorem split_collapse : turn (⟨1, 0, 1, 0⟩ : Split) ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 0⟩ := by decide

end OrientationAlgebras
