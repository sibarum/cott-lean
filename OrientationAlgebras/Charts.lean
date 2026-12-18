import OrientationAlgebras.Exact

/-!
# The classical charts are quotients, and each quotient adds a singularity

The pairs have one excluded element, `0`. In a definite member every other quadruple turns space and loses
nothing (`definite_turn_injective`). The classical charts read three numbers off a quadruple, and each reading is
a quotient that throws away a magnitude. Where that magnitude is `0` there is nothing left to read. Those places
are the charts' singularities. The rotation there is an ordinary one, and the pair holds it.

## The Rodrigues vector `g = v/w`

The quotient of the vector part by the scalar part. Kept unquotiented, it is the pair `(v, w)`.

* `cosNum_add_nrm`: `c + N = 2w²`, in every member. So **the hole `w = 0` is exactly the half turns**
  (`hole_iff_half`). In a definite member these are rotations like any other: `i` is one, with norm `1`
  (`hamilton_i_in_hole`).
* `rodrigues_size`: `V·(c + N) = w²·(N − c)`, which is `|g|² = V/w² = (N − c)/(c + N)` with nothing divided. As the
  turn nears a half turn, `c + N → 0` and `g` grows without bound, though the rotation does not change
  abruptly. `rodrigues_approach` gives the family `1 + n·i`: `|g|² = n²`, while `(c + N)/N = 2/(1 + n²)`.
* `rod_turn`: two pairs with the same `g` (compared by cross-multiplying, `sameRod`) turn alike up to scale. So
  the quotient forgets only the scale, and the rotation can be read from `g` where `g` exists.
* `mul_w`: the scalar part of a product is `w·w' − v·v'`. So the product of two charted rotations falls in the
  hole exactly when `g·g' = 1`. `compose_hole`: the square of the quarter turn `1 + i` is the half turn `2i`.
  The chart is not closed under composition. The pairs are.

## Euler angles, `z`, then `y`, then `z`

In Hamilton's integers, write a rotation about `k` as `a + b·k` and one about `j` as `c + d·j` (half-angle
cosine and sine, unquotiented). The Euler chart multiplies three of them (`euler`).

* `euler_eq`: the product is `P + Q·j`, with `P = c·(A·E)` and `Q = d·(A·Ē)` Gaussian integers in `k`, where
  `A = a + b·k` and `E = e + f·k`. That is the pair over `ℤ[k]` of `Twisted.lean`. The Euler angles read the
  arguments of the two halves, `arg P = (α + γ)/2` and `arg Q = (α − γ)/2`, and `β` from `|Q|/|P|`.
* `nrm_euler`: `N = (a² + b²)(c² + d²)(e² + f²)`. The rotation never degenerates at the lock.
* **Gimbal lock** (`gimbal_lock`). Turn the first angle forward by `Z = s + t·k` and the third back by the same
  amount. That leaves the rotation unchanged (up to the scale `|Z|²`) **exactly when `d = 0`**, the middle angle
  `0`. There `Q = 0` and its argument, `α − γ`, cannot be read (`lock_iff`). `gimbal_example`: `α = 90°, γ = 0`
  and `α = 0, γ = 90°` give the same rotation.
* **The other lock** (`gimbal_lock_flip`). Turn the first and third angles the same way. That leaves the rotation
  unchanged exactly when `c = 0`, the middle angle `180°`, where `P = 0` (`flip_iff`).

Established, not formalized: no chart of three numbers can cover every rotation without a singularity, because
the rotations form a compact 3-manifold, which is not an open subset of `ℝ³`. The pairs escape this by using
four numbers and keeping the scale.
-/

namespace OrientationAlgebras

namespace Quat

variable {a b : ℤ}

/-! ## The Rodrigues vector -/

/-- The form on vector parts: `vn q = dotV q q`. -/
def dotV (p q : Quat a b) : ℤ := -a * p.x * q.x - b * p.y * q.y + a * b * p.z * q.z

theorem vn_eq_dotV (q : Quat a b) : vn q = dotV q q := by
  simp only [vn, dotV]; ring

/-- **`c + N = 2w²`**, in every member. -/
theorem cosNum_add_nrm (q : Quat a b) : cosNum q + nrm q = 2 * q.w ^ 2 := by
  simp only [cosNum, nrm, vn]; ring

/-- **The Rodrigues hole is exactly the half turns.** -/
theorem hole_iff_half (q : Quat a b) : q.w = 0 ↔ IsHalf q := by
  have h := cosNum_add_nrm q
  constructor
  · intro hw
    simp only [IsHalf]
    rw [hw] at h
    linarith
  · intro hh
    simp only [IsHalf] at hh
    have : q.w ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (by norm_num) |>.mp this

/-- **The size of `g`**: `|g|² = V/w² = (N − c)/(c + N)`, cross-multiplied. -/
theorem rodrigues_size (q : Quat a b) :
    vn q * (cosNum q + nrm q) = q.w ^ 2 * (nrm q - cosNum q) := by
  simp only [cosNum, nrm, vn]; ring

/-- Same Rodrigues vector, by cross-multiplying: `v/w = v'/w'`. -/
def sameRod (p q : Quat a b) : Prop := smul q.w p = smul p.w q

theorem turn_smul (n : ℤ) (p v : Quat a b) : turn (smul n p) v = smul (n ^ 2) (turn p v) := by
  ext <;> simp only [turn, mul, star, smul] <;> ring

/-- **The Rodrigues vector determines the rotation**: pairs with the same `g` turn alike, up to scale. -/
theorem rod_turn {p q : Quat a b} (h : sameRod p q) (v : Quat a b) :
    smul (q.w ^ 2) (turn p v) = smul (p.w ^ 2) (turn q v) := by
  rw [← turn_smul, ← turn_smul, h]

/-- The scalar part of a product: `w·w' − v·v'`. -/
theorem mul_w (p q : Quat a b) : (mul p q).w = p.w * q.w - dotV p q := by
  simp only [mul, dotV]; ring

/-- **Composition leaves the chart** exactly when `g·g' = 1`. -/
theorem compose_hole_iff (p q : Quat a b) : (mul p q).w = 0 ↔ dotV p q = p.w * q.w := by
  rw [mul_w]; constructor <;> intro h <;> linarith

end Quat

open Quat

/-- `i` is in the Rodrigues hole: a half turn of norm `1`, which the pair turns without loss. -/
theorem hamilton_i_in_hole :
    (⟨0, 1, 0, 0⟩ : Hamilton).w = 0 ∧ IsHalf (⟨0, 1, 0, 0⟩ : Hamilton) ∧ nrm (⟨0, 1, 0, 0⟩ : Hamilton) = 1 := by
  decide

/-- **Approaching the hole**: `1 + n·i` has `|g|² = n²`, while `c + N = 2` against `N = 1 + n²`. -/
theorem rodrigues_approach (n : ℤ) :
    vn (⟨1, n, 0, 0⟩ : Hamilton) = n ^ 2 ∧ cosNum (⟨1, n, 0, 0⟩ : Hamilton) + nrm (⟨1, n, 0, 0⟩ : Hamilton) = 2 ∧
      nrm (⟨1, n, 0, 0⟩ : Hamilton) = 1 + n ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [vn, cosNum, nrm] <;> ring

/-- **The chart is not closed under composition**: two quarter turns `1 + i`, each in the chart, compose to the
half turn `2i`, which is not. -/
theorem compose_hole :
    (⟨1, 1, 0, 0⟩ : Hamilton).w ≠ 0 ∧ mul (⟨1, 1, 0, 0⟩ : Hamilton) ⟨1, 1, 0, 0⟩ = ⟨0, 2, 0, 0⟩ := by
  decide

/-! ## Euler angles -/

/-- A rotation about `k`: `a + b·k`. -/
def rotZ (a b : ℤ) : Hamilton := ⟨a, 0, 0, b⟩

/-- A rotation about `j`: `c + d·j`. -/
def rotY (c d : ℤ) : Hamilton := ⟨c, 0, d, 0⟩

/-- The Euler chart: `z`, then `y`, then `z`. -/
def euler (a b c d e f : ℤ) : Hamilton := mul (mul (rotZ a b) (rotY c d)) (rotZ e f)

/-- **The Euler product is a pair over `ℤ[k]`**: `P = c·(A·E)` in `w, z` and `Q = d·(A·Ē)` in `y, −x`. -/
theorem euler_eq (a b c d e f : ℤ) :
    euler a b c d e f = ⟨c * (a * e - b * f), d * (a * f - b * e), d * (a * e + b * f), c * (a * f + b * e)⟩ := by
  ext <;> simp only [euler, rotZ, rotY, mul] <;> ring

/-- The rotation never degenerates: its norm is the product of the three. -/
theorem nrm_euler (a b c d e f : ℤ) :
    nrm (euler a b c d e f) = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) * (e ^ 2 + f ^ 2) := by
  rw [euler_eq]; simp only [nrm]; ring

theorem sq_add_sq_pos {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) : 0 < a ^ 2 + b ^ 2 := by
  rcases h with h | h
  · positivity
  · positivity

/-- **The lock is where `Q` vanishes**, so `α − γ` cannot be read: exactly when `d = 0`. -/
theorem lock_iff {a b c d e f : ℤ} (hA : a ≠ 0 ∨ b ≠ 0) (hE : e ≠ 0 ∨ f ≠ 0) :
    (euler a b c d e f).x = 0 ∧ (euler a b c d e f).y = 0 ↔ d = 0 := by
  rw [euler_eq]
  constructor
  · rintro ⟨hx, hy⟩
    have key : d ^ 2 * ((a ^ 2 + b ^ 2) * (e ^ 2 + f ^ 2)) = 0 := by
      linear_combination (d * (a * f - b * e)) * hx + (d * (a * e + b * f)) * hy
    have hpos : 0 < (a ^ 2 + b ^ 2) * (e ^ 2 + f ^ 2) := mul_pos (sq_add_sq_pos hA) (sq_add_sq_pos hE)
    exact pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp key).resolve_right hpos.ne')
  · rintro rfl
    simp

/-- **The other lock is where `P` vanishes**, so `α + γ` cannot be read: exactly when `c = 0`. -/
theorem flip_iff {a b c d e f : ℤ} (hA : a ≠ 0 ∨ b ≠ 0) (hE : e ≠ 0 ∨ f ≠ 0) :
    (euler a b c d e f).w = 0 ∧ (euler a b c d e f).z = 0 ↔ c = 0 := by
  rw [euler_eq]
  constructor
  · rintro ⟨hw, hz⟩
    have key : c ^ 2 * ((a ^ 2 + b ^ 2) * (e ^ 2 + f ^ 2)) = 0 := by
      linear_combination (c * (a * e - b * f)) * hw + (c * (a * f + b * e)) * hz
    have hpos : 0 < (a ^ 2 + b ^ 2) * (e ^ 2 + f ^ 2) := mul_pos (sq_add_sq_pos hA) (sq_add_sq_pos hE)
    exact pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp key).resolve_right hpos.ne')
  · rintro rfl
    simp

/-- **Gimbal lock.** Turning the first angle forward by `Z = s + t·k` and the third back by `Z` leaves the rotation
unchanged, up to the scale `|Z|²`, exactly when the middle angle is `0`. -/
theorem gimbal_lock {a b c d e f s t : ℤ} (hA : a ≠ 0 ∨ b ≠ 0) (hE : e ≠ 0 ∨ f ≠ 0) (ht : t ≠ 0) :
    euler (a * s - b * t) (a * t + b * s) c d (s * e + t * f) (s * f - t * e) =
      smul (s ^ 2 + t ^ 2) (euler a b c d e f) ↔ d = 0 := by
  rw [euler_eq, euler_eq]
  constructor
  · intro h
    have hx := congrArg Quat.x h
    have hy := congrArg Quat.y h
    simp only [smul] at hx hy
    have key : d ^ 2 * (4 * t ^ 2 * (s ^ 2 + t ^ 2) * ((a ^ 2 + b ^ 2) * (e ^ 2 + f ^ 2))) = 0 := by
      linear_combination
        (d * ((a * s - b * t) * (s * f - t * e) - (a * t + b * s) * (s * e + t * f)) -
            (s ^ 2 + t ^ 2) * (d * (a * f - b * e))) * hx +
        (d * ((a * s - b * t) * (s * e + t * f) + (a * t + b * s) * (s * f - t * e)) -
            (s ^ 2 + t ^ 2) * (d * (a * e + b * f))) * hy
    have hpos : 0 < 4 * t ^ 2 * (s ^ 2 + t ^ 2) * ((a ^ 2 + b ^ 2) * (e ^ 2 + f ^ 2)) := by
      have := sq_add_sq_pos (a := s) (b := t) (Or.inr ht)
      have := mul_pos (sq_add_sq_pos hA) (sq_add_sq_pos hE)
      positivity
    exact pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp key).resolve_right hpos.ne')
  · rintro rfl
    ext <;> simp only [smul] <;> ring

/-- **The other lock.** Turning the first and third angles the same way by `Z` leaves the rotation unchanged, up
to the scale `|Z|²`, exactly when the middle angle is `180°`. -/
theorem gimbal_lock_flip {a b c d e f s t : ℤ} (hA : a ≠ 0 ∨ b ≠ 0) (hE : e ≠ 0 ∨ f ≠ 0) (ht : t ≠ 0) :
    euler (a * s - b * t) (a * t + b * s) c d (s * e - t * f) (s * f + t * e) =
      smul (s ^ 2 + t ^ 2) (euler a b c d e f) ↔ c = 0 := by
  rw [euler_eq, euler_eq]
  constructor
  · intro h
    have hw := congrArg Quat.w h
    have hz := congrArg Quat.z h
    simp only [smul] at hw hz
    have key : c ^ 2 * (4 * t ^ 2 * (s ^ 2 + t ^ 2) * ((a ^ 2 + b ^ 2) * (e ^ 2 + f ^ 2))) = 0 := by
      linear_combination
        (c * ((a * s - b * t) * (s * e - t * f) - (a * t + b * s) * (s * f + t * e)) -
            (s ^ 2 + t ^ 2) * (c * (a * e - b * f))) * hw +
        (c * ((a * s - b * t) * (s * f + t * e) + (a * t + b * s) * (s * e - t * f)) -
            (s ^ 2 + t ^ 2) * (c * (a * f + b * e))) * hz
    have hpos : 0 < 4 * t ^ 2 * (s ^ 2 + t ^ 2) * ((a ^ 2 + b ^ 2) * (e ^ 2 + f ^ 2)) := by
      have := sq_add_sq_pos (a := s) (b := t) (Or.inr ht)
      have := mul_pos (sq_add_sq_pos hA) (sq_add_sq_pos hE)
      positivity
    exact pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp key).resolve_right hpos.ne')
  · rintro rfl
    ext <;> simp only [smul] <;> ring

/-- `α = 90°, β = 0, γ = 0` and `α = 0, β = 0, γ = 90°` are the same rotation, the quarter turn `1 + k`. -/
theorem gimbal_example : euler 1 1 1 0 1 0 = euler 1 0 1 0 1 1 ∧ euler 1 1 1 0 1 0 = ⟨1, 0, 0, 1⟩ := by
  decide

end OrientationAlgebras
