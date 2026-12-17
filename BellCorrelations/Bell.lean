import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Bell correlations: what forces the cosine, and what a zero interval cannot do

The parts of `docs/bell-correlations.md` that are mathematics. Nothing here is a claim about which
interpretation of quantum mechanics is right.

* **Linearity forces the cosine** (`cosine_of_linear`). A correlation that is linear in each setting's direction,
  is `−1` whenever the settings agree, and never exceeds `1` in size, is `−cos(a − b)`. The straight line of the
  simplest local model is not linear in the directions (`line_not_linear`).
* **Non-commuting is what allows more than 2** (`chsh_sq`): `S² = 4 − [A, A'][B, B']`, in any ring. If either side's
  two observables commute, `S² = 4` (`chsh_sq_of_commute`).
* **The singlet does it** (`singlet_corr`, `singlet_joint`, `singlet_chsh`): its correlation is `−cos(a − b)`, its
  outcomes follow `joint`, and at the usual four angles `S = −2√2`.
* **The bond is a map** (`bond_flip`, `mean_path`): carried from the left side through the source, a spin comes out
  flipped, and the mean is half the trace of the closed path. Each half alone is completely random (`half_left`,
  `half_right`).
* **What the trace drops sets the violation** (`spin_mul`, `spin_comm`, `singlet_chsh_sq`): two settings multiply to
  `cos(a − b)` and a bivector of size `sin(a − b)`. The bivector is the part that does not commute, and in the singlet
  the mean of `S²` is `4 − 4 sin(a − a') sin(b − b')`, at most `8` (`singlet_chsh_sq_le`).
* **Paths that turn the halves shift the angle and leave the bond intact** (`carried_corr`, `carried_realign`): if one
  half is turned by `g` on its way and the other by `h`, the correlation is `−cos(a − b − (g − h))`. Neither side sees
  it alone (`carried_left`, `carried_right`); the joint record does (`carried_flat_iff`).
* **A record of one half weakens the violation smoothly** (`recorded_chsh_le`, `recorded_chsh_reach`): if the
  environment carries off a record of one half along one direction, of fullness `sin t`, the largest `S²` left in a plane
  through that direction is `8 − 4 sin² t`. It passes the local `4` until the record is complete
  (`recorded_no_threshold`). Noise in every direction at once does have a threshold (`noise_threshold`).
* **What the bond loses, the record gains** (`budget_split`, `budget_le`, `budget_reach`): the same test between one half
  and the record gives at most `S² = 4 sin² t`, so the two shares never pass `8` together and can always reach it. The
  record knows the far half as well as the near one (`record_corr_far`).
* **Two bonds joined at a junction make one bond** (`swapped_path`, `swapped_corr`, `swapped_fix`, `swapped_chsh`): measure
  one half of each of two singlets together, and every outcome leaves the two outer halves, which never met, with a bond at
  full strength. Without the outcome they show nothing (`swapped_unknown`).
* **No-signaling does not pick out the cosine** (`no_signal_left`, `no_signal_right`): with fair outcomes on each side every correlation
  is no-signaling, and one such box reaches `S = 4` (`box_nonneg`, `box_chsh`).
* **Zero interval does not compose** (`back_to_back`, `null_bridge`): two detections, each at zero interval from the
  source, are not at zero interval from each other, and *any* two events share an event at zero interval from both. So a
  transitive relation that holds across every zero interval holds between all events (`pinch_total`).

That a local model cannot give the cosine at all is `no_local_cosine` in `CliffordMachine/Kuramoto.lean`, and the bound
`2√2` is Mathlib's `tsirelson_inequality`.
-/

open Matrix Real
open scoped Kronecker

namespace BellCorrelations

/-! ## Linearity forces the cosine -/

/-- A correlation linear in each of the two setting directions `(cos a, sin a)` and `(cos b, sin b)`. -/
noncomputable def linear (m n p q a b : ℝ) : ℝ :=
  m * cos a * cos b + n * cos a * sin b + p * sin a * cos b + q * sin a * sin b

/-- **Linear, perfectly anticorrelated and bounded by 1 means `−cos(a − b)`.** -/
theorem cosine_of_linear (m n p q : ℝ) (same : ∀ a, linear m n p q a a = -1)
    (le : ∀ a b, |linear m n p q a b| ≤ 1) (a b : ℝ) : linear m n p q a b = -cos (a - b) := by
  unfold linear at *
  have h0 := same 0
  have h1 := same (π / 2)
  have h2 := same (π / 4)
  simp only [cos_zero, sin_zero, cos_pi_div_two, sin_pi_div_two, mul_one, mul_zero, add_zero, zero_add]
    at h0 h1
  rw [cos_pi_div_four, sin_pi_div_four] at h2
  have s2 : √2 / 2 * (√2 / 2) = (1 / 2 : ℝ) := by nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hnp : p = -n := by linear_combination 2 * h2 - h0 - h1 - 2 * (m + n + p + q) * s2
  -- the antisymmetric part would push the size up to `√(1 + n²)`
  have hn : n = 0 := by
    have hz : (⟨1, -n⟩ : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
    have := le 0 (Complex.arg ⟨1, -n⟩)
    rw [Complex.cos_arg hz, Complex.sin_arg] at this
    have hr : 0 < ‖(⟨1, -n⟩ : ℂ)‖ := norm_pos_iff.2 hz
    have hs : ‖(⟨1, -n⟩ : ℂ)‖ ^ 2 = 1 + n ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; ring
    set r := ‖(⟨1, -n⟩ : ℂ)‖
    simp only [cos_zero, sin_zero, h0] at this
    have e : -1 * 1 * (1 / r) + n * 1 * (-n / r) + p * 0 * (1 / r) + q * 0 * (-n / r) = -r := by
      field_simp; linear_combination hs
    rw [e, abs_neg, abs_of_pos hr] at this
    nlinarith [sq_nonneg n]
  rw [cos_sub, hnp, hn, h0, h1]; ring

/-- **The straight line is not linear in the directions**: no choice of coefficients gives `−1 + 2θ/π`. -/
theorem line_not_linear : ¬ ∃ m n p q : ℝ, ∀ θ, 0 ≤ θ → θ ≤ π → linear m n p q 0 θ = -1 + 2 * θ / π := by
  rintro ⟨m, n, p, q, h⟩
  have hπ := pi_pos
  have h0 := h 0 le_rfl hπ.le
  have h1 := h (π / 2) (by linarith) (by linarith)
  have h2 := h (π / 3) (by linarith) (by linarith)
  have e1 : 2 * (π / 2) / π = 1 := by field_simp
  have e2 : 2 * (π / 3) / π = 2 / 3 := by field_simp
  rw [e1] at h1
  rw [e2] at h2
  simp only [linear, cos_zero, sin_zero, cos_pi_div_two, sin_pi_div_two, cos_pi_div_three, mul_one, mul_zero,
    zero_mul, add_zero, zero_add, zero_div] at h0 h1 h2
  rw [h0, h1] at h2
  norm_num at h2

/-! ## Where non-commuting enters -/

section Ring
variable {R : Type*} [Ring R]

/-- The CHSH combination. -/
def chshOp (A A' B B' : R) : R := A * B + A * B' + A' * B - A' * B'

/-- **`S² = 4 − [A, A'][B, B']`**, for observables that square to `1` when each of one side's commutes with each of
the other's. -/
theorem chsh_sq (A A' B B' : R) (a : A * A = 1) (a' : A' * A' = 1) (b : B * B = 1) (b' : B' * B' = 1)
    (h1 : B * A = A * B) (h2 : B' * A = A * B') (h3 : B * A' = A' * B) (h4 : B' * A' = A' * B') :
    chshOp A A' B B' * chshOp A A' B B' = 4 - (A * A' - A' * A) * (B * B' - B' * B) := by
  have k : ∀ X Y Z W : R, Y * Z = Z * Y → X * Y * (Z * W) = X * Z * (Y * W) := fun X Y Z W h => by
    rw [mul_assoc, ← mul_assoc Y, h, mul_assoc Z, ← mul_assoc X]
  simp only [chshOp, mul_add, add_mul, mul_sub, sub_mul, k _ _ _ _ h1, k _ _ _ _ h2, k _ _ _ _ h3, k _ _ _ _ h4,
    a, a', b, b', one_mul, mul_one]
  rw [show (4 : R) = 1 + 1 + 1 + 1 by norm_num]
  abel

/-- **If one side's two observables commute, `S² = 4`**, so nothing exceeds the local bound. -/
theorem chsh_sq_of_commute (A A' B B' : R) (a : A * A = 1) (a' : A' * A' = 1) (b : B * B = 1) (b' : B' * B' = 1)
    (h1 : B * A = A * B) (h2 : B' * A = A * B') (h3 : B * A' = A' * B) (h4 : B' * A' = A' * B')
    (hc : A * A' = A' * A ∨ B * B' = B' * B) : chshOp A A' B B' * chshOp A A' B B' = 4 := by
  rw [chsh_sq A A' B B' a a' b b' h1 h2 h3 h4]
  rcases hc with h | h <;> simp [h]

end Ring

/-! ## Joint outcomes -/

/-- The chance of outcomes `x, y = ±1` when each side is fair and the correlation is `E`. -/
noncomputable def joint (E x y : ℝ) : ℝ := (1 + x * y * E) / 4

/-- **No-signaling, for every correlation**: the right side's chances do not depend on `E`, and so not on the left
setting. -/
theorem no_signal_right (E y : ℝ) : joint E 1 y + joint E (-1) y = 1 / 2 := by unfold joint; ring

/-- The same for the left side. -/
theorem no_signal_left (E x : ℝ) : joint E x 1 + joint E x (-1) = 1 / 2 := by unfold joint; ring

/-- A box that is no-signaling and stronger than quantum mechanics (Popescu–Rohrlich): the outcomes agree unless both
settings are `1`. -/
def box (a b : Fin 2) : ℝ := if a = 1 ∧ b = 1 then -1 else 1

/-- Its chances are chances. -/
theorem box_nonneg (a b : Fin 2) : ∀ x ∈ ({1, -1} : Set ℝ), ∀ y ∈ ({1, -1} : Set ℝ), 0 ≤ joint (box a b) x y := by
  rintro x (rfl | rfl) y (rfl | rfl) <;> unfold joint box <;> split_ifs <;> norm_num

/-- **It reaches `S = 4`**, where quantum mechanics stops at `2√2`. -/
theorem box_chsh : box 0 0 + box 0 1 + box 1 0 - box 1 1 = 4 := by simp [box]; norm_num

/-! ## The singlet -/

/-- Spin along the direction at angle `a` in a plane: `cos a · σ_z + sin a · σ_x`. -/
noncomputable def spin (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cos a, sin a; sin a, -cos a]

/-- The singlet `|01⟩ − |10⟩`, left unnormalized: its squared length is `2`. -/
def singlet : Fin 2 × Fin 2 → ℝ := fun i => !![0, 1; -1, 0] i.1 i.2

theorem singlet_len : singlet ⬝ᵥ singlet = 2 := by
  simp [singlet, dotProduct, Fintype.sum_prod_type]; norm_num

/-- The mean of an observable in the singlet. The squared length is divided out here, once. -/
noncomputable def mean (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) : ℝ :=
  singlet ⬝ᵥ (M *ᵥ singlet) / (singlet ⬝ᵥ singlet)

theorem spin_sq (a : ℝ) : spin a * spin a = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin, Matrix.mul_apply] <;> nlinarith [sin_sq_add_cos_sq a]

/-- **The singlet's correlation is `−cos(a − b)`.** -/
theorem singlet_corr (a b : ℝ) : mean (spin a ⊗ₖ spin b) = -cos (a - b) := by
  rw [mean, singlet_len, cos_sub]
  simp [singlet, spin, dotProduct, mulVec, Fintype.sum_prod_type]
  ring

/-- The projector onto outcome `x = ±1` of `spin a`. -/
noncomputable def proj (a x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 + x • spin a)

/-- **Born's rule on the singlet is `joint`**, so it is no-signaling. -/
theorem singlet_joint (a b x y : ℝ) : mean (proj a x ⊗ₖ proj b y) = joint (-cos (a - b)) x y := by
  rw [mean, singlet_len, cos_sub]
  simp [singlet, proj, spin, joint, dotProduct, mulVec, Fintype.sum_prod_type, Matrix.one_apply]
  ring

/-- **The singlet breaks the local bound**: `S = −2√2` at `0, π/2` against `π/4, −π/4`. -/
theorem singlet_chsh : mean (spin 0 ⊗ₖ spin (π / 4)) + mean (spin 0 ⊗ₖ spin (-(π / 4)))
    + mean (spin (π / 2) ⊗ₖ spin (π / 4)) - mean (spin (π / 2) ⊗ₖ spin (-(π / 4))) = -(2 * √2) := by
  simp only [singlet_corr, cos_sub, cos_neg, sin_neg, cos_zero, sin_zero, cos_pi_div_two, sin_pi_div_two,
    cos_pi_div_four, sin_pi_div_four]
  ring

/-! ## The bond as a map, carried from one side to the other

The singlet read as a matrix: what it does to an observable on its way from the left side, through the source, to the
right. Nothing here mentions time or distance. -/

/-- The singlet as a `2 × 2` matrix. -/
def bond : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- The quarter turn of the plane of settings, the bivector. -/
def turn : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

theorem turn_sq : turn * turn = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn, Matrix.mul_apply]

/-- **Passing through the source flips the spin**, whatever its direction. -/
theorem bond_flip (a : ℝ) : bondᵀ * spin a * bond = -spin a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bond, spin, Matrix.mul_apply]

/-- **The closed path**: the singlet's mean of any pair of observables is half the trace of left, source, right. -/
theorem mean_path (A B : Matrix (Fin 2) (Fin 2) ℝ) : mean (A ⊗ₖ B) = (bondᵀ * A * bond * Bᵀ).trace / 2 := by
  rw [mean, singlet_len]
  simp [singlet, bond, dotProduct, mulVec, Fintype.sum_prod_type, Matrix.trace, Matrix.mul_apply]
  ring

/-- **Each half alone is completely random**: the singlet's mean of any observable of the left side is its mean with
every direction equally likely. -/
theorem half_left (A : Matrix (Fin 2) (Fin 2) ℝ) : mean (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) = A.trace / 2 := by
  rw [mean_path]
  simp [bond, Matrix.trace, Matrix.mul_apply]
  ring

/-- The same for the right side. -/
theorem half_right (B : Matrix (Fin 2) (Fin 2) ℝ) : mean ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ B) = B.trace / 2 := by
  rw [mean_path]
  simp [bond, Matrix.trace, Matrix.mul_apply]

/-- **Two settings multiply to a scalar and a bivector**: the cosine, which the trace keeps, and the sine, which it
drops. -/
theorem spin_mul (a b : ℝ) : spin a * spin b = cos (a - b) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + sin (a - b) • turn := by
  rw [cos_sub, sin_sub]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin, turn, Matrix.mul_apply] <;> ring

/-- **What the trace drops is what does not commute.** -/
theorem spin_comm (a b : ℝ) : spin a * spin b - spin b * spin a = (2 * sin (a - b)) • turn := by
  rw [spin_mul, spin_mul, ← neg_sub a b, cos_neg, sin_neg]
  module

/-- **The dropped part sets the size of the violation**: in the singlet the mean of `S²` is
`4 − 4 sin(a − a') sin(b − b')`, which passes the local `4` exactly when the two sines have opposite signs. -/
theorem singlet_chsh_sq (a a' b b' : ℝ) :
    mean (chshOp (spin a ⊗ₖ 1) (spin a' ⊗ₖ 1) (1 ⊗ₖ spin b) (1 ⊗ₖ spin b') *
      chshOp (spin a ⊗ₖ 1) (spin a' ⊗ₖ 1) (1 ⊗ₖ spin b) (1 ⊗ₖ spin b')) = 4 - 4 * sin (a - a') * sin (b - b') := by
  have comm : ∀ X Y : Matrix (Fin 2) (Fin 2) ℝ, (1 ⊗ₖ Y) * (X ⊗ₖ 1) = (X ⊗ₖ 1) * (1 ⊗ₖ Y) := fun X Y => by
    simp [← Matrix.mul_kronecker_mul]
  have e : ((spin a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (spin a' ⊗ₖ 1) - (spin a' ⊗ₖ 1) * (spin a ⊗ₖ 1)) *
      (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ spin b) * (1 ⊗ₖ spin b') - (1 ⊗ₖ spin b') * (1 ⊗ₖ spin b))
      = (4 * sin (a - a') * sin (b - b')) • (turn ⊗ₖ turn) := by
    have l : (spin a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (spin a' ⊗ₖ 1) - (spin a' ⊗ₖ 1) * (spin a ⊗ₖ 1)
        = (2 * sin (a - a')) • (turn ⊗ₖ 1) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.smul_kronecker, ← spin_comm]
      ext i j; simp [sub_mul]
    have r : ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ spin b) * (1 ⊗ₖ spin b') - (1 ⊗ₖ spin b') * (1 ⊗ₖ spin b)
        = (2 * sin (b - b')) • (1 ⊗ₖ turn) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.kronecker_smul, ← spin_comm]
      ext i j; simp [mul_sub]
    rw [l, r, smul_mul_smul_comm, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
    congr 1; ring
  rw [chsh_sq _ _ _ _ (by simp [← Matrix.mul_kronecker_mul, spin_sq]) (by simp [← Matrix.mul_kronecker_mul, spin_sq])
    (by simp [← Matrix.mul_kronecker_mul, spin_sq]) (by simp [← Matrix.mul_kronecker_mul, spin_sq])
    (comm _ _) (comm _ _) (comm _ _) (comm _ _), e]
  have lin : ∀ c : ℝ, mean (4 - c • (turn ⊗ₖ turn)) = 4 - c * mean (turn ⊗ₖ turn) := fun c => by
    have h4 : (4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) = (4 : ℝ) • 1 := by
      ext i j; simp [Matrix.ofNat_apply, Matrix.one_apply]
    rw [h4, mean, mean, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, singlet_len]
    simp only [smul_eq_mul]; ring
  have ht : mean (turn ⊗ₖ turn) = 1 := by
    rw [mean_path]; simp [bond, turn, Matrix.trace, Matrix.mul_apply]
  rw [lin, ht, mul_one]

/-- **That mean is at most `8`**, the square of `2√2`, for any four settings. -/
theorem singlet_chsh_sq_le (a a' b b' : ℝ) : 4 - 4 * sin (a - a') * sin (b - b') ≤ 8 := by
  have h := abs_mul (sin (a - a')) (sin (b - b'))
  have := mul_le_one₀ (abs_sin_le_one (a - a')) (abs_nonneg _) (abs_sin_le_one (b - b'))
  linarith [neg_abs_le (sin (a - a') * sin (b - b'))]

/-! ## Carrying the halves along paths that turn them

In curved spacetime two distant directions can be compared only by carrying one to the other along a path, and the path
can turn it. Here the turn stays in the plane of the settings, and how far each path turns is given, not computed from
a metric. -/

/-- Carrying a spin along a path that turns directions by `g`. The half angle is the spin cover. -/
noncomputable def carry (g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := cos (g / 2) • 1 + sin (g / 2) • turn

/-- **Carrying turns the direction by `g`.** -/
theorem carry_spin (g a : ℝ) : carry g * spin a * (carry g)ᵀ = spin (a + g) := by
  have hc : cos g = cos (g / 2) ^ 2 - sin (g / 2) ^ 2 := by rw [← cos_two_mul']; ring_nf
  have hs : sin g = 2 * sin (g / 2) * cos (g / 2) := by rw [← sin_two_mul]; ring_nf
  ext i j
  fin_cases i <;> fin_cases j <;> simp [carry, spin, turn, Matrix.mul_apply, cos_add, sin_add, hc, hs] <;> ring

/-- Two stretches of path, one after the other. -/
theorem carry_add (g h : ℝ) : carry g * carry h = carry (g + h) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [carry, turn, Matrix.mul_apply, add_div, cos_add, sin_add] <;> ring

/-- **A path is the sum of its turns**, however many steps it has. -/
theorem carry_path (l : List ℝ) : (l.map carry).prod = carry l.sum := by
  induction l with
  | nil => simp [carry]
  | cons g l ih => rw [List.map_cons, List.prod_cons, ih, carry_add, List.sum_cons]

/-- The singlet after its left half is turned by `g` on its way and its right half by `h`. -/
noncomputable def carried (g h : ℝ) : Fin 2 × Fin 2 → ℝ := (carry g ⊗ₖ carry h) *ᵥ singlet

/-- The mean of an observable in the carried singlet. -/
noncomputable def carriedMean (g h : ℝ) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) : ℝ :=
  carried g h ⬝ᵥ (M *ᵥ carried g h) / (carried g h ⬝ᵥ carried g h)

/-- Only the difference of the two turns is left in the state. -/
theorem carried_eq (g h : ℝ) : carried g h =
    fun i => !![sin ((g - h) / 2), cos ((g - h) / 2); -cos ((g - h) / 2), sin ((g - h) / 2)] i.1 i.2 := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [carried, carry, turn, singlet, mulVec, dotProduct, Fintype.sum_prod_type, sub_div, cos_sub, sin_sub] <;> ring

/-- **The same turn on both sides does nothing.** -/
theorem carried_same (g : ℝ) : carried g g = singlet := by
  rw [carried_eq]; ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [singlet]

/-- Carrying loses none of the state. -/
theorem carried_len (g h : ℝ) : carried g h ⬝ᵥ carried g h = 2 := by
  rw [carried_eq]
  simp [dotProduct, Fintype.sum_prod_type]
  linear_combination 2 * sin_sq_add_cos_sq ((g - h) / 2)

/-- **The correlation in the carried singlet is `−cos(a − b − (g − h))`**: the cosine is kept, and the paths shift which
settings count as the same. -/
theorem carried_corr (g h a b : ℝ) : carriedMean g h (spin a ⊗ₖ spin b) = -cos (a - b - (g - h)) := by
  have hc : cos (g - h) = cos ((g - h) / 2) ^ 2 - sin ((g - h) / 2) ^ 2 := by rw [← cos_two_mul']; ring_nf
  have hs : sin (g - h) = 2 * sin ((g - h) / 2) * cos ((g - h) / 2) := by rw [← sin_two_mul]; ring_nf
  rw [carriedMean, carried_len, carried_eq, cos_sub (a - b), hc, hs, cos_sub a b, sin_sub a b]
  simp [spin, dotProduct, mulVec, Fintype.sum_prod_type]
  ring

/-- **The bond is intact**: turning one setting by the same amount gives the flat correlation back, so whatever settings
do in flat spacetime, the singlet's `2√2` included, the turned settings do here. -/
theorem carried_realign (g h a b : ℝ) :
    carriedMean g h (spin (a + (g - h)) ⊗ₖ spin b) = mean (spin a ⊗ₖ spin b) := by
  rw [carried_corr, singlet_corr]; congr 2; ring

/-- **Neither side sees the paths alone**: the left half is as random as before. -/
theorem carried_left (g h : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    carriedMean g h (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) = A.trace / 2 := by
  rw [carriedMean, carried_len, carried_eq]
  simp [dotProduct, mulVec, Fintype.sum_prod_type, Matrix.trace, Matrix.one_apply]
  linear_combination (A 0 0 + A 1 1) * sin_sq_add_cos_sq ((g - h) / 2)

/-- The same for the right half. -/
theorem carried_right (g h : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    carriedMean g h ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ B) = B.trace / 2 := by
  rw [carriedMean, carried_len, carried_eq]
  simp [dotProduct, mulVec, Fintype.sum_prod_type, Matrix.trace, Matrix.one_apply]
  linear_combination (B 0 0 + B 1 1) * sin_sq_add_cos_sq ((g - h) / 2)

/-- **The joint record does see them**: at equal settings the outcomes are perfectly opposite exactly when the two paths
turn by the same amount, up to whole turns. -/
theorem carried_flat_iff (g h a : ℝ) :
    carriedMean g h (spin a ⊗ₖ spin a) = -1 ↔ ∃ n : ℤ, (n : ℝ) * (2 * π) = g - h := by
  rw [carried_corr, sub_self, zero_sub, cos_neg, neg_inj, cos_eq_one_iff]

/-! ## A record of one half, from none to complete

The environment meets the left half and carries off a record of its spin along one direction, angle `0`. It starts in one
state and ends in one of two, `mark t 0` or `mark t 1`, at an angle `t` to each other: `t = 0` is no record, `t = π / 2` a
complete one. Nobody looks at the environment; the pair is measured as before. -/

/-- The environment's two end states, at an angle `t`. -/
noncomputable def mark (t : ℝ) : Fin 2 → Fin 2 → ℝ := !![1, 0; cos t, sin t]

/-- **How full the record is: `sin t`.** No `spin` reading of the environment tells its two states apart by more than
`2 sin t`, out of the `2` of two perfectly distinct states. -/
theorem mark_le (t c : ℝ) :
    |mark t 0 ⬝ᵥ (spin c *ᵥ mark t 0) - mark t 1 ⬝ᵥ (spin c *ᵥ mark t 1)| ≤ 2 * |sin t| := by
  have e : mark t 0 ⬝ᵥ (spin c *ᵥ mark t 0) - mark t 1 ⬝ᵥ (spin c *ᵥ mark t 1) = 2 * sin t * sin (t - c) := by
    simp [mark, spin, dotProduct, mulVec, sin_sub]
    linear_combination (-cos c) * sin_sq_add_cos_sq t
  rw [e, abs_mul, abs_mul, abs_two]
  exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)

/-- Some reading of the environment reaches it. -/
theorem mark_reach (t : ℝ) : mark t 0 ⬝ᵥ (spin (t - π / 2) *ᵥ mark t 0)
    - mark t 1 ⬝ᵥ (spin (t - π / 2) *ᵥ mark t 1) = 2 * sin t := by
  simp [mark, spin, dotProduct, mulVec, cos_sub, sin_sub]
  linear_combination (sin t) * sin_sq_add_cos_sq t

/-- The singlet with the environment's record of the left half beside it. -/
noncomputable def recorded (t : ℝ) : (Fin 2 × Fin 2) × Fin 2 → ℝ := fun i => singlet i.1 * mark t i.1.1 i.2

/-- The mean of an observable of the pair, the environment left alone. -/
noncomputable def recordedMean (t : ℝ) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) : ℝ :=
  recorded t ⬝ᵥ ((M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ recorded t) / (recorded t ⬝ᵥ recorded t)

theorem recorded_len (t : ℝ) : recorded t ⬝ᵥ recorded t = 2 := by
  simp [recorded, singlet, mark, dotProduct, Fintype.sum_prod_type]
  linear_combination sin_sq_add_cos_sq t

/-- **The record shrinks the correlation across its direction and leaves it along it.** -/
theorem recorded_corr (t a b : ℝ) :
    recordedMean t (spin a ⊗ₖ spin b) = -(cos a * cos b + cos t * (sin a * sin b)) := by
  rw [recordedMean, recorded_len]
  simp [recorded, singlet, mark, spin, dotProduct, mulVec, Fintype.sum_prod_type, Matrix.one_apply]
  linear_combination (-(cos a * cos b) / 2) * sin_sq_add_cos_sq t

/-- The CHSH sum at four settings, with the record taken. -/
noncomputable def recordedS (t a a' b b' : ℝ) : ℝ :=
  recordedMean t (spin a ⊗ₖ spin b) + recordedMean t (spin a ⊗ₖ spin b')
    + recordedMean t (spin a' ⊗ₖ spin b) - recordedMean t (spin a' ⊗ₖ spin b')

/-- **The violation left is at most `S² = 8 − 4 sin² t`**, for settings in any plane through the recorded direction. -/
theorem recorded_chsh_le (t a a' b b' : ℝ) : recordedS t a a' b b' ^ 2 ≤ 8 - 4 * sin t ^ 2 := by
  obtain ⟨p, q, rfl, rfl⟩ : ∃ p q, b = p + q ∧ b' = p - q := ⟨(b + b') / 2, (b - b') / 2, by ring, by ring⟩
  simp only [recordedS, recorded_corr, cos_add, sin_add, cos_sub, sin_sub]
  have hg := sin_sq_add_cos_sq t
  have ha := sin_sq_add_cos_sq a
  have ha' := sin_sq_add_cos_sq a'
  have hp := sin_sq_add_cos_sq p
  have hq := sin_sq_add_cos_sq q
  set g := cos t
  -- the two directions `b + b'` and `b − b'` are perpendicular
  set X := cos a * cos p + g * (sin a * sin p) with hX
  set Y := g * (sin a' * cos p) - cos a' * sin p with hY
  have eX : X ^ 2 + (sin a * cos p - g * (cos a * sin p)) ^ 2 = cos p ^ 2 + g ^ 2 * sin p ^ 2 := by
    rw [hX]; linear_combination (cos p ^ 2 + g ^ 2 * sin p ^ 2) * ha
  have eY : Y ^ 2 + (g * (cos a' * cos p) + sin a' * sin p) ^ 2 = sin p ^ 2 + g ^ 2 * cos p ^ 2 := by
    rw [hY]; linear_combination (sin p ^ 2 + g ^ 2 * cos p ^ 2) * ha'
  have eS : (cos q * X + sin q * Y) ^ 2 + (cos q * Y - sin q * X) ^ 2 = X ^ 2 + Y ^ 2 := by
    linear_combination (X ^ 2 + Y ^ 2) * hq
  have sum : cos p ^ 2 + g ^ 2 * sin p ^ 2 + (sin p ^ 2 + g ^ 2 * cos p ^ 2) = 1 + g ^ 2 := by
    linear_combination (1 + g ^ 2) * hp
  have le : (cos q * X + sin q * Y) ^ 2 ≤ 1 + g ^ 2 := by
    linarith [sq_nonneg (sin a * cos p - g * (cos a * sin p)), sq_nonneg (g * (cos a' * cos p) + sin a' * sin p),
      sq_nonneg (cos q * Y - sin q * X)]
  calc _ = 4 * (cos q * X + sin q * Y) ^ 2 := by rw [hX, hY]; ring
    _ ≤ 4 * (1 + g ^ 2) := by linarith
    _ = _ := by linear_combination 4 * hg

/-- **And that much is reached**, by turning the right side's two settings toward the recorded direction. -/
theorem recorded_chsh_reach (t : ℝ) :
    recordedS t 0 (π / 2) (arctan (cos t)) (-arctan (cos t)) ^ 2 = 8 - 4 * sin t ^ 2 := by
  have h : (0 : ℝ) < 1 + cos t ^ 2 := by positivity
  have hs := sq_sqrt h.le
  have h0 : √(1 + cos t ^ 2) ≠ 0 := (sqrt_pos.2 h).ne'
  simp only [recordedS, recorded_corr, cos_zero, sin_zero, cos_pi_div_two, sin_pi_div_two, cos_neg, sin_neg,
    cos_arctan, sin_arctan]
  have e : -(1 * (1 / √(1 + cos t ^ 2)) + cos t * (0 * (cos t / √(1 + cos t ^ 2))))
      + -(1 * (1 / √(1 + cos t ^ 2)) + cos t * (0 * -(cos t / √(1 + cos t ^ 2))))
      + -(0 * (1 / √(1 + cos t ^ 2)) + cos t * (1 * (cos t / √(1 + cos t ^ 2))))
      - -(0 * (1 / √(1 + cos t ^ 2)) + cos t * (1 * -(cos t / √(1 + cos t ^ 2)))) = -2 * √(1 + cos t ^ 2) := by
    field_simp; rw [hs]; ring
  rw [e, mul_pow, hs]
  linear_combination 4 * sin_sq_add_cos_sq t

/-- **No threshold**: some settings break the local bound exactly when the record is not complete. -/
theorem recorded_no_threshold (t : ℝ) : (∃ a a' b b', 4 < recordedS t a a' b b' ^ 2) ↔ sin t ^ 2 < 1 := by
  constructor
  · rintro ⟨a, a', b, b', h⟩
    linarith [recorded_chsh_le t a a' b b']
  · intro h
    exact ⟨_, _, _, _, by rw [recorded_chsh_reach]; linarith⟩

/-- **Noise in every direction at once does have a threshold** for the violation: if a fraction `v` of the correlation is
left whatever the settings, the local bound is broken exactly when `v² > 1/2`. -/
theorem noise_threshold (v : ℝ) : (∃ a a' b b', 4 < (v * recordedS 0 a a' b b') ^ 2) ↔ 1 / 2 < v ^ 2 := by
  constructor
  · rintro ⟨a, a', b, b', h⟩
    have := recorded_chsh_le 0 a a' b b'
    rw [sin_zero] at this
    rw [mul_pow] at h
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg v)]
  · intro h
    exact ⟨_, _, _, _, by rw [mul_pow, recorded_chsh_reach, sin_zero]; linarith⟩

/-! ## What the bond loses, the record gains

The same test, run between a half and the record instead of between the two halves. -/

/-- The mean of an observable of the left half and one of the record, the right half left alone. -/
noncomputable def recordMean (t : ℝ) (A C : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  recorded t ⬝ᵥ (((A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₖ C) *ᵥ recorded t) / (recorded t ⬝ᵥ recorded t)

/-- The mean of an observable of the right half and one of the record, the left half left alone. -/
noncomputable def recordMeanFar (t : ℝ) (B C : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  recorded t ⬝ᵥ ((((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ B) ⊗ₖ C) *ᵥ recorded t) / (recorded t ⬝ᵥ recorded t)

/-- **The record knows the half along one direction only**, with strength `sin t`. -/
theorem record_corr (t a c : ℝ) : recordMean t (spin a) (spin c) = sin t * (cos a * sin (t - c)) := by
  rw [recordMean, recorded_len]
  simp [recorded, singlet, mark, spin, dotProduct, mulVec, Fintype.sum_prod_type, Matrix.one_apply, sin_sub]
  linear_combination (-(cos a * cos c) / 2) * sin_sq_add_cos_sq t

/-- **The record knows the far half just as well**, with the sign flipped, though it never met it. -/
theorem record_corr_far (t b c : ℝ) : recordMeanFar t (spin b) (spin c) = -recordMean t (spin b) (spin c) := by
  rw [record_corr, recordMeanFar, recorded_len]
  simp [recorded, singlet, mark, spin, dotProduct, mulVec, Fintype.sum_prod_type, Matrix.one_apply, sin_sub]
  linear_combination ((cos b * cos c) / 2) * sin_sq_add_cos_sq t

/-- The CHSH sum between the left half and the record. -/
noncomputable def recordS (t a a' c c' : ℝ) : ℝ :=
  recordMean t (spin a) (spin c) + recordMean t (spin a) (spin c')
    + recordMean t (spin a') (spin c) - recordMean t (spin a') (spin c')

/-- **The record's share is at most `S² = 4 sin² t`**, so it never passes the local `4`. -/
theorem record_chsh_le (t a a' c c' : ℝ) : recordS t a a' c c' ^ 2 ≤ 4 * sin t ^ 2 := by
  have key : ∀ x y u v : ℝ, |x| ≤ 1 → |y| ≤ 1 → |u| ≤ 1 → |v| ≤ 1 → (x * (u + v) + y * (u - v)) ^ 2 ≤ 4 := by
    intro x y u v hx hy hu hv
    have h1 : |x * (u + v)| ≤ |u + v| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hx
    have h2 : |y * (u - v)| ≤ |u - v| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hy
    have h3 : |u + v| + |u - v| ≤ 2 := by
      rw [abs_le] at hu hv
      rcases abs_cases (u + v) with h | h <;> rcases abs_cases (u - v) with h' | h' <;> linarith
    have h4 : |x * (u + v) + y * (u - v)| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    nlinarith [abs_le.1 h4]
  have h := key (cos a) (cos a') (sin (t - c)) (sin (t - c')) (abs_cos_le_one _) (abs_cos_le_one _)
    (abs_sin_le_one _) (abs_sin_le_one _)
  calc _ = sin t ^ 2 * (cos a * (sin (t - c) + sin (t - c')) + cos a' * (sin (t - c) - sin (t - c'))) ^ 2 := by
        simp only [recordS, record_corr]; ring
    _ ≤ sin t ^ 2 * 4 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

/-- And that much is reached, with the same two settings of the left half as in `recorded_chsh_reach`. -/
theorem record_chsh_reach (t : ℝ) : recordS t 0 (π / 2) (t - π / 2) (t - π / 2) ^ 2 = 4 * sin t ^ 2 := by
  simp only [recordS, record_corr, cos_zero, cos_pi_div_two, sub_sub_cancel, sin_pi_div_two]
  ring

/-- **The budget**: what the two halves show together and what one half shows with the record never pass `8` in all,
whatever the settings, the left half's included. -/
theorem budget_le (t a a' b b' d d' c c' : ℝ) : recordedS t a a' b b' ^ 2 + recordS t d d' c c' ^ 2 ≤ 8 := by
  linarith [recorded_chsh_le t a a' b b', record_chsh_le t d d' c c']

/-- **It is always spent in full**: for a record of any fullness, one pair of settings of the left half gives exactly
`8`. -/
theorem budget_reach (t : ℝ) : ∃ a a' b b' c c', recordedS t a a' b b' ^ 2 + recordS t a a' c c' ^ 2 = 8 :=
  ⟨0, π / 2, arctan (cos t), -arctan (cos t), t - π / 2, t - π / 2, by
    rw [recorded_chsh_reach, record_chsh_reach]; ring⟩

/-- **What the bond loses, the record gains**: the largest `S²` left between the halves and the largest `S²` between a
half and the record are `8 − 4 sin² t` and `4 sin² t`. -/
theorem budget_split (t : ℝ) :
    IsGreatest {s | ∃ a a' b b', s = recordedS t a a' b b' ^ 2} (8 - 4 * sin t ^ 2) ∧
      IsGreatest {s | ∃ a a' c c', s = recordS t a a' c c' ^ 2} (4 * sin t ^ 2) := by
  refine ⟨⟨⟨_, _, _, _, (recorded_chsh_reach t).symm⟩, ?_⟩, ⟨⟨_, _, _, _, (record_chsh_reach t).symm⟩, ?_⟩⟩
  · rintro _ ⟨a, a', b, b', rfl⟩; exact recorded_chsh_le t a a' b b'
  · rintro _ ⟨a, a', c, c', rfl⟩; exact record_chsh_le t a a' c c'

/-! ## Two bonds joined at a junction

Two singlets, `1–2` and `3–4`. The inner halves `2` and `3` are measured together, and the outer halves `1` and `4` never
meet. The junction has four outcomes, each a state of `2` and `3` written as a matrix. -/

/-- Two separate singlets, indexed `((1, 2), (3, 4))`. -/
def chain : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℝ := fun i => singlet i.1 * singlet i.2

/-- The four outcomes of the junction, the Bell states: the singlet first, then the other three. -/
def junction : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := ![bond, 1, !![1, 0; 0, -1], !![0, 1; 1, 0]]

/-- **The four outcomes are a complete measurement**: perpendicular, each of squared length `2`. -/
theorem junction_perp (m n : Fin 4) : ((junction m)ᵀ * junction n).trace = if m = n then 2 else 0 := by
  fin_cases m <;> fin_cases n <;> simp [junction, bond, Matrix.trace_fin_two, Matrix.mul_apply] <;> norm_num

/-- And nothing else can happen at the junction. -/
theorem junction_complete (j k j' k' : Fin 2) :
    ∑ n, junction n j k * junction n j' k' = if j = j' ∧ k = k' then 2 else 0 := by
  fin_cases j <;> fin_cases k <;> fin_cases j' <;> fin_cases k' <;> simp [junction, bond, Fin.sum_univ_four] <;> norm_num

/-- What the outcome `J` leaves of the outer halves `1` and `4`. -/
def swapped (J : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 × Fin 2 → ℝ :=
  fun i => ∑ j, ∑ k, J j k * chain ((i.1, j), (k, i.2))

/-- The mean of an observable of the outer halves, given the outcome `J`. -/
noncomputable def swappedMean (J : Matrix (Fin 2) (Fin 2) ℝ) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) : ℝ :=
  swapped J ⬝ᵥ (M *ᵥ swapped J) / (swapped J ⬝ᵥ swapped J)

/-- The chance of the outcome `J`. -/
noncomputable def chance (J : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  swapped J ⬝ᵥ swapped J / ((Jᵀ * J).trace * (chain ⬝ᵥ chain))

/-- **The path runs through both sources and the junction**: `bond · J · bond`, for any `J`. -/
theorem swapped_eq (J : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2 × Fin 2) : swapped J i = (bond * J * bond) i.1 i.2 := by
  obtain ⟨i, l⟩ := i
  fin_cases i <;> fin_cases l <;> simp [swapped, chain, singlet, bond, Matrix.mul_apply, vecMul, dotProduct]

/-- **The mean is the trace of the closed path**, through both sources and the junction, over its value with nothing
measured: `mean_path` for a longer path, and for any `J`. -/
theorem swapped_path (J A B : Matrix (Fin 2) (Fin 2) ℝ) : swappedMean J (A ⊗ₖ B) =
    ((bond * J * bond)ᵀ * A * (bond * J * bond) * Bᵀ).trace / (Jᵀ * J).trace := by
  unfold swappedMean
  congr 1
  · simp only [dotProduct, mulVec, swapped_eq, Fintype.sum_prod_type, Fin.sum_univ_two, kroneckerMap_apply,
      Matrix.trace_fin_two, Matrix.mul_apply, Matrix.transpose_apply]
    ring
  · simp [dotProduct, vecMul, swapped_eq, Fintype.sum_prod_type, bond, Matrix.trace_fin_two, Matrix.mul_apply]
    ring

theorem swapped_len (n : Fin 4) : swapped (junction n) ⬝ᵥ swapped (junction n) = 2 := by
  fin_cases n <;> simp [dotProduct, swapped_eq, Fintype.sum_prod_type, junction, bond, Matrix.mul_apply] <;> norm_num

theorem chain_len : chain ⬝ᵥ chain = 4 := by
  simp [chain, singlet, dotProduct, Fintype.sum_prod_type]; norm_num

/-- **The four outcomes are equally likely.** -/
theorem chance_eq (n : Fin 4) : chance (junction n) = 1 / 4 := by
  rw [chance, swapped_len, chain_len, junction_perp, if_pos rfl]; norm_num

/-- **Each outcome leaves its own cosine** between two halves that never met. -/
theorem swapped_corr (a b : ℝ) :
    swappedMean (junction 0) (spin a ⊗ₖ spin b) = -cos (a - b) ∧
      swappedMean (junction 1) (spin a ⊗ₖ spin b) = cos (a - b) ∧
      swappedMean (junction 2) (spin a ⊗ₖ spin b) = cos (a + b) ∧
      swappedMean (junction 3) (spin a ⊗ₖ spin b) = -cos (a + b) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [swapped_path, junction_perp, if_pos rfl] <;>
    simp [junction, bond, spin, Matrix.trace_fin_two, Matrix.mul_apply, cos_sub, cos_add] <;> ring

/-- How the right side's setting is changed once the outcome is known. -/
noncomputable def fix : Fin 4 → ℝ → ℝ := ![fun b => b, fun b => b + π, fun b => π - b, fun b => -b]

/-- **Told the outcome, one side can undo it**: with its setting changed by `fix`, the singlet's correlation is back. -/
theorem swapped_fix (n : Fin 4) (a b : ℝ) :
    swappedMean (junction n) (spin a ⊗ₖ spin (fix n b)) = mean (spin a ⊗ₖ spin b) := by
  obtain ⟨h0, -, -, -⟩ := swapped_corr a (fix 0 b)
  obtain ⟨-, h1, -, -⟩ := swapped_corr a (fix 1 b)
  obtain ⟨-, -, h2, -⟩ := swapped_corr a (fix 2 b)
  obtain ⟨-, -, -, h3⟩ := swapped_corr a (fix 3 b)
  rw [singlet_corr]
  fin_cases n
  · exact h0
  · refine h1.trans ?_
    change cos (a - (b + π)) = _
    rw [← sub_sub, cos_sub_pi]
  · refine h2.trans ?_
    change cos (a + (π - b)) = _
    rw [show a + (π - b) = a - b + π by ring, cos_add_pi]
  · refine h3.trans ?_
    change -cos (a + -b) = _
    rw [← sub_eq_add_neg]

/-- **Every outcome leaves a bond at full strength**: each reaches `S = −2√2`. -/
theorem swapped_chsh (n : Fin 4) : ∃ a a' b b',
    swappedMean (junction n) (spin a ⊗ₖ spin b) + swappedMean (junction n) (spin a ⊗ₖ spin b')
      + swappedMean (junction n) (spin a' ⊗ₖ spin b) - swappedMean (junction n) (spin a' ⊗ₖ spin b') = -(2 * √2) :=
  ⟨0, π / 2, fix n (π / 4), fix n (-(π / 4)), by simp only [swapped_fix]; exact singlet_chsh⟩

/-- **Without the outcome there is nothing**: averaged over the four outcomes, every observable of the outer halves has the
mean it would have in a completely random pair. -/
theorem swapped_unknown (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    ∑ n, chance (junction n) * swappedMean (junction n) M = M.trace / 4 := by
  simp only [chance_eq, swappedMean, swapped_len, Fin.sum_univ_four]
  simp [dotProduct, mulVec, swapped_eq, Fintype.sum_prod_type, junction, bond, Matrix.trace, Matrix.mul_apply]
  ring

/-- So the two outer settings show no correlation at all until the junction's outcome is known. -/
theorem swapped_unknown_corr (a b : ℝ) :
    ∑ n, chance (junction n) * swappedMean (junction n) (spin a ⊗ₖ spin b) = 0 := by
  rw [swapped_unknown, Matrix.trace_kronecker]; simp [spin, Matrix.trace_fin_two]

/-! ## Zero interval -/

/-- An event in spacetime. -/
structure Event where
  /-- time -/
  t : ℝ
  /-- space -/
  x : ℝ
  /-- space -/
  y : ℝ
  /-- space -/
  z : ℝ

/-- The squared interval between two events, with `c = 1`. -/
def interval (P Q : Event) : ℝ := (P.t - Q.t) ^ 2 - (P.x - Q.x) ^ 2 - (P.y - Q.y) ^ 2 - (P.z - Q.z) ^ 2

/-- **Two photons sent apart**: each detection is at zero interval from the source, and they are spacelike to each
other. -/
theorem back_to_back : interval ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 1⟩ = 0 ∧ interval ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, -1⟩ = 0 ∧
    interval ⟨1, 0, 0, 1⟩ ⟨1, 0, 0, -1⟩ = -4 := by
  norm_num [interval]

/-- **Any two events share an event at zero interval from both.** -/
theorem null_bridge (P Q : Event) : ∃ N, interval P N = 0 ∧ interval N Q = 0 := by
  obtain ⟨t₀, x₀, y₀, z₀⟩ := P
  obtain ⟨t₁, x₁, y₁, z₁⟩ := Q
  obtain ⟨t, rfl⟩ : ∃ t, t₁ = t₀ + t := ⟨t₁ - t₀, by ring⟩
  obtain ⟨x, rfl⟩ : ∃ x, x₁ = x₀ + x := ⟨x₁ - x₀, by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, y₁ = y₀ + y := ⟨y₁ - y₀, by ring⟩
  obtain ⟨z, rfl⟩ : ∃ z, z₁ = z₀ + z := ⟨z₁ - z₀, by ring⟩
  simp only [interval]
  by_cases h : x ^ 2 + y ^ 2 + z ^ 2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    subst hx hy hz
    exact ⟨⟨t₀ + t / 2, x₀ + t / 2, y₀, z₀⟩, by ring, by ring⟩
  · have hp : 0 < x ^ 2 + y ^ 2 + z ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    obtain ⟨r, hr, hrr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 :=
      ⟨√(x ^ 2 + y ^ 2 + z ^ 2), sqrt_pos.2 hp, sq_sqrt hp.le⟩
    refine ⟨⟨t₀ + (t + r) / 2, x₀ + (t + r) / 2 * (x / r), y₀ + (t + r) / 2 * (y / r),
      z₀ + (t + r) / 2 * (z / r)⟩, ?_, ?_⟩ <;> field_simp
    · linear_combination (t + r) ^ 2 * hrr
    · linear_combination (t - r) ^ 2 * hrr

/-- **A pinch across every zero interval that composes pinches everything**: such a relation holds between any two
events. -/
theorem pinch_total (r : Event → Event → Prop) (trans : ∀ P N Q, r P N → r N Q → r P Q)
    (null : ∀ P Q, interval P Q = 0 → r P Q) (P Q : Event) : r P Q :=
  let ⟨N, h, h'⟩ := null_bridge P Q
  trans P N Q (null P N h) (null N Q h')

end BellCorrelations
