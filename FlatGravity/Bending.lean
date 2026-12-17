import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Gravity in flat space: where the second half of light bending comes from

Around a mass that does not spin, general relativity can be written with space exactly flat: every point has a
free-fall velocity `w` toward the mass, with `w² = 2M/r` (`G = c = 1`), and neighbouring free-fall frames differ by a
boost alone. These are Painlevé–Gullstrand coordinates, also called the river model. Slow clocks by themselves bend
light by `2M/b` at closest approach `b`, half of what is seen. This file finds the other half in the boosts.

* **Space is flat and clocks carry the gravity** (`interval_flat`, `interval_fall`, `interval_hover`): at one moment
  distances are Euclidean, a falling clock keeps the common time, and a hovering clock runs at `√(1 − w²)`. Radially
  it is exactly the Schwarzschild interval (`interval_schwarzschild`).
* **Boosts do not commute, and what is left is a turn** (`boost_comm`, `boost_split`): two boosts in a row are a part
  that only depends on where `w` ends up, and a turn by the area `w` sweeps.
* **A ray is carried by boosts** (`ray_boost`, `ray_split`), each one a step of `w` and a pull. The pull is the
  gradient of `w²/2`, the clock-rate gradient (`flow_curl`, `pull_eq`, `pull_grad`). Alone it
  gives `2M/b` (`pull_total`).
* **The two halves are equal, at every point of the path** (`swept_eq_pull`), and only for `w² ∝ 1/r`
  (`double_iff`).
* **The bending is `4M/b`** (`second_deriv`, `second_start`, `second_end`, `bend_light`), to leading order in `M`. At
  speed `v` it is `2M/b · (1 + 1/v²)` (`bend_eq`): the turn is the same at every speed and only the pull depends on it.
* **Round a circle the same turn is `2πM/r`** (`orbit_turn`).

Leading order means the terms of order `M`, which are second order in `w`. `transport_remainder` gives what is dropped
from the equation exactly, and it is third order. No bound on the true ray is proved from it.
-/

open Matrix Real Filter Topology

namespace FlatGravity

/-! ## The interval: flat space, slow clocks -/

/-- Proper time squared for a step `(dt, dx, dy)` where free fall has velocity `(u, v)`. -/
def interval (u v dt dx dy : ℝ) : ℝ := dt ^ 2 - (dx - u * dt) ^ 2 - (dy - v * dt) ^ 2

/-- **Space is flat**: at one moment, distance is Euclidean, whatever the velocity. -/
theorem interval_flat (u v dx dy : ℝ) : interval u v 0 dx dy = -(dx ^ 2 + dy ^ 2) := by
  unfold interval; ring

/-- A clock in free fall keeps the common time. -/
theorem interval_fall (u v dt : ℝ) : interval u v dt (u * dt) (v * dt) = dt ^ 2 := by
  unfold interval; ring

/-- **A hovering clock is slow**, by `√(1 − w²)`. -/
theorem interval_hover (u v dt : ℝ) : interval u v dt 0 0 = (1 - (u ^ 2 + v ^ 2)) * dt ^ 2 := by
  unfold interval; ring

/-- **It is Schwarzschild**: shift the time by `dt = dT + w/(1 − w²) dr` and the radial interval, with the inflow `w`, is
`(1 − w²) dT² − dr²/(1 − w²)`. With `w² = 2M/r` that is the Schwarzschild interval. -/
theorem interval_schwarzschild (w dT dr : ℝ) (h : 1 - w ^ 2 ≠ 0) :
    interval (-w) 0 (dT + w / (1 - w ^ 2) * dr) dr 0 = (1 - w ^ 2) * dT ^ 2 - dr ^ 2 / (1 - w ^ 2) := by
  unfold interval; field_simp; ring

/-! ## Boosts -/

/-- The generator of a boost by the small velocity `(a, b)`, on `(t, x, y)`. -/
def K (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![0, a, b; a, 0, 0; b, 0, 0]

/-- The generator of a turn, from `y` toward `x`: a ray along `x` is turned toward `−y`. -/
def J : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 1; 0, -1, 0]

/-- **Two boosts fail to commute by a turn**, of the size of the area between them. -/
theorem boost_comm (a b c d : ℝ) : K a b * K c d - K c d * K a b = (a * d - b * c) • J := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [K, J] <;> ring

/-- **Boosts in order are a symmetric part and a turn.** For a velocity `w = (a, b)` changing by `(c, d)`, the symmetric
part is the change of `K(w)²/2`, which is gone when `w` comes back to zero. The turn is the area swept, which is not. -/
theorem boost_split (a b c d : ℝ) :
    K c d * K a b = (1 / 2 : ℝ) • (K c d * K a b + K a b * K c d) + ((c * b - d * a) / 2) • J := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [K, J, mul_apply, Fin.sum_univ_three] <;> ring

/-! ## A ray is carried by boosts

Hamilton's equations for a ray or a particle in this interval are `dx/dt = n + w` and `dk/dt = −∇(w · k)`, with `n = k/E` its
velocity against free fall. Write `p, q, s` for `∂ₓwₓ`, `∂ₓw_y = ∂_ywₓ` and `∂_yw_y`. -/

/-- The change of `(E, k)` is a boost by `−(∇w) n`, with no turn in it. -/
theorem ray_boost (p q s E n m : ℝ) :
    K (-(p * n + q * m)) (-(q * n + s * m)) *ᵥ ![E, E * n, E * m] =
      ![-((p * n + q * m) * (E * n) + (q * n + s * m) * (E * m)), -(p * (E * n) + q * (E * m)),
        -(q * (E * n) + s * (E * m))] := by
  ext i; fin_cases i <;> simp [K, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- **The boost is a step of `w` and a pull.** Along the path `w` changes at the rate `(∇w)(n + w)`, so the boost is minus that
step, plus the pull `(∇w) w`. -/
theorem ray_split (p q s n m a b : ℝ) :
    K (-(p * n + q * m)) (-(q * n + s * m)) =
      -K (p * (n + a) + q * (m + b)) (q * (n + a) + s * (m + b)) + K (p * a + q * b) (q * a + s * b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [K] <;> ring

/-- **What second order drops.** Let `W` be the boosts so far, `W'` their rate and `Q` the pull. Solving the transport
`k' = (−εW' + ε²Q) k` to second order gives `k₀ − εWk₀ + ε²k₂` with `k₂' = W'Wk₀ + Qk₀`, and the error in the equation is
exactly `ε³` times something. -/
theorem transport_remainder (W W' Q : Matrix (Fin 3) (Fin 3) ℝ) (k₀ k₂ : Fin 3 → ℝ) (ε : ℝ) :
    -(ε • (W' *ᵥ k₀)) + ε ^ 2 • (W' *ᵥ (W *ᵥ k₀) + Q *ᵥ k₀) =
      (-(ε • W') + ε ^ 2 • Q) *ᵥ (k₀ - ε • (W *ᵥ k₀) + ε ^ 2 • k₂) +
        ε ^ 3 • (W' *ᵥ k₂ + Q *ᵥ (W *ᵥ k₀) - ε • (Q *ᵥ k₂)) := by
  simp only [add_mulVec, neg_mulVec, smul_mulVec, mulVec_add, mulVec_sub, mulVec_smul]
  module

/-! ## The free-fall velocity of a mass at the origin -/

/-- The free-fall velocity at `(x, y)`, first component: `−√(2M) x / r^(3/2)`. -/
noncomputable def flowX (M x y : ℝ) : ℝ := -√(2 * M) * (x ^ 2 + y ^ 2) ^ (-3 / 4 : ℝ) * x

/-- Second component: `−√(2M) y / r^(3/2)`. -/
noncomputable def flowY (M x y : ℝ) : ℝ := -√(2 * M) * (x ^ 2 + y ^ 2) ^ (-3 / 4 : ℝ) * y

section Flow
variable {M x y : ℝ}

theorem quarter_sq {q : ℝ} (hq : 0 < q) : (q ^ (-3 / 4 : ℝ)) ^ 2 = q ^ (-3 / 2 : ℝ) := by
  rw [← rpow_natCast, ← rpow_mul hq.le]; norm_num

theorem quarter_mul {q : ℝ} (hq : 0 < q) : q ^ (-3 / 4 : ℝ) * q ^ (-7 / 4 : ℝ) * q = q ^ (-3 / 2 : ℝ) := by
  rw [← rpow_add hq, ← rpow_add_one hq.ne']; norm_num

theorem half_eq {q : ℝ} (hq : 0 < q) : q ^ (-1 / 2 : ℝ) = q ^ (-3 / 2 : ℝ) * q := by
  rw [← rpow_add_one hq.ne']; norm_num

/-- **`w² = 2M/r`**, the speed of a fall from far away. -/
theorem flow_sq (hM : 0 ≤ M) (h : 0 < x ^ 2 + y ^ 2) :
    flowX M x y ^ 2 + flowY M x y ^ 2 = 2 * M / √(x ^ 2 + y ^ 2) := by
  have e : flowX M x y ^ 2 + flowY M x y ^ 2 =
      √(2 * M) ^ 2 * (((x ^ 2 + y ^ 2) ^ (-3 / 4 : ℝ)) ^ 2 * (x ^ 2 + y ^ 2)) := by
    unfold flowX flowY; ring
  rw [e, sq_sqrt (by positivity), quarter_sq h, ← half_eq h, sqrt_eq_rpow,
    show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, rpow_neg h.le, ← div_eq_mul_inv]

/-- The rate of `flowX` along `x`. -/
noncomputable def flowXX (M x y : ℝ) : ℝ :=
  -√(2 * M) * ((x ^ 2 + y ^ 2) ^ (-3 / 4 : ℝ) - 3 / 2 * x ^ 2 * (x ^ 2 + y ^ 2) ^ (-7 / 4 : ℝ))

/-- The rate of `flowY` along `x`, and of `flowX` along `y`. -/
noncomputable def flowXY (M x y : ℝ) : ℝ := √(2 * M) * (3 / 2 * x * y * (x ^ 2 + y ^ 2) ^ (-7 / 4 : ℝ))

theorem flowX_symm (M x y : ℝ) : flowX M x y = flowY M y x := by
  unfold flowX flowY; rw [add_comm (x ^ 2)]

theorem pow_deriv (a : ℝ) (h : 0 < x ^ 2 + y ^ 2) :
    HasDerivAt (fun t => (t ^ 2 + y ^ 2) ^ a) (2 * x * a * (x ^ 2 + y ^ 2) ^ (a - 1)) x := by
  have := ((hasDerivAt_pow 2 x).add_const (y ^ 2)).rpow_const (p := a) (Or.inl h.ne')
  simpa using this

theorem flowX_deriv_x (h : 0 < x ^ 2 + y ^ 2) : HasDerivAt (fun t => flowX M t y) (flowXX M x y) x := by
  have := ((pow_deriv (-3 / 4) h).const_mul (-√(2 * M))).mul (hasDerivAt_id x)
  refine HasDerivAt.congr_deriv this ?_
  unfold flowXX; norm_num; ring

theorem flowY_deriv_x (h : 0 < x ^ 2 + y ^ 2) : HasDerivAt (fun t => flowY M t y) (flowXY M x y) x := by
  have := ((pow_deriv (-3 / 4) h).const_mul (-√(2 * M))).mul_const y
  refine HasDerivAt.congr_deriv this ?_
  unfold flowXY; norm_num; ring

/-- **The flow does not swirl**: `∂_y wₓ = ∂ₓ w_y`. That is why neighbouring frames differ by a boost and no turn. -/
theorem flow_curl (h : 0 < x ^ 2 + y ^ 2) : HasDerivAt (fun t => flowX M x t) (flowXY M x y) y := by
  have e : (fun t => flowX M x t) = fun t => flowY M t x := funext fun t => flowX_symm M x t
  have s : flowXY M x y = flowXY M y x := by unfold flowXY; rw [add_comm (x ^ 2)]; ring
  rw [e, s]; exact flowY_deriv_x (by linarith)

theorem flowY_deriv_y (h : 0 < x ^ 2 + y ^ 2) : HasDerivAt (fun t => flowY M x t) (flowXX M y x) y := by
  have e : (fun t => flowY M x t) = fun t => flowX M t x := funext fun t => (flowX_symm M t x).symm
  rw [e]; exact flowX_deriv_x (by linarith)

/-- The size of the pull over distance, `M/r³`. -/
noncomputable def pull (M x y : ℝ) : ℝ := M * (x ^ 2 + y ^ 2) ^ (-3 / 2 : ℝ)

/-- **The pull is Newton's**: `(∇w) w = −M (x, y)/r³`. -/
theorem pull_eq (hM : 0 ≤ M) (h : 0 < x ^ 2 + y ^ 2) :
    flowXX M x y * flowX M x y + flowXY M x y * flowY M x y = -pull M x y * x ∧
      flowXY M x y * flowX M x y + flowXX M y x * flowY M x y = -pull M x y * y := by
  have c := sq_sqrt (show 0 ≤ 2 * M by positivity)
  have g := quarter_sq h
  have m := quarter_mul h
  unfold flowXX flowXY flowX flowY pull
  rw [add_comm (y ^ 2)]
  set G := (x ^ 2 + y ^ 2) ^ (-3 / 4 : ℝ)
  set H := (x ^ 2 + y ^ 2) ^ (-7 / 4 : ℝ)
  set R := (x ^ 2 + y ^ 2) ^ (-3 / 2 : ℝ)
  constructor
  · linear_combination (x * G ^ 2 - 3 / 2 * x * (G * H * (x ^ 2 + y ^ 2))) * c + 2 * M * x * g - 3 * M * x * m
  · linear_combination (y * G ^ 2 - 3 / 2 * y * (G * H * (x ^ 2 + y ^ 2))) * c + 2 * M * y * g - 3 * M * y * m

/-- **It is the gradient of the clock rate's `w²/2`**, across the ray. A hovering clock runs at `√(1 − w²)`. -/
theorem pull_grad (hM : 0 ≤ M) (h : 0 < x ^ 2 + y ^ 2) :
    HasDerivAt (fun t => (flowX M x t ^ 2 + flowY M x t ^ 2) / 2) (-pull M x y * y) y := by
  have := (((flow_curl (M := M) h).pow 2).add ((flowY_deriv_y (M := M) h).pow 2)).div_const 2
  refine HasDerivAt.congr_deriv this ?_
  rw [← (pull_eq hM h).2]; push_cast; ring

/-- **The two halves are equal at every point.** As the path runs along `x`, the area swept by `w` grows exactly as fast
as the pull turns the ray. -/
theorem swept_eq_pull (hM : 0 ≤ M) (h : 0 < x ^ 2 + y ^ 2) :
    (flowXX M x y * flowY M x y - flowXY M x y * flowX M x y) / 2 = pull M x y * y := by
  have c := sq_sqrt (show 0 ≤ 2 * M by positivity)
  have g := quarter_sq h
  unfold flowXX flowXY flowX flowY pull
  set G := (x ^ 2 + y ^ 2) ^ (-3 / 4 : ℝ)
  linear_combination (y * G ^ 2 / 2) * c + M * y * g

end Flow

/-- **Equal halves mean inverse-square gravity.** For an inflow with `w² = F(r)`, the pull across a ray at height `b` is
`−F'(r)/2 · b/r` and the area swept is `F(r)/2 · b/r²`. They agree at every distance exactly when `F = c/r`. -/
theorem double_iff {F F' : ℝ → ℝ} (hF : ∀ r, 0 < r → HasDerivAt F (F' r) r) {b : ℝ} (hb : b ≠ 0) :
    (∀ r, 0 < r → -F' r / 2 * (b / r) = F r / 2 * (b / r ^ 2)) ↔ ∃ c, ∀ r, 0 < r → F r = c / r := by
  have key : ∀ r, 0 < r → (-F' r / 2 * (b / r) = F r / 2 * (b / r ^ 2) ↔ F' r * r + F r = 0) := by
    intro r hr
    have := hr.ne'
    field_simp
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have d : ∀ r, 0 < r → HasDerivAt (fun r => F r * r) 0 r := fun r hr => by
      have := (hF r hr).mul (hasDerivAt_id r)
      refine HasDerivAt.congr_deriv this ?_
      simpa using (key r hr).1 (h r hr)
    refine ⟨F 1 * 1, fun r hr => ?_⟩
    have := isOpen_Ioi.is_const_of_deriv_eq_zero (isPreconnected_Ioi (a := (0 : ℝ)))
      (fun s hs => (d s hs).differentiableAt.differentiableWithinAt) (fun s hs => (d s hs).deriv)
      (show r ∈ Set.Ioi 0 from hr) (show (1 : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.2 one_pos)
    rw [eq_div_iff hr.ne']; exact this
  · rintro ⟨c, hc⟩ r hr
    rw [key r hr, hc r hr]
    have e : F =ᶠ[𝓝 r] fun r => c / r := by
      filter_upwards [Ioi_mem_nhds hr] with s hs using hc s hs
    have := ((hF r hr).congr_of_eventuallyEq e.symm).unique ((hasDerivAt_inv hr.ne').const_mul c)
    rw [this]; field_simp; ring

/-! ## The bending -/

/-- The turn gathered so far along the line `y = b`: the area swept by `w`, and also the pull across the ray. -/
noncomputable def swept (M b x : ℝ) : ℝ := M / b * (x * (x ^ 2 + b ^ 2) ^ (-1 / 2 : ℝ) + 1)

/-- The pull gathered along the ray. It cancels between the way in and the way out. -/
noncomputable def along (M b x : ℝ) : ℝ := M * (x ^ 2 + b ^ 2) ^ (-1 / 2 : ℝ)

/-- What moves along `x` at speed `v`, as `(t, x, y)`. Light has `v = 1`. -/
def start (v : ℝ) : Fin 3 → ℝ := ![1, v, 0]

/-- The change of `start v` at second order, after coming from far away to `x`: the symmetric part of the boosts, their
turn, and the pull, which acts for the time `1/v` per unit of length. -/
noncomputable def second (M b v x : ℝ) : Fin 3 → ℝ :=
  (1 / 2 : ℝ) • (K (flowX M x b) (flowY M x b) *ᵥ (K (flowX M x b) (flowY M x b) *ᵥ start v)) +
    swept M b x • (J *ᵥ start v) + (1 / v) • (K (along M b x) (-swept M b x) *ᵥ start v)

section Bend
variable {M b v : ℝ}

theorem second_eq (M b v x : ℝ) : second M b v x =
    ![1 / 2 * (flowX M x b * flowX M x b + flowY M x b * flowY M x b) + 1 / v * (along M b x * v),
      1 / 2 * (flowX M x b * flowX M x b * v) + 1 / v * along M b x,
      1 / 2 * (flowX M x b * flowY M x b * v) - swept M b x * v - 1 / v * swept M b x] := by
  have j : J *ᵥ start v = ![0, 0, -v] := by
    ext i; fin_cases i <;> simp [J, start, mulVec, dotProduct, Fin.sum_univ_three]
  rw [second, j]
  ext i; fin_cases i <;> simp [K, start, dotProduct, Fin.sum_univ_three] <;> first | ring1 | (left; ring)

theorem swept_deriv (hb : b ≠ 0) (x : ℝ) : HasDerivAt (swept M b) (pull M x b * b) x := by
  have h : 0 < x ^ 2 + b ^ 2 := by positivity
  have := (((hasDerivAt_id x).mul (pow_deriv (-1 / 2) h)).add_const 1).const_mul (M / b)
  refine HasDerivAt.congr_deriv this ?_
  unfold pull
  rw [half_eq h]
  norm_num
  field_simp; ring

theorem along_deriv (hb : b ≠ 0) (x : ℝ) : HasDerivAt (along M b) (-pull M x b * x) x := by
  have h : 0 < x ^ 2 + b ^ 2 := by positivity
  have := (pow_deriv (-1 / 2) h).const_mul M
  refine HasDerivAt.congr_deriv this ?_
  unfold pull; norm_num; ring

/-- **`second` solves the transport at second order**: its rate is the rate of the boosts after the boosts so far, plus
the pull. -/
theorem second_deriv (hM : 0 ≤ M) (hb : b ≠ 0) (x : ℝ) :
    HasDerivAt (second M b v)
      (K (flowXX M x b) (flowXY M x b) *ᵥ (K (flowX M x b) (flowY M x b) *ᵥ start v) +
        (1 / v) • (K (flowXX M x b * flowX M x b + flowXY M x b * flowY M x b)
          (flowXY M x b * flowX M x b + flowXX M b x * flowY M x b) *ᵥ start v)) x := by
  have h : 0 < x ^ 2 + b ^ 2 := by positivity
  have dX := flowX_deriv_x (M := M) h
  have dY := flowY_deriv_x (M := M) h
  have dA := swept_deriv (M := M) hb x
  have dP := along_deriv (M := M) hb x
  have area := swept_eq_pull hM h
  rw [(pull_eq hM h).1, (pull_eq hM h).2, hasDerivAt_pi]
  simp only [second_eq]
  intro i
  fin_cases i
  · have := (((dX.mul dX).add (dY.mul dY)).const_mul (1 / 2)).add ((dP.mul_const v).const_mul (1 / v))
    refine HasDerivAt.congr_deriv this ?_
    · simp [K, start, dotProduct, Fin.sum_univ_three]; ring
  · have := (((dX.mul dX).mul_const v).const_mul (1 / 2)).add (dP.const_mul (1 / v))
    refine HasDerivAt.congr_deriv this ?_
    · simp [K, start, dotProduct, Fin.sum_univ_three]; ring
  · have := ((((dX.mul dY).mul_const v).const_mul (1 / 2)).sub (dA.mul_const v)).sub (dA.const_mul (1 / v))
    refine HasDerivAt.congr_deriv this ?_
    · simp [K, start, dotProduct, Fin.sum_univ_three]
      linear_combination v * area

theorem far (b : ℝ) {l : Filter ℝ} (hl : Tendsto (fun x : ℝ => x ^ 2) l atTop) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x => (x ^ 2 + b ^ 2) ^ (-a)) l (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp (tendsto_atTop_add_const_right l (b ^ 2) hl)

theorem sign_top (b : ℝ) : Tendsto (fun x => x * (x ^ 2 + b ^ 2) ^ (-1 / 2 : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => (1 + (b / x) ^ 2) ^ (-1 / 2 : ℝ)) atTop (𝓝 ((1 + 0 ^ 2) ^ (-1 / 2 : ℝ))) :=
    ((((tendsto_const_nhds (x := b)).div_atTop tendsto_id).pow 2).const_add 1).rpow_const (Or.inl (by norm_num))
  norm_num at h1
  refine (h1.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with x hx
  have e : x ^ 2 + b ^ 2 = x ^ 2 * (1 + b ^ 2 / x ^ 2) := by field_simp
  have s : (x ^ 2) ^ (-1 / 2 : ℝ) = x⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hx.le]; norm_num [rpow_neg_one]
  rw [e, mul_rpow (by positivity) (by positivity), s, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
  norm_num [div_pow]

theorem sign_bot (b : ℝ) : Tendsto (fun x => x * (x ^ 2 + b ^ 2) ^ (-1 / 2 : ℝ)) atBot (𝓝 (-1)) := by
  have := ((sign_top b).comp tendsto_neg_atBot_atTop).neg
  refine this.congr fun x => ?_
  simp

/-- **Slow clocks alone give `2M/b`**, half of what is seen: the pull across the ray, gathered over the whole path. -/
theorem pull_total : Tendsto (swept M b) atTop (𝓝 (2 * M / b)) := by
  have := ((sign_top b).add_const 1).const_mul (M / b)
  rwa [show M / b * (1 + 1) = 2 * M / b by ring] at this

/-- Far along the line, where `x/r → s`, the boosts have undone themselves and the turn and the pull are left. -/
theorem second_lim {l : Filter ℝ} (hl : Tendsto (fun x : ℝ => x ^ 2) l atTop) {s : ℝ}
    (hs : Tendsto (fun x => x * (x ^ 2 + b ^ 2) ^ (-1 / 2 : ℝ)) l (𝓝 s)) :
    Tendsto (second M b v) l (𝓝 ![0, 0, -(M / b * (s + 1)) * (v + 1 / v)]) := by
  have f4 : Tendsto (fun x => (x ^ 2 + b ^ 2) ^ (-1 / 4 : ℝ)) l (𝓝 0) := by
    simpa [neg_div] using far b hl (a := 1 / 4) (by norm_num)
  have f34 : Tendsto (fun x => (x ^ 2 + b ^ 2) ^ (-3 / 4 : ℝ)) l (𝓝 0) := by
    simpa [neg_div] using far b hl (a := 3 / 4) (by norm_num)
  have f2 : Tendsto (fun x => (x ^ 2 + b ^ 2) ^ (-1 / 2 : ℝ)) l (𝓝 0) := by
    simpa [neg_div] using far b hl (a := 1 / 2) (by norm_num)
  have pos : ∀ᶠ x in l, 0 < x ^ 2 + b ^ 2 := by
    filter_upwards [hl.eventually_gt_atTop 0] with x hx using by positivity
  have X : Tendsto (fun x => flowX M x b) l (𝓝 0) := by
    have := (hs.mul f4).const_mul (-√(2 * M))
    rw [mul_zero, mul_zero] at this
    refine this.congr' ?_
    filter_upwards [pos] with x hx
    have e : (x ^ 2 + b ^ 2) ^ (-3 / 4 : ℝ) = (x ^ 2 + b ^ 2) ^ (-1 / 2 : ℝ) * (x ^ 2 + b ^ 2) ^ (-1 / 4 : ℝ) := by
      rw [← rpow_add hx]; norm_num
    rw [flowX, e]; ring
  have Y : Tendsto (fun x => flowY M x b) l (𝓝 0) := by
    simpa [flowY] using (f34.const_mul (-√(2 * M))).mul_const b
  have A : Tendsto (swept M b) l (𝓝 (M / b * (s + 1))) := (hs.add_const 1).const_mul _
  have P : Tendsto (along M b) l (𝓝 0) := by
    have := f2.const_mul M
    rwa [mul_zero] at this
  rw [tendsto_pi_nhds]
  simp only [second_eq]
  intro i
  fin_cases i
  · have := (((X.mul X).add (Y.mul Y)).const_mul (1 / 2)).add ((P.mul_const v).const_mul (1 / v))
    refine (this.trans (le_of_eq (congrArg 𝓝 ?_)))
    · simp
  · have := (((X.mul X).mul_const v).const_mul (1 / 2)).add (P.const_mul (1 / v))
    refine (this.trans (le_of_eq (congrArg 𝓝 ?_)))
    · simp
  · have := ((((X.mul Y).mul_const v).const_mul (1 / 2)).sub (A.mul_const v)).sub (A.const_mul (1 / v))
    refine (this.trans (le_of_eq (congrArg 𝓝 ?_)))
    · simp; ring

/-- Nothing has happened yet far away on the way in. -/
theorem second_start : Tendsto (second M b v) atBot (𝓝 0) := by
  have h := second_lim (M := M) (b := b) (v := v)
    (by simpa [Function.comp_def] using
      (tendsto_pow_atTop (α := ℝ) (two_ne_zero (α := ℕ))).comp tendsto_neg_atBot_atTop) (sign_bot b)
  convert h using 2
  ext i; fin_cases i <;> simp

/-- The angle of bending toward the mass at leading order: the sideways part over the forward part, after the whole path. -/
noncomputable def bend (M b v : ℝ) : ℝ := -(limUnder atTop (second M b v)) 2 / v

/-- After the whole path only a sideways part is left. -/
theorem second_end : Tendsto (second M b v) atTop (𝓝 ![0, 0, -(2 * M / b) * (v + 1 / v)]) := by
  have h := second_lim (M := M) (b := b) (v := v) (tendsto_pow_atTop two_ne_zero) (sign_top b)
  convert h using 5; ring

/-- **The bending at speed `v`**: a turn of `2M/b` that is the same for everything, and Newton's `2M/(b v²)`. -/
theorem bend_eq (hv : v ≠ 0) : bend M b v = 2 * M / b + 2 * M / b / v ^ 2 := by
  rw [bend, second_end.limUnder_eq]
  simp only [cons_val]
  field_simp

/-- **Light bends by `4M/b`**, twice what slow clocks give alone. -/
theorem bend_light : bend M b 1 = 4 * M / b := by rw [bend_eq one_ne_zero]; ring

end Bend

/-! ## Round a circle -/

/-- **Once round a circular orbit the swept area is `πw²`**, which is `2πM/r` for `w² = 2M/r`. -/
theorem orbit_turn (M r w : ℝ) (hw : w ^ 2 = 2 * M / r) :
    ∫ t in (0 : ℝ)..(2 * π), ((-w * cos t) * deriv (fun t => -w * sin t) t -
      (-w * sin t) * deriv (fun t => -w * cos t) t) / 2 = 2 * π * M / r := by
  have e : ∀ t, ((-w * cos t) * deriv (fun t => -w * sin t) t -
      (-w * sin t) * deriv (fun t => -w * cos t) t) / 2 = w ^ 2 / 2 := fun t => by
    rw [((hasDerivAt_sin t).const_mul (-w)).deriv, ((hasDerivAt_cos t).const_mul (-w)).deriv]
    linear_combination (w ^ 2 / 2) * sin_sq_add_cos_sq t
  simp only [e, intervalIntegral.integral_const, smul_eq_mul, hw]
  ring

end FlatGravity
