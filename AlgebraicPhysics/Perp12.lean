import AlgebraicPhysics.Axial12

/-!
# The second view of ℤ[ζ₁₂]: conjugation, norm, inflation

`Charge12.lean` writes `ℤ[ζ₁₂]` as `a + b·ω` with Gaussian `a`, `b`. As a lattice it has rank 4, and in the plane it is
dense, not a lattice. Seen twice, it is periodic: once through `ζ` itself, **physical space**, and once through the
Galois map `ζ ↦ ζ⁵`, **perpendicular space**. A dodecagonal quasicrystal is the points whose perpendicular image lies in
a window. The idea being built toward is a cellular automaton on the whole rank-4 lattice, with the quasicrystal only
its view.

Everything here is over the integers. Sizes are kept as squares, and the square of a size is itself a value of the ring:
`|x|² = x·x*`, with `*` the complex conjugation of `Lattice12.lean`, in the real part `ℤ[√3]`.

## The results

* **The conjugation `σ₅`** sends `ζ` to `ζ⁵`. It fixes the Gaussian part and conjugates the Eisenstein one,
  `a + b·ω ↦ a + b·ω²`, which is `⟨a − b, −b⟩` (`perp`). It is multiplicative, its own inverse, and fixes `ℤ[i]`
  (`perp_mul`, `perp_perp`, `perp_gauss`, `perp_zeta`). It is not `Axial12.lean`'s `σ`, which sends `ζ` to `ζ⁷`,
  conjugating `i` and fixing `ω` (`sig`). The two compose to complex conjugation, `ζ ↦ ζ¹¹` (`perp_sig`), so the
  whole Galois group `{1, 5, 7, 11}` is here: the axial charge reads one conjugation, space the other.
* **The norm** `N(x) = |x|²·|σ₅x|²` is an integer (`norm`, `absSq_mul_absSq_perp`). It is multiplicative
  (`norm_mul`), and `4·N(x)` is a sum of two squares with weights 1 and 3 (`four_norm`).
* **No point is small in both views.** `N(x) ≥ 1` for every `x ≠ 0` (`norm_pos`). The physical size times the
  perpendicular size is at least 1, and the units sit on the bound. The proof needs `√3` to be irrational, by descent
  (`four_sq_eq_three_sq`).
* **The inflation unit** `u = 2 + √3`, with `√3 = ζ − ζ⁵` (`sqrt3`, `sqrt3_sq`). It is real, its conjugate is
  `2 − √3 = u⁻¹` (`u_mul_perp_u`), and it is no root of unity (`u_not_root`). Multiplying by it scales `|x|²` by `u²`
  and `|σ₅x|²` by `u⁻²` exactly (`absSq_u_mul`, `absSq_perp_u_mul`), keeping `N`: about 3.73 out in physical space,
  the same in, in perpendicular space. It sends a point in the window to one still in it, far away.

That last is the candidate for a bond light makes: two visible points, far apart in physical space, joined by one
multiplication that keeps a conserved quantity.
-/

namespace AlgebraicPhysics.Perp12

open T Motion Gauge Charge12 Lattice12 Axial12

/-! ## The conjugation `σ₅ : ζ ↦ ζ⁵` -/

/-- `a + b·ω ↦ a + b·ω²`, which is `(a − b) − b·ω`, since `ω² = −1 − ω`. -/
def perp (x : Z12) : Z12 := ⟨x.a - x.b, -x.b⟩

theorem perp_mul (x y : Z12) : perp (x * y) = perp x * perp y := by
  ext <;> simp [perp, Charge12.mul_def] <;> ring

theorem perp_one : perp 1 = 1 := by decide

theorem perp_perp (x : Z12) : perp (perp x) = x := by
  ext <;> simp [perp]

/-- `σ₅` fixes the Gaussian integers: `i = ζ³ ↦ ζ¹⁵ = ζ³`. -/
theorem perp_gauss (c : GaussianInt) : perp (gauss c) = gauss c := by
  ext <;> simp [perp, gauss]

theorem perp_zeta : perp zeta = zpow zeta 5 := by decide

/-- On every power of `ζ`, `σ₅` is `ζⁿ ↦ ζ⁵ⁿ`. -/
theorem perp_zeta_pow : (List.range 12).all fun n => perp (zpow zeta n) == zpow zeta (5 * n % 12) := by
  decide

/-- **The two conjugations make the third**: `σ₅ ∘ σ₇` is complex conjugation, `ζ ↦ ζ¹¹`, and they commute. -/
theorem perp_sig (x : Z12) : perp (sig x) = star x ∧ sig (perp x) = star x := by
  constructor <;> ext <;> simp [perp, sig, Lattice12.star_def]

/-! ## Sizes -/

theorem star_perp (x : Z12) : star (perp x) = perp (star x) := by
  ext <;> simp [Lattice12.star_def, perp]

/-- The square of the size, `|x|² = x·τ(x)`, in the real part of the ring. -/
def absSq (x : Z12) : Z12 := x * star x

theorem absSq_real (x : Z12) : star (absSq x) = absSq x := by
  ext <;> simp [absSq, Lattice12.star_def, Charge12.mul_def] <;> ring

theorem absSq_mul (x y : Z12) : absSq (x * y) = absSq x * absSq y := by
  ext <;> simp [absSq, Lattice12.star_def, Charge12.mul_def] <;> ring

/-! ## The norm -/

/-- The Eisenstein form with Gaussian coefficients, `x·σ(x)`: it lies in `ℤ[i]`. -/
def form (x : Z12) : GaussianInt := x.a * x.a - x.a * x.b + x.b * x.b

theorem mul_perp (x : Z12) : x * perp x = gauss (form x) := by
  ext <;> simp [perp, Charge12.mul_def, gauss, form] <;> ring

theorem form_mul (x y : Z12) : form (x * y) = form x * form y := by
  simp only [form, Charge12.mul_def]; ring

/-- `N(x)`: the Gaussian norm of `x·σ(x)`, the product of `x` over all four embeddings. -/
def norm (x : Z12) : ℤ := (form x).norm

theorem norm_mul (x y : Z12) : norm (x * y) = norm x * norm y := by
  simp only [norm, form_mul, Zsqrtd.norm_mul]

/-- **`N` is the product of the two sizes**: `|x|²·|σ₅x|² = N(x)`. -/
theorem absSq_mul_absSq_perp (x : Z12) : absSq x * absSq (perp x) = gauss (norm x) := by
  ext <;> simp [absSq, Lattice12.star_def, perp, Charge12.mul_def, gauss, norm, form, Zsqrtd.norm_def] <;> ring

/-- **`4·N` as squares.** With `s = |a|²`, `t = |b|²`, `r = Re(a·b̄)`:
`4·N = (2s − t − 2r)² + 3·(t − 2r)²`. -/
theorem four_norm (x : Z12) :
    4 * norm x =
      (2 * (x.a.re ^ 2 + x.a.im ^ 2) - (x.b.re ^ 2 + x.b.im ^ 2) - 2 * (x.a.re * x.b.re + x.a.im * x.b.im)) ^ 2 +
        3 * ((x.b.re ^ 2 + x.b.im ^ 2) - 2 * (x.a.re * x.b.re + x.a.im * x.b.im)) ^ 2 := by
  simp [norm, form, Zsqrtd.norm_def]; ring

theorem norm_nonneg (x : Z12) : 0 ≤ norm x := by
  have h := four_norm x
  nlinarith [sq_nonneg (2 * (x.a.re ^ 2 + x.a.im ^ 2) - (x.b.re ^ 2 + x.b.im ^ 2) -
      2 * (x.a.re * x.b.re + x.a.im * x.b.im)),
    sq_nonneg ((x.b.re ^ 2 + x.b.im ^ 2) - 2 * (x.a.re * x.b.re + x.a.im * x.b.im))]

/-- **`√3` is irrational**, as integers: `4q² = 3t²` only at `t = 0`. By descent on `t`. -/
theorem four_sq_eq_three_sq (q t : ℤ) (h : 4 * q ^ 2 = 3 * t ^ 2) : t = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, t.natAbs = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing q t with
  | _ n ih =>
  have h3 : (3 : ℤ) ∣ q := by
    have : (3 : ℤ) ∣ 4 * q ^ 2 := ⟨t ^ 2, h⟩
    rcases (Int.prime_three.dvd_mul).1 this with h4 | hq
    · exact absurd h4 (by decide)
    · exact Int.prime_three.dvd_of_dvd_pow hq
  obtain ⟨q', rfl⟩ := h3
  have ht : (3 : ℤ) ∣ t := by
    have : t ^ 2 = 3 * (4 * q' ^ 2) := by linarith
    exact Int.prime_three.dvd_of_dvd_pow ⟨_, this⟩
  obtain ⟨t', rfl⟩ := ht
  have h' : 4 * q' ^ 2 = 3 * t' ^ 2 := by nlinarith
  by_contra hne
  have ht' : t' ≠ 0 := by rintro rfl; simp at hne
  have : t'.natAbs < n := by
    rw [← hn, Int.natAbs_mul, show (3 : ℤ).natAbs = 3 from rfl]
    have : 0 < t'.natAbs := Int.natAbs_pos.2 ht'
    omega
  exact ht' (ih _ this q' t' h' rfl)

/-- **No point is small in both views**: `N(x) ≥ 1` unless `x = 0`. -/
theorem norm_pos (x : Z12) (hx : x ≠ 0) : 0 < norm x := by
  rcases (norm_nonneg x).lt_or_eq with h | h
  · exact h
  exfalso
  apply hx; change x = ⟨0, 0⟩
  have h4 := four_norm x
  rw [← h] at h4
  set s := x.a.re ^ 2 + x.a.im ^ 2
  set t := x.b.re ^ 2 + x.b.im ^ 2
  set r := x.a.re * x.b.re + x.a.im * x.b.im
  have e1 : t - 2 * r = 0 := by nlinarith [sq_nonneg (2 * s - t - 2 * r), sq_nonneg (t - 2 * r)]
  have e2 : 2 * s - t - 2 * r = 0 := by nlinarith [sq_nonneg (2 * s - t - 2 * r), sq_nonneg (t - 2 * r)]
  -- Lagrange: s·t = r² + q², so with s = t = 2r, 4q² = 3t².
  have lag : s * t = r ^ 2 + (x.a.re * x.b.im - x.a.im * x.b.re) ^ 2 := by simp only [s, t, r]; ring
  have key : 4 * (x.a.re * x.b.im - x.a.im * x.b.re) ^ 2 = 3 * t ^ 2 := by nlinarith
  have t0 : t = 0 := four_sq_eq_three_sq _ _ key
  have s0 : s = 0 := by linarith
  have b1 : x.b.re = 0 := by nlinarith [sq_nonneg x.b.re, sq_nonneg x.b.im]
  have b2 : x.b.im = 0 := by nlinarith [sq_nonneg x.b.re, sq_nonneg x.b.im]
  have a1 : x.a.re = 0 := by nlinarith [sq_nonneg x.a.re, sq_nonneg x.a.im]
  have a2 : x.a.im = 0 := by nlinarith [sq_nonneg x.a.re, sq_nonneg x.a.im]
  ext <;> simp [a1, a2, b1, b2]

/-! ## `√3` and the inflation unit -/

/-- `√3 = ζ − ζ⁵`. -/
def sqrt3 : Z12 := ⟨-gi, -2 * gi⟩

theorem sqrt3_eq : sqrt3 = zeta - zpow zeta 5 := by decide

theorem sqrt3_sq : sqrt3 * sqrt3 = gauss 3 := by decide

/-- `σ₅` turns `√3` into `−√3`. -/
theorem perp_sqrt3 : perp sqrt3 = ⟨gi, 2 * gi⟩ := by decide

/-- `u = 2 + √3`. -/
def u : Z12 := ⟨2 - gi, -2 * gi⟩

theorem u_eq : u = 1 + 1 + sqrt3 := by decide

/-- **`σ(u) = 2 − √3` is `u⁻¹`**: `u` is a unit, `N(u) = 1`. -/
theorem u_mul_perp_u : u * perp u = 1 := by decide

theorem norm_u : norm u = 1 := by decide

/-- `u` is real, and so is `σ(u)`. -/
theorem star_u : star u = u ∧ star (perp u) = perp u := by decide

/-- **`u` is no root of unity**: it is none of the twelve powers of `ζ`, which are all the roots of unity there are. -/
theorem u_not_root : ∀ n < 12, zpow zeta n ≠ u := by decide

/-- **Inflation, in physical space**: `|u·x|² = u²·|x|²`. -/
theorem absSq_u_mul (x : Z12) : absSq (u * x) = u * u * absSq x := by
  rw [absSq_mul, show absSq u = u * u from by rw [absSq, star_u.1]]

/-- **and the same, inverted, in perpendicular space**: `|σ₅(u·x)|² = σ₅(u)²·|σ₅x|²`, with `σ₅(u) = u⁻¹`. -/
theorem absSq_perp_u_mul (x : Z12) : absSq (perp (u * x)) = perp u * perp u * absSq (perp x) := by
  rw [perp_mul, absSq_mul, show absSq (perp u) = perp u * perp u from by rw [absSq, star_u.2]]

end AlgebraicPhysics.Perp12
