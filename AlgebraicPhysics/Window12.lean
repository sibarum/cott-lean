import AlgebraicPhysics.Perp12
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The window: what inflation keeps, and why the view is discrete

`Perp12.lean` gives `ℤ[ζ₁₂]` its two views, physical (through `ζ`) and perpendicular (through `σ₅ : ζ ↦ ζ⁵`), and the
unit `u = 2 + √3` that trades one for the other. This file makes the comparisons that claim rests on.

The square of a size is a value of the ring, and it is always a pair of integers `m + n·√3` (`absSq_eq`). The second
view has the same `m` and the opposite `n` (`absSq_perp_eq`). The algebra stays in the integers: inflation is
`(m, n) ↦ (7m + 12n, 4m + 7n)`, multiplication by `u² = 7 + 4√3` (`sm_u_mul`, `sn_u_mul`).

Only the order needs `√3` as a number. It is brought in late and by name: `phys x = m + n·√3` and
`perpSize x = m − n·√3` in `ℝ`, the two sizes squared. Everything else is decided before that.

## The results

* **Both sizes are nonnegative, positive unless `x = 0`, and their product is the norm** (`phys_nonneg`,
  `perpSize_nonneg`, `phys_pos`, `perpSize_pos`, `phys_mul_perpSize`).
* **Inflation**: `phys(u·x) = (7 + 4√3)·phys x` and `perpSize(u·x) = (7 − 4√3)·perpSize x` (`phys_u_mul`,
  `perpSize_u_mul`); for `x ≠ 0` the first grows and the second shrinks (`phys_u_mul_gt`, `perpSize_u_mul_lt`).
* **The window** `perpSize x ≤ c` is kept by `u`, every power of it (`window_u_mul`, `window_upow`), while
  `phys(uᵏ·x) ≥ (1 + 12k)·phys x` (`phys_upow_ge`): the point stays in the view and goes as far off as wished.
* **The view is discrete**: within physical size `R`, the window holds only points whose four coordinates have
  squares summing to at most `R + c` (`coords_bounded`), finitely many (`view_finite`). A dense module, cut by a
  window, is a set of separated points: a quasicrystal, not a smear.
-/

namespace AlgebraicPhysics.Window12

open T Motion Gauge Charge12 Lattice12 Axial12 Perp12

/-! ## Sizes as pairs of integers -/

/-- The rational part `m` of `|x|²`: `|a|² + |b|² − Re(a·b̄)`. -/
def sm (x : Z12) : ℤ :=
  (x.a.re ^ 2 + x.a.im ^ 2) + (x.b.re ^ 2 + x.b.im ^ 2) - (x.a.re * x.b.re + x.a.im * x.b.im)

/-- The `√3` part `n` of `|x|²`: `Im(a·b̄)`. -/
def sn (x : Z12) : ℤ := x.a.im * x.b.re - x.a.re * x.b.im

/-- `m + n·√3` in the ring. -/
def ofR3 (m n : ℤ) : Z12 := ⟨⟨m, -n⟩, ⟨0, -2 * n⟩⟩

theorem ofR3_eq (m n : ℤ) : ofR3 m n = gauss ⟨m, 0⟩ + gauss ⟨n, 0⟩ * sqrt3 := by
  ext <;> simp [ofR3, gauss, sqrt3, gi, Lattice12.add_def, Charge12.mul_def]
  ring

/-- **`|x|²` is `m + n·√3`.** -/
theorem absSq_eq (x : Z12) : absSq x = ofR3 (sm x) (sn x) := by
  ext <;> simp [absSq, Lattice12.star_def, Charge12.mul_def, ofR3, sm, sn] <;> ring

theorem sm_perp (x : Z12) : sm (perp x) = sm x := by simp [sm, perp]; ring

theorem sn_perp (x : Z12) : sn (perp x) = -sn x := by simp [sn, perp]; ring

/-- **The second view has the opposite `√3` part**: `|σ₅x|² = m − n·√3`. -/
theorem absSq_perp_eq (x : Z12) : absSq (perp x) = ofR3 (sm x) (-sn x) := by
  rw [absSq_eq, sm_perp, sn_perp]

/-- `m² − 3n² = N(x)`. -/
theorem sm_sq_sub (x : Z12) : sm x ^ 2 - 3 * sn x ^ 2 = Perp12.norm x := by
  simp [sm, sn, Perp12.norm, form, Zsqrtd.norm_def]; ring

/-- `2m ≥ |a|² + |b|²`: the difference is `|a − b|²`. -/
theorem two_sm_ge (x : Z12) : x.a.re ^ 2 + x.a.im ^ 2 + (x.b.re ^ 2 + x.b.im ^ 2) ≤ 2 * sm x := by
  simp only [sm]; nlinarith [sq_nonneg (x.a.re - x.b.re), sq_nonneg (x.a.im - x.b.im)]

/-- **Inflation on the pair**: `u²·(m + n√3) = (7m + 12n) + (4m + 7n)√3`. -/
theorem sm_u_mul (x : Z12) : sm (u * x) = 7 * sm x + 12 * sn x := by
  simp [sm, sn, u, gi, Charge12.mul_def]; ring

theorem sn_u_mul (x : Z12) : sn (u * x) = 4 * sm x + 7 * sn x := by
  simp [sm, sn, u, gi, Charge12.mul_def]; ring

/-! ## The order, applied late: `√3` as a number -/

/-- `√3` in `ℝ`, the one place a number is taken. -/
noncomputable def r3 : ℝ := Real.sqrt 3

theorem r3_sq : r3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem r3_pos : 0 < r3 := Real.sqrt_pos.2 (by norm_num)

theorem r3_gt : 3 / 2 < r3 := by nlinarith [r3_sq, r3_pos]

theorem r3_lt : r3 < 7 / 4 := by nlinarith [r3_sq, r3_pos]

/-- The physical size squared, `m + n·√3`. -/
noncomputable def phys (x : Z12) : ℝ := sm x + sn x * r3

/-- The perpendicular size squared, `m − n·√3`. -/
noncomputable def perpSize (x : Z12) : ℝ := sm x - sn x * r3

theorem perpSize_eq_phys_perp (x : Z12) : perpSize x = phys (perp x) := by
  simp [perpSize, phys, sm_perp, sn_perp]; ring

/-- **The product of the two sizes is the norm.** -/
theorem phys_mul_perpSize (x : Z12) : phys x * perpSize x = Perp12.norm x := by
  rw [← sm_sq_sub]; simp only [phys, perpSize]; push_cast
  linear_combination (-(sn x : ℝ) ^ 2) * r3_sq

theorem sum_sizes (x : Z12) : phys x + perpSize x = 2 * sm x := by simp [phys, perpSize]; ring

theorem sm_nonneg (x : Z12) : 0 ≤ sm x := by
  nlinarith [two_sm_ge x, sq_nonneg x.a.re, sq_nonneg x.a.im, sq_nonneg x.b.re, sq_nonneg x.b.im]

theorem phys_nonneg (x : Z12) : 0 ≤ phys x := by
  have hN : (0 : ℝ) ≤ Perp12.norm x := by exact_mod_cast Perp12.norm_nonneg x
  have hp := phys_mul_perpSize x
  have hs := sum_sizes x
  have hm : (0 : ℝ) ≤ sm x := by exact_mod_cast sm_nonneg x
  by_contra h
  replace h := lt_of_not_ge h
  nlinarith

theorem perpSize_nonneg (x : Z12) : 0 ≤ perpSize x := by
  rw [perpSize_eq_phys_perp]; exact phys_nonneg _

theorem phys_pos (x : Z12) (hx : x ≠ 0) : 0 < phys x := by
  have hN : (1 : ℝ) ≤ Perp12.norm x := by exact_mod_cast Perp12.norm_pos x hx
  have hp := phys_mul_perpSize x
  rcases (phys_nonneg x).lt_or_eq with h | h
  · exact h
  · rw [← h] at hp; linarith

theorem perpSize_pos (x : Z12) (hx : x ≠ 0) : 0 < perpSize x := by
  have hN : (1 : ℝ) ≤ Perp12.norm x := by exact_mod_cast Perp12.norm_pos x hx
  have hp := phys_mul_perpSize x
  rcases (perpSize_nonneg x).lt_or_eq with h | h
  · exact h
  · rw [← h] at hp; linarith

/-! ## Inflation -/

theorem phys_u_mul (x : Z12) : phys (u * x) = (7 + 4 * r3) * phys x := by
  simp only [phys, sm_u_mul, sn_u_mul]; push_cast
  linear_combination (-4 * (sn x : ℝ)) * r3_sq

theorem perpSize_u_mul (x : Z12) : perpSize (u * x) = (7 - 4 * r3) * perpSize x := by
  simp only [perpSize, sm_u_mul, sn_u_mul]; push_cast
  linear_combination (-4 * (sn x : ℝ)) * r3_sq

theorem phys_u_mul_gt (x : Z12) (hx : x ≠ 0) : phys x < phys (u * x) := by
  rw [phys_u_mul]; nlinarith [phys_pos x hx, r3_pos]

theorem perpSize_u_mul_lt (x : Z12) (hx : x ≠ 0) : perpSize (u * x) < perpSize x := by
  rw [perpSize_u_mul]; nlinarith [perpSize_pos x hx, r3_gt]

/-! ## The window -/

/-- `x` is seen: its perpendicular size squared is at most `c`. -/
def InWindow (c : ℝ) (x : Z12) : Prop := perpSize x ≤ c

/-- **Inflation keeps the window.** -/
theorem window_u_mul (c : ℝ) (x : Z12) (h : InWindow c x) : InWindow c (u * x) := by
  unfold InWindow at *
  rw [perpSize_u_mul]
  nlinarith [perpSize_nonneg x, r3_gt, r3_lt]

theorem upow_mul (k : ℕ) (x : Z12) : zpow u (k + 1) * x = u * (zpow u k * x) := by
  rw [zpow]; ring

theorem phys_upow (k : ℕ) (x : Z12) : phys (zpow u k * x) = (7 + 4 * r3) ^ k * phys x := by
  induction k with
  | zero => simp [zpow]
  | succ k ih => rw [upow_mul, phys_u_mul, ih]; ring

theorem perpSize_upow (k : ℕ) (x : Z12) : perpSize (zpow u k * x) = (7 - 4 * r3) ^ k * perpSize x := by
  induction k with
  | zero => simp [zpow]
  | succ k ih => rw [upow_mul, perpSize_u_mul, ih]; ring

/-- **Every power of `u` keeps the window.** -/
theorem window_upow (c : ℝ) (k : ℕ) (x : Z12) (h : InWindow c x) : InWindow c (zpow u k * x) := by
  induction k with
  | zero => simpa [zpow] using h
  | succ k ih => rw [upow_mul]; exact window_u_mul c _ ih

/-- **and moves the point as far off as wished**: `phys(uᵏ·x) ≥ (1 + 12k)·phys x`. -/
theorem phys_upow_ge (k : ℕ) (x : Z12) : (1 + 12 * k) * phys x ≤ phys (zpow u k * x) := by
  rw [phys_upow]
  have hb : 1 + (k : ℝ) * 12 ≤ (1 + 12) ^ k := one_add_mul_le_pow (by norm_num) k
  have hm : (13 : ℝ) ^ k ≤ (7 + 4 * r3) ^ k := by
    apply pow_le_pow_left₀ (by norm_num); nlinarith [r3_gt]
  norm_num at hb
  exact mul_le_mul_of_nonneg_right (by linarith) (phys_nonneg x)

/-! ## The view is discrete -/

/-- **Bounded in both views, bounded in all four coordinates.** -/
theorem coords_bounded (R c : ℝ) (x : Z12) (hR : phys x ≤ R) (hc : InWindow c x) :
    ((x.a.re ^ 2 + x.a.im ^ 2 + (x.b.re ^ 2 + x.b.im ^ 2) : ℤ) : ℝ) ≤ R + c := by
  have h2 : ((x.a.re ^ 2 + x.a.im ^ 2 + (x.b.re ^ 2 + x.b.im ^ 2) : ℤ) : ℝ) ≤ 2 * sm x := by
    exact_mod_cast two_sm_ge x
  unfold InWindow at hc
  linarith [sum_sizes x]

/-- The four coordinates. -/
def coords (x : Z12) : ℤ × ℤ × ℤ × ℤ := (x.a.re, x.a.im, x.b.re, x.b.im)

theorem coords_injective : Function.Injective coords := by
  intro x y h
  simp only [coords, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  ext <;> assumption

/-- **Finitely many points of the window lie within any physical size.** -/
theorem view_finite (R c : ℝ) : {x : Z12 | phys x ≤ R ∧ InWindow c x}.Finite := by
  obtain ⟨K, hK⟩ := exists_nat_ge (R + c)
  have box : (Set.Icc ((-K : ℤ), (-K : ℤ), (-K : ℤ), (-K : ℤ)) ((K : ℤ), (K : ℤ), (K : ℤ), (K : ℤ))).Finite :=
    Set.finite_Icc _ _
  refine Set.Finite.of_finite_image (box.subset ?_) coords_injective.injOn
  rintro _ ⟨x, ⟨hR, hc⟩, rfl⟩
  have hb := coords_bounded R c x hR hc
  have hz : x.a.re ^ 2 + x.a.im ^ 2 + (x.b.re ^ 2 + x.b.im ^ 2) ≤ (K : ℤ) := by
    have : ((x.a.re ^ 2 + x.a.im ^ 2 + (x.b.re ^ 2 + x.b.im ^ 2) : ℤ) : ℝ) ≤ (K : ℝ) := by linarith
    exact_mod_cast this
  have sq_ge : ∀ z : ℤ, -z ≤ z ^ 2 ∧ z ≤ z ^ 2 := fun z => by constructor <;> nlinarith [sq_nonneg (z + 1), sq_nonneg (z - 1)]
  have p1 := sq_nonneg x.a.re
  have p2 := sq_nonneg x.a.im
  have p3 := sq_nonneg x.b.re
  have p4 := sq_nonneg x.b.im
  obtain ⟨l1, u1⟩ := sq_ge x.a.re
  obtain ⟨l2, u2⟩ := sq_ge x.a.im
  obtain ⟨l3, u3⟩ := sq_ge x.b.re
  obtain ⟨l4, u4⟩ := sq_ge x.b.im
  simp only [coords, Set.mem_Icc, Prod.mk_le_mk]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> linarith

end AlgebraicPhysics.Window12
