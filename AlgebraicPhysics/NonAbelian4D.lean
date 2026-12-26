import AlgebraicPhysics.Colour4D
import AlgebraicPhysics.Gap4DIndex

/-!
# The overlap index of a non-abelian SU(2) field, exactly

On the `2 × 3 × 2 × 3` torus, put the fields of charge `1` and `−1` with one flux quantum in each of the planes (1, 2)
and (3, 4) on the diagonal of a `2 × 2` matrix (`base`). It is an SU(2) field (`base_mem`), and its index is
`1 + 1 = 2`. The gap carries that to a neighborhood:

* `index_two`: **every field whose links differ from `base` by `δ_μ` in direction `μ`, `Σ δ_μ < 19/500`, has index 2.**
* `twist`: `base` with one link replaced by a rotation by about `1/50`. It is in SU(2) (`twist_mem`) and has index 2
  (`twist_index`).
* `twist_not_commute`: its plaquettes at the origin in the planes (1, 2) and (3, 4) do not commute.
* `twist_not_abelian`: so **no unitary gauge transformation makes it diagonal**. It is not an abelian field in disguise.

The index is half the signature of `H = γ⁵D_W`. That this counts zero modes of the overlap operator, left-handed minus
right-handed, is the overlap's index theorem, cited as in `Index2D.lean` and not proved here.
-/

open Module Complex ComplexConjugate Matrix

namespace AlgebraicPhysics.NonAbelian4D

open Charge12 Lattice12 Index2D Index4D Gap4D Colour4D

/-- The torus. -/
abbrev Pt := Index4D.Site 2 3 2 3

/-- The charge of a colour: `1` and `11 ≡ −1`. -/
def chg (c : Fin 2) : ℕ := if c = 0 then 1 else 11

/-- The two abelian fields. -/
noncomputable def ab (c : Fin 2) : Fin 4 → Pt → ℂ := embU (Index4D.links 2 2 (chg c))

/-- Charges `1` and `−1` on the diagonal. -/
noncomputable def base : Colour4D.Links 2 3 2 3 (Fin 2) := fun μ x => diagonal fun c => ab c μ x

theorem ab_gap (c : Fin 2) : GapSignature (Index4D.form (ab c)) 73 71 (19 / 250) := by
  fin_cases c
  · exact gap_4d.1
  · exact gap_4d.2.1

theorem emb_unit {z : Z12} (h : star z * z = 1) : conj (emb z) * emb z = 1 := by
  rw [← emb_star, ← map_mul, h, map_one]

theorem ab_unit (c : Fin 2) (μ : Fin 4) (x : Pt) : conj (ab c μ x) * ab c μ x = 1 := by
  apply emb_unit
  revert c μ x; decide +kernel

theorem ab_det (μ : Fin 4) (x : Pt) : ab 0 μ x * ab 1 μ x = 1 := by
  have h : ∀ μ x, Index4D.links 2 2 (chg 0) μ x * Index4D.links 2 2 (chg 1) μ x = 1 := by decide +kernel
  unfold ab embU
  rw [← map_mul, h, map_one]

theorem base_mem (μ : Fin 4) (x : Pt) : base μ x ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff']
  refine ⟨?_, ?_⟩
  · rw [base, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext c; exact ab_unit c μ x
  · rw [base, det_diagonal, Fin.prod_univ_two, ab_det]

/-- **The index near `base` is 2**, for every matrix field, abelian or not. -/
theorem index_two (U : Colour4D.Links 2 3 2 3 (Fin 2)) {δ : Fin 4 → ℝ} (hδ : ∀ μ, 0 ≤ δ μ)
    (h : ∀ μ x, Small (U μ x - base μ x) (δ μ)) (hs : ∑ μ, δ μ < 19 / 500) : IndexN (formN U) 2 :=
  index_near_diagonal ab_gap hδ h (by linarith) (by simp)

/-! ## A field that is not abelian -/

/-- A real rotation, with `tan` of half its angle `1/100`. -/
noncomputable def rot : Matrix (Fin 2) (Fin 2) ℂ := !![9999 / 10001, -(200 / 10001); 200 / 10001, 9999 / 10001]

/-- `base` with the link from the origin in direction 1, which is `1`, replaced by `rot`. -/
noncomputable def twist : Colour4D.Links 2 3 2 3 (Fin 2) := fun μ x => if μ = 0 ∧ x = 0 then rot else base μ x

theorem base_origin : base 0 0 = 1 := by
  have h : ∀ c, Index4D.links 2 2 (chg c) 0 0 = 1 := by decide +kernel
  rw [base, ← diagonal_one]
  congr 1; funext c
  rw [ab, embU, h, map_one]

theorem rot_mem : rot ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff']
  refine ⟨?_, by rw [rot, det_fin_two_of]; norm_num⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, conjTranspose_apply, map_ofNat] <;> norm_num

theorem twist_mem (μ : Fin 4) (x : Pt) : twist μ x ∈ specialUnitaryGroup (Fin 2) ℂ := by
  unfold twist; split_ifs
  · exact rot_mem
  · exact base_mem μ x

theorem rot_sub_one : rot - 1 = !![-2 / 10001, -200 / 10001; 200 / 10001, -2 / 10001] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot] <;> norm_num

theorem twist_origin : twist 0 0 = rot := if_pos ⟨rfl, rfl⟩

theorem twist_ne {μ : Fin 4} {x : Pt} (h : ¬ (μ = 0 ∧ x = 0)) : twist μ x = base μ x := if_neg h

theorem rot_small : Small (rot - 1) (1 / 50) := by
  intro z
  have e0 : (rot - 1).mulVec z 0 = ((-2 / 10001 : ℝ) : ℂ) * z 0 + ((-200 / 10001 : ℝ) : ℂ) * z 1 := by
    rw [rot_sub_one]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have e1 : (rot - 1).mulVec z 1 = ((200 / 10001 : ℝ) : ℂ) * z 0 + ((-2 / 10001 : ℝ) : ℂ) * z 1 := by
    rw [rot_sub_one]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, e0, e1]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [sq_nonneg (z 0).re, sq_nonneg (z 0).im, sq_nonneg (z 1).re, sq_nonneg (z 1).im]

/-- **The index of `twist` is 2.** -/
theorem twist_index : IndexN (formN twist) 2 := by
  refine index_two twist (δ := fun μ => if μ = 0 then 1 / 50 else 0) (fun μ => by split_ifs <;> norm_num) ?_ ?_
  · intro μ x
    unfold twist
    by_cases h : μ = 0 ∧ x = 0
    · obtain ⟨rfl, rfl⟩ := h
      simpa [base_origin] using rot_small
    · rw [if_neg h, sub_self]
      intro z
      simp only [zero_mulVec, Pi.zero_apply, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      positivity
  · simp; norm_num

/-- The plaquette at `x` in the plane `(μ, ν)`. -/
noncomputable def loop (U : Colour4D.Links 2 3 2 3 (Fin 2)) (μ ν : Fin 4) (x : Pt) : Matrix (Fin 2) (Fin 2) ℂ :=
  U μ x * U ν (Index4D.up μ x) * (U μ (Index4D.up ν x))ᴴ * (U ν x)ᴴ

theorem loop_twist_01 : loop twist 0 1 0 = rot * diagonal fun c => emb (zeta ^ (2 * chg c)) := by
  have h : ∀ c, Index4D.links 2 2 (chg c) 1 (Index4D.up 0 0) * star (Index4D.links 2 2 (chg c) 0 (Index4D.up 1 0)) *
      star (Index4D.links 2 2 (chg c) 1 0) = zeta ^ (2 * chg c) := by decide +kernel
  have h1 : ¬ ((1 : Fin 4) = 0 ∧ Index4D.up 0 (0 : Pt) = 0) := by decide
  have h2 : ¬ ((0 : Fin 4) = 0 ∧ Index4D.up 1 (0 : Pt) = 0) := by decide
  have h3 : ¬ ((1 : Fin 4) = 0 ∧ (0 : Pt) = 0) := by decide
  rw [loop, twist_origin, twist_ne h1, twist_ne h2, twist_ne h3]
  simp only [base, diagonal_conjTranspose, Matrix.mul_assoc, diagonal_mul_diagonal]
  congr 2; funext c
  rw [← h c, map_mul, map_mul, emb_star, emb_star]
  rfl

theorem loop_twist_23 : loop twist 2 3 0 = diagonal fun c => emb (zeta ^ (2 * chg c)) := by
  have h : ∀ c, Index4D.links 2 2 (chg c) 2 0 * Index4D.links 2 2 (chg c) 3 (Index4D.up 2 0) *
      star (Index4D.links 2 2 (chg c) 2 (Index4D.up 3 0)) * star (Index4D.links 2 2 (chg c) 3 0) =
        zeta ^ (2 * chg c) := by decide +kernel
  have h2 : ∀ x : Pt, ¬ ((2 : Fin 4) = 0 ∧ x = 0) := fun _ h => absurd h.1 (by decide)
  have h3 : ∀ x : Pt, ¬ ((3 : Fin 4) = 0 ∧ x = 0) := fun _ h => absurd h.1 (by decide)
  rw [loop, twist_ne (h2 _), twist_ne (h3 _), twist_ne (h2 _), twist_ne (h3 _)]
  simp only [base, diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1; funext c
  rw [← h c, map_mul, map_mul, map_mul, emb_star, emb_star]
  rfl

/-- **The two plaquettes at the origin do not commute.** -/
theorem twist_not_commute : loop twist 0 1 0 * loop twist 2 3 0 ≠ loop twist 2 3 0 * loop twist 0 1 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  rw [loop_twist_01, loop_twist_23, Matrix.mul_assoc, diagonal_mul_diagonal, mul_diagonal, diagonal_mul,
    mul_diagonal] at h01
  set a := emb (zeta ^ (2 * chg 0))
  set b := emb (zeta ^ (2 * chg 1))
  have hb : b ≠ 0 := by
    have : conj b * b = 1 := emb_unit (by decide +kernel)
    rintro h0; rw [h0] at this; simp at this
  have hr : rot 0 1 ≠ 0 := by simp [rot]
  have hab : a = b := by
    have : rot 0 1 * b * (a - b) = 0 := by linear_combination -h01
    simpa [hr, hb, sub_eq_zero] using this
  have h3 : (a - b) * (a - b) = -3 := by
    have e : (zeta ^ (2 * chg 0) - zeta ^ (2 * chg 1)) * (zeta ^ (2 * chg 0) - zeta ^ (2 * chg 1)) = -3 := by
      decide +kernel
    have := congrArg emb e
    simpa only [map_mul, map_sub, map_neg, map_ofNat] using this
  rw [hab] at h3; norm_num at h3

/-- **No unitary gauge transformation makes `twist` diagonal.** -/
theorem twist_not_abelian (V : Pt → Matrix (Fin 2) (Fin 2) ℂ) (hV : ∀ x, V x ∈ unitaryGroup (Fin 2) ℂ)
    (d : Fin 4 → Pt → Fin 2 → ℂ) : ¬ ∀ μ x, V x * twist μ x * (V (Index4D.up μ x))ᴴ = diagonal (d μ x) := by
  intro h
  have hV' : ∀ x, (V x)ᴴ * V x = 1 := fun x => mem_unitaryGroup_iff'.1 (hV x)
  have hU : ∀ μ x, twist μ x = (V x)ᴴ * diagonal (d μ x) * V (Index4D.up μ x) := fun μ x => by
    rw [← h]
    calc twist μ x = ((V x)ᴴ * V x) * twist μ x * ((V (Index4D.up μ x))ᴴ * V (Index4D.up μ x)) := by simp [hV']
      _ = _ := by simp only [Matrix.mul_assoc]
  have hV2 : ∀ x, V x * (V x)ᴴ = 1 := fun x => mem_unitaryGroup_iff.1 (hV x)
  have cancel : ∀ x (M : Matrix (Fin 2) (Fin 2) ℂ), V x * ((V x)ᴴ * M) = M := fun x M => by
    rw [← Matrix.mul_assoc, hV2, Matrix.one_mul]
  have hloop : ∀ μ ν x, Index4D.up ν (Index4D.up μ x) = Index4D.up μ (Index4D.up ν x) →
      ∃ e : Fin 2 → ℂ, loop twist μ ν x = (V x)ᴴ * diagonal e * V x := fun μ ν x hc => by
    refine ⟨fun c => d μ x c * (d ν (Index4D.up μ x) c * (star (d μ (Index4D.up ν x) c) * star (d ν x c))), ?_⟩
    simp only [loop, hU, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hc, cancel,
      diagonal_conjTranspose]
    simp only [← Matrix.mul_assoc _ _ (V x), diagonal_mul_diagonal]
    rfl
  obtain ⟨e, he⟩ := hloop 0 1 0 (by decide)
  obtain ⟨f, hf⟩ := hloop 2 3 0 (by decide)
  apply twist_not_commute
  rw [he, hf]
  simp only [Matrix.mul_assoc, cancel]
  simp only [← Matrix.mul_assoc _ _ (V 0), diagonal_mul_diagonal]
  congr 3; funext c; exact mul_comm _ _

end AlgebraicPhysics.NonAbelian4D
