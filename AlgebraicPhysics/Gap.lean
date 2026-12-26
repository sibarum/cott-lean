import AlgebraicPhysics.Index2D
import Mathlib.Analysis.Matrix.Spectrum

/-!
# A spectral gap from an approximate inverse, and what it is for

`Index2D.lean` and `Index4D.lean` fix the signature of `H = γ⁵D_W` for one field. A gap, a distance from zero that no
eigenvalue enters, makes that a statement about every operator near enough. This file is the part that holds for any
Hermitian operator; `Gap4D.lean` applies it.

Let `xⱼ` be vectors with `T xⱼ` near `N·eⱼ`: the entries of `T xⱼ − N eⱼ` have absolute values summing to at most
`δ < N`, and those of `xⱼ` to at most `M`. If `T v = μ v`, take `j` where `v` is largest. Then
`μ⟨xⱼ, v⟩ = ⟨T xⱼ, v⟩` gives `|μ|·M ≥ N − δ`. The `xⱼ` may be rounded.

* `eigen_gap`: the bound above.
* `gapSignature_of_eigen`: if every eigenvalue is at least `g` from zero, the positive and negative subspaces of the
  signature can be chosen with `⟨v, T v⟩ ≥ g‖v‖²` and `≤ −g‖v‖²` on them (`GapSignature`).
* `signature_stable`: **the signature is stable**. A form differing by at most `d‖v‖²`, `d < g`, has the same one.
-/

open Module ComplexConjugate

namespace AlgebraicPhysics.Gap4D

open Index2D

/-! ## Any Hermitian operator -/

section Abstract

variable {ι : Type*} [Fintype ι]

/-- `‖v‖²`. -/
noncomputable def nsq (v : ι → ℂ) : ℝ := ∑ k, ‖v k‖ ^ 2

theorem nsq_nonneg (v : ι → ℂ) : 0 ≤ nsq v := Finset.sum_nonneg fun _ _ => by positivity

theorem nsq_pos {v : ι → ℂ} (h : v ≠ 0) : 0 < nsq v := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨k, Finset.mem_univ _, by have := norm_pos_iff.2 hk; positivity⟩

/-- `⟨u, v⟩`. -/
noncomputable def dot (u v : ι → ℂ) : ℂ := ∑ k, conj (u k) * v k

theorem dot_sum_right (S : Finset ι) (w : ι → ι → ℂ) (d : ι → ℂ) (u : ι → ℂ) :
    dot u (∑ i ∈ S, d i • w i) = ∑ i ∈ S, d i * dot u (w i) := by
  simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem dot_sum_left (S : Finset ι) (w : ι → ι → ℂ) (c : ι → ℂ) (v : ι → ℂ) :
    dot (∑ i ∈ S, c i • w i) v = ∑ i ∈ S, conj (c i) * dot (w i) v := by
  simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **An approximate inverse bounds the eigenvalues away from zero.** -/
theorem eigen_gap [DecidableEq ι] (T : (ι → ℂ) → ι → ℂ) (herm : ∀ u v, dot (T u) v = dot u (T v))
    (x : ι → ι → ℂ) {N δ M : ℝ} (hN : 0 ≤ N)
    (hres : ∀ j, ∑ k, ‖T (x j) k - if k = j then (N : ℂ) else 0‖ ≤ δ) (hsize : ∀ j, ∑ k, ‖x j k‖ ≤ M)
    {v : ι → ℂ} (hv : v ≠ 0) {μ : ℂ} (hT : T v = μ • v) : N - δ ≤ ‖μ‖ * M := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun k => ‖v k‖) ⟨i, Finset.mem_univ _⟩
  have hpos : 0 < ‖v j‖ := lt_of_lt_of_le (norm_pos_iff.2 hi) (hj i (Finset.mem_univ _))
  have bound : ∀ u : ι → ℂ, ‖dot u v‖ ≤ (∑ k, ‖u k‖) * ‖v j‖ := fun u => by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hj k hk) (norm_nonneg _)
  set e : ι → ℂ := fun k => T (x j) k - if k = j then (N : ℂ) else 0
  have split : (N : ℂ) * v j = μ * dot (x j) v - dot e v := by
    have h1 : dot (T (x j)) v = μ * dot (x j) v := by
      rw [herm, hT]; simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h2 : dot e v = dot (T (x j)) v - (N : ℂ) * v j := by
      simp only [dot, e, map_sub, sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single j] <;> simp +contextual
    rw [h2, h1]; ring
  have h := congrArg norm split
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hN] at h
  have h3 : N * ‖v j‖ ≤ ‖μ‖ * (M * ‖v j‖) + δ * ‖v j‖ := by
    rw [h]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((bound _).trans (mul_le_mul_of_nonneg_right (hsize j) hpos.le)) (norm_nonneg _)
    · exact (bound e).trans (mul_le_mul_of_nonneg_right (hres j) hpos.le)
  have h4 : (N - δ) * ‖v j‖ ≤ ‖μ‖ * M * ‖v j‖ := by linarith
  exact le_of_mul_le_mul_right h4 hpos

/-- A signature with room to spare: on the two subspaces the form is at least `g‖v‖²` and at most `−g‖v‖²`. -/
def GapSignature (B : Form ι) (p s : ℕ) (g : ℝ) : Prop :=
  (∃ W : Submodule ℂ (ι → ℂ), finrank ℂ W = p ∧ ∀ v ∈ W, g * nsq v ≤ (B v v).re) ∧
    (∃ W : Submodule ℂ (ι → ℂ), finrank ℂ W = s ∧ ∀ v ∈ W, (B v v).re ≤ -(g * nsq v)) ∧ p + s = Fintype.card ι

/-- **The signature is stable**: a form within `d‖v‖²` of one with gap `g > d` has its signature. -/
theorem signature_stable {B B' : Form ι} {p s : ℕ} {g d : ℝ} (h : GapSignature B p s g) (hd : d < g)
    (hB : ∀ v, |(B' v v).re - (B v v).re| ≤ d * nsq v) : Signature B' p s := by
  obtain ⟨⟨W, hW, hp⟩, ⟨W', hW', hn⟩, hc⟩ := h
  refine ⟨⟨W, hW, fun v hv h0 => ?_⟩, ⟨W', hW', fun v hv h0 => ?_⟩, hc⟩
  · have := abs_le.1 (hB v); have := hp v hv; nlinarith [nsq_pos h0]
  · have := abs_le.1 (hB v); have := hn v hv; nlinarith [nsq_pos h0]

theorem GapSignature.signature {B : Form ι} {p s : ℕ} {g : ℝ} (hg : 0 < g) (h : GapSignature B p s g) :
    Signature B p s := signature_stable (d := 0) h hg fun v => by simp

/-- **Eigenvalues away from zero give the gap signature**, with the `p` and `s` of the signature. -/
theorem gapSignature_of_eigen [DecidableEq ι] (T : (ι → ℂ) →ₗ[ℂ] ι → ℂ) (B : Form ι)
    (hB : ∀ u v, B u v = dot u (T v)) (herm : ∀ u v, dot (T u) v = dot u (T v)) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ (μ : ℂ) (v : ι → ℂ), v ≠ 0 → T v = μ • v → g ≤ ‖μ‖) {p s : ℕ} (hs : Signature B p s) :
    GapSignature B p s g := by
  set A : Matrix ι ι ℂ := LinearMap.toMatrix' T
  have hAT : ∀ v, A.mulVec v = T v := fun v => LinearMap.toMatrix'_mulVec T v
  have hA : A.IsHermitian := by
    ext i j
    have h := herm (Pi.single i 1) (Pi.single j 1)
    simp only [dot, ← hAT] at h
    simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.conjTranspose_apply] using h
  set b := hA.eigenvectorBasis
  set w : ι → ι → ℂ := fun i => (b i).ofLp
  have hw : ∀ i, T (w i) = (hA.eigenvalues i : ℂ) • w i := fun i => by
    rw [← hAT]; simpa using hA.mulVec_eigenvectorBasis i
  have horth : ∀ i j, dot (w i) (w j) = if i = j then 1 else 0 := fun i j => by
    have := orthonormal_iff_ite.1 b.orthonormal i j
    rw [← this]; simp [dot, w, PiLp.inner_apply, mul_comm]
  have hw0 : ∀ i, w i ≠ 0 := fun i h => by
    have := horth i i; rw [h] at this; simp [dot] at this
  have hge : ∀ i, g ≤ |hA.eigenvalues i| := fun i => by
    simpa using hgap _ _ (hw0 i) (hw i)
  have lin : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have : dot (w i) (∑ j, c j • w j) = c i := by
      rw [dot_sum_right]; simp [horth]
    rw [← this, hc]; simp [dot]
  -- a combination of the eigenvectors, and its two forms
  have key : ∀ (S : Finset ι) (c : ι → ℂ), nsq (∑ i ∈ S, c i • w i) = ∑ i ∈ S, ‖c i‖ ^ 2 ∧
      (B (∑ i ∈ S, c i • w i) (∑ i ∈ S, c i • w i)).re = ∑ i ∈ S, hA.eigenvalues i * ‖c i‖ ^ 2 := by
    intro S c
    have e : ∀ d : ι → ℂ, dot (∑ i ∈ S, c i • w i) (∑ i ∈ S, d i • w i) = ∑ i ∈ S, conj (c i) * d i := fun d => by
      rw [dot_sum_left]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [dot_sum_right]; simp [horth, hi]
    have hT : T (∑ i ∈ S, c i • w i) = ∑ i ∈ S, (c i * (hA.eigenvalues i : ℂ)) • w i := by
      simp only [map_sum, map_smul, hw, smul_smul]
    constructor
    · have h1 : (nsq (∑ i ∈ S, c i • w i) : ℂ) = dot (∑ i ∈ S, c i • w i) (∑ i ∈ S, c i • w i) := by
        simp only [nsq, dot, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [Complex.conj_mul']; push_cast; rfl
      rw [e] at h1
      have h2 := congrArg Complex.re h1
      rw [Complex.ofReal_re] at h2
      rw [h2, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    · rw [hB, hT, e, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  have dim : ∀ S : Finset ι, finrank ℂ (Submodule.span ℂ (w '' S)) = S.card := fun S => by
    classical
    rw [← Finset.coe_image, finrank_span_finset_eq_card, Finset.card_image_of_injective _ lin.injective]
    rw [Finset.coe_image]
    exact (lin.linearIndepOn (s := (S : Set ι))).id_image
  have mem : ∀ (S : Finset ι) v, v ∈ Submodule.span ℂ (w '' S) → ∃ c : ι → ℂ, v = ∑ i ∈ S, c i • w i := by
    intro S v hv
    obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℂ).1 hv
    refine ⟨fun i => if h : i ∈ S then c ⟨i, h⟩ else 0, ?_⟩
    rw [← hc, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun i _ => by simp
  set S := Finset.univ.filter fun i => 0 < hA.eigenvalues i
  have G : GapSignature B S.card (Fintype.card ι - S.card) g := by
    refine ⟨⟨_, dim S, fun v hv => ?_⟩, ⟨_, (dim Sᶜ).trans (Finset.card_compl S), fun v hv => ?_⟩, ?_⟩
    · obtain ⟨c, rfl⟩ := mem S v hv
      rw [(key S c).1, (key S c).2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := hge i; rwa [abs_of_pos (Finset.mem_filter.1 hi).2] at this
    · obtain ⟨c, rfl⟩ := mem Sᶜ v hv
      rw [(key _ c).1, (key _ c).2, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have h0 : hA.eigenvalues i ≤ 0 := by simpa [S] using hi
      have := hge i; rw [abs_of_nonpos h0] at this
      nlinarith [sq_nonneg ‖c i‖]
    · have := Finset.card_le_univ S; omega
  obtain ⟨h1, h2⟩ := signature_unique B (G.signature hg) hs
  rw [← h1, ← h2]; exact G

end Abstract

end AlgebraicPhysics.Gap4D
