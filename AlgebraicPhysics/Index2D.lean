import AlgebraicPhysics.Lattice12
import AlgebraicPhysics.Index2DData

/-!
# The overlap index in a gauge field, exactly (2D)

`GinspargWilson.lean` left the overlap operator `D = 1 + γ⁵·sign(H)`, `H = γ⁵D_W`, exact only where `H²` is a perfect
square, which fails in a gauge field. Its index does not need the square root. The index theorem of the overlap
(Hasenfratz–Laliena–Niedermayer, Lüscher) says the number of left-handed minus right-handed zero modes is
`−½ Tr sign(H)`, half the signature of `H` up to sign: positive minus negative eigenvalues. A signature is exact in
integers: give a basis of vectors, pairwise orthogonal for `H`, and count the signs of their norms. This file does that
on a 2D torus with `ℤ[ζ₁₂]` links, and finds the index equal to the topological charge.

A 2D Dirac spinor has two components, left and right, the two halves of one tessarine: `γ⁵ = j`, `γ¹` swaps the halves
as `conjJ` does, and `γ²` swaps them with the phases `∓i`.

## What is proved

* `signature_unique`: **the signature is well defined**. A positive definite and a negative definite subspace meet
  only in `0`, so their dimensions add to at most the whole (`pos_add_neg_le`). This is the part of Sylvester's law
  of inertia that the index needs, for any form, with no eigenvalues.
* `signature_of_orthogonal`: **a certificate fixes it**. Vectors pairwise orthogonal for the form, with norms of
  nonzero real part, span a positive definite subspace (the positive ones) and a negative definite one (the rest).
* `emb`: `ℤ[ζ₁₂]` inside `ℂ`, with `ω = (−1 + i√3)/2`, compatible with conjugation; the sign of the real part of
  any element, `(m − r√3)/2`, is decided in integers (`posTest_sound`, `re_pos`, `re_neg`).
* `Hop`, `Hc`, `form`: the Wilson–Dirac operator at mass `−1` on the `L1 × L2` torus, scaled by 2 to stay in the ring,
  written once for any ring, and `H = γ⁵D_W` as a complex form; `form_emb` shows the complex form of embedded vectors
  is the embedding of the `ℤ[ζ₁₂]` form, so a certificate is checked in `ℤ[ζ₁₂]`.
* `plaq_links_one`, `plaq_links`: on the `3 × 4` torus the background has plaquette `ζ` on every square, 30° each and
  360° in all: one flux quantum. A field of charge `q` hops with `U^q` and sees `ζ^q` on every square.
* `index_eq_topCharge`: **the index theorem, exactly**. For charges `q = 0, 1, 2, 3` and `q = 9 ≡ −3`, `11 ≡ −1`,
  `H` in `U^q` has signature `(12 + Q, 12 − Q)` with `Q = q`, `−3`, `−1` the topological charge read from the
  plaquettes. Each is a checked certificate of 24 vectors over `ℤ[ζ₁₂]` (`Index2DData.lean`).
* `anomaly_from_index`: for Weyl fermions of chirality `χ` and these charges, `Σ χ·q·index(q) = Σ χ·q²·Q`. The lattice
  computes the 2D gauge anomaly coefficient `Σ χ q²` from zero modes.

## Bounds

The certified charges see at most 90° a square. Numerically (not proved), the index stays `qQ` up to 90° and fails
beyond: at 180° a square (`q = 6`) it is 0, at 120° it is 0 with a nearly closed gap. In 4D, with flux in two planes,
the index is `q²·Q₁₂·Q₃₄` up to 60° a square and fails at 90°; a 4D certificate (576 dimensions over `ℤ[ζ₁₂]`) is out of
reach of the kernel here, and charge `−3` would need finer phases than `Z12`.

**Input, not result.** The overlap's index theorem, `index = −½ Tr sign(H)`, is established and not proved here; the
link between the signature and eigenvalues is Sylvester's law. What is proved is the signature itself, exactly.
-/

open Module

namespace AlgebraicPhysics.Index2D

/-! ## Signatures without square roots -/

section Signature

variable {ι : Type*} [Fintype ι]

/-- A form on `ι → ℂ`, conjugate-linear in the first argument and linear in the second. -/
abbrev Form (ι : Type*) := (ι → ℂ) →ₗ⋆[ℂ] (ι → ℂ) →ₗ[ℂ] ℂ

/-- `W` is positive definite for `B`. -/
def PosOn (B : Form ι) (W : Submodule ℂ (ι → ℂ)) : Prop := ∀ w ∈ W, w ≠ 0 → 0 < (B w w).re

/-- `W` is negative definite for `B`. -/
def NegOn (B : Form ι) (W : Submodule ℂ (ι → ℂ)) : Prop := ∀ w ∈ W, w ≠ 0 → (B w w).re < 0

/-- **The signature `(p, s)`**: a positive definite subspace of dimension `p`, a negative definite one of dimension
`s`, and `p + s` the whole dimension. For a Hermitian form these are the numbers of positive and negative
eigenvalues (Sylvester); `signature_unique` shows they do not depend on the subspaces. -/
def Signature (B : Form ι) (p s : ℕ) : Prop :=
  (∃ W : Submodule ℂ (ι → ℂ), finrank ℂ W = p ∧ PosOn B W) ∧
    (∃ W : Submodule ℂ (ι → ℂ), finrank ℂ W = s ∧ NegOn B W) ∧ p + s = Fintype.card ι

/-- A positive definite and a negative definite subspace together have dimension at most the whole. -/
theorem pos_add_neg_le (B : Form ι) (W₁ W₂ : Submodule ℂ (ι → ℂ)) (h₁ : PosOn B W₁) (h₂ : NegOn B W₂) :
    finrank ℂ W₁ + finrank ℂ W₂ ≤ Fintype.card ι := by
  have hinf : W₁ ⊓ W₂ = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    by_contra hne
    have a := h₁ w hw.1 hne
    have b := h₂ w hw.2 hne
    linarith
  have key := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  rw [hinf, finrank_bot, add_zero] at key
  rw [← key, ← Module.finrank_fintype_fun_eq_card (R := ℂ)]
  exact Submodule.finrank_le _

/-- **The signature is unique.** -/
theorem signature_unique (B : Form ι) {p s p' s' : ℕ} (h : Signature B p s) (h' : Signature B p' s') :
    p = p' ∧ s = s' := by
  obtain ⟨⟨P, hP, hPp⟩, ⟨N, hN, hNn⟩, hps⟩ := h
  obtain ⟨⟨P', hP', hPp'⟩, ⟨N', hN', hNn'⟩, hps'⟩ := h'
  have a := pos_add_neg_le B P N' hPp hNn'
  have b := pos_add_neg_le B P' N hPp' hNn
  omega

/-- **A certificate fixes the signature.** `n` vectors, pairwise orthogonal for `B`, each with a nonzero real part of
its norm: those with positive norm span a positive definite subspace, the rest a negative definite one. -/
theorem signature_of_orthogonal [DecidableEq ι] (B : Form ι) (v : ι → ι → ℂ) (S : Finset ι)
    (horth : ∀ i j, i ≠ j → B (v i) (v j) = 0)
    (hpos : ∀ i ∈ S, 0 < (B (v i) (v i)).re) (hneg : ∀ i ∉ S, (B (v i) (v i)).re < 0) :
    Signature B S.card (Fintype.card ι - S.card) := by
  -- the span of the vectors indexed by `T` has dimension `T.card` and the sign of `B` on it is the sign on each
  have hnz : ∀ i, B (v i) (v i) ≠ 0 := by
    intro i h
    by_cases hi : i ∈ S
    · have := hpos i hi; rw [h] at this; simp at this
    · have := hneg i hi; rw [h] at this; simp at this
  have expand : ∀ (T : Finset ι) (c : ι → ℂ),
      B (∑ i ∈ T, c i • v i) (∑ i ∈ T, c i • v i) = ∑ i ∈ T, (starRingEnd ℂ (c i) * c i) * B (v i) (v i) := by
    intro T c
    simp only [map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp only [RingHom.id_apply]; ring
    · intro j _ hji; rw [horth j i hji]; ring
    · intro h; exact absurd ‹i ∈ T› h
  have indep : ∀ T : Finset ι, LinearIndependent ℂ (fun i : T => v i) := by
    intro T
    rw [linearIndependent_iff']
    intro s g hg i hi
    have := congrArg (B (v i)) hg
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at this
    rw [Finset.sum_eq_single i] at this
    · exact (mul_eq_zero.1 this).resolve_right (hnz i)
    · intro j _ hji; rw [horth i j (fun h => hji (Subtype.ext h.symm)), mul_zero]
    · intro h; exact absurd hi h
  have dimT : ∀ T : Finset ι, finrank ℂ (Submodule.span ℂ (Set.range (fun i : T => v i))) = T.card := by
    intro T
    rw [finrank_span_eq_card (indep T), Fintype.card_coe]
  have memT : ∀ (T : Finset ι) w, w ∈ Submodule.span ℂ (Set.range (fun i : T => v i)) →
      ∃ c : ι → ℂ, w = ∑ i ∈ T, c i • v i := by
    intro T w hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, rfl⟩ := hw
    refine ⟨fun i => if h : i ∈ T then c ⟨i, h⟩ else 0, ?_⟩
    rw [← Finset.sum_coe_sort T]
    apply Finset.sum_congr rfl
    intro i _
    simp [i.2]
  have signT : ∀ (T : Finset ι) (σ : ℝ), (∀ i ∈ T, 0 < σ * (B (v i) (v i)).re) →
      ∀ w ∈ Submodule.span ℂ (Set.range (fun i : T => v i)), w ≠ 0 → 0 < σ * (B w w).re := by
    intro T σ hσ w hw hw0
    obtain ⟨c, rfl⟩ := memT T w hw
    rw [expand, Complex.re_sum, Finset.mul_sum]
    have hc : ∃ i ∈ T, c i ≠ 0 := by
      by_contra h
      simp only [not_exists, not_and, not_not] at h
      exact hw0 (Finset.sum_eq_zero fun i hi => by rw [h i hi, zero_smul])
    obtain ⟨i, hi, hci⟩ := hc
    have term : ∀ j ∈ T, σ * ((starRingEnd ℂ (c j) * c j) * B (v j) (v j)).re
        = Complex.normSq (c j) * (σ * (B (v j) (v j)).re) := by
      intro j _
      rw [mul_comm (starRingEnd ℂ (c j)), Complex.mul_conj, Complex.re_ofReal_mul]
      ring
    rw [Finset.sum_congr rfl term]
    apply Finset.sum_pos' (fun j hj => mul_nonneg (Complex.normSq_nonneg _) (hσ j hj).le)
    exact ⟨i, hi, mul_pos (Complex.normSq_pos.2 hci) (hσ i hi)⟩
  refine ⟨⟨_, dimT S, ?_⟩, ⟨_, (dimT Sᶜ).trans (Finset.card_compl S), ?_⟩, ?_⟩
  · intro w hw hw0
    have := signT S 1 (fun i hi => by rw [one_mul]; exact hpos i hi) w hw hw0
    linarith
  · intro w hw hw0
    have := signT Sᶜ (-1) (fun i hi => by have := hneg i (Finset.mem_compl.1 hi); linarith) w hw hw0
    linarith
  · have := Finset.card_le_univ S; omega

end Signature

/-! ## `ℤ[ζ₁₂]` inside `ℂ` -/

section Embed

open Charge12 Lattice12 Complex

/-- `ω = (−1 + i√3)/2`. -/
noncomputable def ωc : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem sqrt3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem ωc_sq : ωc * ωc = -1 - ωc := by
  apply Complex.ext <;> simp [ωc] <;> nlinarith [sqrt3_sq]

theorem conj_ωc : starRingEnd ℂ ωc = -1 - ωc := by
  apply Complex.ext <;> simp [ωc]
  ring

/-- **`ℤ[ζ₁₂]` in the complex numbers**: `a + b·ω ↦ a + b·ω`. -/
noncomputable def emb : Z12 →+* ℂ where
  toFun x := (x.a : ℂ) + (x.b : ℂ) * ωc
  map_one' := by simp [show (1 : Z12) = ⟨1, 0⟩ from rfl]
  map_zero' := by simp [show (0 : Z12) = ⟨0, 0⟩ from rfl]
  map_add' x y := by
    show GaussianInt.toComplex (x.a + y.a) + GaussianInt.toComplex (x.b + y.b) * ωc = _
    rw [map_add, map_add]; ring
  map_mul' x y := by
    rw [mul_def]
    simp only [map_sub, map_add, map_mul]
    linear_combination (-((x.b : ℂ) * (y.b : ℂ))) * ωc_sq

theorem emb_apply (x : Z12) : emb x = (x.a : ℂ) + (x.b : ℂ) * ωc := rfl

theorem emb_star (x : Z12) : emb (star x) = starRingEnd ℂ (emb x) := by
  rw [Lattice12.star_def, emb_apply, emb_apply]
  simp only [map_sub, map_neg, map_add, map_mul, GaussianInt.toComplex_star, conj_ωc]
  ring

theorem emb_i : emb (gauss Motion.gi) = Complex.I := by
  simp [emb_apply, gauss, Motion.gi, GaussianInt.toComplex_def']

/-- The real part, with `√3` kept apart: `2·Re = (2a.re − b.re) − b.im·√3`. -/
theorem emb_re (x : Z12) :
    2 * (emb x).re = ((2 * x.a.re - x.b.re : ℤ) : ℝ) - (x.b.im : ℝ) * Real.sqrt 3 := by
  simp only [emb_apply, GaussianInt.toComplex_def, ωc, Complex.add_re, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
  push_cast; ring

/-- A decision for `0 < m − r·√3`, in integers. -/
def posTest (m r : ℤ) : Bool :=
  if r ≤ 0 then (0 < m || (m = 0 && r < 0) || (m < 0 && m * m < 3 * r * r)) else (0 < m && 3 * r * r < m * m)

theorem posTest_sound (m r : ℤ) (h : posTest m r = true) : 0 < (m : ℝ) - r * Real.sqrt 3 := by
  have s0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have s2 := sqrt3_sq
  unfold posTest at h
  split_ifs at h with hr
  · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    have hr' : (r : ℝ) ≤ 0 := by exact_mod_cast hr
    rcases h with (h | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · have : (0 : ℝ) < m := by exact_mod_cast h
      nlinarith
    · have : (r : ℝ) < 0 := by exact_mod_cast h2
      have : (m : ℝ) = 0 := by exact_mod_cast h1
      have : 0 < Real.sqrt 3 := by positivity
      nlinarith
    · have hm : (m : ℝ) < 0 := by exact_mod_cast h1
      have hq : (m : ℝ) * m < 3 * r * r := by exact_mod_cast h2
      have hA0 : 0 ≤ -((r : ℝ) * Real.sqrt 3) := by nlinarith
      by_contra hc
      have hle : -((r : ℝ) * Real.sqrt 3) ≤ -m := by linarith
      have := mul_self_le_mul_self hA0 hle
      nlinarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    have hm : (0 : ℝ) < m := by exact_mod_cast h1
    have hr' : (0 : ℝ) < r := by push_cast [not_le] at hr; exact_mod_cast hr
    have hq : 3 * (r : ℝ) * r < m * m := by exact_mod_cast h2
    have hA0 : 0 ≤ (r : ℝ) * Real.sqrt 3 := by positivity
    by_contra hc
    have hle : (m : ℝ) ≤ r * Real.sqrt 3 := by linarith
    have := mul_self_le_mul_self hm.le hle
    nlinarith

/-- Positive real part, decided in integers. -/
theorem re_pos (x : Z12) (h : posTest (2 * x.a.re - x.b.re) x.b.im = true) : 0 < (emb x).re := by
  have := posTest_sound _ _ h
  have e := emb_re x
  linarith

/-- Negative real part, decided in integers. -/
theorem re_neg (x : Z12) (h : posTest (-(2 * x.a.re - x.b.re)) (-x.b.im) = true) : (emb x).re < 0 := by
  have := posTest_sound _ _ h
  have e := emb_re x
  push_cast at this e
  linarith

end Embed

/-! ## The 2D lattice operator -/

section Lattice

variable {L1 L2 : ℕ} [NeZero L1] [NeZero L2]

/-- A site of the `L1 × L2` torus. -/
abbrev Site (L1 L2 : ℕ) := Fin L1 × Fin L2

/-- A site and a half: the left (`0`) or right (`1`) Weyl component. -/
abbrev Idx (L1 L2 : ℕ) := Site L1 L2 × Fin 2

/-- The neighbor in direction `μ`. -/
def up (μ : Fin 2) (x : Site L1 L2) : Site L1 L2 := if μ = 0 then (x.1 + 1, x.2) else (x.1, x.2 + 1)

/-- The neighbor against direction `μ`. -/
def dn (μ : Fin 2) (x : Site L1 L2) : Site L1 L2 := if μ = 0 then (x.1 - 1, x.2) else (x.1, x.2 - 1)

variable {R : Type*} [CommRing R] [Star R]

/-- **The 2D gammas on the halves**: `γ¹` swaps them, as `conjJ` swaps the halves of a tessarine, and `γ²` swaps them
with the phases `−i`, `i`. `γ⁵ = j` acts as `+1` on the left half and `−1` on the right. -/
def gam (iR : R) (μ : Fin 2) (a : Fin 2) (p : Fin 2 → R) : R :=
  if μ = 0 then (if a = 0 then p 1 else p 0) else (if a = 0 then -(iR * p 1) else iR * p 0)

/-- One direction of the Wilson–Dirac operator: `(γ − 1)·U·ψ(x + μ) + (−γ − 1)·U*·ψ(x − μ)`. -/
def hop (iR : R) (U : Fin 2 → Site L1 L2 → R) (ψ : Idx L1 L2 → R) (μ : Fin 2) (x : Site L1 L2) (a : Fin 2) : R :=
  U μ x * (gam iR μ a (fun b => ψ (up μ x, b)) - ψ (up μ x, a)) +
    star (U μ (dn μ x)) * (-gam iR μ a (fun b => ψ (dn μ x, b)) - ψ (dn μ x, a))

/-- **`H = γ⁵·D_W`**, with `D_W` the Wilson–Dirac operator at mass `−1`, scaled by 2 to stay in the ring:
`2·D_W ψ(x) = 2ψ(x) + Σ_μ hop`. -/
def Hop (iR : R) (U : Fin 2 → Site L1 L2 → R) (ψ : Idx L1 L2 → R) : Idx L1 L2 → R := fun k =>
  (if k.2 = 0 then 1 else -1) * (2 * ψ k + hop iR U ψ 0 k.1 k.2 + hop iR U ψ 1 k.1 k.2)

open Charge12 Lattice12

/-- The form `⟨u, H v⟩` over `ℤ[ζ₁₂]`. -/
def Bz (U : Fin 2 → Site L1 L2 → Z12) (u v : Idx L1 L2 → Z12) : Z12 :=
  ∑ k, star (u k) * Hop (gauss Motion.gi) U v k

theorem emb_Hop (U : Fin 2 → Site L1 L2 → Z12) (ψ : Idx L1 L2 → Z12) (k : Idx L1 L2) :
    emb (Hop (gauss Motion.gi) U ψ k) = Hop Complex.I (fun μ x => emb (U μ x)) (fun k => emb (ψ k)) k := by
  simp only [Hop, hop, gam, apply_ite emb, map_mul, map_add, map_sub, map_neg, map_one, map_ofNat, emb_star,
    emb_i]
  rfl

/-- `H` over `ℂ`, as a linear map. -/
noncomputable def Hc (U : Fin 2 → Site L1 L2 → ℂ) : (Idx L1 L2 → ℂ) →ₗ[ℂ] (Idx L1 L2 → ℂ) where
  toFun := Hop Complex.I U
  map_add' u v := by
    funext k
    simp only [Hop, hop, gam, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c v := by
    funext k
    simp only [Hop, hop, gam, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The form `⟨u, H v⟩` over `ℂ`. -/
noncomputable def form (U : Fin 2 → Site L1 L2 → ℂ) : Form (Idx L1 L2) :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun u v => ∑ k, starRingEnd ℂ (u k) * Hc U v k)
    (fun u u' v => by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib])
    (fun c u v => by simp only [Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc])
    (fun u v v' => by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c u v => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring)

theorem form_emb (U : Fin 2 → Site L1 L2 → Z12) (u v : Idx L1 L2 → Z12) :
    form (fun μ x => emb (U μ x)) (fun k => emb (u k)) (fun k => emb (v k)) = emb (Bz U u v) := by
  simp only [form, LinearMap.mk₂'ₛₗ_apply, Bz, map_sum, map_mul, emb_star, emb_Hop]
  rfl

end Lattice

/-! ## One flux quantum on the `3 × 4` torus -/

section Torus

open Charge12 Lattice12

/-- Link exponents of the background: `U₂(x) = ζ^(x₁)`, and on the seam `x₁ = 2` the first link closes the torus,
`U₁(x) = ζ^(−3·x₂)`. -/
def expo (μ : Fin 2) (x : Site 3 4) : ℤ := if μ = 1 then x.1.val else if x.1.val = 2 then -(3 * x.2.val) else 0

/-- The links a field of charge `q` hops with: `U^q`, as in `Lattice12.lean`. -/
def links (q : ℕ) (μ : Fin 2) (x : Site 3 4) : Z12 := zetaPow (expo μ x) ^ q

/-- The plaquette, the product of the links around a square. -/
def plaq (U : Fin 2 → Site 3 4 → Z12) (x : Site 3 4) : Z12 :=
  U 0 x * U 1 (up 0 x) * star (U 0 (up 1 x)) * star (U 1 x)

/-- **Every plaquette of the background is `ζ`**, a flux of 30° a square, 360° on the 12 squares of the torus: one
flux quantum. -/
theorem plaq_links_one : ∀ x, plaq (links 1) x = zeta := by decide

/-- A field of charge `q` sees `ζ^q` on every square. -/
theorem plaq_links (q : ℕ) (x : Site 3 4) : plaq (links q) x = zeta ^ q := by
  rw [← plaq_links_one x]
  simp only [plaq, links, pow_one, star_pow12, mul_pow]

/-- The angle of `ζ^q`, in units of 30°, read in `(−180°, 180°]`. -/
def angle12 (q : ℕ) : ℤ := if q % 12 ≤ 6 then (q % 12 : ℕ) else (q % 12 : ℕ) - 12

/-- The topological charge a field of charge `q` sees: 12 squares of `angle12 q · 30°`, over 360°. -/
def topCharge (q : ℕ) : ℤ := 12 * angle12 q / 12

/-- The form of `H = γ⁵D_W` in the links `U`. -/
noncomputable def formOf (U : Fin 2 → Site 3 4 → Z12) : Form (Idx 3 4) := form (fun μ x => emb (U μ x))

/-- Position of a component in a certificate vector. -/
def flat (k : Idx 3 4) : ℕ := 2 * (k.1.1.val * 4 + k.1.2.val) + k.2.val

theorem flat_lt : ∀ k : Idx 3 4, flat k < 24 := by decide

theorem flat_inj : ∀ k k' : Idx 3 4, flat k = flat k' → k = k' := by decide

/-- The `i`-th certificate vector. -/
def cvec (data : List (List (ℕ × Z12))) (i : ℕ) (k : Idx 3 4) : Z12 := ((data.getD i []).lookup (flat k)).getD 0

/-- `⟨vᵢ, H vⱼ⟩`. -/
def gram (U : Fin 2 → Site 3 4 → Z12) (data : List (List (ℕ × Z12))) (i j : ℕ) : Z12 :=
  Bz U (cvec data i) (cvec data j)

/-- The certificate vectors are pairwise orthogonal. -/
def checkOrth (U : Fin 2 → Site 3 4 → Z12) (data : List (List (ℕ × Z12))) : Bool :=
  (List.range 24).all fun i => (List.range 24).all fun j => i == j || gram U data i j == 0

/-- The real part of a norm has the sign the certificate claims. -/
def normOk (x : Z12) (pos : Bool) : Bool :=
  if pos then posTest (2 * x.a.re - x.b.re) x.b.im else posTest (-(2 * x.a.re - x.b.re)) (-x.b.im)

/-- Every norm has the claimed sign. -/
def checkNorms (U : Fin 2 → Site 3 4 → Z12) (data : List (List (ℕ × Z12))) (pos : List ℕ) : Bool :=
  (List.range 24).all fun i => normOk (gram U data i i) (pos.contains i)

theorem card_idx : Fintype.card (Idx 3 4) = 24 := rfl

/-- **A checked certificate gives the signature.** -/
theorem signature_of_cert (U : Fin 2 → Site 3 4 → Z12) (data : List (List (ℕ × Z12))) (pos : List ℕ)
    (h1 : checkOrth U data = true) (h2 : checkNorms U data pos = true) :
    Signature (formOf U) (Finset.univ.filter (fun k : Idx 3 4 => flat k ∈ pos)).card
      (24 - (Finset.univ.filter (fun k : Idx 3 4 => flat k ∈ pos)).card) := by
  rw [← card_idx]
  simp only [checkOrth, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h1
  simp only [checkNorms, List.all_eq_true, List.mem_range] at h2
  apply signature_of_orthogonal (formOf U) (fun i k => emb (cvec data (flat i) k))
  · intro i j hij
    rw [formOf, form_emb]
    rcases h1 (flat i) (flat_lt i) (flat j) (flat_lt j) with h | h
    · exact absurd (flat_inj _ _ h) hij
    · exact (congrArg emb h).trans (map_zero emb)
  · intro i hi
    have h := h2 (flat i) (flat_lt i)
    have hc : pos.contains (flat i) = true := by simpa using (Finset.mem_filter.1 hi).2
    rw [hc, normOk, if_pos rfl] at h
    rw [formOf, form_emb]
    exact re_pos _ h
  · intro i hi
    have h := h2 (flat i) (flat_lt i)
    have hc : pos.contains (flat i) = false := by
      simpa using fun h' => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
    rw [hc, normOk, if_neg (by decide)] at h
    rw [formOf, form_emb]
    exact re_neg _ h

/-- **The index is `Q`**: `H` has signature `(p, s)` with `p − s = 2Q`. By the overlap's index theorem this is the
number of left-handed minus right-handed zero modes of `D = 1 + γ⁵·sign(H)`. -/
def IndexIs (B : Form (Idx 3 4)) (Q : ℤ) : Prop := ∃ p s : ℕ, Signature B p s ∧ (p : ℤ) - s = 2 * Q

/-- The index is well defined. -/
theorem index_unique (B : Form (Idx 3 4)) {Q Q' : ℤ} (h : IndexIs B Q) (h' : IndexIs B Q') : Q = Q' := by
  obtain ⟨p, s, hs, he⟩ := h
  obtain ⟨p', s', hs', he'⟩ := h'
  obtain ⟨rfl, rfl⟩ := signature_unique B hs hs'
  omega

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem index0 : IndexIs (formOf (links 0)) 0 :=
  ⟨_, _, signature_of_cert _ cert0 cert0_pos (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem index1 : IndexIs (formOf (links 1)) 1 :=
  ⟨_, _, signature_of_cert _ cert1 cert1_pos (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem index2 : IndexIs (formOf (links 2)) 2 :=
  ⟨_, _, signature_of_cert _ cert2 cert2_pos (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem index3 : IndexIs (formOf (links 3)) 3 :=
  ⟨_, _, signature_of_cert _ cert3 cert3_pos (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem index9 : IndexIs (formOf (links 9)) (-3) :=
  ⟨_, _, signature_of_cert _ cert9 cert9_pos (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem index11 : IndexIs (formOf (links 11)) (-1) :=
  ⟨_, _, signature_of_cert _ cert11 cert11_pos (by decide +kernel) (by decide +kernel), by decide +kernel⟩


/-- **The index theorem on the `3 × 4` torus, exactly.** In one flux quantum, a field of charge `q` has index equal
to the topological charge it sees. -/
theorem index_eq_topCharge :
    ∀ q ∈ ({0, 1, 2, 3, 9, 11} : Finset ℕ), IndexIs (formOf (links q)) (topCharge q) := by
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact index0
  · exact index1
  · exact index2
  · exact index3
  · exact index9
  · exact index11

/-- The certified charges, as integers. -/
def certified : List ℤ := [-3, -1, 0, 1, 2, 3]

/-- **The index is linear in the charge**: `index(U^q) = q·Q` with `Q = 1`. -/
theorem index_linear (q : ℤ) (hq : q ∈ certified) : IndexIs (formOf (links (q % 12).toNat)) q := by
  simp only [certified, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact index9
  · exact index11
  · exact index0
  · exact index1
  · exact index2
  · exact index3

/-- **The anomaly from the zero modes.** For Weyl fermions `(χ, q)`, chirality `χ` and a certified charge `q`, the
chiral rotation by the charges sees `Σ χ·q·index(q)` in the flux quantum, and that is `Σ χ·q²`: the 2D gauge anomaly
coefficient, computed from the lattice. -/
theorem anomaly_from_index (f : List (ℤ × ℤ)) (hf : ∀ p ∈ f, p.2 ∈ certified) (ind : ℤ → ℤ)
    (hind : ∀ q ∈ certified, IndexIs (formOf (links (q % 12).toNat)) (ind q)) :
    (f.map fun p => p.1 * p.2 * ind p.2).sum = (f.map fun p => p.1 * p.2 ^ 2).sum := by
  congr 1
  apply List.map_congr_left
  intro p hp
  have := index_unique _ (hind p.2 (hf p hp)) (index_linear p.2 (hf p hp))
  rw [this]; ring

end Torus

end AlgebraicPhysics.Index2D
