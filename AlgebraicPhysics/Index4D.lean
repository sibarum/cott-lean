import AlgebraicPhysics.Index2D

/-!
# The overlap index in a gauge field, exactly (4D): the theory

`Index2D.lean` reads the overlap index as half the signature of `H = γ⁵D_W` and fixes the signature with a certificate
of pairwise orthogonal vectors. In 4D the smallest torus with the right index is `2 × 3 × 2 × 3` with 60° a square,
one flux quantum in each of the planes (1, 2) and (3, 4): 144 dimensions, where checking every pair costs too much.
This file proves what lets a certificate be checked by computing only `H vⱼ`.

## What is proved

* `Hop`: the 4D Wilson–Dirac operator at mass `−1`, scaled by 2, with the Euclidean gammas in the chiral basis
  (`γ⁵ = diag(1, 1, −1, −1)`), written once for any ring; `gam_add`, `gam_smul`.
* `form_herm`: **`H = γ⁵D_W` is Hermitian for every link field**, `⟨u, H v⟩ = conj ⟨v, H u⟩`. The form splits into
  its diagonal and its forward and backward hops (`form_split`); the backward hop in direction `μ`, reindexed by the
  shift of the torus (`shift`), is the conjugate of the forward one site by site (`bw_fw_point`, `bw_fw`), because
  `γ⁵(γ^μ − 1)` and `γ⁵(−γ^μ − 1)` are each other's adjoints. The links need not be units.
* `signature_of_triangular`: **a triangular certificate fixes the signature**. If in some order each `vⱼ` uses only
  the first `j` basis vectors and `H vⱼ` vanishes on the ones before `j`, the `vⱼ` are pairwise orthogonal: term by
  term one way and by Hermiticity the other.
* `emb_Hop`, `form_emb`, `Hc_emb`: the operator over `ℤ[ζ₁₂]` and over `ℂ` agree, so a certificate is checked in
  `ℤ[ζ₁₂]`.

## Computed, not yet checked in Lean

In exact `ℤ[ζ₁₂]` arithmetic outside Lean, on `2 × 3 × 2 × 3` with plaquette `ζ²` in both planes, triangular
certificates in the natural order give signature `(73, 71)`: index 1 = `Q₁₂·Q₃₄`. Charge `−1` also gives index `+1`
(the 4D index goes as `q²`), opposite flux gives `−1`, and flux in one plane `0`; charge 2 (120°) gives 0, beyond the
smoothness bound. Each certificate is about 9 000 entries of up to 490 bits, and checking one in the kernel takes
longer than the build can carry.
-/

open Module

namespace AlgebraicPhysics.Index4D

open Index2D

section Lattice

variable {L1 L2 L3 L4 : ℕ} [NeZero L1] [NeZero L2] [NeZero L3] [NeZero L4]

/-- A site of the 4D torus. -/
abbrev Site (L1 L2 L3 L4 : ℕ) := Fin L1 × Fin L2 × Fin L3 × Fin L4

/-- A site and one of four Dirac components: `0, 1` left-handed, `2, 3` right-handed. -/
abbrev Idx (L1 L2 L3 L4 : ℕ) := Site L1 L2 L3 L4 × Fin 4

/-- The neighbor in direction `μ`. -/
def up (μ : Fin 4) (x : Site L1 L2 L3 L4) : Site L1 L2 L3 L4 :=
  if μ = 0 then (x.1 + 1, x.2) else if μ = 1 then (x.1, x.2.1 + 1, x.2.2)
  else if μ = 2 then (x.1, x.2.1, x.2.2.1 + 1, x.2.2.2) else (x.1, x.2.1, x.2.2.1, x.2.2.2 + 1)

/-- The neighbor against direction `μ`. -/
def dn (μ : Fin 4) (x : Site L1 L2 L3 L4) : Site L1 L2 L3 L4 :=
  if μ = 0 then (x.1 - 1, x.2) else if μ = 1 then (x.1, x.2.1 - 1, x.2.2)
  else if μ = 2 then (x.1, x.2.1, x.2.2.1 - 1, x.2.2.2) else (x.1, x.2.1, x.2.2.1, x.2.2.2 - 1)

theorem dn_up (μ : Fin 4) (x : Site L1 L2 L3 L4) : dn μ (up μ x) = x := by
  unfold up dn; fin_cases μ <;> simp

theorem up_dn (μ : Fin 4) (x : Site L1 L2 L3 L4) : up μ (dn μ x) = x := by
  unfold up dn; fin_cases μ <;> simp

/-- Translation by `e_μ`, a bijection of the torus. -/
def shift (μ : Fin 4) : Site L1 L2 L3 L4 ≃ Site L1 L2 L3 L4 :=
  ⟨up μ, dn μ, dn_up μ, up_dn μ⟩

variable {R : Type*} [CommRing R] [Star R]

/-- **The Euclidean gammas in the chiral basis**: `γᵏ = [[0, −iσᵏ], [iσᵏ, 0]]` for `k = 1, 2, 3` and
`γ⁴ = [[0, 1], [1, 0]]`, with `γ⁵ = diag(1, 1, −1, −1)`. Component `a` of `γ^μ p`. -/
def gam (iR : R) (μ a : Fin 4) (p : Fin 4 → R) : R :=
  if μ = 0 then (if a = 0 then -(iR * p 3) else if a = 1 then -(iR * p 2) else if a = 2 then iR * p 1 else iR * p 0)
  else if μ = 1 then (if a = 0 then -p 3 else if a = 1 then p 2 else if a = 2 then p 1 else -p 0)
  else if μ = 2 then
    (if a = 0 then -(iR * p 2) else if a = 1 then iR * p 3 else if a = 2 then iR * p 0 else -(iR * p 1))
  else (if a = 0 then p 2 else if a = 1 then p 3 else if a = 2 then p 0 else p 1)

omit [Star R] in
theorem gam_add (iR : R) (μ a : Fin 4) (p p' : Fin 4 → R) :
    gam iR μ a (fun b => p b + p' b) = gam iR μ a p + gam iR μ a p' := by
  unfold gam; split_ifs <;> ring

omit [Star R] in
theorem gam_smul (iR c : R) (μ a : Fin 4) (p : Fin 4 → R) : gam iR μ a (fun b => c * p b) = c * gam iR μ a p := by
  unfold gam; split_ifs <;> ring

/-- One direction of the Wilson–Dirac operator. -/
def hop (iR : R) (U : Fin 4 → Site L1 L2 L3 L4 → R) (ψ : Idx L1 L2 L3 L4 → R) (μ : Fin 4)
    (x : Site L1 L2 L3 L4) (a : Fin 4) : R :=
  U μ x * (gam iR μ a (fun b => ψ (up μ x, b)) - ψ (up μ x, a)) +
    star (U μ (dn μ x)) * (-gam iR μ a (fun b => ψ (dn μ x, b)) - ψ (dn μ x, a))

/-- The sign of `γ⁵` on component `a`. -/
def g5 (a : Fin 4) : R := if a.val < 2 then 1 else -1

/-- **`H = γ⁵·D_W`**, with `D_W` the Wilson–Dirac operator at mass `−1`, scaled by 2:
`2·D_W ψ(x) = 6ψ(x) + Σ_μ hop`. -/
def Hop (iR : R) (U : Fin 4 → Site L1 L2 L3 L4 → R) (ψ : Idx L1 L2 L3 L4 → R) (k : Idx L1 L2 L3 L4) : R :=
  g5 k.2 * (6 * ψ k + (hop iR U ψ 0 k.1 k.2 + hop iR U ψ 1 k.1 k.2 + hop iR U ψ 2 k.1 k.2 + hop iR U ψ 3 k.1 k.2))

/-! ## The complex form, and Hermiticity -/

open Complex ComplexConjugate

/-- `H` over `ℂ`, as a linear map. -/
noncomputable def Hc (U : Fin 4 → Site L1 L2 L3 L4 → ℂ) :
    (Idx L1 L2 L3 L4 → ℂ) →ₗ[ℂ] (Idx L1 L2 L3 L4 → ℂ) where
  toFun := Hop Complex.I U
  map_add' u v := by
    funext k
    simp only [Hop, hop, Pi.add_apply, gam_add]
    ring
  map_smul' c v := by
    funext k
    simp only [Hop, hop, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, gam_smul]
    ring

/-- The form `⟨u, H v⟩` over `ℂ`. -/
noncomputable def form (U : Fin 4 → Site L1 L2 L3 L4 → ℂ) : Form (Idx L1 L2 L3 L4) :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun u v => ∑ k, starRingEnd ℂ (u k) * Hc U v k)
    (fun u u' v => by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib])
    (fun c u v => by simp only [Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc])
    (fun u v v' => by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c u v => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring)

variable (U : Fin 4 → Site L1 L2 L3 L4 → ℂ)

/-- The forward hops of `⟨u, H v⟩` in direction `μ`. -/
noncomputable def fw (μ : Fin 4) (u v : Idx L1 L2 L3 L4 → ℂ) : ℂ :=
  ∑ x, ∑ a, conj (u (x, a)) * g5 a * (U μ x * (gam I μ a (fun b => v (up μ x, b)) - v (up μ x, a)))

/-- The backward hops of `⟨u, H v⟩` in direction `μ`. -/
noncomputable def bw (μ : Fin 4) (u v : Idx L1 L2 L3 L4 → ℂ) : ℂ :=
  ∑ x, ∑ a, conj (u (x, a)) * g5 a * (star (U μ (dn μ x)) * (-gam I μ a (fun b => v (dn μ x, b)) - v (dn μ x, a)))

/-- The diagonal part. -/
noncomputable def dg (u v : Idx L1 L2 L3 L4 → ℂ) : ℂ := ∑ x, ∑ a, conj (u (x, a)) * g5 a * (6 * v (x, a))

theorem form_split (u v : Idx L1 L2 L3 L4 → ℂ) :
    form U u v = dg u v + ((fw U 0 u v + bw U 0 u v) + (fw U 1 u v + bw U 1 u v) +
      (fw U 2 u v + bw U 2 u v) + (fw U 3 u v + bw U 3 u v)) := by
  simp only [form, LinearMap.mk₂'ₛₗ_apply, Hc, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type, dg, fw,
    bw, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro a _
  simp only [Hop, hop]
  ring

set_option maxHeartbeats 1000000 in
/-- **The backward hop is the conjugate of the forward hop**, site by site: `γ⁵(γ^μ − 1)` and `γ⁵(−γ^μ − 1)` are
each other's adjoints. -/
theorem bw_fw_point (μ : Fin 4) (y : Site L1 L2 L3 L4) (u v : Idx L1 L2 L3 L4 → ℂ) :
    conj (∑ a, conj (v (up μ y, a)) * g5 a * (star (U μ y) * (-gam I μ a (fun b => u (y, b)) - u (y, a)))) =
      ∑ a, conj (u (y, a)) * g5 a * (U μ y * (gam I μ a (fun b => v (up μ y, b)) - v (up μ y, a))) := by
  simp only [Fin.sum_univ_four, gam, g5, map_add, map_mul, map_neg, map_sub, Complex.star_def,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  fin_cases μ <;> simp <;> ring_nf

theorem bw_fw (μ : Fin 4) (u v : Idx L1 L2 L3 L4 → ℂ) : conj (bw U μ v u) = fw U μ u v := by
  unfold bw fw
  rw [← Equiv.sum_comp (shift μ), map_sum]
  apply Finset.sum_congr rfl; intro y _
  simp only [shift, Equiv.coe_fn_mk, dn_up]
  exact bw_fw_point U μ y u v

theorem dg_herm (u v : Idx L1 L2 L3 L4 → ℂ) : conj (dg v u) = dg u v := by
  unfold dg
  simp only [map_sum, map_mul, conj_conj, g5, map_ofNat]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro a _
  split_ifs <;> simp <;> ring

/-- **`H = γ⁵D_W` is Hermitian**, for every link field: `⟨u, H v⟩ = conj ⟨v, H u⟩`. -/
theorem form_herm (u v : Idx L1 L2 L3 L4 → ℂ) : form U u v = conj (form U v u) := by
  have fb : ∀ μ, conj (fw U μ v u) = bw U μ u v := fun μ => by rw [← bw_fw U μ v u, conj_conj]
  rw [form_split, form_split]
  simp only [map_add, dg_herm, bw_fw, fb]
  ring

/-- **A triangular certificate fixes the signature.** In some order of the basis, each `vⱼ` uses only the first `j`
basis vectors and `H vⱼ` vanishes on the ones before `j`. Then `⟨vᵢ, H vⱼ⟩ = 0` for `i` before `j` term by term, and
for `i` after `j` by Hermiticity; so the `vⱼ` are pairwise orthogonal, and only `H vⱼ` is ever computed. -/
theorem signature_of_triangular [DecidableEq (Idx L1 L2 L3 L4)] (v : Idx L1 L2 L3 L4 → Idx L1 L2 L3 L4 → ℂ)
    (ord : Idx L1 L2 L3 L4 → ℕ) (hord : Function.Injective ord) (S : Finset (Idx L1 L2 L3 L4))
    (hsupp : ∀ i k, ord i < ord k → v i k = 0) (hzero : ∀ j k, ord k < ord j → Hc U (v j) k = 0)
    (hpos : ∀ i ∈ S, 0 < (form U (v i) (v i)).re) (hneg : ∀ i ∉ S, (form U (v i) (v i)).re < 0) :
    Signature (form U) S.card (Fintype.card (Idx L1 L2 L3 L4) - S.card) := by
  have lower : ∀ i j, ord i < ord j → form U (v i) (v j) = 0 := by
    intro i j hij
    simp only [form, LinearMap.mk₂'ₛₗ_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : ord i < ord k
    · rw [hsupp i k hk, map_zero, zero_mul]
    · rw [hzero j k (by omega), mul_zero]
  apply signature_of_orthogonal (form U) v S _ hpos hneg
  intro i j hij
  rcases lt_or_gt_of_ne (fun h => hij (hord h)) with h | h
  · exact lower i j h
  · rw [form_herm, lower j i h, map_zero]

end Lattice

/-! ## Over `ℤ[ζ₁₂]` -/

section Z12

open Charge12 Lattice12

variable {L1 L2 L3 L4 : ℕ} [NeZero L1] [NeZero L2] [NeZero L3] [NeZero L4]

theorem emb_gam (μ a : Fin 4) (p : Fin 4 → Z12) :
    emb (gam (gauss Motion.gi) μ a p) = gam Complex.I μ a (fun b => emb (p b)) := by
  unfold gam; split_ifs <;> simp [emb_i]

theorem emb_g5 (a : Fin 4) : emb (g5 a) = g5 a := by unfold g5; split_ifs <;> simp

theorem emb_Hop (U : Fin 4 → Site L1 L2 L3 L4 → Z12) (ψ : Idx L1 L2 L3 L4 → Z12) (k : Idx L1 L2 L3 L4) :
    emb (Hop (gauss Motion.gi) U ψ k) = Hop Complex.I (fun μ x => emb (U μ x)) (fun k => emb (ψ k)) k := by
  simp only [Hop, hop, map_mul, map_add, map_sub, map_neg, map_ofNat, emb_star, emb_gam, emb_g5]
  rfl

/-- The form `⟨u, H v⟩` over `ℤ[ζ₁₂]`. -/
def Bz (U : Fin 4 → Site L1 L2 L3 L4 → Z12) (u v : Idx L1 L2 L3 L4 → Z12) : Z12 :=
  ∑ k, star (u k) * Hop (gauss Motion.gi) U v k

theorem form_emb (U : Fin 4 → Site L1 L2 L3 L4 → Z12) (u v : Idx L1 L2 L3 L4 → Z12) :
    form (fun μ x => emb (U μ x)) (fun k => emb (u k)) (fun k => emb (v k)) = emb (Bz U u v) := by
  simp only [form, LinearMap.mk₂'ₛₗ_apply, Hc, LinearMap.coe_mk, AddHom.coe_mk, Bz, map_sum, map_mul, emb_star,
    emb_Hop]

theorem Hc_emb (U : Fin 4 → Site L1 L2 L3 L4 → Z12) (ψ : Idx L1 L2 L3 L4 → Z12) (k : Idx L1 L2 L3 L4) :
    Hc (fun μ x => emb (U μ x)) (fun k => emb (ψ k)) k = emb (Hop (gauss Motion.gi) U ψ k) := by
  rw [emb_Hop]; rfl

end Z12

end AlgebraicPhysics.Index4D
