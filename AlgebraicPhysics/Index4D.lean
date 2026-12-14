import AlgebraicPhysics.Index2D

/-!
# The overlap index in a gauge field, exactly (4D): the theory and the check

`Index2D.lean` reads the overlap index as half the signature of `H = γ⁵D_W` and fixes the signature with a certificate
of pairwise orthogonal vectors. In 4D the smallest torus with the right index is `2 × 3 × 2 × 3` with 60° a square,
one flux quantum in each of the planes (1, 2) and (3, 4): 144 dimensions, where checking every pair costs too much.
This file proves what lets a certificate be checked by computing only `H vⱼ`, and only by row sums.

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

* `Hop_eq_row`: each row of `H` has 17 entries, the diagonal and four in each direction (`gamI`, `gamC` write
  each gamma as one entry), so `H` on a vector stored flat (`flatE`, `vecOf`) is a row sum (`Hop_vecOf`).
* `signature_of_gaps`, `index_of_gaps`: **a gap certificate fixes the signature and the index.** Its rows are those of
  `H` up to order (checked once, as permutations), each stored sorted as gaps between columns so that a row sum
  (`rsg`) walks the vector once (`rsg_toAbs`); each vector `j` is stored up to its entry `j`, so it is triangular by
  construction, and is checked on its own (`chkVec`). The walks use the recursors, which the kernel reduces directly.
* The `2 × 3 × 2 × 3` torus: `links k kk q`, with plaquette `ζ^k` on every square of the plane (1, 2) and `ζ^kk` on
  every square of (3, 4), and the plaquettes checked (`plaq_same`, `plaq_opp`, `plaq_charge11`, `plaq_one`).

The certificates themselves, and the index they give, are in `Index4DQ1.lean`, `Index4DQ11.lean`, `Index4DOpp.lean`,
`Index4DOne.lean` and `Index4DIndex.lean`. Checking 144 vectors in one kernel check slows down far more than
linearly; one theorem per vector keeps each certificate to a few minutes.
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


/-! ## The rows of `H`

Each row of `H` has 17 entries: the diagonal and, in each direction, two forward and two backward. Writing them out
lets a certificate be checked by row sums over a flat index, with no lookups through the torus. -/

section Rows

variable {R : Type*} [CommRing R] [Star R]

/-- The component `γ^μ` takes in row `a`. -/
def gamI (μ a : Fin 4) : Fin 4 :=
  if μ.val < 2 then (if a = 0 then 3 else if a = 1 then 2 else if a = 2 then 1 else 0)
  else (if a = 0 then 2 else if a = 1 then 3 else if a = 2 then 0 else 1)

/-- Its coefficient. -/
def gamC (iR : R) (μ a : Fin 4) : R :=
  if μ = 0 then (if a = 0 then -iR else if a = 1 then -iR else iR)
  else if μ = 1 then (if a = 0 then -1 else if a = 1 then 1 else if a = 2 then 1 else -1)
  else if μ = 2 then (if a = 0 then -iR else if a = 1 then iR else if a = 2 then iR else -iR)
  else 1

omit [Star R] in
theorem gam_eq (iR : R) (μ a : Fin 4) (p : Fin 4 → R) : gam iR μ a p = gamC iR μ a * p (gamI μ a) := by
  fin_cases μ <;> fin_cases a <;> simp [gam, gamC, gamI]

/-- The four entries of row `(x, a)` from direction `μ`. -/
def dirRow (iR : R) (U : Fin 4 → Site L1 L2 L3 L4 → R) (μ : Fin 4) (x : Site L1 L2 L3 L4) (a : Fin 4) :
    List (Idx L1 L2 L3 L4 × R) :=
  [((up μ x, gamI μ a), g5 a * U μ x * gamC iR μ a), ((up μ x, a), -(g5 a * U μ x)),
    ((dn μ x, gamI μ a), -(g5 a * star (U μ (dn μ x)) * gamC iR μ a)), ((dn μ x, a), -(g5 a * star (U μ (dn μ x))))]

/-- Row `k` of `H`, as (column, coefficient) pairs. -/
def row (iR : R) (U : Fin 4 → Site L1 L2 L3 L4 → R) (k : Idx L1 L2 L3 L4) : List (Idx L1 L2 L3 L4 × R) :=
  (k, g5 k.2 * 6) :: (dirRow iR U 0 k.1 k.2 ++ dirRow iR U 1 k.1 k.2 ++ dirRow iR U 2 k.1 k.2 ++ dirRow iR U 3 k.1 k.2)

theorem Hop_eq_row (iR : R) (U : Fin 4 → Site L1 L2 L3 L4 → R) (ψ : Idx L1 L2 L3 L4 → R) (k : Idx L1 L2 L3 L4) :
    Hop iR U ψ k = ((row iR U k).map fun p => p.2 * ψ p.1).sum := by
  simp only [Hop, hop, row, dirRow, gam_eq, List.map_cons, List.map_append, List.map_nil, List.sum_cons,
    List.sum_append, List.sum_nil]
  ring

end Rows

/-- The flat index: site lexicographic, the first coordinate slowest, then the spinor component. -/
def siteE : Site L1 L2 L3 L4 ≃ Fin (L1 * (L2 * (L3 * L4))) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans
    finProdFinEquiv

def flatE : Idx L1 L2 L3 L4 ≃ Fin (L1 * (L2 * (L3 * L4)) * 4) :=
  (Equiv.prodCongr siteE (Equiv.refl _)).trans finProdFinEquiv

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

omit [NeZero L1] [NeZero L2] [NeZero L3] [NeZero L4] in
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

/-! ## Certificates over a flat index -/

/-- Row `k` of `H` over `ℤ[ζ₁₂]`, with flat column indices. -/
def rowN (U : Fin 4 → Site L1 L2 L3 L4 → Z12) (k : Idx L1 L2 L3 L4) : List (ℕ × Z12) :=
  (row (gauss Motion.gi) U k).map fun p => ((flatE p.1 : ℕ), p.2)

/-- A row against a vector stored flat. -/
def rowsum (r : List (ℕ × Z12)) (vl : List Z12) : Z12 := (r.map fun p => p.2 * vl.getD p.1 0).sum

/-- The vector a flat list stores; entries past its end are `0`. -/
def vecOf (vl : List Z12) (k : Idx L1 L2 L3 L4) : Z12 := vl.getD (flatE k) 0

theorem Hop_vecOf (U : Fin 4 → Site L1 L2 L3 L4 → Z12) (vl : List Z12) (k : Idx L1 L2 L3 L4) :
    Hop (gauss Motion.gi) U (vecOf vl) k = rowsum (rowN U k) vl := by
  simp only [Hop_eq_row, rowsum, rowN, vecOf, List.map_map, Function.comp_def]

/-! ### Gap-encoded rows

A certificate stores each row of `H` sorted, every column as its gap from the one before, so that a row sum walks the
vector once. The walks are written with the recursors, which the kernel reduces directly. -/

/-- `l.drop n`, by the recursors. -/
def dropR (n : ℕ) : List Z12 → List Z12 :=
  Nat.rec (motive := fun _ => List Z12 → List Z12) (fun l => l)
    (fun _ ih l => List.rec (motive := fun _ => List Z12) [] (fun _ t _ => ih t) l) n

theorem dropR_eq : ∀ (n : ℕ) (l : List Z12), dropR n l = l.drop n
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: t => dropR_eq n t

/-- The head, `0` for the empty list. -/
def hd (l : List Z12) : Z12 := List.rec (motive := fun _ => Z12) 0 (fun h _ _ => h) l

theorem hd_eq (l : List Z12) : hd l = l.getD 0 0 := by cases l <;> rfl

/-- A gap-encoded row against a vector. -/
def rsg (r : List (ℕ × Z12)) : List Z12 → Z12 :=
  List.rec (motive := fun _ => List Z12 → Z12) (fun _ => 0)
    (fun p _ ih vl => p.2 * hd (dropR p.1 vl) + ih (dropR p.1 vl)) r

/-- The absolute columns of a gap-encoded row, from `b` on. -/
def toAbs : ℕ → List (ℕ × Z12) → List (ℕ × Z12)
  | _, [] => []
  | b, p :: t => (b + p.1, p.2) :: toAbs (b + p.1) t

theorem rsg_toAbs : ∀ (r : List (ℕ × Z12)) (b : ℕ) (vl : List Z12), rsg r (vl.drop b) = rowsum (toAbs b r) vl
  | [], _, _ => by simp [toAbs, rowsum]; rfl
  | p :: t, b, vl => by
    have ih := rsg_toAbs t (b + p.1) vl
    have hdrop : (vl.drop b).drop p.1 = vl.drop (b + p.1) := by
      rw [List.drop_drop]
    show p.2 * hd (dropR p.1 (vl.drop b)) + rsg t (dropR p.1 (vl.drop b)) = _
    rw [dropR_eq, hdrop, hd_eq, ih]
    simp [toAbs, rowsum, List.getD_eq_getElem?_getD]

theorem rowsum_perm {r r' : List (ℕ × Z12)} (h : r.Perm r') (vl : List Z12) : rowsum r vl = rowsum r' vl :=
  (h.map _).sum_eq

/-- The rows before `n` all vanish on `vl`. -/
def chkRows (vl : List Z12) : ℕ → List (List (ℕ × Z12)) → Bool :=
  Nat.rec (motive := fun _ => List (List (ℕ × Z12)) → Bool) (fun _ => true)
    (fun _ ih rs => List.rec (motive := fun _ => Bool) true (fun r t _ => (rsg r vl == 0) && ih t) rs)

theorem chkRows_spec (vl : List Z12) : ∀ (n : ℕ) (rs : List (List (ℕ × Z12))), chkRows vl n rs = true →
    ∀ m < n, rsg (rs.getD m []) vl = 0
  | 0, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | _ + 1, [], _, _, _ => by simp; rfl
  | n + 1, r :: t, h, m, hm => by
    have h' : ((rsg r vl == 0) && chkRows vl n t) = true := h
    rw [Bool.and_eq_true, beq_iff_eq] at h'
    cases m with
    | zero => simpa using h'.1
    | succ m => simpa using chkRows_spec vl n t h'.2 m (by omega)

/-- Vector `j` of a gap certificate: it stops at `j`, `H` of it vanishes on the rows before `j`, and its norm has the
claimed sign. -/
def chkVec (G : List (List (ℕ × Z12))) (pos : List ℕ) (vl : List Z12) (j : ℕ) : Bool :=
  decide (vl.length ≤ j + 1) && chkRows vl j G && normOk (star (vl.getD j 0) * rsg (G.getD j []) vl) (pos.contains j)

theorem chkVec_spec {G : List (List (ℕ × Z12))} {pos : List ℕ} {vl : List Z12} {j : ℕ}
    (h : chkVec G pos vl j = true) :
    vl.length ≤ j + 1 ∧ (∀ m < j, rsg (G.getD m []) vl = 0) ∧
      normOk (star (vl.getD j 0) * rsg (G.getD j []) vl) (pos.contains j) = true := by
  simp only [chkVec, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, chkRows_spec vl j G h.1.2, h.2⟩

theorem star_zero12 : star (0 : Z12) = 0 := by ext <;> simp [star_def, zero_def]

/-- The links over `ℂ`. -/
noncomputable def embU (U : Fin 4 → Site L1 L2 L3 L4 → Z12) : Fin 4 → Site L1 L2 L3 L4 → ℂ := fun μ x => emb (U μ x)

/-- The positive vectors of a flat certificate, as a set of basis indices. -/
def posSet (pos : List ℕ) : Finset (Idx L1 L2 L3 L4) :=
  (Finset.univ.filter fun m : Fin (L1 * (L2 * (L3 * L4)) * 4) => (m : ℕ) ∈ pos).map flatE.symm.toEmbedding

omit [NeZero L1] [NeZero L2] [NeZero L3] [NeZero L4] in
theorem mem_posSet (pos : List ℕ) (k : Idx L1 L2 L3 L4) : k ∈ posSet pos ↔ (flatE k : ℕ) ∈ pos := by
  simp only [posSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨m, hm, rfl⟩; simpa using hm
  · intro h; exact ⟨flatE k, h, by simp⟩

/-- **A gap certificate fixes the signature.** The rows are checked once to be those of `H`, up to order; then every
vector is checked by row sums alone, one vector at a time. -/
theorem signature_of_gaps (U : Fin 4 → Site L1 L2 L3 L4 → Z12) (G : List (List (ℕ × Z12)))
    (V : List (List Z12)) (pos : List ℕ)
    (hG : ∀ m : Fin (L1 * (L2 * (L3 * L4)) * 4), (toAbs 0 (G.getD m [])).isPerm (rowN U (flatE.symm m)) = true)
    (hV : ∀ j < L1 * (L2 * (L3 * L4)) * 4, chkVec G pos (V.getD j []) j = true) :
    Signature (form (embU U)) (posSet (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4) pos).card
      (Fintype.card (Idx L1 L2 L3 L4) - (posSet (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4) pos).card) := by
  classical
  have spec : ∀ i : Idx L1 L2 L3 L4, chkVec G pos (V.getD (flatE i) []) (flatE i) = true := fun i =>
    hV _ (flatE i).isLt
  have hrow : ∀ (k : Idx L1 L2 L3 L4) (vl : List Z12),
      Hop (gauss Motion.gi) U (vecOf vl) k = rsg (G.getD (flatE k) []) vl := fun k vl => by
    have hp := List.isPerm_iff.1 (hG (flatE k))
    rw [Equiv.symm_apply_apply] at hp
    rw [Hop_vecOf, ← rowsum_perm hp, ← rsg_toAbs, List.drop_zero]
  set ψ : Idx L1 L2 L3 L4 → Idx L1 L2 L3 L4 → Z12 := fun i => vecOf (V.getD (flatE i) [])
  have supp : ∀ i k : Idx L1 L2 L3 L4, (flatE i : ℕ) < flatE k → ψ i k = 0 := fun i k hik => by
    simp only [ψ, vecOf]
    have := (chkVec_spec (spec i)).1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  have zero : ∀ j k : Idx L1 L2 L3 L4, (flatE k : ℕ) < flatE j → Hop (gauss Motion.gi) U (ψ j) k = 0 :=
    fun j k hkj => by
      simp only [ψ, hrow]
      exact (chkVec_spec (spec j)).2.1 _ hkj
  have norm : ∀ i : Idx L1 L2 L3 L4, Bz U (ψ i) (ψ i) =
      star ((V.getD (flatE i) []).getD (flatE i) 0) * rsg (G.getD (flatE i) []) (V.getD (flatE i) []) :=
    fun i => by
      unfold Bz
      rw [Finset.sum_eq_single i]
      · simp only [ψ, hrow, vecOf]
      · intro k _ hki
        rcases lt_or_gt_of_ne (fun h => hki (flatE.injective (Fin.ext h))) with h | h
        · rw [zero i k h, mul_zero]
        · rw [supp i k h, star_zero12, zero_mul]
      · simp
  apply signature_of_triangular (embU U) (fun i k => emb (ψ i k)) (fun k => (flatE k : ℕ))
    (fun a b h => flatE.injective (Fin.ext h)) (posSet pos)
  · intro i k h; simp [supp i k h]
  · intro j k h
    show Hc (embU U) (fun k => emb (ψ j k)) k = 0
    unfold embU; rw [Hc_emb, zero j k h, map_zero]
  · intro i hi
    unfold embU; rw [form_emb, norm]
    have := (chkVec_spec (spec i)).2.2
    rw [(mem_posSet pos i).1 hi |> List.contains_iff_mem.2] at this
    exact re_pos _ this
  · intro i hi
    unfold embU; rw [form_emb, norm]
    have := (chkVec_spec (spec i)).2.2
    have hc : pos.contains (flatE i : ℕ) = false := by
      simpa [List.contains_iff_mem] using fun h => hi ((mem_posSet pos i).2 h)
    rw [hc] at this
    exact re_neg _ this

/-- The index of `H` is `Q`: half the difference of its positive and negative directions. -/
def IndexIs (B : Form (Idx L1 L2 L3 L4)) (Q : ℤ) : Prop := ∃ p s : ℕ, Signature B p s ∧ (p : ℤ) - s = 2 * Q

omit [NeZero L1] [NeZero L2] [NeZero L3] [NeZero L4] in
/-- The index is well defined. -/
theorem index_unique (B : Form (Idx L1 L2 L3 L4)) {Q Q' : ℤ} (h : IndexIs B Q) (h' : IndexIs B Q') : Q = Q' := by
  obtain ⟨p, s, hs, he⟩ := h
  obtain ⟨p', s', hs', he'⟩ := h'
  obtain ⟨rfl, rfl⟩ := signature_unique B hs hs'
  omega

theorem posSet_card (pos : List ℕ) :
    (posSet (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4) pos).card =
      (Finset.univ.filter fun m : Fin (L1 * (L2 * (L3 * L4)) * 4) => (m : ℕ) ∈ pos).card :=
  Finset.card_map _

/-- **The index from a gap certificate.** -/
theorem index_of_gaps (U : Fin 4 → Site L1 L2 L3 L4 → Z12) (G : List (List (ℕ × Z12)))
    (V : List (List Z12)) (pos : List ℕ) (Q : ℤ)
    (hG : ∀ m : Fin (L1 * (L2 * (L3 * L4)) * 4), (toAbs 0 (G.getD m [])).isPerm (rowN U (flatE.symm m)) = true)
    (hV : ∀ j < L1 * (L2 * (L3 * L4)) * 4, chkVec G pos (V.getD j []) j = true)
    (hQ : 2 * ((Finset.univ.filter fun m : Fin (L1 * (L2 * (L3 * L4)) * 4) => (m : ℕ) ∈ pos).card : ℤ) -
      (L1 * (L2 * (L3 * L4)) * 4 : ℕ) = 2 * Q) :
    IndexIs (form (embU U)) Q := by
  refine ⟨_, _, signature_of_gaps U G V pos hG hV, ?_⟩
  have hc : Fintype.card (Idx L1 L2 L3 L4) = L1 * (L2 * (L3 * L4)) * 4 := by
    simp [Idx, Site, Fintype.card_prod, Fintype.card_fin]
  have hle := Finset.card_le_univ (posSet (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4) pos)
  rw [hc] at hle ⊢
  rw [Nat.cast_sub hle, ← hQ, posSet_card]
  ring

omit [NeZero L1] [NeZero L2] [NeZero L3] [NeZero L4] in
theorem below_zero (P : ℕ → Prop) : ∀ j < 0, P j := fun j h => absurd h (Nat.not_lt_zero j)

omit [NeZero L1] [NeZero L2] [NeZero L3] [NeZero L4] in
theorem below_succ {P : ℕ → Prop} {n : ℕ} (h : ∀ j < n, P j) (hn : P n) : ∀ j < n + 1, P j := fun j hj =>
  (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (h j) fun e => e ▸ hn

end Z12

/-! ## The `2 × 3 × 2 × 3` torus

The smallest torus found with the right index. The background has flux `k` twelfths of a turn on each square of the
plane (1, 2) and `kk` on each square of the plane (3, 4), with a seam closing each plane; a field of charge `q` hops
with the `q`-th power of the links. -/

section Torus

open Charge12 Lattice12

/-- The exponents of the background. -/
def expo (k kk : ℤ) (μ : Fin 4) (x : Site 2 3 2 3) : ℤ :=
  if μ = 1 then k * x.1.val else if μ = 0 then (if x.1.val = 1 then -(2 * k * x.2.1.val) else 0)
  else if μ = 3 then kk * x.2.2.1.val else (if x.2.2.1.val = 1 then -(2 * kk * x.2.2.2.val) else 0)

/-- The links a field of charge `q` sees. -/
def links (k kk : ℤ) (q : ℕ) (μ : Fin 4) (x : Site 2 3 2 3) : Z12 := zetaPow (expo k kk μ x) ^ q

/-- The plaquette in the plane `(μ, ν)` at `x`. -/
def plaq (U : Fin 4 → Site 2 3 2 3 → Z12) (μ ν : Fin 4) (x : Site 2 3 2 3) : Z12 :=
  U μ x * U ν (up μ x) * star (U μ (up ν x)) * star (U ν x)

/-- The background with `k = kk = 2`: `ζ²` (60°) on every square of the planes (1, 2) and (3, 4), six squares each,
one flux quantum in each; the other four planes are flat. -/
theorem plaq_same : ∀ x, plaq (links 2 2 1) 0 1 x = zeta ^ 2 ∧ plaq (links 2 2 1) 2 3 x = zeta ^ 2 ∧
    plaq (links 2 2 1) 0 2 x = 1 ∧ plaq (links 2 2 1) 0 3 x = 1 ∧ plaq (links 2 2 1) 1 2 x = 1 ∧
      plaq (links 2 2 1) 1 3 x = 1 := by decide +kernel

/-- Opposite flux in the plane (3, 4): `ζ⁻²`. -/
theorem plaq_opp : ∀ x, plaq (links 2 (-2) 1) 0 1 x = zeta ^ 2 ∧ plaq (links 2 (-2) 1) 2 3 x = zeta ^ 10 ∧
    plaq (links 2 (-2) 1) 0 2 x = 1 ∧ plaq (links 2 (-2) 1) 0 3 x = 1 ∧ plaq (links 2 (-2) 1) 1 2 x = 1 ∧
      plaq (links 2 (-2) 1) 1 3 x = 1 := by decide +kernel

/-- Charge `−1`, as `11`, sees `ζ⁻²` in both planes. -/
theorem plaq_charge11 : ∀ x, plaq (links 2 2 11) 0 1 x = zeta ^ 10 ∧ plaq (links 2 2 11) 2 3 x = zeta ^ 10 := by
  decide +kernel

/-- Flux in the plane (3, 4) only: `ζ²` there, and every other plane flat, so `Q₁₂·Q₃₄ = 0`. -/
theorem plaq_one : ∀ x, plaq (links 0 2 1) 0 1 x = 1 ∧ plaq (links 0 2 1) 2 3 x = zeta ^ 2 ∧
    plaq (links 0 2 1) 0 2 x = 1 ∧ plaq (links 0 2 1) 0 3 x = 1 ∧ plaq (links 0 2 1) 1 2 x = 1 ∧
      plaq (links 0 2 1) 1 3 x = 1 := by decide +kernel

end Torus

end AlgebraicPhysics.Index4D
