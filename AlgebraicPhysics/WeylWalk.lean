import AlgebraicPhysics.FermionWalk

/-!
# Rung 1 of the baseline, second part: the Weyl and Dirac walks in 3 + 1 dimensions

Rung 0's walk (`DiracWalk.lean`) moved each component of a spinor one site along the one axis. In three dimensions
the spinor is split along a different Pauli matrix for each axis: along axis `j`, the `σ_j = +1` part moves one way
and the `σ_j = −1` part the other. As a scaled unitary that is

  `(A_j ψ)(r) = (1 + σ_j)·ψ(r + e_j) + (1 − σ_j)·ψ(r − e_j)`,

of scale 4, since `(1 ± σ_j)/2` are the projectors. One tick of the **Weyl walk** is `W = A_x A_y A_z`, of scale 64.
Every coordinate moves by exactly one site per tick, so a tick reaches the eight neighbours `(±1, ±1, ±1)`, which
generate the body-centred cubic lattice. That is the lattice of the Weyl automata of Bisio and collaborators
(established: arXiv:1601.04832), and the dispersion below has the form of theirs,
`ω = arccos(c_x c_y c_z ∓ s_x s_y s_z)`, with the sign `+`; that the two automata agree beyond their spectra is not
checked.

The **Dirac walk** runs the left-handed spinor by `W` and the right-handed one by `W'`, the walk with the
projectors exchanged, and then mixes the two at every site with rung 0's mass coin. Everything is a translation or a
scaled unitary over ℤ[i]; nothing else is added.

## What is proved

* `box_ax`, `box_weyl`, `light_cone`: **nothing outruns light.** After `t` ticks the value at `r` depends only on the
  field within `t` sites of `r` along every axis.
* `norm_split`, `norm_proj`, `total_ax`, `total_weyl`: **probability is kept, the scale deferred.** Each `A_j`
  multiplies `Σ|ψ|²` by exactly 4, so a tick by 64; the same for `A'_j` and `W'` (`total_axR`, `total_weylR`).
* `ax_plane_wave`, `weyl_plane_wave`: a plane wave stays one, carried by `T_j = (z_j + w_j) + (z_j − w_j)·σ_j` and
  `W(z, w) = T_x T_y T_z`.
* `weyl_det`, `weyl_trace`, `cayley2`, `weyl_dispersion`: when `z_j·w_j = 1`, `det W = 64` and
  `tr W = 2(c_x c_y c_z + i·s_x s_y s_z)` with `c = z + w`, `s = z − w`, so every eigenvalue satisfies
  `λ² − tr W·λ + 64 = 0`. With `z = e^{ik}`, `λ = 8e^{iω}`, that is `cos ω = cos k_x cos k_y cos k_z +
  sin k_x sin k_y sin k_z`, which near `k = 0` is `ω² ≈ |k|²`: massless, isotropic to second order, with a first
  anisotropy at third order that is odd under `k ↦ −k`.
* `weylR_plane_wave`, `weyl_mul_weylR`: the right-handed walk carries `W' = T'_z T'_y T'_x`, `T'_j = c − s·σ_j`,
  and `W·W' = 64`: at each momentum the right-handed walk is the left-handed one run backwards.
* `total_dirac`, `dirac_plane_wave`, `dirac_dispersion`: the Dirac walk multiplies the total by exactly
  `64(n² + m²)`, and on a momentum where `W v = λ v` and `W' v = λ' v` it acts as `[n·λ, i·m·λ'; i·m·λ, n·λ']`, whose eigenvalues `μ` satisfy
  `μ² − n(λ + λ')μ + (n² + m²)·λλ' = 0`. With `λλ' = 64` that reads `cos ω = (n/√s)·cos ω_W`, rung 0's relation
  with the Weyl walk's `ω_W` in place of `k`.

Not here: many particles in 3 + 1D, where Jordan–Wigner is no longer local; isotropy at finite `k`, which
`tools/WeylWalkBench.java` measures against the continuum at the same size.
-/

open Matrix

namespace AlgebraicPhysics.WeylWalk

open DiracWalk

/-- A site of the periodic cubic lattice. -/
abbrev Site (N : ℕ) := Fin 3 → ZMod N

/-- The unit step along axis `j`. -/
def e {N : ℕ} (j : Fin 3) : Site N := Pi.single j 1

section Ring

variable {R : Type*} [CommRing R] (iR : R) {N : ℕ}

/-- The Pauli matrices over `R`, with `iR` playing `i`. -/
def sig (j : Fin 3) : Matrix (Fin 2) (Fin 2) R :=
  ![!![0, 1; 1, 0], !![0, -iR; iR, 0], !![1, 0; 0, -1]] j

/-- One axis of the left-handed walk: the `σ_j = +1` part from `r + e_j`, the `σ_j = −1` part from `r − e_j`. -/
def ax (j : Fin 3) (ψ : Site N → Fin 2 → R) : Site N → Fin 2 → R :=
  fun r => (1 + sig iR j) *ᵥ ψ (r + e j) + (1 - sig iR j) *ᵥ ψ (r - e j)

/-- One axis of the right-handed walk: the projectors exchanged. -/
def axR (j : Fin 3) (ψ : Site N → Fin 2 → R) : Site N → Fin 2 → R :=
  fun r => (1 + sig iR j) *ᵥ ψ (r - e j) + (1 - sig iR j) *ᵥ ψ (r + e j)

/-- **The Weyl walk**: one tick is `A_x A_y A_z`. -/
def weyl (ψ : Site N → Fin 2 → R) : Site N → Fin 2 → R := ax iR 0 (ax iR 1 (ax iR 2 ψ))

/-- The right-handed walk, `A'_z A'_y A'_x`. -/
def weylR (ψ : Site N → Fin 2 → R) : Site N → Fin 2 → R := axR iR 2 (axR iR 1 (axR iR 0 ψ))

/-! ### The light cone -/

/-- `s` is within `ρ i` sites of `r` along every axis `i`. -/
def box (ρ : Fin 3 → ℕ) (r s : Site N) : Prop := ∀ i, ∃ d : ℤ, |d| ≤ ρ i ∧ s i = r i + d

theorem box_step {ρ ρ' : Fin 3 → ℕ} {j : Fin 3} (hρ : ∀ i, ρ i + (if i = j then 1 else 0) ≤ ρ' i) {r s : Site N}
    (hs : box ρ r s) (c : ℤ) (hc : |c| ≤ 1) : box ρ' r (s + (c : ZMod N) • e j) := by
  intro i
  obtain ⟨d, hd, hsd⟩ := hs i
  have hi := hρ i
  by_cases hij : i = j
  · subst hij
    refine ⟨d + c, ?_, ?_⟩
    · simp only at hi
      have := abs_add_le d c
      push_cast at hi ⊢
      linarith
    · simp [e, hsd]; ring
  · refine ⟨d, ?_, ?_⟩
    · simp only [if_neg hij, add_zero] at hi
      exact le_trans hd (by exact_mod_cast hi)
    · simp [e, hsd, hij]

/-- One axis moves one site along that axis only. -/
theorem box_ax {ρ ρ' : Fin 3 → ℕ} (j : Fin 3) (hρ : ∀ i, ρ i + (if i = j then 1 else 0) ≤ ρ' i)
    (r : Site N) (ψ φ : Site N → Fin 2 → R) (h : ∀ s, box ρ' r s → ψ s = φ s) :
    ∀ s, box ρ r s → ax iR j ψ s = ax iR j φ s := by
  intro s hs
  have h1 := h _ (box_step hρ hs 1 (by norm_num))
  have h2 := h _ (box_step hρ hs (-1) (by norm_num))
  simp only [Int.cast_one, one_smul, Int.cast_neg, neg_smul, ← sub_eq_add_neg] at h1 h2
  simp only [ax, h1, h2]

/-- One tick moves every coordinate by at most one site. -/
theorem box_weyl (ρ : Fin 3 → ℕ) (r : Site N) (ψ φ : Site N → Fin 2 → R)
    (h : ∀ s, box (fun i => ρ i + 1) r s → ψ s = φ s) :
    ∀ s, box ρ r s → weyl iR ψ s = weyl iR φ s := by
  have h2 := box_ax iR (ρ := fun i => ρ i + if i = 2 then 0 else 1) (ρ' := fun i => ρ i + 1) 2
    (by intro i; fin_cases i <;> simp) r ψ φ h
  have h1 := box_ax iR (ρ := fun i => ρ i + if i = 0 then 1 else 0) (ρ' := fun i => ρ i + if i = 2 then 0 else 1) 1
    (by intro i; fin_cases i <;> simp) r _ _ h2
  exact box_ax iR (ρ := ρ) (ρ' := fun i => ρ i + if i = 0 then 1 else 0) 0
    (by intro i; fin_cases i <;> simp) r _ _ h1

/-- **The light cone**: after `t` ticks the value at `r` depends only on the field within `t` sites of `r` along
every axis. -/
theorem light_cone (t : ℕ) (r : Site N) : ∀ ψ φ : Site N → Fin 2 → R,
    (∀ s, box (fun _ => t) r s → ψ s = φ s) → (weyl iR)^[t] ψ r = (weyl iR)^[t] φ r := by
  induction t with
  | zero =>
    intro ψ φ h
    exact h r fun i => ⟨0, by simp⟩
  | succ t ih =>
    intro ψ φ h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih _ _ (box_weyl iR (fun _ => t) r ψ φ (by simpa using h))

/-! ### Plane waves and the dispersion -/

/-- The transfer matrix of one axis: `z(1 + σ_j) + w(1 − σ_j)`. -/
def tr1 (j : Fin 3) (z w : R) : Matrix (Fin 2) (Fin 2) R := z • (1 + sig iR j) + w • (1 - sig iR j)

/-- The right-handed axis: `w(1 + σ_j) + z(1 − σ_j)`. -/
def tr1R (j : Fin 3) (z w : R) : Matrix (Fin 2) (Fin 2) R := w • (1 + sig iR j) + z • (1 - sig iR j)

theorem ax_plane_wave (j : Fin 3) (z w : R) (f : Site N → R) (hz : ∀ r, f (r + e j) = z * f r)
    (hw : ∀ r, f (r - e j) = w * f r) (v : Fin 2 → R) :
    ax iR j (fun r => f r • v) = fun r => f r • (tr1 iR j z w *ᵥ v) := by
  funext r a
  simp only [ax, tr1, hz, hw, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem axR_plane_wave (j : Fin 3) (z w : R) (f : Site N → R) (hz : ∀ r, f (r + e j) = z * f r)
    (hw : ∀ r, f (r - e j) = w * f r) (v : Fin 2 → R) :
    axR iR j (fun r => f r • v) = fun r => f r • (tr1R iR j z w *ᵥ v) := by
  funext r a
  simp only [axR, tr1R, hz, hw, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- The Weyl walk's transfer matrix, `T_x T_y T_z`. -/
def weylT (z w : Fin 3 → R) : Matrix (Fin 2) (Fin 2) R := tr1 iR 0 (z 0) (w 0) * tr1 iR 1 (z 1) (w 1) * tr1 iR 2 (z 2) (w 2)

/-- The right-handed transfer matrix, `T'_z T'_y T'_x`. -/
def weylRT (z w : Fin 3 → R) : Matrix (Fin 2) (Fin 2) R :=
  tr1R iR 2 (z 2) (w 2) * tr1R iR 1 (z 1) (w 1) * tr1R iR 0 (z 0) (w 0)

/-- **Plane waves stay plane waves** under the Weyl walk. -/
theorem weyl_plane_wave (z w : Fin 3 → R) (f : Site N → R) (hz : ∀ j r, f (r + e j) = z j * f r)
    (hw : ∀ j r, f (r - e j) = w j * f r) (v : Fin 2 → R) :
    weyl iR (fun r => f r • v) = fun r => f r • (weylT iR z w *ᵥ v) := by
  simp only [weyl, ax_plane_wave iR _ _ _ f (hz _) (hw _), weylT, ← Matrix.mulVec_mulVec]

theorem weylR_plane_wave (z w : Fin 3 → R) (f : Site N → R) (hz : ∀ j r, f (r + e j) = z j * f r)
    (hw : ∀ j r, f (r - e j) = w j * f r) (v : Fin 2 → R) :
    weylR iR (fun r => f r • v) = fun r => f r • (weylRT iR z w *ᵥ v) := by
  simp only [weylR, axR_plane_wave iR _ _ _ f (hz _) (hw _), weylRT, ← Matrix.mulVec_mulVec]

/-- **Cayley–Hamilton** for a 2 × 2 matrix. -/
theorem cayley2 (A : Matrix (Fin 2) (Fin 2) R) : A * A = A.trace • A - A.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, det_fin_two] <;> ring

/-- An eigenvalue of a 2 × 2 matrix is a root of its characteristic polynomial. -/
theorem eigen2 [IsDomain R] (A : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → R) (hv : v ≠ 0) (l : R)
    (h : A *ᵥ v = l • v) : l ^ 2 - A.trace * l + A.det = 0 := by
  have h2 : (A * A) *ᵥ v = (l ^ 2) • v := by
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, h, smul_smul, sq]
  rw [cayley2, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, h, Matrix.one_mulVec] at h2
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv (funext hc)
  have h3 := congrFun h2 k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h3
  have h4 : (l ^ 2 - A.trace * l + A.det) * v k = 0 := by linear_combination -h3
  exact (mul_eq_zero.mp h4).resolve_right hk

variable {iR}

theorem tr1_det (hi : iR * iR = -1) (j : Fin 3) (z w : R) : (tr1 iR j z w).det = 4 * (z * w) := by
  fin_cases j <;> simp [tr1, sig, det_fin_two] <;> first | linear_combination (z - w) ^ 2 * hi | ring

theorem tr1R_det (hi : iR * iR = -1) (j : Fin 3) (z w : R) : (tr1R iR j z w).det = 4 * (z * w) := by
  fin_cases j <;> simp [tr1R, sig, det_fin_two] <;> first | linear_combination (z - w) ^ 2 * hi | ring

/-- `det W = 64` at every momentum. -/
theorem weyl_det (hi : iR * iR = -1) (z w : Fin 3 → R) (hzw : ∀ j, z j * w j = 1) : (weylT iR z w).det = 64 := by
  simp only [weylT, det_mul, tr1_det hi, hzw]
  norm_num

/-- `tr W = 2(c_x c_y c_z + i·s_x s_y s_z)`, `c = z + w`, `s = z − w`. -/
theorem weyl_trace (z w : Fin 3 → R) :
    (weylT iR z w).trace = 2 * ((z 0 + w 0) * (z 1 + w 1) * (z 2 + w 2) + iR * ((z 0 - w 0) * (z 1 - w 1) * (z 2 - w 2))) := by
  simp [weylT, tr1, sig, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- **The Weyl dispersion**: every eigenvalue satisfies `λ² − 2(c_x c_y c_z + i·s_x s_y s_z)·λ + 64 = 0`. -/
theorem weyl_dispersion [IsDomain R] (hi : iR * iR = -1) (z w : Fin 3 → R) (hzw : ∀ j, z j * w j = 1)
    (v : Fin 2 → R) (hv : v ≠ 0) (l : R) (h : weylT iR z w *ᵥ v = l • v) :
    l ^ 2 - 2 * ((z 0 + w 0) * (z 1 + w 1) * (z 2 + w 2) + iR * ((z 0 - w 0) * (z 1 - w 1) * (z 2 - w 2))) * l
      + 64 = 0 := by
  have := eigen2 _ v hv l h
  rwa [weyl_trace, weyl_det hi z w hzw] at this

theorem tr1_mul_tr1R (hi : iR * iR = -1) (j : Fin 3) (z w : R) (hzw : z * w = 1) :
    tr1 iR j z w * tr1R iR j z w = (4 : R) • 1 := by
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [tr1, tr1R, sig, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination 4 * hzw + (z - w) ^ 2 * hi | linear_combination 4 * hzw | ring

/-- **The right-handed walk is the left-handed one run backwards**: `W·W' = 64`. -/
theorem weyl_mul_weylR (hi : iR * iR = -1) (z w : Fin 3 → R) (hzw : ∀ j, z j * w j = 1) :
    weylT iR z w * weylRT iR z w = (64 : R) • 1 := by
  have h0 := tr1_mul_tr1R hi 0 (z 0) (w 0) (hzw 0)
  have h1 := tr1_mul_tr1R hi 1 (z 1) (w 1) (hzw 1)
  have h2 := tr1_mul_tr1R hi 2 (z 2) (w 2) (hzw 2)
  simp only [weylT, weylRT, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (tr1 iR 2 (z 2) (w 2)), h2]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
  rw [← Matrix.mul_assoc (tr1 iR 1 (z 1) (w 1)), h1]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
  rw [h0]
  simp only [smul_smul]
  norm_num

/-- **The Dirac dispersion**: on a momentum where `W v = λ v` and `W' v = λ' v`, the Dirac walk acts on the two
chiralities as `K = [n·λ, i·m·λ'; i·m·λ, n·λ']`, with trace `n(λ + λ')` and determinant `(n² − (i·m)²)·λλ'`. -/
theorem dirac_dispersion [IsDomain R] (n b l l' : R) (x : Fin 2 → R) (hx : x ≠ 0) (μ : R)
    (h : !![n * l, b * l'; b * l, n * l'] *ᵥ x = μ • x) :
    μ ^ 2 - n * (l + l') * μ + (n ^ 2 - b ^ 2) * (l * l') = 0 := by
  have := eigen2 _ x hx μ h
  simp only [Matrix.trace_fin_two, det_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_fin_one, Fin.isValue] at this
  linear_combination this

end Ring

/-! ### Over ℤ[i]: probability -/

/-- `i` in ℤ[i]. -/
def gi : GaussianInt := ⟨0, 1⟩

/-- Orthogonality: the two projected parts add without cross terms. -/
theorem norm_split (j : Fin 3) (a b : Fin 2 → GaussianInt) :
    normSq ((1 + sig gi j) *ᵥ a + (1 - sig gi j) *ᵥ b) = normSq ((1 + sig gi j) *ᵥ a) + normSq ((1 - sig gi j) *ᵥ b) := by
  fin_cases j <;>
    simp [normSq, sig, gi, Zsqrtd.norm_def, mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;> ring

/-- The two projections of `v` together carry `4|v|²`. -/
theorem norm_proj (j : Fin 3) (v : Fin 2 → GaussianInt) :
    normSq ((1 + sig gi j) *ᵥ v) + normSq ((1 - sig gi j) *ᵥ v) = 4 * normSq v := by
  fin_cases j <;>
    simp [normSq, sig, gi, Zsqrtd.norm_def, mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;> ring

/-- `Σ_r |ψ(r)|²`. -/
def total3 {N : ℕ} [NeZero N] (ψ : Site N → Fin 2 → GaussianInt) : ℤ := ∑ r, normSq (ψ r)

/-- **One axis multiplies the total by exactly 4.** -/
theorem total_ax {N : ℕ} [NeZero N] (j : Fin 3) (ψ : Site N → Fin 2 → GaussianInt) :
    total3 (ax gi j ψ) = 4 * total3 ψ := by
  have e0 : ∑ r : Site N, normSq ((1 + sig gi j) *ᵥ ψ (r + e j)) = ∑ r, normSq ((1 + sig gi j) *ᵥ ψ r) :=
    Equiv.sum_comp (Equiv.addRight (e j)) (fun s => normSq ((1 + sig gi j) *ᵥ ψ s))
  have e1 : ∑ r : Site N, normSq ((1 - sig gi j) *ᵥ ψ (r - e j)) = ∑ r, normSq ((1 - sig gi j) *ᵥ ψ r) :=
    Equiv.sum_comp (Equiv.subRight (e j)) (fun s => normSq ((1 - sig gi j) *ᵥ ψ s))
  simp only [total3, ax, norm_split]
  rw [Finset.sum_add_distrib, e0, e1, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => norm_proj j (ψ r)

theorem total_axR {N : ℕ} [NeZero N] (j : Fin 3) (ψ : Site N → Fin 2 → GaussianInt) :
    total3 (axR gi j ψ) = 4 * total3 ψ := by
  have e0 : ∑ r : Site N, normSq ((1 + sig gi j) *ᵥ ψ (r - e j)) = ∑ r, normSq ((1 + sig gi j) *ᵥ ψ r) :=
    Equiv.sum_comp (Equiv.subRight (e j)) (fun s => normSq ((1 + sig gi j) *ᵥ ψ s))
  have e1 : ∑ r : Site N, normSq ((1 - sig gi j) *ᵥ ψ (r + e j)) = ∑ r, normSq ((1 - sig gi j) *ᵥ ψ r) :=
    Equiv.sum_comp (Equiv.addRight (e j)) (fun s => normSq ((1 - sig gi j) *ᵥ ψ s))
  simp only [total3, axR, norm_split]
  rw [Finset.sum_add_distrib, e0, e1, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => norm_proj j (ψ r)

/-- **One tick of the Weyl walk multiplies the total by exactly 64.** -/
theorem total_weyl {N : ℕ} [NeZero N] (ψ : Site N → Fin 2 → GaussianInt) : total3 (weyl gi ψ) = 64 * total3 ψ := by
  simp only [weyl, total_ax]
  ring

theorem total_weylR {N : ℕ} [NeZero N] (ψ : Site N → Fin 2 → GaussianInt) :
    total3 (weylR gi ψ) = 64 * total3 ψ := by
  simp only [weylR, total_axR]
  ring

/-! ### The Dirac walk -/

/-- **The Dirac walk**: the left-handed spinor (`0`) by `W`, the right-handed (`1`) by `W'`, then rung 0's mass coin
across the two at every site and spin component. -/
def dirac {N : ℕ} (n m : ℤ) (Ψ : Site N → Fin 2 → Fin 2 → GaussianInt) : Site N → Fin 2 → Fin 2 → GaussianInt :=
  fun r c a => (massCoin n m *ᵥ ![weyl gi (fun s => Ψ s 0) r a, weylR gi (fun s => Ψ s 1) r a]) c

/-- `Σ_r Σ_chirality |Ψ|²`. -/
def totalD {N : ℕ} [NeZero N] (Ψ : Site N → Fin 2 → Fin 2 → GaussianInt) : ℤ :=
  total3 (fun r => Ψ r 0) + total3 (fun r => Ψ r 1)

/-- **One tick of the Dirac walk multiplies the total by exactly `64(n² + m²)`.** -/
theorem total_dirac {N : ℕ} [NeZero N] (n m : ℤ) (Ψ : Site N → Fin 2 → Fin 2 → GaussianInt) :
    totalD (dirac n m Ψ) = 64 * (n ^ 2 + m ^ 2) * totalD Ψ := by
  -- the coin, at each site and spin component
  have hc : ∀ r, normSq (fun a => dirac n m Ψ r 0 a) + normSq (fun a => dirac n m Ψ r 1 a) =
      (n ^ 2 + m ^ 2) * (normSq (weyl gi (fun s => Ψ s 0) r) + normSq (weylR gi (fun s => Ψ s 1) r)) := by
    intro r
    have h0 := coin_norm n m ![weyl gi (fun s => Ψ s 0) r 0, weylR gi (fun s => Ψ s 1) r 0]
    have h1 := coin_norm n m ![weyl gi (fun s => Ψ s 0) r 1, weylR gi (fun s => Ψ s 1) r 1]
    simp only [normSq, dirac] at h0 h1 ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1 ⊢
    linear_combination h0 + h1
  simp only [totalD, total3, ← Finset.sum_add_distrib, hc, ← Finset.mul_sum]
  rw [Finset.sum_add_distrib]
  have := total_weyl (fun s => Ψ s 0)
  have := total_weylR (fun s => Ψ s 1)
  simp only [total3] at *
  rw [‹∑ r, normSq (weyl gi (fun s => Ψ s 0) r) = _›, ‹∑ r, normSq (weylR gi (fun s => Ψ s 1) r) = _›]
  rw [Finset.sum_add_distrib]
  ring

/-- **The Dirac walk on a momentum**: if `W v = λ v` and `W' v = λ' v`, a plane wave with the chiralities `x·v` stays
one, and the chiralities go by `[n·λ, i·m·λ'; i·m·λ, n·λ']`, the matrix of `dirac_dispersion`. -/
theorem dirac_plane_wave {N : ℕ} (n m : ℤ) (z w : Fin 3 → GaussianInt) (f : Site N → GaussianInt)
    (hz : ∀ j r, f (r + e j) = z j * f r) (hw : ∀ j r, f (r - e j) = w j * f r) (v : Fin 2 → GaussianInt)
    (l l' : GaussianInt) (hl : weylT gi z w *ᵥ v = l • v) (hl' : weylRT gi z w *ᵥ v = l' • v)
    (x : Fin 2 → GaussianInt) :
    dirac n m (fun r c a => f r * (x c * v a)) =
      fun r c a => f r * ((!![(n : GaussianInt) * l, ⟨0, m⟩ * l'; ⟨0, m⟩ * l, n * l'] *ᵥ x) c * v a) := by
  have hL : (fun s a => f s * (x 0 * v a)) = fun s => f s • (x 0 • v) := by
    funext s a; simp [smul_eq_mul]
  have hR : (fun s a => f s * (x 1 * v a)) = fun s => f s • (x 1 • v) := by
    funext s a; simp [smul_eq_mul]
  funext r c a
  simp only [dirac]
  rw [hL, hR, weyl_plane_wave gi z w f hz hw, weylR_plane_wave gi z w f hz hw, Matrix.mulVec_smul,
    Matrix.mulVec_smul, hl, hl']
  fin_cases c <;>
    simp [massCoin, coin, mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul] <;> ring

end AlgebraicPhysics.WeylWalk
