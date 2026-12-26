import AlgebraicPhysics.Gap4D

/-!
# The 4D operator with colour, and how far a change of the links moves it

`Index4D.lean`'s operator hops with one number per link. Here a link is a matrix on a finite set `κ` of colours, so the
field may be non-abelian.

* `HcN`, `formN`: `2H = 2γ⁵D_W` with matrix links.
* `formN_diagonal`: with diagonal links it is one abelian operator for each colour, and `gapSignature_sum` adds their
  signatures, keeping the gap.
* `formN_near`: **a change of the links moves `2H` by at most twice the sum over the four directions of the largest
  change of a link** (`Small`, the operator norm written out). A projector on each hop keeps this from being four times.
* `index_near_diagonal`: **the index of every field near a diagonal one**, unitary or not, abelian or not.
-/

open Module Complex ComplexConjugate

namespace AlgebraicPhysics.Colour4D

open Index2D Index4D Gap4D

/-! ## Direct sums -/

section Sum

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Colour `c` of a vector. -/
def sl (c : κ) (v : ι × κ → ℂ) : ι → ℂ := fun k => v (k, c)

/-- Colour `c`, as a linear map. -/
def slL (c : κ) : (ι × κ → ℂ) →ₗ[ℂ] ι → ℂ := ⟨⟨sl c, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem nsq_sum (v : ι × κ → ℂ) : nsq v = ∑ c, nsq (sl c v) := by
  simp only [nsq, sl, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Vectors with every colour in its own subspace. -/
def piS (W : κ → Submodule ℂ (ι → ℂ)) : Submodule ℂ (ι × κ → ℂ) := ⨅ c, (W c).comap (slL c)

omit [Fintype ι] [Fintype κ] in
theorem mem_piS {W : κ → Submodule ℂ (ι → ℂ)} {v : ι × κ → ℂ} : v ∈ piS W ↔ ∀ c, sl c v ∈ W c := by
  simp only [piS, Submodule.mem_iInf, Submodule.mem_comap]; rfl

theorem finrank_piS (W : κ → Submodule ℂ (ι → ℂ)) : finrank ℂ (piS W) = ∑ c, finrank ℂ (W c) := by
  rw [← Module.finrank_pi_fintype ℂ]
  exact LinearEquiv.finrank_eq
    { toFun := fun v c => ⟨sl c v.1, mem_piS.1 v.2 c⟩
      invFun := fun f => ⟨fun k => (f k.2).1 k.1, mem_piS.2 fun c => (f c).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **Signatures add over a direct sum**, and a common gap is kept. -/
theorem gapSignature_sum {B : Form (ι × κ)} {b : κ → Form ι}
    (hB : ∀ v, B v v = ∑ c, b c (sl c v) (sl c v)) {p s : κ → ℕ} {g : ℝ}
    (h : ∀ c, GapSignature (b c) (p c) (s c) g) : GapSignature B (∑ c, p c) (∑ c, s c) g := by
  choose W hW hp using fun c => (h c).1
  choose W' hW' hn using fun c => (h c).2.1
  refine ⟨⟨piS W, by rw [finrank_piS]; exact Finset.sum_congr rfl fun c _ => hW c, fun v hv => ?_⟩,
    ⟨piS W', by rw [finrank_piS]; exact Finset.sum_congr rfl fun c _ => hW' c, fun v hv => ?_⟩, ?_⟩
  · rw [hB, nsq_sum, Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_le_sum fun c _ => hp c _ (mem_piS.1 hv c)
  · rw [hB, nsq_sum, Finset.mul_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun c _ => hn c _ (mem_piS.1 hv c)
  · rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun c _ => (h c).2.2, Finset.sum_const, Fintype.card_prod,
      Finset.card_univ, smul_eq_mul, mul_comm]

/-- The index: half the difference of the positive and negative directions. -/
def IndexN (B : Form ι) (Q : ℤ) : Prop := ∃ p s : ℕ, Signature B p s ∧ (p : ℤ) - s = 2 * Q

/-- The index is well defined. -/
theorem indexN_unique (B : Form ι) {Q Q' : ℤ} (h : IndexN B Q) (h' : IndexN B Q') : Q = Q' := by
  obtain ⟨p, s, hs, he⟩ := h
  obtain ⟨p', s', hs', he'⟩ := h'
  obtain ⟨rfl, rfl⟩ := signature_unique B hs hs'
  omega

end Sum

/-! ## The operator -/

variable {L1 L2 L3 L4 : ℕ} [NeZero L1] [NeZero L2] [NeZero L3] [NeZero L4] {κ : Type*} [Fintype κ]

/-- Matrix links. -/
abbrev Links (L1 L2 L3 L4 : ℕ) (κ : Type*) := Fin 4 → Site L1 L2 L3 L4 → Matrix κ κ ℂ

variable (U : Links L1 L2 L3 L4 κ)

/-- What colour `c'` sends to colour `c` along direction `μ`: forward with the link, backward with its adjoint. -/
noncomputable def hopT (v : Idx L1 L2 L3 L4 × κ → ℂ) (μ : Fin 4) (k : Idx L1 L2 L3 L4) (c c' : κ) : ℂ :=
  U μ k.1 c c' * (gam I μ k.2 (fun b => v ((up μ k.1, b), c')) - v ((up μ k.1, k.2), c')) +
    star (U μ (dn μ k.1) c' c) * (-gam I μ k.2 (fun b => v ((dn μ k.1, b), c')) - v ((dn μ k.1, k.2), c'))

/-- **`2H = 2γ⁵D_W` with matrix links**, `D_W` the Wilson–Dirac operator at mass `−1`. -/
noncomputable def HcN : (Idx L1 L2 L3 L4 × κ → ℂ) →ₗ[ℂ] (Idx L1 L2 L3 L4 × κ → ℂ) where
  toFun v k := g5 k.1.2 * (6 * v k + ∑ μ, ∑ c', hopT U v μ k.1 k.2 c')
  map_add' u v := by
    funext k
    have h : ∀ μ c', hopT U (u + v) μ k.1 k.2 c' = hopT U u μ k.1 k.2 c' + hopT U v μ k.1 k.2 c' := fun μ c' => by
      simp only [hopT, Pi.add_apply, gam_add]; ring
    simp only [h, Finset.sum_add_distrib, Pi.add_apply]; ring
  map_smul' a v := by
    funext k
    have h : ∀ μ c', hopT U (a • v) μ k.1 k.2 c' = a * hopT U v μ k.1 k.2 c' := fun μ c' => by
      simp only [hopT, Pi.smul_apply, smul_eq_mul, gam_smul]; ring
    simp only [h, ← Finset.mul_sum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The form `⟨u, 2H v⟩`. -/
noncomputable def formN : Form (Idx L1 L2 L3 L4 × κ) :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun u v => ∑ k, conj (u k) * HcN U v k)
    (fun u u' v => by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib])
    (fun c u v => by simp only [Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc])
    (fun u v v' => by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c u v => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring)

/-- The forward hops in direction `μ`. -/
noncomputable def fwN (μ : Fin 4) (v : Idx L1 L2 L3 L4 × κ → ℂ) : ℂ :=
  ∑ c, ∑ c', fw (fun μ x => U μ x c c') μ (sl c v) (sl c' v)

theorem formN_split (v : Idx L1 L2 L3 L4 × κ → ℂ) :
    formN U v v = ∑ c, dg (sl c v) (sl c v) + ∑ μ, ∑ c, ∑ c',
      (fw (fun μ x => U μ x c c') μ (sl c v) (sl c' v) + bw (fun μ x => U μ x c' c) μ (sl c v) (sl c' v)) := by
  have e : ∀ (k : Idx L1 L2 L3 L4) (c : κ), conj (v (k, c)) * HcN U v (k, c) =
      conj (v (k, c)) * g5 k.2 * (6 * v (k, c)) + ∑ μ, ∑ c', conj (v (k, c)) * g5 k.2 * hopT U v μ k c c' :=
    fun k c => by
      simp only [HcN, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.mul_sum]; ring
  have h : formN U v v = ∑ c, ∑ k, conj (v (k, c)) * HcN U v (k, c) := by
    change ∑ k, conj (v k) * HcN U v k = _
    rw [Fintype.sum_prod_type]; exact Finset.sum_comm
  rw [h]
  simp only [e, Finset.sum_add_distrib (s := (Finset.univ : Finset (Idx L1 L2 L3 L4)))]
  rw [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    simp only [dg, sl, Fintype.sum_prod_type]
  · rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4)))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => ?_
    simp only [fw, bw, sl, hopT, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring_nf

/-- The form is the diagonal part and twice the real part of the forward hops. -/
theorem formN_re (v : Idx L1 L2 L3 L4 × κ → ℂ) :
    (formN U v v).re = (∑ c, dg (sl c v) (sl c v)).re + 2 * ∑ μ, (fwN U μ v).re := by
  have hb : ∀ μ, (∑ c, ∑ c', bw (fun μ x => U μ x c' c) μ (sl c v) (sl c' v)).re = (fwN U μ v).re := fun μ => by
    rw [← Complex.conj_re, map_sum, fwN, Finset.sum_comm
      (f := fun (c c' : κ) => fw (fun μ x => U μ x c c') μ (sl c v) (sl c' v))]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun c' _ => bw_fw _ μ _ _
  rw [formN_split, Complex.add_re]
  refine congrArg₂ (· + ·) rfl ?_
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [Finset.sum_add_distrib, Complex.add_re, hb]
  rw [fwN]; ring

/-- **Diagonal links give one abelian operator for each colour.** -/
theorem formN_diagonal [DecidableEq κ] (u : κ → Fin 4 → Site L1 L2 L3 L4 → ℂ) (v : Idx L1 L2 L3 L4 × κ → ℂ) :
    formN (fun μ x => Matrix.diagonal fun c => u c μ x) v v = ∑ c, form (u c) (sl c v) (sl c v) := by
  rw [formN_split, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : ∀ μ, ∑ c', (fw (fun μ x => Matrix.diagonal (fun c => u c μ x) c c') μ (sl c v) (sl c' v) +
      bw (fun μ x => Matrix.diagonal (fun c => u c μ x) c' c) μ (sl c v) (sl c' v)) =
        fw (u c) μ (sl c v) (sl c v) + bw (u c) μ (sl c v) (sl c v) := fun μ => by
    rw [Finset.sum_eq_single c]
    · simp [fw, bw]
    · intro c' _ hc
      simp [fw, bw, Matrix.diagonal_apply_ne _ hc, Matrix.diagonal_apply_ne' _ hc]
    · simp
  simp only [h]
  rw [form_split, Fin.sum_univ_four]

/-! ## A change of the links -/

/-- `D` has operator norm at most `δ`, written out. -/
def Small (D : Matrix κ κ ℂ) (δ : ℝ) : Prop := ∀ z : κ → ℂ, ∑ c, ‖D.mulVec z c‖ ^ 2 ≤ δ ^ 2 * ∑ c, ‖z c‖ ^ 2

theorem small_pair {D : Matrix κ κ ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (h : Small D δ) (y z : κ → ℂ) :
    ∑ c, ‖y c‖ * ‖D.mulVec z c‖ ≤ δ / 2 * (∑ c, ‖y c‖ ^ 2 + ∑ c, ‖z c‖ ^ 2) := by
  have hz := h z
  set Y := ∑ c, ‖y c‖ ^ 2
  set Z := ∑ c, ‖z c‖ ^ 2
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ => by positivity
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => by positivity
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c => ‖y c‖) (fun c => ‖D.mulVec z c‖)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  calc _ ≤ Y * ∑ c, ‖D.mulVec z c‖ ^ 2 := cs
    _ ≤ Y * (δ ^ 2 * Z) := mul_le_mul_of_nonneg_left hz hY
    _ ≤ (δ / 2 * (Y + Z)) ^ 2 := by nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg (Y - Z))]

omit [NeZero L1] [NeZero L2] [NeZero L3] [NeZero L4] in
/-- **The projector on a hop**: `γ^μ − 1` is `−½(γ^μ − 1)²`, so half of it can be moved to the left. -/
theorem hop_projector (μ : Fin 4) (p q : Fin 4 → ℂ) :
    ∑ a, conj (p a) * g5 a * (gam I μ a q - q a) =
      1 / 2 * ∑ a, conj (gam I μ a p + p a) * g5 a * (gam I μ a q - q a) := by
  have h : I ^ 2 = -1 := Complex.I_sq
  fin_cases μ <;> simp [Fin.sum_univ_four, Index4D.gam, Index4D.g5] <;> ring_nf <;> simp only [h] <;> ring

theorem gam_nsq (μ : Fin 4) (p : Fin 4 → ℂ) : ∑ a, ‖gam I μ a p‖ ^ 2 = ∑ a, ‖p a‖ ^ 2 := by
  fin_cases μ <;> simp [Fin.sum_univ_four, Index4D.gam] <;> ring

theorem hop_halves (μ : Fin 4) (p : Fin 4 → ℂ) :
    ∑ a, ‖gam I μ a p + p a‖ ^ 2 + ∑ a, ‖gam I μ a p - p a‖ ^ 2 = 4 * ∑ a, ‖p a‖ ^ 2 := by
  rw [← Finset.sum_add_distrib]
  have h : ∀ x y : ℂ, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := fun x y => by
    have := parallelogram_law_with_norm ℝ x y; nlinarith
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, gam_nsq]
  ring

theorem gam_mulVec (D : Matrix κ κ ℂ) (μ a : Fin 4) (q : κ → Fin 4 → ℂ) (c : κ) :
    ∑ c', D c c' * (gam I μ a (q c') - q c' a) =
      gam I μ a (fun b => ∑ c', D c c' * q c' b) - ∑ c', D c c' * q c' a := by
  simp only [gam_eq, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **A small link moves its hops by a small amount.** -/
theorem fwN_small {D : Links L1 L2 L3 L4 κ} {μ : Fin 4} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ x, Small (D μ x) δ)
    (v : Idx L1 L2 L3 L4 × κ → ℂ) : ‖fwN D μ v‖ ≤ δ * nsq v := by
  -- the two halves of the spinors at the ends of a link
  set P : Site L1 L2 L3 L4 → Fin 4 → κ → ℂ := fun x a c => gam I μ a (fun b => v ((x, b), c)) + v ((x, a), c)
  set M : Site L1 L2 L3 L4 → Fin 4 → κ → ℂ := fun x a c => gam I μ a (fun b => v ((x, b), c)) - v ((x, a), c)
  have e : fwN D μ v = ∑ x, 1 / 2 * ∑ a, ∑ c, conj (P x a c) * g5 a * (D μ x).mulVec (M (up μ x) a) c := by
    have e1 : fwN D μ v = ∑ x, ∑ c, ∑ a, conj (v ((x, a), c)) * g5 a * ∑ c', D μ x c c' * M (up μ x) a c' := by
      simp only [fwN, fw, sl, M, Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Index4D.Site L1 L2 L3 L4)))]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [e1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [M, Matrix.mulVec, dotProduct]
    simp only [gam_mulVec (D μ x) μ _ (fun c' b => v ((up μ x, b), c')) c]
    exact hop_projector μ (fun a => v ((x, a), c)) _
  have hg : ∀ a : Fin 4, ‖(g5 a : ℂ)‖ = 1 := fun a => by unfold Index4D.g5; split_ifs <;> simp
  have site : ∀ x, ‖1 / 2 * ∑ a, ∑ c, conj (P x a c) * g5 a * (D μ x).mulVec (M (up μ x) a) c‖ ≤
      δ / 4 * (∑ a, ∑ c, ‖P x a c‖ ^ 2 + ∑ a, ∑ c, ‖M (up μ x) a c‖ ^ 2) := fun x => by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have : ‖∑ a, ∑ c, conj (P x a c) * g5 a * (D μ x).mulVec (M (up μ x) a) c‖ ≤
        ∑ a, δ / 2 * (∑ c, ‖P x a c‖ ^ 2 + ∑ c, ‖M (up μ x) a c‖ ^ 2) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) (small_pair hδ (h x) (P x a) (M (up μ x) a)))
      exact Finset.sum_congr rfl fun c _ => by rw [norm_mul, norm_mul, hg, Complex.norm_conj, mul_one]
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at this
    linarith
  rw [e]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => site x).trans (le_of_eq ?_))
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    show ∑ x, ∑ a, ∑ c, ‖M (up μ x) a c‖ ^ 2 = ∑ x, ∑ a, ∑ c, ‖M x a c‖ ^ 2 from
      Equiv.sum_comp (shift μ) (fun x => ∑ a, ∑ c, ‖M x a c‖ ^ 2), ← Finset.sum_add_distrib]
  have hx : ∀ x, ∑ a, ∑ c, ‖P x a c‖ ^ 2 + ∑ a, ∑ c, ‖M x a c‖ ^ 2 = 4 * ∑ a, ∑ c, ‖v ((x, a), c)‖ ^ 2 := fun x => by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun a c => ‖M x a c‖ ^ 2), ← Finset.sum_add_distrib,
      Finset.sum_comm (f := fun a c => ‖v ((x, a), c)‖ ^ 2), Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => hop_halves μ fun a => v ((x, a), c)
  simp only [hx, ← Finset.mul_sum, nsq, Fintype.sum_prod_type]
  ring

theorem fwN_sub (U' : Links L1 L2 L3 L4 κ) (μ : Fin 4) (v : Idx L1 L2 L3 L4 × κ → ℂ) :
    fwN U' μ v - fwN U μ v = fwN (fun μ x => U' μ x - U μ x) μ v := by
  simp only [fwN, fw, ← Finset.sum_sub_distrib, Matrix.sub_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- **A change of the links moves `2H` by at most `2 Σ_μ δ_μ`.** -/
theorem formN_near (U' : Links L1 L2 L3 L4 κ) {δ : Fin 4 → ℝ} (hδ : ∀ μ, 0 ≤ δ μ)
    (h : ∀ μ x, Small (U' μ x - U μ x) (δ μ)) (v : Idx L1 L2 L3 L4 × κ → ℂ) :
    |(formN U' v v).re - (formN U v v).re| ≤ 2 * (∑ μ, δ μ) * nsq v := by
  have e : (formN U' v v).re - (formN U v v).re = 2 * ∑ μ, (fwN (fun μ x => U' μ x - U μ x) μ v).re := by
    have h1 : ∑ μ, (fwN (fun μ x => U' μ x - U μ x) μ v).re = ∑ μ, (fwN U' μ v).re - ∑ μ, (fwN U μ v).re := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun μ _ => by rw [← fwN_sub, Complex.sub_re]
    rw [formN_re U', formN_re U, h1, mul_sub]
    exact add_sub_add_left_eq_sub _ _ _
  rw [e, abs_mul, abs_two, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)) (by norm_num)
  exact (Complex.abs_re_le_norm _).trans (fwN_small (D := fun μ x => U' μ x - U μ x) (hδ μ) (h μ) v)

/-- **The index near a diagonal field**: if each colour's abelian field has gap `g` in `2H`, every field whose links
differ by less than `g/2`, summed over the directions, has the sum of their indices. -/
theorem index_near_diagonal [DecidableEq κ] {u : κ → Fin 4 → Site L1 L2 L3 L4 → ℂ} {p s : κ → ℕ} {g : ℝ}
    (hg : ∀ c, GapSignature (form (u c)) (p c) (s c) g) {U : Links L1 L2 L3 L4 κ} {δ : Fin 4 → ℝ}
    (hδ : ∀ μ, 0 ≤ δ μ) (h : ∀ μ x, Small (U μ x - Matrix.diagonal fun c => u c μ x) (δ μ))
    (hs : 2 * ∑ μ, δ μ < g) {Q : ℤ} (hQ : ((∑ c, p c : ℕ) : ℤ) - (∑ c, s c : ℕ) = 2 * Q) : IndexN (formN U) Q :=
  ⟨_, _, signature_stable (gapSignature_sum (formN_diagonal u) hg) hs (formN_near _ U hδ h), hQ⟩

end AlgebraicPhysics.Colour4D
