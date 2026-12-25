import Distinctions.Debts
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Neighbours are enough

Every node looks only at its neighbours: each link carries the same small share of how far downhill it runs, over and over. The
debts then close in on the one state where all has settled (`neighbours_settle`), and the share can be read off the links
(`neighbours_share`). This is `step` in `Debts` of `cott-ledger`. The limit needs the reals; every round before it is
fractions if the start is.
-/

set_option linter.unusedFintypeInType false

namespace Distinctions.Debts
open Finset Filter Topology

/-! ## Two maps that are one relation -/

section General
variable {M P : Type*} [Fintype M] [Fintype P] {D : (M → ℝ) →ₗ[ℝ] (P → ℝ)} {A : (P → ℝ) →ₗ[ℝ] (M → ℝ)}

/-- On what can be reached, nothing is large while hardly anything runs downhill. -/
theorem no_flat_place (adj : ∀ h f, D h ⬝ᵥ f = h ⬝ᵥ A f) :
    ∃ c : ℝ, 0 < c ∧ ∀ v ∈ LinearMap.range A, v ⬝ᵥ v ≤ c * (D v ⬝ᵥ D v) := by
  have hker : LinearMap.ker (D.domRestrict (LinearMap.range A)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨v, f, rfl⟩ hv
    have hv' : D (A f) = 0 := hv
    have := adj (A f) f
    rw [hv', zero_dotProduct] at this
    exact Subtype.ext (dotProduct_self_eq_zero.1 this.symm)
  obtain ⟨K, _, hK⟩ := (D.domRestrict (LinearMap.range A)).exists_antilipschitzWith hker
  refine ⟨Fintype.card M * (K : ℝ) ^ 2 + 1, by positivity, fun v hv => ?_⟩
  have h1 : ‖v‖ ≤ K * ‖D v‖ := ZeroHomClass.bound_of_antilipschitz _ hK ⟨v, hv⟩
  have h2 : ‖D v‖ ^ 2 ≤ D v ⬝ᵥ D v := by
    have h0 : 0 ≤ D v ⬝ᵥ D v := sum_nonneg fun i _ => mul_self_nonneg _
    have : ‖D v‖ ≤ √(D v ⬝ᵥ D v) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
      rw [Real.norm_eq_abs]
      refine Real.abs_le_sqrt ?_
      rw [sq]
      exact single_le_sum (f := fun i => D v i * D v i) (fun i _ => mul_self_nonneg _) (mem_univ i)
    calc ‖D v‖ ^ 2 ≤ √(D v ⬝ᵥ D v) ^ 2 := by gcongr
      _ = _ := Real.sq_sqrt h0
  have h3 : v ⬝ᵥ v ≤ Fintype.card M * ‖v‖ ^ 2 := by
    calc v ⬝ᵥ v ≤ ∑ _i : M, ‖v‖ ^ 2 := by
          refine sum_le_sum fun i _ => ?_
          have := norm_le_pi_norm v i
          rw [Real.norm_eq_abs] at this
          rw [← sq, ← sq_abs]
          gcongr
      _ = _ := by simp
  calc v ⬝ᵥ v ≤ Fintype.card M * (K * ‖D v‖) ^ 2 := h3.trans (by gcongr)
    _ = Fintype.card M * (K : ℝ) ^ 2 * ‖D v‖ ^ 2 := by ring
    _ ≤ Fintype.card M * (K : ℝ) ^ 2 * (D v ⬝ᵥ D v) := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg ‖D v‖]

/-- Sharing downhill over and over leaves nothing of what can be reached, if the share is small enough. -/
theorem fades (adj : ∀ h f, D h ⬝ᵥ f = h ⬝ᵥ A f) {C s : ℝ} (hC0 : 0 < C) (hC : ∀ h, D h ⬝ᵥ D h ≤ C * (h ⬝ᵥ h))
    (hs : 0 < s) (hsC : s * C < 2) {v : M → ℝ} (hv : v ∈ LinearMap.range A) :
    Tendsto (fun n => (fun h => h - s • A (D h))^[n] v) atTop (𝓝 0) := by
  obtain ⟨c, hc, gap⟩ := no_flat_place adj
  set T : (M → ℝ) → (M → ℝ) := fun h => h - s • A (D h) with hT
  set q := max (1 - s * (2 - s * C) / c) 0 with hq
  have hq0 : 0 ≤ q := le_max_right _ _
  have hq1 : q < 1 := by
    refine max_lt ?_ one_pos
    have : 0 < s * (2 - s * C) / c := div_pos (mul_pos hs (by linarith)) hc
    linarith
  have hback : ∀ h, A (D h) ⬝ᵥ A (D h) ≤ C * (D h ⬝ᵥ D h) := by
    intro h
    have e1 := adj (A (D h)) (D h)
    have e2 := hC (A (D h))
    have e3 : 0 ≤ (D (A (D h)) - C • D h) ⬝ᵥ (D (A (D h)) - C • D h) := sum_nonneg fun i _ => mul_self_nonneg _
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at e3
    rw [dotProduct_comm (D h) (D (A (D h))), e1] at e3
    nlinarith
  have hstep : ∀ h ∈ LinearMap.range A, T h ⬝ᵥ T h ≤ q * (h ⬝ᵥ h) := by
    intro h hh
    have e1 := adj h (D h)
    have e2 := hback h
    have e3 := gap h hh
    have e0 : T h ⬝ᵥ T h = h ⬝ᵥ h - 2 * s * (D h ⬝ᵥ D h) + s ^ 2 * (A (D h) ⬝ᵥ A (D h)) := by
      simp only [hT, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm (A (D h)) h, ← e1]
      ring
    have hk : 0 < s * (2 - s * C) := mul_pos hs (by linarith)
    have e4 : (h ⬝ᵥ h) / c ≤ D h ⬝ᵥ D h := by rw [div_le_iff₀ hc]; linarith
    calc T h ⬝ᵥ T h ≤ h ⬝ᵥ h - s * (2 - s * C) * (D h ⬝ᵥ D h) := by
          rw [e0]; nlinarith [mul_le_mul_of_nonneg_left e2 (sq_nonneg s)]
      _ ≤ h ⬝ᵥ h - s * (2 - s * C) * ((h ⬝ᵥ h) / c) := by gcongr
      _ = (1 - s * (2 - s * C) / c) * (h ⬝ᵥ h) := by ring
      _ ≤ q * (h ⬝ᵥ h) := by
          have : 0 ≤ h ⬝ᵥ h := sum_nonneg fun i _ => mul_self_nonneg _
          gcongr
          exact le_max_left _ _
  have hstay : ∀ h ∈ LinearMap.range A, T h ∈ LinearMap.range A := fun h hh =>
    sub_mem hh (Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _))
  have hall : ∀ n, T^[n] v ∈ LinearMap.range A ∧ T^[n] v ⬝ᵥ T^[n] v ≤ q ^ n * (v ⬝ᵥ v) := by
    intro n
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hstay _ ih.1, (hstep _ ih.1).trans ?_⟩
      calc q * (T^[n] v ⬝ᵥ T^[n] v) ≤ q * (q ^ n * (v ⬝ᵥ v)) := by gcongr; exact ih.2
        _ = _ := by ring
  have hlim : Tendsto (fun n => √(q ^ n * (v ⬝ᵥ v))) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (v ⬝ᵥ v)).sqrt
    simpa using this
  rw [tendsto_pi_nhds]
  intro i
  refine squeeze_zero_norm (fun n => ?_) hlim
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt (le_trans ?_ (hall n).2)
  rw [sq]
  exact single_le_sum (f := fun i => T^[n] v i * T^[n] v i) (fun i _ => mul_self_nonneg _) (mem_univ i)

end General

/-! ## Debts -/

variable {N L : Type*} [Fintype N] [Fintype L] [DecidableEq N] (G : Links N L ℝ)

/-- One round: every link carries the share `s` of how far downhill it runs. -/
def share (s : ℝ) (at_ : N → ℝ) : N → ℝ := after G at_ (s • downhill G at_)

/-- **Neighbours are enough.** With a small enough share, the rounds close in on the state where nothing runs downhill, and
that state is the one a flow can reach (`settled`). -/
theorem neighbours_settle {C s : ℝ} (hC0 : 0 < C) (hC : ∀ h, downhill G h ⬝ᵥ downhill G h ≤ C * (h ⬝ᵥ h)) (hs : 0 < s)
    (hsC : s * C < 2) {start left : N → ℝ} (hl : downhill G left = 0) (hr : ∃ f, after G start f = left) :
    Tendsto (fun n => (share G s)^[n] start) atTop (𝓝 left) := by
  obtain ⟨f, hf⟩ := hr
  have hv : start - left ∈ LinearMap.range (-arrive G) := ⟨f, by rw [← hf, after, LinearMap.neg_apply]; abel⟩
  have h0 := fades (downhill_arrive G) hC0 hC hs hsC hv
  have key : ∀ n, (share G s)^[n] start = (fun h => h - s • (-arrive G) (downhill G h))^[n] (start - left) + left := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp only [share, after, map_add, hl, add_zero, map_smul, LinearMap.neg_apply, smul_neg, sub_neg_eq_add]
      abel
  simp_rw [key]
  simpa using h0.add_const left

/-- What the ends of links at a node count for: `1` where a link leaves, and the square of its rate where it arrives. -/
def ends (n : N) : ℝ := ∑ l, ((if G.src l = n then 1 else 0) + if G.dst l = n then (G.rate l : ℝ) ^ 2 else 0)

/-- **The share can be read off the links**: one over one more than the most at any node, which is the share the ledger uses.
No node has to know more than its own links and that one bound. -/
theorem neighbours_share {most : ℝ} (h0 : 0 ≤ most) (hm : ∀ n, ends G n ≤ most) {start left : N → ℝ}
    (hl : downhill G left = 0) (hr : ∃ f, after G start f = left) :
    Tendsto (fun n => (share G (1 / (most + 1)))^[n] start) atTop (𝓝 left) := by
  refine neighbours_settle G (C := 2 * most + 1) (by positivity) (fun h => ?_) (by positivity) ?_ hl hr
  · have e : ∑ n, ends G n * h n ^ 2 = ∑ l, (h (G.src l) ^ 2 + (G.rate l : ℝ) ^ 2 * h (G.dst l) ^ 2) := by
      simp_rw [ends, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      simp [add_mul, sum_add_distrib, ite_mul]
    have e1 : downhill G h ⬝ᵥ downhill G h ≤ 2 * ∑ n, ends G n * h n ^ 2 := by
      rw [e, mul_sum]
      refine sum_le_sum fun l _ => ?_
      simp only [downhill, LinearMap.coe_mk, AddHom.coe_mk]
      nlinarith [sq_nonneg (h (G.src l) + G.rate l * h (G.dst l))]
    have e2 : ∑ n, ends G n * h n ^ 2 ≤ most * (h ⬝ᵥ h) := by
      rw [dotProduct, mul_sum]
      refine sum_le_sum fun n _ => ?_
      rw [← sq]
      exact mul_le_mul_of_nonneg_right (hm n) (sq_nonneg _)
    have e3 : 0 ≤ h ⬝ᵥ h := sum_nonneg fun i _ => mul_self_nonneg _
    linarith
  · rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
    linarith

end Distinctions.Debts
