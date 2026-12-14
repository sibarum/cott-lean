import AlgebraicPhysics.Current
import AlgebraicPhysics.Doublers
import AlgebraicPhysics.Index4D

/-!
# Conservation of energy and momentum

So far energy and momentum have appeared only as kinematics: the mass shell, the change of frame, the
integer momentum `(5, 0, 0, 4)` of mass 3. Here they are conserved, in two exact forms.

## A conservation law holds in every frame

A 4-momentum is an event (`Spacetime.lean`), the Hermitian matrix `H(p)`, and a frame change acts as
`H ↦ A·H·A†`. Both steps are additive, so a balance of 4-momenta in one frame is a balance in every frame.

* `ev`, `ev_sum`, `ev_injective`: the event of a 4-momentum is additive and determines it, so a sum of
  4-momenta is the sum of their events, and a balance of momenta is a balance of events.
* `frame_sum`, `balance_every_frame`: `A·(Σ Hᵢ)·A† = Σ A·Hᵢ·A†`, so **if the incoming events sum to the
  outgoing ones, they do after any frame change**.
* `conserved_every_frame`: **conservation of 4-momentum holds in every frame.** If `Σ pᵢ = Σ p'ⱼ` and `A`
  carries each `pᵢ` to `qᵢ` and each `p'ⱼ` to `q'ⱼ`, then `Σ qᵢ = Σ q'ⱼ`.
* `invariant_mass`: the invariant mass `s = det H(Σ p)` of the total is `p·p` (`det_event`) and changes only by
  the scale, `s(q) = |det A|²·s(p)`.
* `decay_rest`, `decay_boosted`, `decay_masses`: **a decay in integers.** A particle of mass 10 at rest,
  `(10, 0, 0, 0)`, splits into two of mass 3, `(5, 0, 0, ±4)`. The boost `2 + j` of `Covariance.lean` gives,
  from the balance alone, `(50, 0, 0, 40) = (41, 0, 0, 40) + (9, 0, 0, 0)`: in the new frame one product is at
  rest. The masses become `30, 9, 9`, three times the old ones, the scale `det = 3` of the boost.

## Lattice momentum from translation symmetry (discrete Noether)

On the torus of `Index4D.lean` translation by `e_ν` is `T_ν ψ(x) = ψ(x + e_ν)` (`trans`).

* `up_up`, `dn_up_comm`: steps in different directions commute on the torus.
* `Hop_trans`: **the Wilson–Dirac operator `H = γ⁵D_W` commutes with every translation along which the links
  are invariant**, `H T_ν = T_ν H`. Constant links, the free field `U = 1` among them, are invariant along every
  direction (`Hop_trans_const`).
* `momentum_kept`: **the lattice momentum is conserved.** If `T_ν ψ = c·ψ`, then `T_ν (Hψ) = c·Hψ`: `H` keeps every
  eigenspace of the translation, so a field of lattice momentum `c` stays one. Dually (`eigen_trans`), translation
  keeps every eigenspace of `H`.
* `wave_trans`, `wave_kept`: the alternating wave `(−1)^(x₁)·u` of `Doublers.lean`, on a torus of even length in
  direction 1, has momentum `π` along `e₁` (`T₁ψ = −ψ`) and `0` along the others (`T_νψ = ψ`), and `H` applied to it,
  on constant links, has the same four momenta.

The ring is any commutative ring with a conjugation, as in `Index4D.lean`; `ℤ[ζ₁₂]` and `ℂ` are both cases.

## The continuity equation in momentum space

* `dinner_slash`: `γ⁰p̸` is self-adjoint for `φ†ψ` (`Current.lean`'s `dinner`), `φ†γ⁰(p̸ψ) = (p̸φ)†γ⁰ψ`.
* `continuity`: **for two solutions of the same mass, `p̸′φ = mφ` and `p̸ψ = mψ`, the transition current is
  orthogonal to `p − p′`**: `φ̄ (p − p′)̸ ψ = 0`. The cross term of the current of `φ e^{−ip′x} + ψ e^{−ipx}` varies
  as `e^{i(p′ − p)x}`, so its divergence is `i` times this: `∂·J = 0` on solutions of the free Dirac equation. The
  current of a single wave is constant.

Not here: a time evolution and the energy it conserves; the continuity equation on the lattice.
-/

open Matrix

namespace AlgebraicPhysics.Conservation

open Motion Spinor TwoAxes Spacetime Dirac Clifford Covariance

/-! ## 4-momenta as events -/

/-- The event of a 4-momentum `p = (E, p₁, p₂, p₃)`. -/
def ev (p : Fin 4 → ℤ) : M2 := event (p 0) (p 1) (p 2) (p 3)

theorem ev_zero : ev 0 = 0 := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [ev, event]

theorem ev_add (p q : Fin 4 → ℤ) : ev (p + q) = ev p + ev q := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [ev, event] <;> ring

/-- The event map as an additive map. -/
def evHom : (Fin 4 → ℤ) →+ M2 where
  toFun := ev
  map_zero' := ev_zero
  map_add' := ev_add

/-- The event of a sum of 4-momenta is the sum of their events. -/
theorem ev_sum {ι : Type*} (s : Finset ι) (p : ι → Fin 4 → ℤ) : ev (∑ i ∈ s, p i) = ∑ i ∈ s, ev (p i) :=
  map_sum evHom p s

/-- The event determines the 4-momentum. -/
theorem ev_injective : Function.Injective ev := by
  intro p q h
  have h00 := congrArg (fun M : M2 => (M 0 0).re) h
  have h11 := congrArg (fun M : M2 => (M 1 1).re) h
  have h10r := congrArg (fun M : M2 => (M 1 0).re) h
  have h10i := congrArg (fun M : M2 => (M 1 0).im) h
  simp [ev, event, gi] at h00 h11 h10r h10i
  funext μ
  fin_cases μ <;> simp <;> omega

/-! ## Conservation in every frame -/

/-- A frame change is additive: `A·(Σ Hᵢ)·A† = Σ A·Hᵢ·A†`. -/
theorem frame_sum {ι : Type*} (s : Finset ι) (A : M2) (H : ι → M2) :
    A * (∑ i ∈ s, H i) * Aᴴ = ∑ i ∈ s, A * H i * Aᴴ := by
  rw [Matrix.mul_sum, Matrix.sum_mul]

/-- **A balance of events holds in every frame.** -/
theorem balance_every_frame {ι κ : Type*} [Fintype ι] [Fintype κ] (A : M2) (H : ι → M2) (H' : κ → M2)
    (h : ∑ i, H i = ∑ j, H' j) : ∑ i, A * H i * Aᴴ = ∑ j, A * H' j * Aᴴ := by
  rw [← frame_sum, ← frame_sum, h]

/-- **Conservation of 4-momentum holds in every frame.** If the incoming momenta `pᵢ` sum to the outgoing
`p'ⱼ`, and `A` carries each `pᵢ` to `qᵢ` and each `p'ⱼ` to `q'ⱼ`, then the `qᵢ` sum to the `q'ⱼ`. -/
theorem conserved_every_frame {ι κ : Type*} [Fintype ι] [Fintype κ] (A : M2)
    (p q : ι → Fin 4 → ℤ) (p' q' : κ → Fin 4 → ℤ)
    (hq : ∀ i, A * ev (p i) * Aᴴ = ev (q i)) (hq' : ∀ j, A * ev (p' j) * Aᴴ = ev (q' j))
    (h : ∑ i, p i = ∑ j, p' j) : ∑ i, q i = ∑ j, q' j := by
  apply ev_injective
  rw [ev_sum, ev_sum]
  simp only [← hq, ← hq']
  apply balance_every_frame
  rw [← ev_sum, ← ev_sum, h]

/-- The invariant mass of a 4-momentum is the determinant of its event, `p·p`. -/
theorem det_ev (p : Fin 4 → ℤ) : (ev p).det = ((Clifford.msq p : ℤ) : GaussianInt) := by
  rw [ev, det_event, Clifford.msq]

/-- **The invariant mass of the total changes only by the scale**: `s(q) = |det A|²·s(p)`. -/
theorem invariant_mass {ι : Type*} [Fintype ι] (A : M2) (p q : ι → Fin 4 → ℤ)
    (hq : ∀ i, A * ev (p i) * Aᴴ = ev (q i)) :
    ((Clifford.msq (∑ i, q i) : ℤ) : GaussianInt) =
      star A.det * A.det * ((Clifford.msq (∑ i, p i) : ℤ) : GaussianInt) := by
  rw [← det_ev, ← det_ev, ev_sum, ev_sum]
  simp only [← hq]
  rw [← frame_sum, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  ring

/-! ## A decay in integers -/

/-- The particle of mass 10 at rest. -/
def parent : Fin 1 → Fin 4 → ℤ := ![![10, 0, 0, 0]]

/-- Its two products, of mass 3, momentum `±4` along `Z`. -/
def products : Fin 2 → Fin 4 → ℤ := ![![5, 0, 0, 4], ![5, 0, 0, -4]]

theorem decay_rest : ∑ i, parent i = ∑ j, products j := by decide

theorem decay_rest_masses :
    Clifford.msq (parent 0) = 10 ^ 2 ∧ Clifford.msq (products 0) = 3 ^ 2 ∧ Clifford.msq (products 1) = 3 ^ 2 := by
  decide

theorem boostZ_ev (p : Fin 4 → ℤ) :
    boostZ * ev p * boostZᴴ = ev ![5 * p 0 + 4 * p 3, 3 * p 1, 3 * p 2, 4 * p 0 + 5 * p 3] := by
  rw [ev, ev, boostZ_event]; simp

/-- **The decay seen from the frame boosted by `2 + j`**, from the balance at rest alone:
`(50, 0, 0, 40) = (41, 0, 0, 40) + (9, 0, 0, 0)`. One product is at rest in the new frame. -/
theorem decay_boosted :
    ∑ i, (![![50, 0, 0, 40]] : Fin 1 → Fin 4 → ℤ) i =
      ∑ j, (![![41, 0, 0, 40], ![9, 0, 0, 0]] : Fin 2 → Fin 4 → ℤ) j := by
  refine conserved_every_frame boostZ parent _ products _ (fun i => ?_) (fun j => ?_) decay_rest
  · fin_cases i; rw [boostZ_ev]; congr 1
  · fin_cases j <;> (rw [boostZ_ev]; congr 1)

/-- In the boosted frame the masses are `30, 9, 9`: three times `10, 3, 3`, the scale of the boost. -/
theorem decay_masses :
    Clifford.msq ![50, 0, 0, 40] = (3 * 10) ^ 2 ∧ Clifford.msq ![41, 0, 0, 40] = (3 * 3) ^ 2 ∧
      Clifford.msq ![9, 0, 0, 0] = (3 * 3) ^ 2 := by
  decide

/-! ## Lattice momentum from translation symmetry -/

section Lattice

open Index4D Doublers

variable {L1 L2 L3 L4 : ℕ} [NeZero L1] [NeZero L2] [NeZero L3] [NeZero L4]

/-- Steps forward in two directions commute on the torus. -/
theorem up_up (μ ν : Fin 4) (x : Site L1 L2 L3 L4) : up μ (up ν x) = up ν (up μ x) := by
  unfold up; fin_cases μ <;> fin_cases ν <;> simp

/-- A step back and a step forward commute on the torus. -/
theorem dn_up_comm (μ ν : Fin 4) (x : Site L1 L2 L3 L4) : dn μ (up ν x) = up ν (dn μ x) := by
  unfold up dn; fin_cases μ <;> fin_cases ν <;> simp

variable {R : Type*} [CommRing R] [Star R]

/-- Translation by `e_ν`: `T_ν ψ(x) = ψ(x + e_ν)`. -/
def trans (ν : Fin 4) (ψ : Idx L1 L2 L3 L4 → R) : Idx L1 L2 L3 L4 → R := fun k => ψ (up ν k.1, k.2)

theorem hop_trans (iR : R) (U : Fin 4 → Site L1 L2 L3 L4 → R) (ν : Fin 4)
    (hU : ∀ μ x, U μ (up ν x) = U μ x) (ψ : Idx L1 L2 L3 L4 → R) (μ : Fin 4) (x : Site L1 L2 L3 L4)
    (a : Fin 4) : hop iR U (trans ν ψ) μ x a = hop iR U ψ μ (up ν x) a := by
  simp only [hop, trans]
  rw [up_up μ ν x, dn_up_comm μ ν x, hU μ x, hU μ (dn μ x)]

/-- **`H` commutes with every translation along which the links are invariant.** -/
theorem Hop_trans (iR : R) (U : Fin 4 → Site L1 L2 L3 L4 → R) (ν : Fin 4)
    (hU : ∀ μ x, U μ (up ν x) = U μ x) (ψ : Idx L1 L2 L3 L4 → R) :
    Hop iR U (trans ν ψ) = trans ν (Hop iR U ψ) := by
  funext k
  obtain ⟨x, a⟩ := k
  simp only [Hop, hop_trans iR U ν hU]
  rfl

/-- Constant links, the free field among them, are invariant along every direction. -/
theorem Hop_trans_const (iR : R) (u : Fin 4 → R) (ν : Fin 4) (ψ : Idx L1 L2 L3 L4 → R) :
    Hop iR (fun μ _ => u μ) (trans ν ψ) = trans ν (Hop iR (fun μ _ => u μ) ψ) :=
  Hop_trans iR _ ν (fun _ _ => rfl) ψ

theorem hop_smul (iR : R) (U : Fin 4 → Site L1 L2 L3 L4 → R) (c : R) (ψ : Idx L1 L2 L3 L4 → R) (μ : Fin 4)
    (x : Site L1 L2 L3 L4) (a : Fin 4) : hop iR U (fun k => c * ψ k) μ x a = c * hop iR U ψ μ x a := by
  simp only [hop, gam_smul]; ring

/-- `H` is linear. -/
theorem Hop_smul (iR : R) (U : Fin 4 → Site L1 L2 L3 L4 → R) (c : R) (ψ : Idx L1 L2 L3 L4 → R) :
    Hop iR U (fun k => c * ψ k) = fun k => c * Hop iR U ψ k := by
  funext k
  simp only [Hop, hop_smul]; ring

/-- **The lattice momentum is conserved**: if `T_ν ψ = c·ψ`, then `T_ν (Hψ) = c·Hψ`. -/
theorem momentum_kept (iR : R) (U : Fin 4 → Site L1 L2 L3 L4 → R) (ν : Fin 4)
    (hU : ∀ μ x, U μ (up ν x) = U μ x) (c : R) (ψ : Idx L1 L2 L3 L4 → R)
    (hψ : trans ν ψ = fun k => c * ψ k) : trans ν (Hop iR U ψ) = fun k => c * Hop iR U ψ k := by
  rw [← Hop_trans iR U ν hU, hψ, Hop_smul]

/-- Dually, translation keeps every eigenspace of `H`: if `Hψ = λψ`, then `H(T_ν ψ) = λ·T_ν ψ`. -/
theorem eigen_trans (iR : R) (U : Fin 4 → Site L1 L2 L3 L4 → R) (ν : Fin 4)
    (hU : ∀ μ x, U μ (up ν x) = U μ x) (l : R) (ψ : Idx L1 L2 L3 L4 → R)
    (hψ : Hop iR U ψ = fun k => l * ψ k) : Hop iR U (trans ν ψ) = fun k => l * trans ν ψ k := by
  rw [Hop_trans iR U ν hU, hψ]; rfl

/-! ### The alternating wave -/

/-- The alternating wave `(−1)^(x₁)·u` along direction 1 (index `0`). -/
def wave (u : Fin 4 → R) : Idx L1 L2 L3 L4 → R := fun k => (alt (k.1.1.val : ℤ) : R) * u k.2

theorem alt_succ_mod (L : ℕ) (hL : 2 ∣ L) (v : ℕ) : alt (((v + 1) % L : ℕ) : ℤ) = -alt (v : ℤ) := by
  have hL' : (2 : ℤ) ∣ (L : ℤ) := by exact_mod_cast hL
  have h : (((v + 1) % L : ℕ) : ℤ) % 2 = ((v : ℤ) + 1) % 2 := by
    push_cast; exact Int.emod_emod_of_dvd _ hL'
  simp only [alt, h]
  split_ifs <;> omega

omit [Star R] in
/-- **The alternating wave has momentum `π` along `e₁` and `0` along the others.** -/
theorem wave_trans (hL : 2 ∣ L1) (u : Fin 4 → R) (ν : Fin 4) :
    trans ν (wave (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4) u) =
      fun k => (if ν = 0 then -1 else 1) * wave u k := by
  funext k
  obtain ⟨⟨x1, x2, x3, x4⟩, a⟩ := k
  fin_cases ν
  · have h2 : 2 ≤ L1 := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L1)) hL
    have h1 : ((x1 + 1 : Fin L1) : ℕ) = (x1.val + 1) % L1 := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L1)]
    simp only [trans, wave, up, Fin.zero_eta, ↓reduceIte]
    rw [h1, alt_succ_mod L1 hL]
    push_cast; ring
  all_goals simp [trans, wave, up]

/-- **`H` keeps the four momenta of the alternating wave** on constant links: `π` along `e₁`, `0` along the
others. -/
theorem wave_kept (hL : 2 ∣ L1) (iR : R) (c : Fin 4 → R) (u : Fin 4 → R) (ν : Fin 4) :
    trans ν (Hop iR (fun μ _ => c μ) (wave (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4) u)) =
      fun k => (if ν = 0 then -1 else 1) * Hop iR (fun μ _ => c μ) (wave u) k :=
  momentum_kept iR _ ν (fun _ _ => rfl) _ _ (wave_trans hL u ν)

end Lattice

/-! ## The continuity equation in momentum space -/

open Current Doublers in
/-- `γ⁰p̸` is self-adjoint for `φ†ψ`: `φ†γ⁰(p̸ψ) = (p̸φ)†γ⁰ψ`. -/
theorem dinner_slash (q : Fin 4 → ℤ) (φ ψ : DSpinor) :
    dinner φ (gamma 0 (slash q ψ)) = dinner (slash q φ) (gamma 0 ψ) := by
  simp only [dinner, gamma, slash, gammaM_left, gammaM_right]
  simp [slashM, Γ, conjM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul', star_neg,
    star_gi]
  ring

open Current in
theorem dinner_slash_sub (p p' : Fin 4 → ℤ) (φ ψ : DSpinor) :
    dinner φ (gamma 0 (slash (p - p') ψ)) =
      dinner φ (gamma 0 (slash p ψ)) - dinner φ (gamma 0 (slash p' ψ)) := by
  simp only [dinner, gamma, slash, gammaM_left, gammaM_right]
  simp [slashM, Γ, conjM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul', star_neg,
    star_gi]
  ring

open Current in
theorem dinner_zsmul_right (m : ℤ) (φ χ : DSpinor) : dinner φ (zsmul m χ) = m * dinner φ χ := by
  simp only [dinner, left_zsmul, right_zsmul, dotProduct_smul, smul_eq_mul]; ring

open Current in
theorem dinner_zsmul_left (m : ℤ) (φ χ : DSpinor) : dinner (zsmul m φ) χ = m * dinner φ χ := by
  simp only [dinner, left_zsmul, right_zsmul, star_smul, star_intCast, smul_dotProduct, smul_eq_mul]
  ring

open Current Doublers in
/-- **The continuity equation in momentum space.** For two solutions of the Dirac equation with the same
mass, `p̸′φ = mφ` and `p̸ψ = mψ`, the transition current `φ̄γ^μψ` is orthogonal to `p − p′`:
`φ̄ (p − p′)̸ ψ = 0`. The cross term of the current of the superposition `φ e^{−ip′x} + ψ e^{−ipx}` varies as
`e^{i(p′ − p)x}`, so its divergence is this contraction times `i`: `∂·J = 0`. For one wave, `p = p′`, the current
is constant. -/
theorem continuity (p p' : Fin 4 → ℤ) (m : ℤ) (φ ψ : DSpinor) (hφ : slash p' φ = zsmul m φ)
    (hψ : slash p ψ = zsmul m ψ) : dinner φ (gamma 0 (slash (p - p') ψ)) = 0 := by
  rw [dinner_slash_sub, dinner_slash p' φ ψ, hφ, hψ, gamma_zsmul, dinner_zsmul_right, dinner_zsmul_left,
    sub_self]

end AlgebraicPhysics.Conservation
