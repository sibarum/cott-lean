import AlgebraicPhysics.FermionWalk

/-!
# Baseline rung 1, a first interaction: the Thirring walk

The free walks so far are matchgate circuits, which a classical computer runs in polynomial time however magic their
gates are. The simplest interaction that leaves that class is the on-site one of the Thirring model,
`exp(iχ n₀ n₁)`: a phase when a site holds a particle in both modes. Bisio, D'Ariano, Perinotti and Tosini solve the
two-particle sector of this automaton exactly (arXiv:1711.03920, arXiv:1804.08508), which makes it a reference.

Over `ℤ[i]` the phase is deferred like the coin's scale: for `z = a + ib`, the gate `thirring z` is `z̄` on a site with
fewer than two particles and `z` on a full one, a scaled unitary of scale `|z|²` whose relative phase is
`z / z̄ = e^{iχ}`, `χ = 2·arg z`.

* `thirring_scale`: `T·T† = |z|²`.
* `thirring_comm_fock`: it commutes with every coin `fock C`, so on one site the order does not matter.
* `thirring_matchgate`: the matchgate identity fails by `z̄·(z − z̄)`, so the gate leaves the matchgate class
  exactly when `χ ≠ 0`.
* `thirring_not_clifford`: when `a·b ≠ 0` it takes `X ⊗ 1` to no multiple of a Pauli string, so it is magic unless
  `χ ∈ {0, π}`; at `χ = π` it is `CZ` up to a phase, Clifford but not a matchgate.

On the walk the meeting sits between the two half-shifts, as in Bisio et al.: one tick is the coin, mode 0's shift,
the meeting, mode 1's shift. Without the meeting the two shifts make `DiracWalk.step`.

* `tick2_free`: at `z = 1` the tick is `FermionWalk.step2`.
* `tick2_antisymm`: a two-fermion field stays one.
* `total2_tick2`: the two-particle total is multiplied by exactly `|z|²·(n² + m²)²` per tick.
* `tick2_translate`: the tick commutes with moving both particles together, so the total momentum is kept.
-/

open Matrix

namespace AlgebraicPhysics.ThirringWalk

open DiracWalk FermionWalk

/-! ## The gate on one site -/

/-- **The Thirring gate**: `z̄` unless both modes are occupied, `z` when they are. -/
def thirring (z : GaussianInt) : Matrix Two Two GaussianInt :=
  Matrix.diagonal fun p => if p = (1, 1) then z else star z

theorem thirring_apply (z : GaussianInt) (p q : Two) :
    thirring z p q = if p = q then (if p = (1, 1) then z else star z) else 0 := by
  by_cases h : p = q
  · subst h; simp [thirring]
  · simp [thirring, h]

/-- **A scaled unitary of scale `|z|²`.** -/
theorem thirring_scale (z : GaussianInt) : thirring z * (thirring z)ᴴ = (z.norm : GaussianInt) • 1 := by
  rw [thirring, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.smul_one_eq_diagonal]
  congr 1
  funext p
  simp only [Pi.star_apply]
  split_ifs <;> simp [Zsqrtd.norm_eq_mul_conj, mul_comm]

/-- **The meeting commutes with every coin on its site.** -/
theorem thirring_comm_fock (z : GaussianInt) (C : Matrix (Fin 2) (Fin 2) GaussianInt) :
    thirring z * fock C = fock C * thirring z := by
  refine Matrix.ext fun p q => ?_
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [thirring, fock, fockTable, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

/-- **The matchgate identity fails by `z̄·(z − z̄)`**: even block's determinant minus the odd block's. -/
theorem thirring_matchgate (z : GaussianInt) :
    (thirring z (0, 0) (0, 0) * thirring z (1, 1) (1, 1) - thirring z (0, 0) (1, 1) * thirring z (1, 1) (0, 0)) -
      (thirring z (1, 0) (1, 0) * thirring z (0, 1) (0, 1) - thirring z (1, 0) (0, 1) * thirring z (0, 1) (1, 0)) =
      star z * (z - star z) := by
  simp [thirring_apply]
  ring

/-- So, for `z ≠ 0`, **the gate is a matchgate only at `χ = 0`**, `z = z̄`. -/
theorem thirring_matchgate_iff (z : GaussianInt) (hz : z ≠ 0) :
    (thirring z (0, 0) (0, 0) * thirring z (1, 1) (1, 1) - thirring z (0, 0) (1, 1) * thirring z (1, 1) (0, 0) =
      thirring z (1, 0) (1, 0) * thirring z (0, 1) (0, 1) - thirring z (1, 0) (0, 1) * thirring z (0, 1) (1, 0)) ↔
      z = star z := by
  rw [← sub_eq_zero, thirring_matchgate, mul_eq_zero, sub_eq_zero]
  have : star z ≠ 0 := fun h => hz (by simpa using congrArg star h)
  simp [this]

/-- Every Pauli string vanishes at `(10, 00)` or at `(11, 01)`, or has the same entry there up to sign. -/
theorem pauli_pattern_X (a b : Fin 4) :
    pstr a b (1, 0) (0, 0) = 0 ∨ pstr a b (1, 1) (0, 1) = 0 ∨ pstr a b (1, 1) (0, 1) = pstr a b (1, 0) (0, 0) ∨
      pstr a b (1, 1) (0, 1) = -pstr a b (1, 0) (0, 0) := by
  fin_cases a <;> fin_cases b <;> decide

/-- The gate's image of `X ⊗ 1` at `(10, 00)` and at `(11, 01)`: `|z|²` and `z²`. -/
theorem thirring_conj_entries (z : GaussianInt) :
    (thirring z * pstr 1 0 * (thirring z)ᴴ) (1, 0) (0, 0) = z.norm ∧
      (thirring z * pstr 1 0 * (thirring z)ᴴ) (1, 1) (0, 1) = z * z := by
  constructor <;> refine Zsqrtd.ext ?_ ?_ <;>
    simp [thirring_apply, pstr, pauli, Particles.pauliX, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Zsqrtd.norm_def]
  all_goals ring

/-- **The meeting is magic unless `χ ∈ {0, π}`**: if `a·b ≠ 0`, it takes `X ⊗ 1` to no multiple of a Pauli
string. -/
theorem thirring_not_clifford (z : GaussianInt) (h : z.re * z.im ≠ 0) (c : GaussianInt) (a b : Fin 4) :
    thirring z * pstr 1 0 * (thirring z)ᴴ ≠ c • pstr a b := by
  intro hc
  obtain ⟨h1, h2⟩ := thirring_conj_entries z
  have e1 := congrFun (congrFun hc (1, 0)) (0, 0)
  have e2 := congrFun (congrFun hc (1, 1)) (0, 1)
  rw [h1, Matrix.smul_apply, smul_eq_mul] at e1
  rw [h2, Matrix.smul_apply, smul_eq_mul] at e2
  have hz : z ≠ 0 := by rintro rfl; simp at h
  have hn : (z.norm : GaussianInt) ≠ 0 := by
    rw [Ne, Int.cast_eq_zero, GaussianInt.norm_eq_zero]; exact hz
  rcases pauli_pattern_X a b with hp | hp | hp | hp
  · rw [hp, mul_zero] at e1; exact hn e1
  · rw [hp, mul_zero] at e2; exact mul_ne_zero hz hz e2
  · rw [hp, ← e1] at e2
    have := congrArg Zsqrtd.im e2
    simp at this
    apply h; linarith
  · rw [hp, mul_neg, ← e1] at e2
    have := congrArg Zsqrtd.im e2
    simp at this
    apply h; linarith

/-! ## Two fermions that meet -/

section Two

variable {N : ℕ}

/-- A two-fermion field. -/
abbrev Field2 (N : ℕ) := ZMod N → Fin 2 → ZMod N → Fin 2 → GaussianInt

/-- Both slots read from `x + d i`: a shift of each mode by its own amount. -/
def mv (d : Fin 2 → ZMod N) (Ψ : Field2 N) : Field2 N := fun x i y j => Ψ (x + d i) i (y + d j) j

/-- The coin at every site, in both slots. -/
def coin2 (a b : GaussianInt) (Ψ : Field2 N) : Field2 N :=
  fun x i y j => ∑ i', ∑ j', coin a b i i' * coin a b j j' * Ψ x i' y j'

/-- **The meeting**: `z` where the two particles share a site in different modes, `z̄` elsewhere. -/
def meet (z : GaussianInt) (Ψ : Field2 N) : Field2 N :=
  fun x i y j => (if x = y ∧ i ≠ j then z else star z) * Ψ x i y j

/-- Mode 0's half of the shift, and mode 1's. -/
def sh0 : Fin 2 → ZMod N := ![1, 0]
def sh1 : Fin 2 → ZMod N := ![0, -1]

/-- **One tick of the Thirring walk**: the coin, mode 0's shift, the meeting, mode 1's shift. -/
def tick2 (a b z : GaussianInt) (Ψ : Field2 N) : Field2 N := mv sh1 (meet z (mv sh0 (coin2 a b Ψ)))

theorem mv_mv (d e : Fin 2 → ZMod N) (Ψ : Field2 N) : mv d (mv e Ψ) = mv (d + e) Ψ := by
  funext x i y j
  simp only [mv, Pi.add_apply, add_assoc]

theorem sh1_add_sh0 : (sh1 + sh0 : Fin 2 → ZMod N) = sh := by
  funext i
  fin_cases i <;> simp [sh0, sh1, sh]

/-- The free tick is the coin, then the whole shift. -/
theorem step2_eq (a b : GaussianInt) (Ψ : Field2 N) : step2 a b Ψ = mv sh (coin2 a b Ψ) := by
  funext x i y j
  rw [step2_apply]
  rfl

/-- **Without the meeting it is the free walk of two fermions.** -/
theorem tick2_free (a b : GaussianInt) (Ψ : Field2 N) : tick2 a b 1 Ψ = step2 a b Ψ := by
  have : meet 1 (mv sh0 (coin2 a b Ψ)) = mv sh0 (coin2 a b Ψ) := by
    funext x i y j
    simp [meet]
  rw [tick2, this, mv_mv, sh1_add_sh0, step2_eq]

/-- **Antisymmetry is kept**: the meeting's condition is symmetric in the two particles. -/
theorem tick2_antisymm (a b z : GaussianInt) (Ψ : Field2 N) (hΨ : ∀ x i y j, Ψ x i y j = -Ψ y j x i)
    (x : ZMod N) (i : Fin 2) (y : ZMod N) (j : Fin 2) : tick2 a b z Ψ x i y j = -tick2 a b z Ψ y j x i := by
  have hc : ∀ x i y j, coin2 a b Ψ x i y j = -coin2 a b Ψ y j x i := by
    intro x i y j
    simp only [coin2]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [hΨ x i' y j']
    ring
  simp only [tick2, mv, meet]
  have hcond : (x + sh1 i = y + sh1 j ∧ i ≠ j) ↔
      (y + sh1 j = x + sh1 i ∧ j ≠ i) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, Ne.symm h2⟩
  rw [if_congr hcond rfl rfl, hc]
  ring

/-- **Translations of both particles together commute with the tick**: the total momentum is kept. -/
theorem tick2_translate (a b z : GaussianInt) (c : ZMod N) (Ψ : Field2 N) :
    tick2 a b z (fun x i y j => Ψ (x + c) i (y + c) j) = fun x i y j => tick2 a b z Ψ (x + c) i (y + c) j := by
  funext x i y j
  simp only [tick2, mv, meet, coin2]
  have : (x + sh1 i = y + sh1 j ∧ i ≠ j) ↔ (x + c + sh1 i = y + c + sh1 j ∧ i ≠ j) := by
    rw [add_right_comm x, add_right_comm y, add_left_inj]
  rw [if_congr this rfl rfl]
  congr 1
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [add_right_comm (x + sh1 i), add_right_comm (y + sh1 j), add_right_comm x c, add_right_comm y c]

end Two

/-! ## The two-particle sector's scale -/

/-- Re-indexing each mode by its own shift leaves a sum unchanged. -/
theorem sum_shift {N : ℕ} [NeZero N] (d : Fin 2 → ZMod N) (g : ZMod N → Fin 2 → ℤ) :
    ∑ x, ∑ i, g (x + d i) i = ∑ x, ∑ i, g x i := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x i => g x i)]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp (Equiv.addRight (d i)) (fun x => g x i)

theorem total2_mv {N : ℕ} [NeZero N] (d : Fin 2 → ZMod N) (Ψ : Field2 N) : total2 (mv d Ψ) = total2 Ψ := by
  simp only [total2, total_eq, mv]
  have : ∀ x i, ∑ y, ∑ j, (Ψ (x + d i) i (y + d j) j).norm = ∑ y, ∑ j, (Ψ (x + d i) i y j).norm :=
    fun x i => sum_shift d (fun y j => (Ψ (x + d i) i y j).norm)
  simp only [this]
  exact sum_shift d (fun x i => ∑ y, ∑ j, (Ψ x i y j).norm)

theorem total2_meet {N : ℕ} [NeZero N] (z : GaussianInt) (Ψ : Field2 N) :
    total2 (meet z Ψ) = z.norm * total2 Ψ := by
  simp only [total2, total_eq, meet, Finset.mul_sum, Zsqrtd.norm_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [Zsqrtd.norm_conj]

theorem total2_coin2 {N : ℕ} [NeZero N] (n m : ℤ) (Ψ : Field2 N) :
    total2 (coin2 (n : GaussianInt) ⟨0, m⟩ Ψ) = (n ^ 2 + m ^ 2) ^ 2 * total2 Ψ := by
  rw [← total2_mv sh, ← step2_eq, total2_step2]

/-- **One tick multiplies the two-particle total by `|z|²·(n² + m²)²`**, exactly. -/
theorem total2_tick2 {N : ℕ} [NeZero N] (n m : ℤ) (z : GaussianInt) (Ψ : Field2 N) :
    total2 (tick2 (n : GaussianInt) ⟨0, m⟩ z Ψ) = z.norm * (n ^ 2 + m ^ 2) ^ 2 * total2 Ψ := by
  rw [tick2, total2_mv, total2_meet, total2_mv, total2_coin2, mul_assoc]

end AlgebraicPhysics.ThirringWalk
