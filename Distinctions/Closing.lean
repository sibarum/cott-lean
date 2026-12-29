import Distinctions.Joining

/-!
# Why a loop that returns after two rounds reads `0`

`Joining.lean` takes a rule for loops: a loop reads `0` when it returns after two rounds and not after one. Here it follows from one statement.

**What the values round a loop are called is not a fact** (`closing_forced`). Closing a loop leaves a table on the other ports. If two settings of those ports give
the same loop, up to renaming the values at a port on it (`Renamed`), the table reads the same for both.

* **Minus the loop is the same loop, renamed, exactly when the sum over its routes is `0`** (`minus_iff`), that is, when it returns after two rounds and not one, or goes
  nowhere (`minus_iff_rounds`). Such a loop has two answers, one kept and one turned into minus itself, and a renaming exchanges them.
* **A table changes sign when the pair at a port does**, and so does the step round the loop. So a loop that is the same as minus itself reads the same as minus what it reads: `0`.
* **That settles the table**: it is the added one, up to a size, which is `0` only if closing the loop leaves nothing (`closing_forced`). The added table does not
  depend on names (`trace_renamed`).

So the rule for loops, and with it adding over the second shared port, comes from tables being linear in the pair at each port and from names not being facts.
No sum over routes is assumed. There has to be at least one other port: a graph with no open port has no sign that could be changed.
-/

namespace Distinctions.Closing

open Matrix Distinctions.Joining

variable {F : Type*} [Field F]

/-- `S'` is the step `S` once the values at the port are renamed by `T`. -/
def Renamed (S S' : Matrix (Fin 2) (Fin 2) F) : Prop := ∃ T : Matrix (Fin 2) (Fin 2) F, T.det ≠ 0 ∧ S' * T = T * S

/-- The sum over the routes round a loop does not depend on names. -/
theorem trace_renamed {S S' : Matrix (Fin 2) (Fin 2) F} (h : Renamed S S') : S'.trace = S.trace := by
  obtain ⟨T, d, e⟩ := h
  have u : IsUnit T.det := isUnit_iff_ne_zero.2 d
  have : S' = T * S * T⁻¹ := by rw [← e, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ u, Matrix.mul_one]
  rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ u, Matrix.one_mul]

/-- **A loop is minus itself, renamed, exactly when the sum over its routes is `0`.** -/
theorem minus_iff (h2 : (2 : F) ≠ 0) (S : Matrix (Fin 2) (Fin 2) F) : Renamed S (-S) ↔ S.trace = 0 := by
  constructor
  · intro h
    have := trace_renamed h
    rw [Matrix.trace_neg] at this
    exact (mul_eq_zero.1 (show 2 * S.trace = 0 by linear_combination -this)).resolve_left h2
  · intro t
    rw [Matrix.trace_fin_two] at t
    have e : S 1 1 = -S 0 0 := by linear_combination t
    by_cases a : S 0 0 = 0
    · refine ⟨!![1, 0; 0, -1], by simp [Matrix.det_fin_two], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e, a]
    by_cases b : S 0 1 = 0
    · by_cases c : S 1 0 = 0
      · refine ⟨!![0, 1; 1, 0], by simp [Matrix.det_fin_two], ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e, b, c]
      · refine ⟨!![S 1 0, -2 * S 0 0; 0, -S 1 0], by simpa [Matrix.det_fin_two] using c, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e, b] <;> ring
    · refine ⟨!![S 0 1, 0; -2 * S 0 0, -S 0 1], by simpa [Matrix.det_fin_two] using b, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e] <;> ring

/-- The same, as the rule for loops. -/
theorem minus_iff_rounds (h2 : (2 : F) ≠ 0) (S : Matrix (Fin 2) (Fin 2) F) : Renamed S (-S) ↔ TwoRounds S := by
  rw [minus_iff h2, rounds_iff h2]

/-! ## One size, which may be `0` -/

section
variable {V : Type*} [AddCommGroup V] [Module F V]

theorem one_size {L L' : (Fin 2 → F) →ₗ[F] V} (h : ∀ x, ∃ k : F, L' x = k • L x) : ∃ k : F, L' = k • L := by
  have split : ∀ (M : (Fin 2 → F) →ₗ[F] V) (x : Fin 2 → F), M x = x 0 • M ![1, 0] + x 1 • M ![0, 1] := fun M x => by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext i; fin_cases i <;> simp
  obtain ⟨k, a⟩ := h ![1, 0]
  obtain ⟨l, b⟩ := h ![0, 1]
  have done : ∀ m : F, L' ![1, 0] = m • L ![1, 0] → L' ![0, 1] = m • L ![0, 1] → L' = m • L := fun m p q => by
    apply LinearMap.ext; intro x
    rw [LinearMap.smul_apply, split L', split L, p, q]; module
  by_cases z0 : L ![1, 0] = 0
  · exact ⟨l, done l (by rw [a, z0, smul_zero, smul_zero]) b⟩
  by_cases z1 : L ![0, 1] = 0
  · exact ⟨k, done k a (by rw [b, z1, smul_zero, smul_zero])⟩
  suffices e : k = l from ⟨k, done k a (by rw [b, e])⟩
  by_contra ne
  by_cases dep : ∃ c : F, L ![0, 1] = c • L ![1, 0]
  · obtain ⟨c, hc⟩ := dep
    have c0 : c ≠ 0 := by rintro rfl; exact z1 (by rw [hc, zero_smul])
    obtain ⟨m, e⟩ := h ![-c, 1]
    rw [split L', split L, a, b, hc] at e
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e
    have : (c * (l - k)) • L ![1, 0] = 0 := by
      have e' : -c • k • L ![1, 0] + (1 : F) • l • c • L ![1, 0] = 0 := by rw [e]; module
      rw [← e']; module
    exact (mul_ne_zero c0 (sub_ne_zero.2 (Ne.symm ne))) ((smul_eq_zero.1 this).resolve_right z0)
  · obtain ⟨m, e⟩ := h ![1, 1]
    rw [split L', split L, a, b] at e
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e
    have r : (l - m) • L ![0, 1] = (m - k) • L ![1, 0] := by
      have e' : (l - m) • L ![0, 1] - (m - k) • L ![1, 0] =
        ((1 : F) • k • L ![1, 0] + (1 : F) • l • L ![0, 1]) - m • ((1 : F) • L ![1, 0] + (1 : F) • L ![0, 1]) := by module
      rw [← sub_eq_zero, e', e, sub_self]
    by_cases lm : l - m = 0
    · rw [lm, zero_smul] at r
      have := (smul_eq_zero.1 r.symm).resolve_right z0
      exact ne (by linear_combination -this - lm)
    · exact dep ⟨(l - m)⁻¹ * (m - k), by rw [mul_smul, ← r, smul_smul, inv_mul_cancel₀ lm, one_smul]⟩

theorem plain_settles : ∀ (n : ℕ) (T T' : MultilinearMap F (fun _ : Fin n => Fin 2 → F) V), (∀ x, ∃ k : F, T' x = k • T x) → ∃ k : F, T' = k • T := by
  intro n
  induction n with
  | zero =>
    intro T T' h
    obtain ⟨k, e⟩ := h 0
    exact ⟨k, MultilinearMap.ext fun x => by rw [Subsingleton.elim x 0, e]; rfl⟩
  | succ n ih =>
    intro T T' h
    have each : ∀ x : Fin 2 → F, ∃ k : F, T'.curryLeft x = k • T.curryLeft x := fun x => by
      refine ih (T.curryLeft x) (T'.curryLeft x) fun m => ?_
      rw [MultilinearMap.curryLeft_apply, MultilinearMap.curryLeft_apply]
      exact h (Fin.cons x m)
    obtain ⟨k, e⟩ := one_size (L := T.curryLeft) (L' := T'.curryLeft) each
    refine ⟨k, MultilinearMap.ext fun x => ?_⟩
    have e' : T'.curryLeft (x 0) (Fin.tail x) = k • T.curryLeft (x 0) (Fin.tail x) := by rw [e]; rfl
    rw [MultilinearMap.curryLeft_apply, MultilinearMap.curryLeft_apply, Fin.cons_self_tail] at e'
    exact e'
end

/-! ## Closing a loop -/

section
variable {n : ℕ} (S : MultilinearMap F (fun _ : Fin (n + 1) => Fin 2 → F) (Matrix (Fin 2) (Fin 2) F))
  (K : MultilinearMap F (fun _ : Fin (n + 1) => Fin 2 → F) F)

/-- **A loop that is minus itself, renamed, reads `0`**, if names are not facts. -/
theorem reads_zero (h2 : (2 : F) ≠ 0) (h : ∀ x x', Renamed (S x) (S x') → K x = K x') (x : Fin (n + 1) → Fin 2 → F) (m : Renamed (S x) (-S x)) : K x = 0 := by
  -- turn the pair at one other port into minus itself
  have s : S (Function.update x 0 ((-1 : F) • x 0)) = -S x := by rw [MultilinearMap.map_update_smul, Function.update_eq_self, neg_one_smul]
  have k : K (Function.update x 0 ((-1 : F) • x 0)) = -K x := by rw [MultilinearMap.map_update_smul, Function.update_eq_self, neg_one_smul]
  have := h x _ (by rw [s]; exact m)
  rw [k] at this
  exact (mul_eq_zero.1 (show 2 * K x = 0 by linear_combination this)).resolve_left h2

/-- **Closing a loop adds over its routes, because names are not facts.** `S x` is the step round the loop when the other ports hold `x`, and `K` is the table that
closing it leaves. If loops that differ in names only read the same, `K` is the sum over the routes, up to one size. -/
theorem closing_forced (h2 : (2 : F) ≠ 0) (h : ∀ x x', Renamed (S x) (S x') → K x = K x') : ∃ k : F, ∀ x, K x = k * (S x).trace := by
  obtain ⟨k, e⟩ := plain_settles (n + 1) ((Matrix.traceLinearMap (Fin 2) F F).compMultilinearMap S) K fun x => by
    by_cases t : (S x).trace = 0
    · exact ⟨0, by rw [zero_smul]; exact reads_zero S K h2 h x ((minus_iff h2 _).2 t)⟩
    · exact ⟨K x / (S x).trace, by
        change K x = _ * (S x).trace
        rw [div_mul_cancel₀ _ t]⟩
  exact ⟨k, fun x => by rw [e]; rfl⟩

/-- So, unless closing the loop leaves nothing, it reads `0` exactly when the loop returns after two rounds and not one, or goes nowhere. -/
theorem loop_rule (h2 : (2 : F) ≠ 0) (h : ∀ x x', Renamed (S x) (S x') → K x = K x') (hK : K ≠ 0) (x : Fin (n + 1) → Fin 2 → F) : K x = 0 ↔ TwoRounds (S x) := by
  obtain ⟨k, e⟩ := closing_forced S K h2 h
  have k0 : k ≠ 0 := by rintro rfl; exact hK (MultilinearMap.ext fun x => by rw [e x, zero_mul]; rfl)
  rw [e x, ← rounds_iff h2, mul_eq_zero]
  exact or_iff_right k0
end

end Distinctions.Closing
