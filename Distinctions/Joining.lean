import Distinctions.Joint
import Distinctions.Reading
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Why tables are joined by multiplying and adding

A relation between ports is a table: a number that is linear in the pair `(p, q)` at each port. Only where it reads `0` is used here. That is what the
relation says: `x + y = z` holds where the table of `+` reads `0`. Two rules say when relations that meet hold together, and neither adds anything up.

* **One shared port: some value fits both** (`fits_iff`). `x` and `z` are related through a port exactly when some value `y` there meets both relations. The table
  that reads `0` exactly then is `A * equal * B`: multiply along each route through the middle port and add the routes.
* **A second shared port closes a loop: it returns after two rounds and not after one** (`loop_iff`). Go out by one relation and back by the other. The
  sum over both ports is `0` exactly when the loop returns after two rounds and not one, up to size, or goes nowhere.

**Where a table reads `0` settles the table**, up to one size for the whole, with any number of ports (`settled_by_zeros`). It is enough to look at plain values, one
at each port. So the added tables are the only ones that obey the two rules (`chain_forced`, `loop_forced`), and adding is not a further assumption.

**"Some value fits" is not enough for two shared ports** (`fit_is_blind`): it holds for two relations that exclude each other and for two that are the
same.

Assumed, not explained: that a relation is a table at all, linear in the pair at each port, which `+` and `×` are; and the rule for a loop.
-/

namespace Distinctions.Joining

open Matrix Distinctions.Ports Distinctions.Reading

variable {F : Type*} [Field F]

/-! ## One shared port -/

/-- A row and a column share a value exactly when their cross product is `0`. -/
theorem fits_pair (a b : Fin 2 → F) : (∃ y : Fin 2 → F, y ≠ 0 ∧ a 0 * y 0 + a 1 * y 1 = 0 ∧ y 0 * b 0 + y 1 * b 1 = 0) ↔ a 0 * b 1 - a 1 * b 0 = 0 := by
  constructor
  · rintro ⟨y, y0, h1, h2⟩
    by_contra h
    apply y0
    have e0 : (a 0 * b 1 - a 1 * b 0) * y 0 = 0 := by linear_combination b 1 * h1 - a 1 * h2
    have e1 : (a 0 * b 1 - a 1 * b 0) * y 1 = 0 := by linear_combination a 0 * h2 - b 0 * h1
    ext i; fin_cases i
    · exact (mul_eq_zero.1 e0).resolve_left h
    · exact (mul_eq_zero.1 e1).resolve_left h
  · intro h
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · exact ⟨![1, 0], fun e => one_ne_zero (congrFun e 0), by simp [ha], by simp [hb]⟩
      · refine ⟨![-b 1, b 0], fun e => hb ?_, by simp [ha], by simp; ring⟩
        have e0 := congrFun e 0
        have e1 := congrFun e 1
        simp at e0 e1
        ext i; fin_cases i <;> simp [e0, e1]
    · refine ⟨![-a 1, a 0], fun e => ha ?_, by simp; ring, by simp; linear_combination h⟩
      have e0 := congrFun e 0
      have e1 := congrFun e 1
      simp at e0 e1
      ext i; fin_cases i <;> simp [e0, e1]

/-- **Some value in the middle fits both relations exactly when the added table reads `0`.** -/
theorem fits_iff (A B : Matrix (Fin 2) (Fin 2) F) (x z : Fin 2 → F) :
    (∃ y : Fin 2 → F, y ≠ 0 ∧ at' A x y = 0 ∧ at' B y z = 0) ↔ at' (A * equal F * B) x z = 0 := by
  have := fits_pair ![x 0 * A 0 0 + x 1 * A 1 0, x 0 * A 0 1 + x 1 * A 1 1] ![B 0 0 * z 0 + B 0 1 * z 1, B 1 0 * z 0 + B 1 1 * z 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
  have e1 : ∀ y : Fin 2 → F, at' A x y = (x 0 * A 0 0 + x 1 * A 1 0) * y 0 + (x 0 * A 0 1 + x 1 * A 1 1) * y 1 := fun y => by simp only [at']; ring
  have e2 : ∀ y : Fin 2 → F, at' B y z = y 0 * (B 0 0 * z 0 + B 0 1 * z 1) + y 1 * (B 1 0 * z 0 + B 1 1 * z 1) := fun y => rfl
  have e3 : at' (A * equal F * B) x z = (x 0 * A 0 0 + x 1 * A 1 0) * (B 1 0 * z 0 + B 1 1 * z 1) - (x 0 * A 0 1 + x 1 * A 1 1) * (B 0 0 * z 0 + B 0 1 * z 1) := by
    simp [at', equal, Matrix.mul_apply, Fin.sum_univ_two]; ring
  simp only [e1, e2, e3]
  exact this

/-! ## Zeros settle a table -/

section
variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Two linear things on a pair that agree at each value up to some size agree up to one size. -/
theorem one_size {L L' : (Fin 2 → F) →ₗ[F] V} (h : ∀ x, ∃ k : F, k ≠ 0 ∧ L' x = k • L x) : ∃ k : F, k ≠ 0 ∧ L' = k • L := by
  have split : ∀ (M : (Fin 2 → F) →ₗ[F] V) (x : Fin 2 → F), M x = x 0 • M ![1, 0] + x 1 • M ![0, 1] := fun M x => by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext i; fin_cases i <;> simp
  obtain ⟨k, hk, a⟩ := h ![1, 0]
  obtain ⟨l, hl, b⟩ := h ![0, 1]
  have done : ∀ m : F, L' ![1, 0] = m • L ![1, 0] → L' ![0, 1] = m • L ![0, 1] → L' = m • L := fun m p q => by
    apply LinearMap.ext; intro x
    rw [LinearMap.smul_apply, split L', split L, p, q]; module
  by_cases z0 : L ![1, 0] = 0
  · exact ⟨l, hl, done l (by rw [a, z0, smul_zero, smul_zero]) b⟩
  by_cases z1 : L ![0, 1] = 0
  · exact ⟨k, hk, done k a (by rw [b, z1, smul_zero, smul_zero])⟩
  suffices e : k = l from ⟨k, hk, done k a (by rw [b, e])⟩
  by_contra ne
  by_cases dep : ∃ c : F, L ![0, 1] = c • L ![1, 0]
  · -- a value that reads `0` reads `0` in both
    obtain ⟨c, hc⟩ := dep
    have c0 : c ≠ 0 := by rintro rfl; exact z1 (by rw [hc, zero_smul])
    obtain ⟨m, _, e⟩ := h ![-c, 1]
    rw [split L', split L, a, b, hc] at e
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e
    have : (c * (l - k)) • L ![1, 0] = 0 := by
      have e' : -c • k • L ![1, 0] + (1 : F) • l • c • L ![1, 0] = 0 := by rw [e]; module
      rw [← e']; module
    exact (mul_ne_zero c0 (sub_ne_zero.2 (Ne.symm ne))) ((smul_eq_zero.1 this).resolve_right z0)
  · obtain ⟨m, _, e⟩ := h ![1, 1]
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

/-- **Plain values settle a table, with any number of ports**, up to one size for the whole. -/
theorem plain_settles : ∀ (n : ℕ) (T T' : MultilinearMap F (fun _ : Fin n => Fin 2 → F) V),
    (∀ x, ∃ k : F, k ≠ 0 ∧ T' x = k • T x) → ∃ k : F, k ≠ 0 ∧ T' = k • T := by
  intro n
  induction n with
  | zero =>
    intro T T' h
    obtain ⟨k, hk, e⟩ := h 0
    exact ⟨k, hk, MultilinearMap.ext fun x => by rw [Subsingleton.elim x 0, e]; rfl⟩
  | succ n ih =>
    intro T T' h
    have each : ∀ x : Fin 2 → F, ∃ k : F, k ≠ 0 ∧ T'.curryLeft x = k • T.curryLeft x := fun x => by
      refine ih (T.curryLeft x) (T'.curryLeft x) fun m => ?_
      rw [MultilinearMap.curryLeft_apply, MultilinearMap.curryLeft_apply]
      exact h (Fin.cons x m)
    obtain ⟨k, hk, e⟩ := one_size (L := T.curryLeft) (L' := T'.curryLeft) each
    refine ⟨k, hk, MultilinearMap.ext fun x => ?_⟩
    have e' : T'.curryLeft (x 0) (Fin.tail x) = k • T.curryLeft (x 0) (Fin.tail x) := by rw [e]; rfl
    rw [MultilinearMap.curryLeft_apply, MultilinearMap.curryLeft_apply, Fin.cons_self_tail] at e'
    exact e'
end

/-- **Where a table reads `0` settles the table**, up to one size, with any number of ports. -/
theorem settled_by_zeros {n : ℕ} {T T' : MultilinearMap F (fun _ : Fin n => Fin 2 → F) F} (h : ∀ x, T' x = 0 ↔ T x = 0) :
    ∃ k : F, k ≠ 0 ∧ T' = k • T := by
  refine plain_settles n T T' fun x => ?_
  by_cases z : T x = 0
  · exact ⟨1, one_ne_zero, by rw [z, (h x).2 z, smul_zero]⟩
  · exact ⟨T' x / T x, div_ne_zero (fun e => z ((h x).1 e)) z, by rw [smul_eq_mul, div_mul_cancel₀ _ z]⟩

/-- The same for a table between two ports. -/
theorem table_by_zeros {K K' : Matrix (Fin 2) (Fin 2) F} (h : ∀ x z, at' K' x z = 0 ↔ at' K x z = 0) : ∃ k : F, k ≠ 0 ∧ K' = k • K := by
  let lin : Matrix (Fin 2) (Fin 2) F → (Fin 2 → F) →ₗ[F] (Fin 2 → F) →ₗ[F] F := fun M =>
    LinearMap.mk₂ F (at' M) (by intros; simp [at']; ring) (by intros; simp [at']; ring) (by intros; simp [at']; ring) (by intros; simp [at']; ring)
  have ap : ∀ M x z, lin M x z = at' M x z := fun _ _ _ => rfl
  obtain ⟨k, hk, e⟩ := one_size (L := lin K) (L' := lin K') fun x => one_size fun z => by
    by_cases w : at' K x z = 0
    · exact ⟨1, one_ne_zero, by rw [ap, ap, w, (h x z).2 w, smul_zero]⟩
    · exact ⟨at' K' x z / at' K x z, div_ne_zero (fun e => w ((h x z).1 e)) w, by rw [ap, ap, smul_eq_mul, div_mul_cancel₀ _ w]⟩
  refine ⟨k, hk, ?_⟩
  have g : ∀ x z, at' K' x z = k * at' K x z := fun x z => by
    have := congrArg (fun M => M x z) e
    simpa [ap] using this
  ext i j
  have := g (Pi.single i 1) (Pi.single j 1)
  fin_cases i <;> fin_cases j <;> simpa [at'] using this

/-- **Adding is forced at one shared port.** A table that reads `0` exactly where some value in the middle fits is the added one, up to size. -/
theorem chain_forced {A B K : Matrix (Fin 2) (Fin 2) F}
    (h : ∀ x z, at' K x z = 0 ↔ ∃ y : Fin 2 → F, y ≠ 0 ∧ at' A x y = 0 ∧ at' B y z = 0) : ∃ k : F, k ≠ 0 ∧ K = k • (A * equal F * B) :=
  table_by_zeros fun x z => (h x z).trans (fits_iff A B x z)

/-! ## Two shared ports -/

/-- The step out by `A` and back by `B`. -/
def loop (A B : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 2) (Fin 2) F := A * equal F * Bᵀ * (equal F)ᵀ

/-- The loop returns after two rounds and not after one, up to size, or it goes nowhere. -/
def TwoRounds (S : Matrix (Fin 2) (Fin 2) F) : Prop := S = 0 ∨ (∀ z : F, S ≠ z • 1) ∧ ∃ z : F, S * S = z • 1

/-- Multiply along each route through both ports, and add the routes. -/
def added (A B : Matrix (Fin 2) (Fin 2) F) : F := ∑ m, ∑ n, ∑ m', ∑ n', A m n * equal F m m' * equal F n n' * B m' n'

theorem added_loop (A B : Matrix (Fin 2) (Fin 2) F) : added A B = (loop A B).trace := by
  simp [added, loop, equal, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem rounds_iff (h2 : (2 : F) ≠ 0) (S : Matrix (Fin 2) (Fin 2) F) : S.trace = 0 ↔ TwoRounds S := by
  by_cases h : ∃ z : F, S = z • 1
  · obtain ⟨z, rfl⟩ := h
    have t : (z • 1 : Matrix (Fin 2) (Fin 2) F).trace = 2 * z := by simp [Matrix.trace_fin_two]; ring
    rw [t]
    constructor
    · intro e; left; rw [(mul_eq_zero.1 e).resolve_left h2, zero_smul]
    · rintro (e | ⟨e, -⟩)
      · have := congrFun (congrFun e 0) 0
        simp at this; rw [this, mul_zero]
      · exact absurd rfl (e z)
  · push Not at h
    rw [Joint.returns_iff S h]
    refine ⟨fun e => Or.inr ⟨h, e⟩, ?_⟩
    rintro (e | e)
    · exact absurd (by rw [e, zero_smul]) (h 0)
    · exact e.2

/-- **With two shared ports, the added number is `0` exactly when the loop returns after two rounds and not one.** -/
theorem loop_iff (h2 : (2 : F) ≠ 0) (A B : Matrix (Fin 2) (Fin 2) F) : added A B = 0 ↔ TwoRounds (loop A B) := by
  rw [added_loop, rounds_iff h2]

/-- **Adding is forced when a loop closes.** Let the step round a loop depend on `n` other ports. A table on those ports that reads `0` exactly when the
loop returns after two rounds and not one is the added one, up to size. -/
theorem loop_forced (h2 : (2 : F) ≠ 0) {n : ℕ} (S : MultilinearMap F (fun _ : Fin n => Fin 2 → F) (Matrix (Fin 2) (Fin 2) F))
    (K : MultilinearMap F (fun _ : Fin n => Fin 2 → F) F) (h : ∀ x, K x = 0 ↔ TwoRounds (S x)) :
    ∃ k : F, k ≠ 0 ∧ ∀ x, K x = k * (S x 0 0 + S x 1 1) := by
  obtain ⟨k, hk, e⟩ := settled_by_zeros (T := (Matrix.traceLinearMap (Fin 2) F F).compMultilinearMap S) (T' := K) fun x => by
    rw [h x, ← rounds_iff h2]; rfl
  exact ⟨k, hk, fun x => by rw [e, ← Matrix.trace_fin_two]; rfl⟩

/-- **"Some value fits" cannot tell two shared ports apart**: in both cases some values fit both relations, but the same relation twice does not read `0`, and two that
exclude each other do. -/
theorem fit_is_blind : ∃ A B C : Matrix (Fin 2) (Fin 2) ℚ, added A B ≠ 0 ∧ added A C = 0 ∧
    (∃ x y : Fin 2 → ℚ, x ≠ 0 ∧ y ≠ 0 ∧ at' A x y = 0 ∧ at' B x y = 0) ∧ ∃ x y : Fin 2 → ℚ, x ≠ 0 ∧ y ≠ 0 ∧ at' A x y = 0 ∧ at' C x y = 0 := by
  have e : (![1, 0] : Fin 2 → ℚ) ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  refine ⟨equal ℚ, equal ℚ, !![0, 1; 1, 0], ?_, ?_, ⟨![1, 0], ![1, 0], e, e, ?_, ?_⟩, ⟨![1, 0], ![1, 0], e, e, ?_, ?_⟩⟩ <;>
    simp [added, equal, at', Fin.sum_univ_two]

end Distinctions.Joining
