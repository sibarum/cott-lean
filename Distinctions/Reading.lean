import Distinctions.Ports

/-!
# What a sign says about two answers

A distinction `S` that is not `±1` keeps one pair, `S u = u`, and turns another into minus itself, `S v = −v`. Its two answers are those two values. A table `K` gives a
number to a value at each of two ends (`at'`). **Assume one thing: where the number is `0`, the two values never occur together.** Then the signs need no reading of their own.

* `K` turns into minus itself, with `S` made at both ends, exactly when the same answer never occurs at both: the ends always disagree (`disagree_iff`).
* `K` stays as it is exactly when different answers never occur: the ends always agree (`agree_iff`).

**Only one table is certain for every distinction** (`only_one`): `p s − q r`, up to size, and it always disagrees. It is `0` exactly when the two values are the same (`same_iff`).
So the pair at the two ends of a port is not "the same value twice". It is the relation that rules out the same value, for every value at once. No table does that for different
values: the pair can disagree about everything, and cannot agree about everything.
-/

namespace Distinctions.Reading

open Matrix Distinctions.Ports

variable {F : Type*} [Field F]

/-- The number a table gives to the pair `u` at one end and `v` at the other. -/
def at' (K : Matrix (Fin 2) (Fin 2) F) (u v : Fin 2 → F) : F :=
  u 0 * (K 0 0 * v 0 + K 0 1 * v 1) + u 1 * (K 1 0 * v 0 + K 1 1 * v 1)

theorem at_ends (S K : Matrix (Fin 2) (Fin 2) F) (u v : Fin 2 → F) : at' (atEnds S S K) u v = at' K (S *ᵥ u) (S *ᵥ v) := by
  simp [at', atEnds, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

theorem at_neg_neg (K : Matrix (Fin 2) (Fin 2) F) (u v : Fin 2 → F) : at' K (-u) (-v) = at' K u v := by simp [at']; ring
theorem at_neg_right (K : Matrix (Fin 2) (Fin 2) F) (u v : Fin 2 → F) : at' K u (-v) = -at' K u v := by simp [at']; ring
theorem at_neg_left (K : Matrix (Fin 2) (Fin 2) F) (u v : Fin 2 → F) : at' K (-u) v = -at' K u v := by simp [at']; ring
theorem at_neg (K : Matrix (Fin 2) (Fin 2) F) (u v : Fin 2 → F) : at' (-K) u v = -at' K u v := by simp [at']; ring

/-- The two values a distinction keeps are different. -/
theorem apart {S : Matrix (Fin 2) (Fin 2) F} {u v : Fin 2 → F} (h2 : (2 : F) ≠ 0) (hu : S *ᵥ u = u) (hv : S *ᵥ v = -v) (u0 : u ≠ 0) (v0 : v ≠ 0) :
    u 0 * v 1 - u 1 * v 0 ≠ 0 := by
  intro h
  have e : ∃ z : F, v = z • u := by
    by_cases a : u 0 = 0
    · have b : u 1 ≠ 0 := by
        intro b; apply u0; ext i; fin_cases i <;> simp [a, b]
      refine ⟨v 1 / u 1, ?_⟩
      have c : v 0 = 0 := by rw [a, zero_mul, zero_sub, neg_eq_zero] at h; exact (mul_eq_zero.1 h).resolve_left b
      ext i; fin_cases i <;> simp [a, c, b]
    · refine ⟨v 0 / u 0, ?_⟩
      ext i; fin_cases i
      · simp [a]
      · simp; field_simp; linear_combination h
  obtain ⟨z, rfl⟩ := e
  rw [Matrix.mulVec_smul, hu] at hv
  apply v0
  have : (2 : F) • (z • u) = 0 := by rw [two_smul]; nth_rw 1 [hv]; simp
  exact (smul_eq_zero.1 this).resolve_left h2

/-- A table that gives `0` to every choice of two different values at each end is `0`. -/
theorem table_ext {K : Matrix (Fin 2) (Fin 2) F} {u v : Fin 2 → F} (d : u 0 * v 1 - u 1 * v 0 ≠ 0) (a : at' K u u = 0) (b : at' K u v = 0)
    (c : at' K v u = 0) (e : at' K v v = 0) : K = 0 := by
  unfold at' at a b c e
  have dd : (u 0 * v 1 - u 1 * v 0) ^ 2 ≠ 0 := pow_ne_zero 2 d
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.zero_apply] <;> apply mul_left_cancel₀ dd
  · linear_combination v 1 * v 1 * a - v 1 * u 1 * b - u 1 * v 1 * c + u 1 * u 1 * e
  · linear_combination -v 1 * v 0 * a + v 1 * u 0 * b + u 1 * v 0 * c - u 1 * u 0 * e
  · linear_combination -v 0 * v 1 * a + v 0 * u 1 * b + u 0 * v 1 * c - u 0 * u 1 * e
  · linear_combination v 0 * v 0 * a - v 0 * u 0 * b - u 0 * v 0 * c + u 0 * u 0 * e

theorem at_add (K L : Matrix (Fin 2) (Fin 2) F) (u v : Fin 2 → F) : at' (K + L) u v = at' K u v + at' L u v := by simp [at']; ring

variable {S K : Matrix (Fin 2) (Fin 2) F} {u v : Fin 2 → F}

/-- **A minus sign says exactly that the same answer never occurs at both ends.** -/
theorem disagree_iff (h2 : (2 : F) ≠ 0) (hu : S *ᵥ u = u) (hv : S *ᵥ v = -v) (u0 : u ≠ 0) (v0 : v ≠ 0) :
    atEnds S S K = -K ↔ at' K u u = 0 ∧ at' K v v = 0 := by
  constructor
  · intro h
    have a := at_ends S K u u
    have b := at_ends S K v v
    rw [h, at_neg, hu] at a
    rw [h, at_neg, hv, at_neg_neg] at b
    exact ⟨(mul_eq_zero.1 (show 2 * at' K u u = 0 by linear_combination -a)).resolve_left h2,
      (mul_eq_zero.1 (show 2 * at' K v v = 0 by linear_combination -b)).resolve_left h2⟩
  · rintro ⟨a, b⟩
    apply eq_neg_of_add_eq_zero_left
    apply table_ext (apart h2 hu hv u0 v0) <;> rw [at_add, at_ends] <;> simp only [hu, hv, at_neg_neg, at_neg_left, at_neg_right, a, b] <;> ring

/-- **A plus sign says exactly that different answers never occur.** -/
theorem agree_iff (h2 : (2 : F) ≠ 0) (hu : S *ᵥ u = u) (hv : S *ᵥ v = -v) (u0 : u ≠ 0) (v0 : v ≠ 0) :
    atEnds S S K = K ↔ at' K u v = 0 ∧ at' K v u = 0 := by
  constructor
  · intro h
    have a := at_ends S K u v
    have b := at_ends S K v u
    rw [h, hu, hv, at_neg_right] at a
    rw [h, hu, hv, at_neg_left] at b
    exact ⟨(mul_eq_zero.1 (show 2 * at' K u v = 0 by linear_combination a)).resolve_left h2,
      (mul_eq_zero.1 (show 2 * at' K v u = 0 by linear_combination b)).resolve_left h2⟩
  · rintro ⟨a, b⟩
    apply sub_eq_zero.1
    rw [sub_eq_add_neg]
    apply table_ext (apart h2 hu hv u0 v0) <;> rw [at_add, at_ends, at_neg] <;> simp only [hu, hv, at_neg_neg, at_neg_left, at_neg_right, a, b] <;> ring

/-- **The shared port's table is `0` exactly when the two values are the same**, `u₀/u₁ = v₀/v₁` without dividing. -/
theorem same_iff (u v : Fin 2 → F) : at' (equal F) u v = 0 ↔ u 0 * v 1 = u 1 * v 0 := by
  simp [at', equal]; constructor <;> intro h <;> linear_combination h

/-- **Only one table is certain for every distinction**, up to size, and it is the one that always disagrees. -/
theorem only_one (h2 : (2 : F) ≠ 0) (h : ∀ S : Matrix (Fin 2) (Fin 2) F, S * S = 1 → atEnds S S K = K ∨ atEnds S S K = -K) :
    ∃ z : F, K = z • equal F := by
  have two : ∀ x : F, x = -x → x = 0 := fun x hx =>
    (mul_eq_zero.1 (show 2 * x = 0 by linear_combination hx)).resolve_left h2
  have n := h !![1, 0; 0, -1] (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  have s := h !![1, 1; 0, -1] (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  have r := h !![1, 0; 1, -1] (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  have E : ∀ {A B : Matrix (Fin 2) (Fin 2) F}, A = B → ∀ i j, A i j = B i j := fun h i j => by rw [h]
  have diag : K 0 0 = 0 ∧ K 1 1 = 0 := by
    rcases n with n | n
    · have a := E n 0 1; have b := E n 1 0
      simp [atEnds, Matrix.mul_apply, Fin.sum_univ_two] at a b
      have a := two _ a.symm; have b := two _ b.symm
      constructor
      · rcases s with s | s <;> · have c := E s 0 1; simp [atEnds, Matrix.mul_apply, Fin.sum_univ_two, a, b] at c; exact c
      · rcases r with r | r <;> · have c := E r 0 1; simp [atEnds, Matrix.mul_apply, Fin.sum_univ_two, a, b] at c; exact c
    · have a := E n 0 0; have b := E n 1 1
      simp [atEnds, Matrix.mul_apply, Fin.sum_univ_two] at a b
      exact ⟨two _ a, two _ b⟩
  obtain ⟨d0, d1⟩ := diag
  have anti : K 0 1 + K 1 0 = 0 := by
    rcases s with s | s <;> · have c := E s 1 1; simp [atEnds, Matrix.mul_apply, Fin.sum_univ_two, d0, d1] at c; linear_combination -c
  refine ⟨K 0 1, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [equal, d0, d1]
  linear_combination anti

end Distinctions.Reading
