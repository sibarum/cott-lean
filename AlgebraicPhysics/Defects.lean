import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# When a defect counts as a particle

Turns sit on links, and only loops count. A **defect** is a loop that does not close. The gravity and scale note asks
three things of a defect before it may be called a particle: moving it leaves no trace except on loops round another
defect; taking one kind round the other gives `-1`, without that being put in; and it has a cost.

* **The first forces the second.** A turn that moves no place, on pairs, is `1` or `-1` (`unseen_pair`). So a defect
  that leaves no trace in the places, and is there at all, gives `-1` to a pair carried round it (`carried_round`).
  On triples it is a cube root of one (`unseen_root`).
* **No trace.** Changing links by unseen turns changes a loop only by the unseen turns along it (`carry_unseen`), and
  round a rectangle that is the product of the defects inside (`around_eq_inside`).
* **Lines, not points.** In three directions the squares of a cube cancel (`cube_closed`), so a defect goes on through
  every cube it enters (`no_end`). Lines on triples can meet in threes (`three_lines_meet`); on pairs they cannot
  (`no_three_on_pairs`).
* **What can stand alone.** `k` ends and `m` opposite ends are unchanged by an unseen turn exactly when `k - m` is a
  multiple of the number of entries (`stands_alone`): on triples, three ends, or an end and its opposite.
* **The cost is not there for smooth turns.** Spread over `n` squares, a half turn costs at most `π²/(2n)`
  (`spread_cost`), so less than any amount (`no_least_cost`). If the turns are of finitely many sizes there is a least
  cost (`least_cost`).

All of this is known in physics (center vortices, `N`-ality). Assumed: the determinant is `1`, a square costs one minus
the cosine of its turn, and the group is the full one for pairs or triples.
-/

namespace AlgebraicPhysics.Defects

open Matrix Finset

/-! ## Turns that move no place -/

section Unseen

variable {K : Type*} [Field K] {n : ℕ}

/-- A turn is unseen if every list of entries comes back as a multiple of itself, so that every ratio stays. -/
def Unseen (M : Matrix (Fin n) (Fin n) K) : Prop := ∀ v, ∃ c : K, M *ᵥ v = c • v

/-- An unseen turn multiplies everything by one and the same number. -/
theorem unseen_scalar [NeZero n] {M : Matrix (Fin n) (Fin n) K} (h : Unseen M) :
    ∃ z : K, M = z • (1 : Matrix (Fin n) (Fin n) K) := by
  have off : ∀ i j, i ≠ j → M i j = 0 := by
    intro i j hij
    obtain ⟨c, hc⟩ := h (Pi.single j 1)
    have := congrFun hc i
    simpa [hij] using this
  have same : ∀ i j, M i i = M j j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    obtain ⟨c, hc⟩ := h (Pi.single i 1 + Pi.single j 1)
    have hi : M i i = c := by simpa [mulVec_add, hij, off i j hij] using congrFun hc i
    have hj : M j j = c := by simpa [mulVec_add, Ne.symm hij, off j i (Ne.symm hij)] using congrFun hc j
    rw [hi, hj]
  refine ⟨M 0 0, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij; simp [same i 0]
  · simp [hij, off i j hij]

/-- With determinant `1`, that number is an `n`-th root of one. -/
theorem unseen_root [NeZero n] {M : Matrix (Fin n) (Fin n) K} (h : Unseen M) (hd : M.det = 1) :
    ∃ z : K, z ^ n = 1 ∧ M = z • (1 : Matrix (Fin n) (Fin n) K) := by
  obtain ⟨z, rfl⟩ := unseen_scalar h
  exact ⟨z, by simpa [det_smul] using hd, rfl⟩

/-- **On pairs, a turn that moves no place is `1` or `-1`.** -/
theorem unseen_pair {M : Matrix (Fin 2) (Fin 2) K} (h : Unseen M) (hd : M.det = 1) : M = 1 ∨ M = -1 := by
  obtain ⟨z, hz, rfl⟩ := unseen_root h hd
  have hz' : z * z = 1 := by rw [← sq]; exact hz
  rcases mul_self_eq_one_iff.mp hz' with rfl | rfl <;> simp

/-- **The first condition forces the second.** If the turn round a loop moves no place and is not nothing, a pair
carried round comes back as minus itself. -/
theorem carried_round {M : Matrix (Fin 2) (Fin 2) K} (h : Unseen M) (hd : M.det = 1) (there : M ≠ 1)
    (v : Fin 2 → K) : M *ᵥ v = -v := by
  rcases unseen_pair h hd with rfl | rfl
  · exact absurd rfl there
  · simp [neg_mulVec]

end Unseen

/-! ## Moving a defect leaves no trace -/

section Carry

variable {G L : Type*} [Group G]

/-- What is picked up along a list of links, each taken forwards (`true`) or backwards. -/
def carry (U : L → G) : List (L × Bool) → G
  | [] => 1
  | (l, true) :: p => U l * carry U p
  | (l, false) :: p => (U l)⁻¹ * carry U p

/-- **Unseen changes factor out**: a loop notices them only through what they come to along the loop itself. -/
theorem carry_unseen (c U : L → G) (hc : ∀ l g, Commute (c l) g) (p : List (L × Bool)) :
    carry (fun l => c l * U l) p = carry c p * carry U p := by
  induction p with
  | nil => simp [carry]
  | cons s p ih =>
    obtain ⟨l, b⟩ := s
    have commInv : ∀ g, (c l)⁻¹ * g = g * (c l)⁻¹ := fun g => (hc l g).inv_left.eq
    have commP : ∀ g, carry c p * g = g * carry c p := by
      intro g
      clear ih
      induction p with
      | nil => simp [carry]
      | cons s p ih =>
        obtain ⟨k, b⟩ := s
        cases b
        · simp only [carry]; rw [mul_assoc, ih, ← mul_assoc, (hc k g).inv_left.eq, mul_assoc]
        · simp only [carry]; rw [mul_assoc, ih, ← mul_assoc, (hc k g).eq, mul_assoc]
    cases b
    · simp only [carry, ih, _root_.mul_inv_rev]
      rw [← commInv, mul_assoc, mul_assoc, ← mul_assoc (U l)⁻¹, ← commP, mul_assoc]
    · simp only [carry, ih]
      rw [mul_assoc, mul_assoc, ← mul_assoc (U l), ← commP, mul_assoc]

end Carry

section Plane

variable {A : Type*} [CommGroup A] (h u : ℕ → ℕ → A)

/-- The turn round the unit square at `(i, j)`: `h` on links to the right, `u` on links up. -/
def square (i j : ℕ) : A := (h i j / h i (j + 1)) * (u (i + 1) j / u i j)

/-- The turn round the `n` by `m` rectangle at the corner. -/
def around (n m : ℕ) : A :=
  ((∏ i ∈ range n, h i 0) / ∏ i ∈ range n, h i m) * ((∏ j ∈ range m, u n j) / ∏ j ∈ range m, u 0 j)

/-- **Round a rectangle is the product of the squares inside.** So a defect moved about inside, or outside, is not
noticed. -/
theorem around_eq_inside (n m : ℕ) : around h u n m = ∏ i ∈ range n, ∏ j ∈ range m, square h u i j := by
  simp only [square, prod_mul_distrib, around]
  congr 1
  · rw [← prod_div_distrib]
    exact prod_congr rfl fun i _ => (prod_range_div' (fun j => h i j) m).symm
  · rw [prod_comm]
    rw [← prod_div_distrib]
    exact prod_congr rfl fun j _ => (prod_range_div (fun i => u i j) n).symm

end Plane

/-! ## In three directions a defect is a line -/

section Cube

variable {A : Type*} [AddCommGroup A] (X Y Z : Fin 2 → Fin 2 → A)

/-- Faces of a cube, turns added. `X y z`, `Y x z`, `Z x y` are the links along each direction. -/
def faceXY (z : Fin 2) : A := X 0 z + Y 1 z - X 1 z - Y 0 z
/-- The face across the first direction. -/
def faceYZ (x : Fin 2) : A := Y x 0 + Z x 1 - Y x 1 - Z x 0
/-- The face across the second direction. -/
def faceZX (y : Fin 2) : A := Z 0 y + X y 1 - Z 1 y - X y 0

/-- **What enters a cube leaves it.** -/
theorem cube_closed : (faceXY X Y 1 - faceXY X Y 0) + (faceYZ Y Z 1 - faceYZ Y Z 0) +
    (faceZX X Z 1 - faceZX X Z 0) = 0 := by
  simp only [faceXY, faceYZ, faceZX]; abel

/-- **A defect cannot end**: if five faces close, so does the sixth. -/
theorem no_end (h1 : faceXY X Y 0 = 0) (h2 : faceYZ Y Z 1 = 0) (h3 : faceYZ Y Z 0 = 0)
    (h4 : faceZX X Z 1 = 0) (h5 : faceZX X Z 0 = 0) : faceXY X Y 1 = 0 := by
  simpa [h1, h2, h3, h4, h5] using cube_closed X Y Z

end Cube

/-- **On triples, three lines can meet in a cube.** -/
theorem three_lines_meet : ∃ X Y Z : Fin 2 → Fin 2 → ZMod 3,
    faceXY X Y 1 = 1 ∧ faceYZ Y Z 1 = 1 ∧ faceZX X Z 1 = 1 ∧
      faceXY X Y 0 = 0 ∧ faceYZ Y Z 0 = 0 ∧ faceZX X Z 0 = 0 :=
  ⟨!![0, 0; 0, 0], !![0, 0; 0, 1], !![0, 0; 0, 2], by decide⟩

/-- On pairs they cannot. -/
theorem no_three_on_pairs (X Y Z : Fin 2 → Fin 2 → ZMod 2) :
    ¬ (faceXY X Y 1 = 1 ∧ faceYZ Y Z 1 = 1 ∧ faceZX X Z 1 = 1 ∧
      faceXY X Y 0 = 0 ∧ faceYZ Y Z 0 = 0 ∧ faceZX X Z 0 = 0) := by
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  have := cube_closed X Y Z
  rw [h1, h2, h3, h4, h5, h6] at this
  exact absurd this (by decide)

/-! ## What can stand alone -/

/-- **`k` ends and `m` opposite ends are unchanged by the unseen turns exactly when `k - m` is a multiple of `n`.** -/
theorem stands_alone {K : Type*} [Field K] {n : ℕ} [NeZero n] {z : K} (hz : IsPrimitiveRoot z n)
    (k m : ℕ) : z ^ k * (z⁻¹) ^ m = 1 ↔ (n : ℤ) ∣ (k : ℤ) - m := by
  have h0 : z ≠ 0 := hz.ne_zero (NeZero.ne n)
  rw [← hz.zpow_eq_one_iff_dvd, zpow_sub₀ h0, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

/-! ## The cost -/

/-- The cost of a half turn shared equally by `n` squares, a square costing one minus the cosine of its turn. -/
noncomputable def cost (n : ℕ) : ℝ := n * (1 - Real.cos (Real.pi / n))

/-- **Spread out, a defect gets cheap.** -/
theorem spread_cost {n : ℕ} (hn : 0 < n) : cost n ≤ Real.pi ^ 2 / (2 * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.one_sub_sq_div_two_le_cos (x := Real.pi / n)
  calc cost n ≤ n * ((Real.pi / n) ^ 2 / 2) := by
        unfold cost; exact mul_le_mul_of_nonneg_left (by linarith) hn'.le
    _ = Real.pi ^ 2 / (2 * n) := by field_simp

/-- **With smooth turns no amount is a least cost.** -/
theorem no_least_cost {m : ℝ} (hm : 0 < m) : ∃ n : ℕ, 0 < n ∧ cost n < m := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.pi ^ 2 / (2 * m))
  have h0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hpos : 0 < n := by exact_mod_cast h0
  refine ⟨n, hpos, (spread_cost hpos).trans_lt ?_⟩
  rw [div_lt_iff₀ (by positivity)] at hn ⊢
  linarith

/-- **With turns of finitely many sizes there is one**: if every turn but `1` costs at least `m`, so does any defect,
however it is spread. -/
theorem least_cost {G : Type*} [Group G] (c : G → ℝ) {m : ℝ} (h0 : ∀ g, 0 ≤ c g) (hm : ∀ g, g ≠ 1 → m ≤ c g)
    (squares : List G) (defect : squares.prod ≠ 1) : m ≤ (squares.map c).sum := by
  obtain ⟨g, hg, hne⟩ : ∃ g ∈ squares, g ≠ 1 := by
    by_contra hall
    push Not at hall
    exact defect (List.prod_eq_one hall)
  refine (hm g hne).trans (List.single_le_sum ?_ _ (List.mem_map_of_mem hg))
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  exact h0 y

end AlgebraicPhysics.Defects
