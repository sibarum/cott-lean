import Distinctions.Passing

/-!
# Which light can take a route and still show two of them

Light puts a mark on each port it meets. `Passing.lean` assumes that the mark is the same at every port, and that it is the mirror. Here both follow, for a route that goes in by one port of a `×` and out by another.

* **The mirror is the only mark that keeps sizes and leaves no record at the node** (`only_mirror`). The marks on the two ports need not be taken to be the same: they come out the same, up to sign.
* **Nothing crosses a `+` that way** (`plus_stops`).
* **The crossed mirror needs all three ports of a `×`** (`three_ports`), so it goes on in every direction at once, and that is not a route.
* **A mirror whose axis is turned by `a` leaves `cos² 2a` of each node as it was** (`kept`), so over a long route only the mirror is left.
* **Once the joins have closed there are more** (`cancels_iff`). A mark on both ports of a join cancels for all four ways exactly when it is itself one of the four, up to size. So light with the crossed mirror then leaves no record either. Its signs are fixed by the ways of the
  joins and not by the turns (`tools/join-grid/OnlyMirror.py`).

**Assumed:** a mark keeps sizes, and ports hold real numbers.
-/

namespace Distinctions.OnlyMirror

open Matrix Finset Distinctions.LeftBehind Distinctions.Passing

abbrev Mark := Matrix (Fin 2) (Fin 2) ℝ

/-- The mark `K` on the first port of a node, `L` on the second and `N` on the third. -/
def on3 (T : Fin 2 → Fin 2 → Fin 2 → ℝ) (K L N : Mark) (x y z : Fin 2) : ℝ := ∑ i, ∑ j, ∑ k, K x i * L y j * N z k * T i j k

/-- A mark that changes no size. -/
def Keeps (K : Mark) : Prop := K 0 0 ^ 2 + K 1 0 ^ 2 = 1 ∧ K 0 1 ^ 2 + K 1 1 ^ 2 = 1 ∧ K 0 0 * K 0 1 + K 1 0 * K 1 1 = 0

/-- The `+` node, with the third port named so that the three numbers add to nothing. All three ports are then alike. -/
def plus (x y z : Fin 2) : ℝ := if x.val + y.val + z.val = 2 then 1 else 0


theorem pm {x : ℝ} (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have : (x - 1) * (x + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · left; linarith
  · right; linarith

/-- **Two marks that keep sizes leave no record at a `×` exactly when both are nothing or both are the mirror**, up to sign. -/
theorem only_mirror {K L : Mark} (hK : Keeps K) (hL : Keeps L) :
    (∃ c : ℝ, c ≠ 0 ∧ ∀ x y z, on3 node K L 1 x y z = c * node x y z) ↔ ((K = 1 ∨ K = -1) ∧ (L = 1 ∨ L = -1)) ∨ ((K = mirror ∨ K = -mirror) ∧ (L = mirror ∨ L = -mirror)) := by
  constructor
  · rintro ⟨c, hc, h⟩
    have a := h 0 0 0; have b := h 1 1 1; have d := h 1 0 0; have e := h 0 1 0; have f := h 0 1 1; have g := h 1 0 1
    simp [on3, node, Fin.sum_univ_two] at a b d e f g
    have k0 : K 0 0 ≠ 0 := fun z => hc (by rw [← a, z, zero_mul])
    have l0 : L 0 0 ≠ 0 := fun z => hc (by rw [← a, z, mul_zero])
    have k1 : K 1 1 ≠ 0 := fun z => hc (by rw [← b, z, zero_mul])
    have l1 : L 1 1 ≠ 0 := fun z => hc (by rw [← b, z, mul_zero])
    have k10 : K 1 0 = 0 := d.resolve_right l0
    have l10 : L 1 0 = 0 := e.resolve_left k0
    have k01 : K 0 1 = 0 := f.resolve_right l1
    have l01 : L 0 1 = 0 := g.resolve_left k1
    obtain ⟨p, q, -⟩ := hK; obtain ⟨r, s, -⟩ := hL
    rw [k10] at p; rw [k01] at q; rw [l10] at r; rw [l01] at s
    have t : K 0 0 * L 0 0 = K 1 1 * L 1 1 := a.trans b.symm
    rcases pm (x := K 0 0) (by linarith) with p | p <;> rcases pm (x := K 1 1) (by linarith) with q | q <;> rcases pm (x := L 0 0) (by linarith) with r | r <;>
      rcases pm (x := L 1 1) (by linarith) with s | s <;> rw [p, q, r, s] at t <;> norm_num at t <;>
      first
      | (left; constructor <;> first
          | (left; ext i j; fin_cases i <;> fin_cases j <;> simp [*]; done)
          | (right; ext i j; fin_cases i <;> fin_cases j <;> simp [*]; done))
      | (right; constructor <;> first
          | (left; ext i j; fin_cases i <;> fin_cases j <;> simp [mirror, *]; done)
          | (right; ext i j; fin_cases i <;> fin_cases j <;> simp [mirror, *]; done))
  · have go : ∀ (c : ℝ), c ≠ 0 → (∀ x y z, on3 node K L 1 x y z = c * node x y z) → ∃ c : ℝ, c ≠ 0 ∧ ∀ x y z, on3 node K L 1 x y z = c * node x y z := fun c h k => ⟨c, h, k⟩
    rintro (⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩) <;>
      first
      | (refine go 1 (by norm_num) fun x y z => ?_; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [on3, node, mirror, Matrix.one_apply, Fin.sum_univ_two]; done)
      | (refine go (-1) (by norm_num) fun x y z => ?_; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [on3, node, mirror, Matrix.one_apply, Fin.sum_univ_two]; done)

/-- **Nothing crosses a `+`.** Marks that keep sizes and leave no record there do nothing. -/
theorem plus_stops {K L : Mark} (hK : Keeps K) (hL : Keeps L) {c : ℝ} (hc : c ≠ 0) (h : ∀ x y z, on3 plus K L 1 x y z = c * plus x y z) : (K = 1 ∨ K = -1) ∧ (L = 1 ∨ L = -1) := by
  have a := h 0 0 0; have b := h 1 1 0; have d := h 1 0 1; have e := h 0 1 1; have f := h 0 0 1; have g := h 1 1 1; have i := h 1 0 0; have j := h 0 1 0
  simp [on3, plus, Fin.sum_univ_two] at a b d e f g i j
  obtain ⟨p, q, r⟩ := hK; obtain ⟨s, t, u⟩ := hL
  have k : K 0 1 = 0 ∨ L 0 1 = 0 := a
  have k01 : K 0 1 = 0 := by
    by_contra z
    have l01 := k.resolve_left z
    have l11 : L 1 1 = 0 := j.resolve_left z
    rw [l01, l11] at t; norm_num at t
  have l01 : L 0 1 = 0 := by
    by_contra z
    have k11 : K 1 1 = 0 := i.resolve_right z
    rw [k01, k11] at q; norm_num at q
  rw [k01] at q r; rw [l01] at t u
  have q' : K 1 1 ^ 2 = 1 := by linarith
  have t' : L 1 1 ^ 2 = 1 := by linarith
  have k10 : K 1 0 = 0 := by rcases pm q' with z | z <;> rw [z] at r <;> linarith
  have l10 : L 1 0 = 0 := by rcases pm t' with z | z <;> rw [z] at u <;> linarith
  simp only [k01, l01, k10, l10, zero_mul, mul_zero, add_zero, zero_add] at b d e
  have x : K 0 0 = K 1 1 := by
    have l : L 1 1 ≠ 0 := fun z => by rw [z] at t'; norm_num at t'
    exact mul_right_cancel₀ l (e.trans b.symm)
  have y : L 0 0 = L 1 1 := by
    have l : K 1 1 ≠ 0 := fun z => by rw [z] at q'; norm_num at q'
    exact mul_left_cancel₀ l (d.trans b.symm)
  constructor
  · rcases pm q' with z | z
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [x, z, k01, k10]
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [x, z, k01, k10]
  · rcases pm t' with z | z
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [y, z, l01, l10]
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [y, z, l01, l10]

/-- The crossed mirror. -/
def crossed : Mark := !![0, 1; 1, 0]

/-- **The crossed mirror on all three ports of a `×` leaves it as it was.** By `only_mirror` two are not enough. -/
theorem three_ports (x y z : Fin 2) : on3 node crossed crossed crossed x y z = node x y z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [on3, node, crossed, Fin.sum_univ_two]

/-- What a filter's step can put on a port: a mirror whose axis is turned by `a`. At an eighth of a turn it is the crossed mirror. -/
noncomputable def off (a : ℝ) : Mark := !![Real.cos (2 * a), Real.sin (2 * a); Real.sin (2 * a), -Real.cos (2 * a)]

/-- **What is left of the node is `cos² 2a` of what was there.** -/
theorem kept (a : ℝ) : (∑ x, ∑ y, ∑ z, on3 node (off a) (off a) 1 x y z * node x y z) / ∑ x, ∑ y, ∑ z, node x y z ^ 2 = Real.cos (2 * a) ^ 2 := by
  have n : ∑ x, ∑ y, ∑ z, node x y z ^ 2 = 2 := by simp only [node, Fin.sum_univ_two]; norm_num
  have m : ∑ x, ∑ y, ∑ z, on3 node (off a) (off a) 1 x y z * node x y z = 2 * Real.cos (2 * a) ^ 2 := by
    simp only [on3, node, off, Fin.sum_univ_two, Matrix.one_apply]; norm_num; ring
  rw [n, m]; ring

/-- **Once a join has closed, a mark on both its ports cancels for every way exactly when the mark is of the four itself**, up to size. -/
theorem cancels_iff (K : Mark) : (∀ p, ∃ c : ℝ, c ≠ 0 ∧ K * way p * Kᵀ = c • way p) ↔ ∃ q, ∃ k : ℝ, k ≠ 0 ∧ K = k • way q := by
  constructor
  · intro h
    obtain ⟨c, hc, a⟩ := h (0, 0); obtain ⟨d, hd, b⟩ := h (1, 0)
    have a0 := congrFun (congrFun a 0) 0; have a1 := congrFun (congrFun a 1) 1; have a2 := congrFun (congrFun a 0) 1
    have b0 := congrFun (congrFun b 0) 0; have b1 := congrFun (congrFun b 1) 1; have b2 := congrFun (congrFun b 0) 1
    simp [way, Matrix.mul_apply, Fin.sum_univ_two] at a0 a1 a2 b0 b1 b2
    have n0 : K 0 0 ^ 2 + K 0 1 ^ 2 ≠ 0 := by rw [show K 0 0 ^ 2 + K 0 1 ^ 2 = c by linear_combination a0]; exact hc
    have n1 : K 1 0 ^ 2 + K 1 1 ^ 2 ≠ 0 := by rw [show K 1 0 ^ 2 + K 1 1 ^ 2 = c by linear_combination a1]; exact hc
    have x : K 0 0 * K 1 0 = 0 := by linear_combination (a2 + b2) / 2
    have y : K 0 1 * K 1 1 = 0 := by linear_combination (a2 - b2) / 2
    have sq : K 1 1 ^ 2 = K 0 0 ^ 2 := by linear_combination (a1 - a0 - b0 - b1) / 2
    have sq' : K 1 0 ^ 2 = K 0 1 ^ 2 := by linear_combination (a1 - a0 + b0 + b1) / 2
    rcases mul_eq_zero.mp x with z | z
    · have w : K 1 1 = 0 := by rw [z] at sq; simpa using sq
      have m : K 0 1 ≠ 0 := fun h => n0 (by rw [z, h]; norm_num)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq' with h | h
      · exact ⟨(0, 1), K 0 1, m, by ext i j; fin_cases i <;> fin_cases j <;> simp [way, z, w, h]⟩
      · exact ⟨(1, 1), K 0 1, m, by ext i j; fin_cases i <;> fin_cases j <;> simp [way, z, w, h]⟩
    · have w : K 0 1 = 0 := by rw [z] at sq'; simpa using sq'.symm
      have m : K 0 0 ≠ 0 := fun h => n0 (by rw [w, h]; norm_num)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h | h
      · exact ⟨(0, 0), K 0 0, m, by ext i j; fin_cases i <;> fin_cases j <;> simp [way, z, w, h]⟩
      · exact ⟨(1, 0), K 0 0, m, by ext i j; fin_cases i <;> fin_cases j <;> simp [way, z, w, h]⟩
  · rintro ⟨q, k, hk, rfl⟩ p
    have t : ∀ q p : Kind, ∃ c : ℝ, c ≠ 0 ∧ way q * way p * (way q)ᵀ = c • way p := by
      intro q p
      refine kinds (fun q => ∃ c : ℝ, c ≠ 0 ∧ way q * way p * (way q)ᵀ = c • way p) ?_ ?_ ?_ ?_ q <;>
      refine kinds (fun p => ∃ c : ℝ, c ≠ 0 ∧ way _ * way p * (way _)ᵀ = c • way p) ?_ ?_ ?_ ?_ p <;>
      first
      | (refine ⟨1, by norm_num, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [way, Matrix.mul_apply, Fin.sum_univ_two]; done)
      | (refine ⟨-1, by norm_num, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [way, Matrix.mul_apply, Fin.sum_univ_two]; done)
    obtain ⟨c, hc, e⟩ := t q p
    exact ⟨k * k * c, mul_ne_zero (mul_ne_zero hk hk) hc, by rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, e, smul_smul, smul_smul]⟩

end Distinctions.OnlyMirror
