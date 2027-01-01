import Distinctions.HiddenTurns

/-!
# Where the record is when light passes a joined graph

Light that meets a port does so by one `×`, and that has three ports: the light that comes in, the light that goes out, and the port it meets. So the port is the record. On one of the light's two routes a mark `K` is put on it, on the
other nothing. Two routes interfere as far as the graph is the same after both.

* **A mark on one port of a join is a full record** (`one_port`): what is left has nothing in common with what was there.
* **The same mark on both ports is no record** (`both_ports`). The two marks cancel, and a sign is left that depends on the way in which the join closed.
* **Only the mirror can pass a node** (`passes_iff`). Going in by one port of a `×` and out by another leaves nothing on the third exactly when the mark is the mirror or nothing, up to size. Any other mark is left behind there.
* **So a mark travels** (`travels`). Along any walk through links of the four ways, a mirror at the start is the same as a mirror at the end, up to a sign that the links fix. Nothing is left on the way. Two routes with the same ends leave
  the same marks there, and through the links themselves they agree in sign too (`two_walks`). The `−1` of `tools/join-grid/Crossing.py` needs a turn in a link, which says nothing about sides.

**Assumed:** light meets each port on its way once, and puts the same mark on each. Ports hold real numbers, and the number of a graph is the sum in `HiddenTurns.lean`.
-/

namespace Distinctions.Passing

open Matrix Finset Distinctions.LeftBehind Distinctions.HiddenTurns

/-- The mirror. -/
def mirror : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- The sign that a mirror gives to a side. -/
def sign (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

theorem sign_add (x y : ZMod 2) : sign (x + y) = sign x * sign y := by
  have h : (1 : ZMod 2) ≠ 0 := by decide
  have t : (1 : ZMod 2) + 1 = 0 := by decide
  refine both (Q := fun x => ∀ y, sign (x + y) = sign x * sign y) (fun y => by simp [sign]) (both ?_ ?_) x y <;> simp [sign, h, t]

theorem sign_sq (x : ZMod 2) : sign x * sign x = 1 := by unfold sign; split_ifs <;> norm_num

/-- What two joined ports have in common, before and after. -/
def common (A B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

/-- **A mirror on one port only is a full record.** -/
theorem one_port (p : Kind) : common (way p) (mirror * way p) = 0 := by
  refine kinds (fun p => common (way p) (mirror * way p) = 0) ?_ ?_ ?_ ?_ p <;> simp [common, way, mirror, Fin.sum_univ_two, Matrix.mul_apply]

/-- **A mirror on both ports is none**, and leaves the sign of the way. -/
theorem both_ports (p : Kind) : mirror * way p * mirrorᵀ = sign p.2 • way p := by
  have h : (1 : ZMod 2) ≠ 0 := by decide
  refine kinds (fun p => mirror * way p * mirrorᵀ = sign p.2 • way p) ?_ ?_ ?_ ?_ p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [way, mirror, sign, h, Matrix.mul_apply, Fin.sum_univ_two]

/-- A `×` node in its own names: all three ports hold the same side. -/
def node (x y z : Fin 2) : ℝ := if x = z ∧ y = z then 1 else 0

/-- The node with the mark `K` on two of its ports. -/
def marked (K : Matrix (Fin 2) (Fin 2) ℝ) (x y z : Fin 2) : ℝ := ∑ i, ∑ j, K x i * K y j * node i j z

/-- **Only the mirror, or nothing, passes a node without leaving a record**, up to size. -/
theorem passes_iff (K : Matrix (Fin 2) (Fin 2) ℝ) :
    (∃ c ≠ 0, ∀ x y z, marked K x y z = c * node x y z) ↔ ∃ k : ℝ, k ≠ 0 ∧ (K = k • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∨ K = k • mirror) := by
  constructor
  · rintro ⟨c, hc, h⟩
    have a := h 0 0 0; have b := h 1 1 1; have d := h 1 1 0; have e := h 0 0 1
    simp [marked, node, Fin.sum_univ_two] at a b d e
    have a0 : K 0 0 ≠ 0 := fun z => hc (by rw [← a, z]; ring)
    refine ⟨K 0 0, a0, ?_⟩
    have s : (K 1 1 - K 0 0) * (K 1 1 + K 0 0) = 0 := by linear_combination b - a
    rcases mul_eq_zero.mp s with s | s
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [d, e]; linarith
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [mirror, d, e]; linarith
  · rintro ⟨k, hk, rfl | rfl⟩ <;> refine ⟨k * k, mul_ne_zero hk hk, fun x y z => ?_⟩ <;> fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp [marked, node, mirror, Fin.sum_univ_two]

variable {V E : Type*} [Fintype E] {src tgt : E → V} {M : E → Link}

/-- **A mark travels.** For every choice of sides that counts, a mirror at the start of a walk is a mirror at its end, times the sign of the links between. -/
theorem travels {n : ℕ} (v : ℕ → V) (w : ℕ → E) (c : ℕ → ZMod 2) (path : ∀ i < n, (src (w i) = v i ∧ tgt (w i) = v (i + 1)) ∨ (src (w i) = v (i + 1) ∧ tgt (w i) = v i))
    (told : ∀ i < n, Says (M (w i)) (c i)) (s : V → ZMod 2) : sign (s (v 0)) * term src tgt M s = sign (∑ i ∈ range n, c i) * sign (s (v n)) * term src tgt M s := by
  by_cases hs : term src tgt M s = 0
  · simp [hs]
  have two : ∀ a : ZMod 2, a + a = 0 := by decide
  have go : ∀ k ≤ n, s (v 0) = ∑ i ∈ range k, c i + s (v k) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have a := says_term (told k hk) hs
      rw [ih (by omega), sum_range_succ]
      rcases path k hk with ⟨p, q⟩ | ⟨p, q⟩ <;> rw [p, q] at a <;> rw [a]
      · rw [add_assoc, add_comm (s (v k)), ← add_assoc (c k), two, zero_add]
      · ring
  rw [go n le_rfl, sign_add]

/-- **Two walks with the same ends agree**, for every choice of sides that counts. So through the links themselves there is never a `−1` between two routes. -/
theorem two_walks {n m : ℕ} (v v' : ℕ → V) (w w' : ℕ → E) (c c' : ℕ → ZMod 2)
    (path : ∀ i < n, (src (w i) = v i ∧ tgt (w i) = v (i + 1)) ∨ (src (w i) = v (i + 1) ∧ tgt (w i) = v i)) (told : ∀ i < n, Says (M (w i)) (c i))
    (path' : ∀ i < m, (src (w' i) = v' i ∧ tgt (w' i) = v' (i + 1)) ∨ (src (w' i) = v' (i + 1) ∧ tgt (w' i) = v' i)) (told' : ∀ i < m, Says (M (w' i)) (c' i))
    (start : v 0 = v' 0) (stop : v n = v' m) {s : V → ZMod 2} (hs : term src tgt M s ≠ 0) : sign (∑ i ∈ range n, c i) = sign (∑ i ∈ range m, c' i) := by
  have a := travels v w c path told s; have b := travels v' w' c' path' told' s
  rw [start, b, stop] at a
  have k : sign (s (v' m)) ≠ 0 := by unfold sign; split_ifs <;> norm_num
  exact (mul_right_cancel₀ k (mul_right_cancel₀ hs a)).symm

end Distinctions.Passing
