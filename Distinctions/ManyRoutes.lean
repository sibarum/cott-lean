import Distinctions.OnlyMirror

/-!
# When light crosses a growing graph, and by how many routes

`OnlyMirror.lean` leaves a gap: in a finished graph light with the crossed mirror leaves no record either. Could a graph that is still growing rule it out?

* **When the light comes makes no difference** (`any_time`). Put the mark of one of the four ways on both ports of a join that is still to be made, whatever the two ports hold. Each way of closing then gets the number it would have had, times a sign that depends only on
  the two ways. So a record that the crossed mirror leaves at a node is undone when the joins close, and what is left is the sign that it would have met in the finished graph. Growing does not close the gap.
* **The number of routes does make one** (`random_signs`). If every link gives a sign of its own, as often `−1` as `+1`, the squares of the sum over `N` routes average to `N`. If all routes agree, as for the mirror, the square is `N²` (`agree`). So light with the
  crossed mirror is weaker by the number of its routes.

**Assumed:** light takes all its routes with equal strength, and odds are squares. That the signs are spread evenly comes from the nodes: `kept` in `OnlyMirror.lean` is `0` for the crossed mirror. It is checked in `tools/join-grid/Growing.py` for one graph.
-/

namespace Distinctions.ManyRoutes

open Matrix Finset Distinctions.LeftBehind Distinctions.Passing Distinctions.OnlyMirror

/-- **When the light comes makes no difference.** `M` is anything that two ports hold together, `q` the light's mark and `p` the way in which the join closes afterwards. The sign is that of taking one kind round the other. -/
theorem any_time (q p : Kind) (M : Mark) : common (way p) (way q * M * (way q)ᵀ) = sgn p q * common (way p) M := by
  have h : (1 : ZMod 2) ≠ 0 := by decide
  have t : (1 : ZMod 2) + 1 = 0 := by decide
  rw [Matrix.eta_fin_two M]
  refine kinds (fun q => common (way p) (way q * _ * (way q)ᵀ) = sgn p q * common (way p) _) ?_ ?_ ?_ ?_ q <;>
  refine kinds (fun p => common (way p) (way _ * _ * (way _)ᵀ) = sgn p _ * common (way p) _) ?_ ?_ ?_ ?_ p <;>
    simp [common, way, sgn, h, t, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The sign of a link: `−1` if there is a mirror in the way in which it closed. -/
def sg (b : Bool) : ℝ := if b then -1 else 1

/-- The sign of a route. A route is the set of links that it takes. -/
def route (s : E → Bool) (r : Finset E) : ℝ := ∏ e ∈ r, sg (s e)

theorem two_routes (r t : Finset E) : ∑ s : E → Bool, route s r * route s t = if r = t then 2 ^ Fintype.card E else 0 := by
  have h : ∀ s : E → Bool, route s r * route s t = ∏ e, (if e ∈ r then sg (s e) else 1) * (if e ∈ t then sg (s e) else 1) := by
    intro s; rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter]; rfl
  simp_rw [h]
  rw [← Fintype.prod_sum (fun (e : E) (b : Bool) => (if e ∈ r then sg b else 1) * (if e ∈ t then sg b else 1))]
  split_ifs with k
  · subst k
    rw [prod_congr rfl (g := fun _ => (2 : ℝ)) fun e _ => by by_cases m : e ∈ r <;> simp [m, sg] <;> norm_num]
    simp
  · obtain ⟨e, he⟩ : ∃ e, ¬(e ∈ r ↔ e ∈ t) := by
      by_contra z; push Not at z; exact k (Finset.ext z)
    refine prod_eq_zero (mem_univ e) ?_
    by_cases m : e ∈ r <;> by_cases n : e ∈ t <;> simp [m, n, sg] at he ⊢

/-- **With a sign of its own on every link, the square of the sum over the routes averages to their number.** -/
theorem random_signs (R : Finset (Finset E)) : (∑ s : E → Bool, (∑ r ∈ R, route s r) ^ 2) / 2 ^ Fintype.card E = R.card := by
  have h : ∑ s : E → Bool, (∑ r ∈ R, route s r) ^ 2 = R.card * 2 ^ Fintype.card E := by
    simp_rw [sq, sum_mul_sum]
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset (E → Bool))), two_routes]
    simp
  rw [h]; field_simp

/-- If all routes agree it is the square of their number. -/
theorem agree (R : Finset (Finset E)) : (∑ r ∈ R, route (fun _ => false) r) ^ 2 = (R.card : ℝ) ^ 2 := by simp [route, sg]

end Distinctions.ManyRoutes
