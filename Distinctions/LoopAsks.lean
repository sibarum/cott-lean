import Distinctions.OneGraph
import Distinctions.Filter

/-!
# Whether a loop asks what a filter asks

A loop that keeps an opposite has two answers, each other's opposites (`OneGraph.lean`). That is the form of a question put by a filter. Here the two are compared, for ports that hold
real numbers and the usual opposite `p/q ↦ −q/p`.

**The questions are the same.**

* For each direction `v` there is a loop, the mirror at `v`, that keeps the opposite and that `v` and its opposite fit (`mirror_keeps`, `mirror_fits`).
* **There is no other**: a loop that keeps the opposite and that some value fits is closed, or is the mirror at that value (`only_mirrors`).
* One `+` and one `×` are not enough for this. They give only the direction of `1` and `−1` (`one_each`). Three constraints give every direction but that of `0` and `1/0` (`three_constraints`),
  and `0` and `1/0` are what `x ↦ −x` leaves alone (`axis`).

**The odds are the same, if it does not matter which end is asked first** (`same_odds`). Ask the far end with a filter and the near end with a loop. Suppose an answer of the loop acts as a port that
holds it, exactly one of its two answers occurs, and either end can be asked first. Then the loop answers as often as a filter would. How often it answers when nothing else is asked is not
put in.

**A loop is not a whole filter.** The step of a filter is a mirror and a record: the record stays for one answer of the mirror and flips for the other (`filter_is_mirror`). The mirror alone leaves no
record (`mirror_twice`: it only sends the light on), so it is the question and not the measurement.

Not shown: that a loop has odds at all, and the same for ports that hold `i`.
-/

namespace Distinctions.LoopAsks

open Matrix Real Distinctions.Chains Distinctions.Probes

/-- The mirror at `v`: it leaves `v` as it is and turns its opposite into minus itself, up to size. -/
def mirror (v : Val) : Table := !![v 0 ^ 2 - v 1 ^ 2, 2 * v 0 * v 1; 2 * v 0 * v 1, v 1 ^ 2 - v 0 ^ 2]

theorem mirror_on (v : Val) : mirror v *ᵥ v = Filter.sq v • v ∧ mirror v *ᵥ opp v = -Filter.sq v • opp v := by
  constructor <;> ext i <;> fin_cases i <;> simp [mirror, opp, Filter.sq, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- **A direction and its opposite fit its mirror.** -/
theorem mirror_fits (v : Val) : Fits (mirror v) v ∧ Fits (mirror v) (opp v) := by
  constructor
  · rw [Fits, (mirror_on v).1]; simp [Probes.cross]; ring
  · rw [Fits, (mirror_on v).2]; simp [Probes.cross]; ring

theorem mirror_twice (v : Val) : mirror v * mirror v = Filter.sq v ^ 2 • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mirror, Filter.sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem mirror_det (v : Val) (hv : v ≠ 0) : (mirror v).det ≠ 0 := by
  have h := pow_pos (sq_pos hv) 2
  have e : (mirror v).det = -(v 0 ^ 2 + v 1 ^ 2) ^ 2 := by simp [mirror, Matrix.det_fin_two]; ring
  rw [e]; exact (neg_neg_of_pos h).ne

/-- As a step of a loop. -/
noncomputable def mirrorStep (v : Val) (hv : v ≠ 0) : Step := Matrix.GeneralLinearGroup.mkOfDetNeZero (mirror v) (mirror_det v hv)

/-- **A mirror keeps the usual opposite.** -/
theorem mirror_keeps (v : Val) (hv : v ≠ 0) : mirrorStep v hv • Opp.of usual usual_sq = Opp.of usual usual_sq := by
  refine (Probes.keeps_iff _ usual_sq).2 (.inr ?_)
  change mirror v * usual = -(usual * mirror v)
  ext i j; fin_cases i <;> fin_cases j <;> simp [mirror, usual, Matrix.mul_apply, Fin.sum_univ_two]

/-- **There is no other such loop**: it leaves every value alone, or it is the mirror at a value that fits. -/
theorem only_mirrors {g : Step} (k : g • Opp.of usual usual_sq = Opp.of usual usual_sq) {v : Val} (hv : v ≠ 0) (f : Fits g.1 v) :
    (∃ l : ℝ, g.1 = l • 1) ∨ ∃ l : ℝ, g.1 = l • mirror v := by
  have q := sq_pos hv
  rcases (Probes.keeps_iff _ usual_sq).1 k with c | c
  all_goals
    have a := congrFun (congrFun c 0) 0
    have b := congrFun (congrFun c 0) 1
    simp [usual, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at a b
    simp [Fits, Probes.cross, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at f
  · left
    have b0 : g.1 0 1 = 0 := by
      refine (mul_eq_zero.1 (?_ : g.1 0 1 * (v 0 ^ 2 + v 1 ^ 2) = 0)).resolve_right q.ne'
      linear_combination (-1 : ℝ) * f + v 0 ^ 2 * a - v 0 * v 1 * b
    refine ⟨g.1 0 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [b0] <;> linarith
  · right
    refine ⟨(g.1 0 0 * (v 0 ^ 2 - v 1 ^ 2) + 2 * g.1 0 1 * v 0 * v 1) / (v 0 ^ 2 + v 1 ^ 2) ^ 2, ?_⟩
    have c10 : g.1 1 0 = g.1 0 1 := by linarith
    have c11 : g.1 1 1 = -g.1 0 0 := by linarith
    rw [c10, c11] at f
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_pos q 2).ne']
    fin_cases i <;> fin_cases j <;> simp [mirror, c10, c11]
    · linear_combination (-2 * v 0 * v 1) * f
    · linear_combination (v 0 ^ 2 - v 1 ^ 2) * f
    · linear_combination (v 0 ^ 2 - v 1 ^ 2) * f
    · linear_combination (2 * v 0 * v 1) * f

/-- **One `+` and one `×` give one direction only.** The loop `x + y = s`, `x × y = p` keeps the usual opposite only when `s = 0` and `p = ±1`, and of those only `p = −1` has numbers that fit: `1` and `−1`. -/
theorem one_each {s p : ℝ} {hp : p ≠ 0} (k : round s p hp • Opp.of usual usual_sq = Opp.of usual usual_sq) : s = 0 ∧ (p = 1 ∨ p = -1) := by
  obtain ⟨-, h⟩ := OnePort.round_kept usual_sq k
  simp [usual] at h
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨a, .inl b⟩
  · exact ⟨a, .inr b⟩

/-- Past a `+` with `c` in a small port, and past a `×` with `c` in the big one. -/
def plus (c : ℝ) : Table := !![1, c; 0, 1]
def part (c : ℝ) : Table := !![0, c; 1, 0]

/-- **Three constraints give every other direction**: `x + m' = m`, `m × n = 1 + c²`, `n + c = x`, with `m' = −c`. -/
theorem three_constraints {v : Val} (h0 : v 0 ≠ 0) (h1 : v 1 ≠ 0) : ∃ c : ℝ, mirror v = (2 * v 0 * v 1) • (plus c * part (1 + c ^ 2) * plus (-c)) := by
  refine ⟨(v 0 ^ 2 - v 1 ^ 2) / (2 * v 0 * v 1), ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [mirror, plus, part] <;> field_simp <;> ring

/-- The direction of `0` and `1/0` is that of `x ↦ −x`. -/
theorem axis : mirror ![1, 0] = !![1, 0; 0, -1] ∧ mirror ![0, 1] = !![-1, 0; 0, 1] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [mirror]

/-! ## The step of a filter -/

/-- **A filter is a mirror and a record.** The part that the mirror leaves as it is leaves the record alone, and the part that it turns into minus itself flips the record. -/
theorem filter_is_mirror {u : Val} (h : Filter.sq u = 1) (M : Filter.Both) (r : Fin 2) :
    Filter.step u M r = (1 / 2 : ℝ) • ((M r + mirror u *ᵥ M r) + (M (1 - r) - mirror u *ᵥ M (1 - r))) := by
  have m : ∀ x, mirror u *ᵥ x = (2 : ℝ) • Filter.along u x - x := fun x => by
    unfold Filter.sq at h
    ext i; fin_cases i <;> simp [mirror, Filter.along, Filter.dot, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · linear_combination -x 0 * h
    · linear_combination -x 1 * h
  have o : ∀ x, Filter.along (opp u) x = x - Filter.along u x := fun x => eq_sub_of_add_eq' (Filter.parts h x)
  fin_cases r
  · change Filter.along u (M 0) + Filter.along (opp u) (M 1) = (1 / 2 : ℝ) • ((M 0 + mirror u *ᵥ M 0) + (M 1 - mirror u *ᵥ M 1))
    rw [m, m, o]; module
  · change Filter.along u (M 1) + Filter.along (opp u) (M 0) = (1 / 2 : ℝ) • ((M 1 + mirror u *ᵥ M 1) + (M 0 - mirror u *ᵥ M 0))
    rw [m, m, o]; module

/-! ## The odds -/

/-- `L w v` is how often a loop that `v` fits answers `v` at the near end, when the far end gave `w`. -/
structure LoopOdds (D : (Val → Prop) → Val → ℝ) (A : Val → ℝ) (L : Val → Val → ℝ) : Prop where
  /-- Exactly one of its two answers occurs. -/
  one : ∀ w v, w ≠ 0 → v ≠ 0 → L w v + L w (opp v) = 1
  /-- **Either end can be asked first.** Asked first, the loop answers `v` with some frequency `t`, and `v` then acts as a port that holds it. -/
  either : ∀ v (hv : v ≠ 0), ∃ t : ℝ, ∀ w, w ≠ 0 → A w * L w v = t * D (Tree.holds v hv : Tree ℝ Unit).says w

theorem share_self (v : Val) : Chains.share v v = 0 := by rw [Chains.share, show v 0 * v 1 - v 1 * v 0 = 0 by ring]; simp

theorem share_opp {v w : Val} (hv : v ≠ 0) (hw : w ≠ 0) : Chains.share v w + Chains.share (opp v) w = 1 := by
  have a := (sq_pos hv).ne'
  have b := (sq_pos hw).ne'
  have e : (opp v) 0 ^ 2 + (opp v) 1 ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by simp [opp]; ring
  rw [Chains.share, Chains.share, e, ← add_div, div_eq_one_iff_eq (mul_ne_zero a b)]
  simp [opp]; ring

/-- **A loop answers as often as a filter does.** -/
theorem same_odds {D : (Val → Prop) → Val → ℝ} {A : Val → ℝ} {L : Val → Val → ℝ} (O : Odds D A) (H : Asks D A) (Q : LoopOdds D A L) {v w : Val} (hv : v ≠ 0) (hw : w ≠ 0) :
    L w v = Chains.share w v ∧ L w v = D (Tree.holds w hw : Tree ℝ Unit).says v := by
  have sq : ∀ {a b : Val} (ha : a ≠ 0), b ≠ 0 → D (Tree.holds a ha : Tree ℝ Unit).says b = Chains.share a b := fun ha hb =>
    squared_rule_of_chains O H ha (fun _ => Iff.rfl) hb
  have ov := Polarizers.opp_ne hv
  obtain ⟨t, ht⟩ := Q.either v hv
  obtain ⟨t', ht'⟩ := Q.either (opp v) ov
  have key : ∀ u, u ≠ 0 → t * Chains.share v u + t' * Chains.share (opp v) u = 1 / 2 := fun u hu => by
    have a := ht u hu
    have b := ht' u hu
    rw [sq hv hu, half O hu] at a
    rw [sq ov hu, half O hu] at b
    linear_combination (1 / 2 : ℝ) * Q.one u v hu hv - a - b
  have k := key (opp v) ov
  rw [share_self, mul_zero, add_zero, show Chains.share v (opp v) = 1 by linear_combination share_opp hv ov - share_self (opp v), mul_one] at k
  have a := ht w hw
  rw [sq hv hw, half O hw, k] at a
  have c : Chains.share v w = Chains.share w v := by rw [Chains.share, Chains.share, mul_comm (v 0 ^ 2 + v 1 ^ 2)]; congr 1; ring
  have r : L w v = Chains.share w v := by rw [← c]; linear_combination 2 * a
  exact ⟨r, by rw [r, sq hw hv]⟩

/-- The squared rule meets it, so the assumptions do not contradict each other. -/
theorem met : LoopOdds born (fun _ => 1 / 2) Chains.share where
  one w v hw hv := by
    have c : ∀ a b : Val, Chains.share a b = Chains.share b a := fun a b => by rw [Chains.share, Chains.share, mul_comm (a 0 ^ 2 + a 1 ^ 2)]; congr 1; ring
    rw [c w v, c w (opp v)]; exact share_opp hv hw
  either v hv := ⟨1 / 2, fun w _ => by
    rw [show born (Tree.holds v hv : Tree ℝ Unit).says w = Chains.share v w from born_eq hv (fun _ => Iff.rfl) w, Chains.share, Chains.share, mul_comm (w 0 ^ 2 + w 1 ^ 2)]; congr 2; ring⟩

end Distinctions.LoopAsks
